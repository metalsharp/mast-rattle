// Copyright 2026 MetalSharp
// SPDX-License-Identifier: Apache-2.0

// run GROUP COUNT SEED [compat]: runs single instructions, and a few short sequences, on this processor, and
// writes what each did to standard output for `arm64-check`.
//
// GROUP is integer, float, vector, memory, branch, system or all, or call: svc and brk. Those are written without
// being run, for a program that puts something else in the processor's place: see sail/execute.c. `compat` first asks macOS for the thread
// mode that has x86's parity and adjust flags, which takes an entitlement.

#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <unistd.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

struct state {
  u64 x[31], sp, pc, nzcv, fpcr, fpsr;
  _Alignas(16) u64 v[32][2];
};

struct record {
  u32 count, status;  // 0: it came to `after.pc`, 1: undefined, 2: a fault
  u32 words[4];
  u8 before[800], after[800];  // `struct state`, which a record doesn't align
  u64 changed, unused;
  u8 memory[192];  // of the page, from `changed` on
};
_Static_assert(sizeof(struct state) == 800 && sizeof(struct record) == 24 + 1600 + 208, "what enter.s has");

void mast_enter(struct record *, void *);
extern char mast_leave[];

enum { PAGE = 16384, CODE = 4 * PAGE, PADS = 512, POOL = 4096 };

static u8 *page, *code;
static u32 *start;
static u8 pattern[PAGE];
static int status;
static struct record *now;

/* ---- Chance ---- */

static u64 seed;
static u64 chance(void) {
  seed += 0x9E3779B97F4A7C15;
  u64 z = seed;
  z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9;
  z = (z ^ z >> 27) * 0x94D049BB133111EB;
  return z ^ z >> 31;
}
static u64 below(u64 n) { return chance() % n; }
static bool one_in(u64 n) { return below(n) == 0; }

static u64 integer(void) {
  switch (below(8)) {
    case 0: return below(16);
    case 1: return -below(16);
    case 2: return 1ull << below(64);
    case 3: return (1ull << below(64)) - 1;
    case 4: return (u64)(int64_t)(int32_t)chance();
    case 5: return (u32)chance();
    default: return chance();
  }
}

// The bits of a number of this many bits with this many in its fraction, often a special one.
static u64 number(int bits, int fraction) {
  int exponent = bits - 1 - fraction;
  u64 sign = below(2) << (bits - 1), full = (1ull << exponent) - 1, bias = full >> 1;
  u64 low = chance() & ((1ull << fraction) - 1);
  u64 e = full, f = low;
  switch (below(16)) {
    case 0: return sign;
    case 1: return sign | full << fraction;
    case 2: f = low | 1ull << (fraction - 1); break;                // a quiet NaN
    case 3: f = (low & ~(1ull << (fraction - 1))) | 1; break;       // a signalling one
    case 4: e = 0; break;                                           // subnormal
    case 5: e = 0, f = below(4); break;
    case 6: e = 1, f = below(2) ? 0 : low; break;
    case 7: e = full - 1, f = below(2) ? (1ull << fraction) - 1 : low; break;
    case 8: e = bias, f = below(2) ? 0 : 1; break;
    case 9: e = bias + below(fraction + 2), f = 0; break;           // whole numbers
    case 10: e = bias - 1 + below(6), f = low & (full >> 2) << (fraction - exponent + 2); break;  // with halves
    case 11: e = bias + fraction - 2 + below(5); break;
    case 12: e = (bias + bits - 4 + below(6)) & full; break;        // near the limits of integers
    case 13: e = (bias + 30 + below(5)) % full; break;
    case 14: e = bias - 3 + below(6); break;
    default: e = chance() & full;
  }
  if (e >= full && e != full) e = full - 1;
  return sign | e << fraction | f;
}

static u64 lanes(void) {
  switch (below(6)) {
    case 0: return number(64, 52);
    case 1: case 2: return number(32, 23) | number(32, 23) << 32;
    case 3: return number(16, 10) | number(16, 10) << 16 | number(16, 10) << 32 | number(16, 10) << 48;
    case 4: {
      u64 all = 0;
      for (int i = 0; i < 8; i++) {
        static const u8 edges[] = { 0, 1, 0x7F, 0x80, 0x81, 0xFF, 0xFE, 0x40 };
        all = all << 8 | (below(2) ? edges[below(8)] : (u8)chance());
      }
      return all;
    }
    default: return integer();
  }
}

/* ---- Words ---- */

// A word with these bits, and chance in the others.
struct shape { u32 bits, fixed; };
static u32 from(const struct shape *shapes, size_t count) {
  struct shape it = shapes[below(count)];
  return (it.bits & it.fixed) | ((u32)chance() & ~it.fixed);
}
#define FROM(shapes) from(shapes, sizeof shapes / sizeof *shapes)

static u32 at(u32 word, int low) { return word >> low & 31; }
static u32 with(u32 word, int low, u32 r) { return (word & ~(31u << low)) | r << low; }

// Keeps a general register out of the test's own.
static u32 spare(u32 word, int low) {
  static const u8 to[32] = { [16] = 1, [17] = 2, [18] = 3, [28] = 5, [29] = 6 };
  u32 r = at(word, low);
  return to[r] ? with(word, low, to[r] - 1) : word;
}

// The same for a word whose general registers are in the fields of this mask's lowest bits. Other fields have to
// keep every value they can have.
static u32 spare_all(u32 word, u32 fields) {
  for (int low = 0; low <= 16; low++)
    if (fields >> low & 1) word = spare(word, low);
  return word;
}

enum { RD = 1 << 0, RN = 1 << 5, RA = 1 << 10, RM = 1 << 16 };

static u32 immediate_registers(u32 w) {
  if ((w & 0x1F000000) == 0x10000000 || (w & 0x1F800000) == 0x12800000) return RD;        // adr, movz
  return (w & 0x1F800000) == 0x13800000 ? RD | RN | RM : RD | RN;                          // extr
}
static u32 register_registers(u32 w) {
  if ((w & 0x1FE00000) == 0x1A400000) return w >> 11 & 1 ? RN : RN | RM;                   // ccmp
  if ((w & 0x7FE00000) == 0x5AC00000) return RD | RN;                                      // rbit and so on
  if ((w & 0x1FE07C00) == 0x1A000400 || (w & 0x1FE03C00) == 0x1A000800) return RN;         // rmif, setf
  return (w & 0x1F000000) == 0x1B000000 ? RD | RN | RA | RM : RD | RN | RM;                // madd and so on
}
static u32 float_registers(u32 w) {
  bool general = (w & 0x5F200000) == 0x1E000000 || (w & 0x5F20FC00) == 0x1E200000;         // fcvtzs, fmov
  return general ? RD | RN : 0;
}

static const struct shape immediate_shapes[] = {
  { 0x10000000, 0x1F000000 }, { 0x11000000, 0x1F800000 }, { 0x12000000, 0x1F800000 },
  { 0x12800000, 0x1F800000 }, { 0x13000000, 0x1F800000 }, { 0x13800000, 0x1F800000 },
};
static const struct shape register_shapes[] = {
  { 0x0A000000, 0x1F000000 }, { 0x0B000000, 0x1F200000 }, { 0x0B200000, 0x1F200000 }, { 0x1A000000, 0x1FE0FC00 },
  { 0x1A400800, 0x1FE00C10 }, { 0x1A400000, 0x1FE00C10 }, { 0x1A800000, 0x1FE00800 }, { 0x1AC00000, 0x7FE0C000 },
  { 0x5AC00000, 0x7FFFE000 }, { 0x1B000000, 0x7F000000 }, { 0x1AC04000, 0x7FE0E000 },
  { 0x1A000000, 0x1FE00000 },
  { 0xBA000400, 0xFFE07C10 }, { 0x3A00080D, 0xFFFFBC1F },  // rmif, setf
};
static const struct shape float_shapes[] = {
  { 0x1E200000, 0x7F20FC00 }, { 0x1E200000, 0x7F20FC00 }, { 0x1E000000, 0x7F200000 },
  { 0x1E204000, 0xFF207C00 }, { 0x1E202000, 0xFF20FC07 }, { 0x1E201000, 0xFF201FE0 }, { 0x1E200400, 0xFF200C00 },
  { 0x1E200800, 0xFF200C00 }, { 0x1E200800, 0xFF200C00 }, { 0x1E200C00, 0xFF200C00 }, { 0x1F000000, 0xFF000000 },
  { 0x1F000000, 0xFF000000 }, { 0x1E000000, 0x1F000000 },
};
static const struct shape vector_shapes[] = {
  { 0x0E200400, 0x9F200400 }, { 0x0E20C400, 0x9F20C400 }, { 0x5E200400, 0xDF200400 }, { 0x5E20C400, 0xDF20C400 },
  { 0x0E200000, 0x9F200C00 }, { 0x5E200000, 0xDF200C00 }, { 0x0E200800, 0x9F3E0C00 }, { 0x0E200800, 0x9F3E0C00 },
  { 0x5E200800, 0xDF3E0C00 }, { 0x0E300800, 0x9F3E0C00 }, { 0x5E300800, 0xDF3E0C00 }, { 0x0E000400, 0x9FE08400 },
  { 0x5E000400, 0xFFE0FC00 }, { 0x0E000800, 0xBF208C00 }, { 0x2E000000, 0xBFE08400 }, { 0x0E000000, 0xBFE08C00 },
  { 0x0F000400, 0x9FF80C00 }, { 0x0F000400, 0x9F800400 }, { 0x5F000400, 0xDF800400 }, { 0x0F000000, 0x9F000400 },
  { 0x5F000000, 0xDF000400 }, { 0x0E809400, 0x9FE0FC00 }, { 0x4E284800, 0xFFFFCC00 }, { 0x0E000000, 0x1E000000 },
};

// Where an access may go: within the page most of the time, or over an end of it.
static u64 place(bool aligned) {
  u64 to = one_in(16) ? below(2) ? below(48) : PAGE - 1 - below(80) : 1024 + below(PAGE - 2048);
  return (u64)page + (aligned ? to & ~15ull : to);
}

static void memory(struct record *r, struct state *s) {
  r->count = 1;
  u32 w = 0;
  int rn, kind = (int)below(12);
  bool aligned = !one_in(8), offset = false;
  switch (kind) {
    case 0:  // a scaled offset
      w = 0x39000000 | (u32)chance();
      w = (w & 0xFDC003FF) | (u32)below(64) << 10;
      if (w >> 26 & 1) w &= ~0u; 
      w = (w & ~0x3F000000u) | 0x39000000u | (one_in(2) ? 1u << 26 : 0);
      break;
    case 1: w = ((u32)chance() & 0xC0DFFFFF) | 0x38000000 | (one_in(2) ? 1u << 26 : 0); break;
    case 2:  // by a register
      w = ((u32)chance() & 0xC0DFF3FF) | 0x38200800 | (one_in(2) ? 1u << 26 : 0);
      offset = true;
      break;
    case 3: case 4: w = ((u32)chance() & 0xC1FFFFFF) | 0x28000000 | (one_in(2) ? 1u << 26 : 0); break;
    case 5: w = ((u32)chance() & 0xC0FFFC00) | 0x38200000 | ((u32)chance() & 0x3FF); w &= ~0xC00u; break;
    case 6: w = ((u32)chance() & 0xC0BFFFFF) | 0x08007C00 | 0x00800000; w |= below(2) << 22; w &= ~0x00200000u; w |= 0x1F0000; break;
    case 7: w = ((u32)chance() & 0xC05F83FF) | 0x08A07C00; break;                          // cas
    case 8: w = ((u32)chance() & 0x405E83FE) | 0x08207C00; break;                          // casp
    case 9: w = ((u32)chance() & 0xC0DFF3FF) | 0x19000000; break;                          // stlur, ldapur
    case 10:                                                                              // ld1 to st4
      w = one_in(2) ? ((u32)chance() & 0x405FFFFF) | 0x0C000000 | (one_in(2) ? 1u << 23 : 0)
                    : ((u32)chance() & 0x407FFFFF) | 0x0D000000 | (one_in(2) ? 1u << 23 : 0);
      if (!(w >> 23 & 1)) w &= ~0x1F0000u;
      else offset = true;
      break;
    case 11: {  // ldr of what is near the code
      w = ((u32)chance() & 0xC400001F) | 0x18000000;
      u32 words = (u32)(((u8 *)code + CODE - POOL - (u8 *)start) / 4 + below(POOL / 4 - 4));
      w |= words << 5;
      if (!(w >> 26 & 1)) w = spare(w, 0);
      r->words[0] = w;
      return;
    }
  }
  w = spare(w, 5);
  rn = (int)at(w, 5);
  bool vector = (w >> 26 & 1) && kind != 10;
  if (kind == 10) vector = true;
  if (!vector) w = spare(w, 0);
  if (kind == 3 || kind == 4) {
    if (!vector) w = spare(w, 10);
    // Two loads to one register, or a base that the registers have too, may do anything.
    while (at(w, 10) == at(w, 0) || (!vector && (at(w, 10) == (u32)rn || at(w, 0) == (u32)rn)))
      w = with(w, 0, (u32)below(8)), w = with(w, 10, 8 + (u32)below(7));
    if (!vector) while ((int)at(w, 0) == rn || (int)at(w, 10) == rn) rn = 19, w = with(w, 5, 19);
  } else if (!vector && kind <= 2 && (int)at(w, 0) == rn && kind == 1) w = with(w, 0, (u32)(rn + 1) % 8);
  if (kind == 2 || (kind >= 5 && kind <= 8) || kind == 10) w = spare(w, 16);
  if (offset && (int)at(w, 16) == rn && at(w, 16) != 31) w = with(w, 16, (u32)(rn + 1) % 8);
  r->words[0] = w;

  u64 to = place(aligned);
  if (kind < 5 && below(2)) to = place(false);
  if (rn == 31) s->sp = one_in(32) ? to : to & ~15ull;
  else s->x[rn] = to;
  u32 m = at(w, 16);
  if (offset && m < 31) {
    int64_t small = (int64_t)below(129) - 64;
    u32 extend = w >> 13 & 7;
    s->x[m] = kind == 2 && (extend == 2 || extend == 6) ? chance() << 32 | (u32)small : (u64)small;
    if (kind == 2 && extend == 2) s->x[m] = chance() << 32 | below(64);
  }
  // What a comparison expects is there half of the time.
  if ((kind == 7 || kind == 8) && below(2) && to + 16 <= (u64)page + PAGE) {
    u64 here[2] = { 0 };
    u32 size = kind == 7 ? 1u << (w >> 30) : w >> 30 & 1 ? 8 : 4;
    memcpy(&here[0], (void *)to, size);
    memcpy(&here[1], (void *)(to + size), size);
    if ((int)m != rn && m < 31) s->x[m] = here[0] | (size < 8 ? chance() << 8 * size : 0);
    if (kind == 8 && m + 1 < 31 && (int)m + 1 != rn) s->x[m + 1] = here[1];
  }
}

// A load that marks memory, something between, and the store, with the same address and size.
static void exclusive(struct record *r, struct state *s) {
  u32 size = (u32)below(4), pair = size >= 2 && one_in(2), n = (u32)below(8), t = 8 + (u32)below(4);
  u32 load = size << 30 | 0x08400000 | 31 << 16 | 0x7C00 | (u32)below(2) << 15 | n << 5 | t;
  u32 store = size << 30 | 0x08000000 | (20 + (u32)below(4)) << 16 | 0x7C00 | (u32)below(2) << 15 | n << 5 | (12 + (u32)below(2));
  if (pair) load = (with(load, 10, 24) | 1 << 21), store = (with(store, 10, 25) | 1 << 21);
  u32 between = one_in(4) ? 0xD5033F5F : 0x8B000000 | t << 16 | t << 5 | 12;
  s->x[n] = place(!one_in(8));
  switch (below(4)) {
    case 0: r->count = 1, r->words[0] = load; break;
    case 1: r->count = 1, r->words[0] = store; break;
    default: r->count = 3, r->words[0] = load, r->words[1] = between, r->words[2] = store;
  }
}

static void branch(struct record *r, struct state *s) {
  r->count = 1;
  int k = (int)below(PADS) - PADS / 2;
  int words = k < 0 ? 2 * k : 1 + 2 * k;  // There is a landing at each of these.
  u32 w = 0;
  switch (below(5)) {
    case 0: w = 0x14000000 | (u32)below(2) << 31 | (words & 0x3FFFFFF); break;
    case 1: w = 0x54000000 | (words & 0x7FFFF) << 5 | (u32)below(16); break;
    case 2: w = spare(0x34000000 | ((u32)chance() & 0x8100001F) | (words & 0x7FFFF) << 5, 0); break;
    case 3: w = spare(0x36000000 | ((u32)chance() & 0x81F8001F) | (words & 0x3FFF) << 5, 0); break;
    case 4: {
      static const u32 ops[] = { 0xD61F0000, 0xD63F0000, 0xD65F0000 };
      u32 n = (u32)below(16);
      s->x[n] = (u64)(start + words);
      w = ops[below(3)] | n << 5;
    }
  }
  if ((w & 0x7C000000) == 0x34000000 && below(2) && at(w, 0) < 31) s->x[at(w, 0)] = below(2) ? 0 : 1ull << below(64);
  r->words[0] = w;
}

static void system_(struct record *r, struct state *s) {
  static const u32 words[] = {
    0xD500401F, 0xD500403F, 0xD500405F, 0xD503201F, 0xD5033BBF, 0xD5033ABF, 0xD50339BF, 0xD5033F9F, 0xD5033FDF,
    0xD503203F, 0xD5033F5F, 0xD53B4200, 0xD53B4400, 0xD53B4420, 0xD51B4200, 0xD51B4400, 0xD51B4420,
  };
  r->count = 1;
  u32 w = words[below(sizeof words / sizeof *words)];
  if ((w >> 20) == 0xD53 || (w >> 20) == 0xD51) {
    u32 t = (u32)below(16);
    if (w == 0xD51B4200) s->x[t] &= 0xF0000000;
    if (w == 0xD51B4400) s->x[t] &= 0x03C00007;
    if (w == 0xD51B4420) s->x[t] &= 0x0800009F;
    w |= t;
  }
  r->words[0] = w;
}

/* ---- Running ---- */

static void on_signal(int number, siginfo_t *info, void *context) {
  (void)info;
  ucontext_t *it = context;
  status = number == SIGILL ? 1 : 2;
  if (it->uc_mcontext->__ss.__x[28] != (u64)now) {  // mast_leave would fault for ever
    fprintf(stderr, "%08x wrote a register of the test's own\n", now->words[0]);
    _exit(4);
  }
  it->uc_mcontext->__ss.__pc = (u64)mast_leave;
}

static void run(struct record *r) {
  now = r;
  for (int tries = 0; tries < 20; tries++) {
    pthread_jit_write_protect_np(0);
    for (u32 i = 0; i < r->count; i++) start[i] = r->words[i];
    // After more than one instruction comes a landing that tells only that it came to the end.
    if (r->count > 1) start[r->count] = 0xD2800011, start[r->count + 1] = 0x14000000 | ((u32)(((u32 *)code + 0) - (start + r->count + 1)) & 0x3FFFFFF);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(start, 32);
    status = 0;
    mast_enter(r, start);
    if (r->count > 1) {
      pthread_jit_write_protect_np(0);
      for (int i = 0; i < 4; i++)
        start[1 + 2 * i] = 0xD2800011 | (u32)(PADS / 2 + i) << 5,
        start[2 + 2 * i] = 0x14000000 | ((u32)((u32 *)code - (start + 2 + 2 * i)) & 0x3FFFFFF);
      pthread_jit_write_protect_np(1);
      sys_icache_invalidate(start, 64);
    }
    // An interrupt clears the mark of an exclusive load, so a store that failed is tried again.
    u32 last = r->words[r->count - 1];
    bool fails = r->count == 3 && r->words[1] != 0xD5033F5F && (last & 0x3F400000) == 0x08000000;
    u64 result;
    memcpy(&result, r->after + 8 * at(last, 16), 8);
    if (!fails || status || !result) break;
  }
  r->status = (u32)status;
  struct state after;
  memcpy(&after, r->after, sizeof after);
  int64_t k = (int64_t)after.pc - PADS / 2;
  after.pc = r->count > 1 ? (u64)(start + r->count) : (u64)(start + (k < 0 ? 2 * k : 1 + 2 * k));
  memcpy(r->after, &after, sizeof after);

  // Finds what it stored, and puts back what was there.
  r->changed = 0;
  if (memcmp(page, pattern, PAGE)) {
    u64 i = 0;
    while (page[i] == pattern[i]) i++;
    r->changed = i < 64 ? 0 : i - 64;
  } else {
    u32 n = at(r->words[0], 5);
    struct state before;
    memcpy(&before, r->before, sizeof before);
    u64 base = (n == 31 ? before.sp : before.x[n]) - (u64)page;
    if (base < PAGE) r->changed = base < 64 ? 0 : base - 64;
  }
  for (u64 i = 0; i < 192; i++) r->memory[i] = r->changed + i < PAGE ? page[r->changed + i] : 0;
  memcpy(page, pattern, PAGE);
}

extern int thread_set_x86_64_compat(int) __attribute__((weak_import));

int main(int count, char **arguments) {
  if (count < 4) return fputs("usage: run GROUP COUNT SEED [compat]\n", stderr), 2;
  const char *group = arguments[1];
  long tests = atol(arguments[2]);
  seed = strtoull(arguments[3], NULL, 0);
  bool compat = count > 4 && !strcmp(arguments[4], "compat");
  if (compat && (!thread_set_x86_64_compat || thread_set_x86_64_compat(1)))
    return fputs("this program may not turn the x86 mode on\n", stderr), 2;

  u8 *reserved = mmap(NULL, 1 << 22, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  page = mmap(reserved + (1 << 21), PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
  for (int i = 0; i < PAGE; i++) pattern[i] = (u8)(i * 167 + i / 256 * 59 + 13);
  memcpy(page, pattern, PAGE);

  // `start` is in the middle of the landings: each puts its number in x17 and leaves.
  code = mmap(NULL, CODE, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
  if (code == MAP_FAILED) return perror("mmap"), 2;
  start = (u32 *)(code + PAGE);
  pthread_jit_write_protect_np(0);
  u32 *leave = (u32 *)code;
  leave[0] = 0x58000050, leave[1] = 0xD61F0200;  // ldr x16, the address after these; br x16
  memcpy(leave + 2, &(u64){ (u64)mast_leave }, 8);
  for (int i = 0; i < PADS; i++) {
    int k = i - PADS / 2;
    u32 *pad = start + (k < 0 ? 2 * k : 1 + 2 * k);
    pad[0] = 0xD2800011 | (u32)i << 5;
    pad[1] = 0x14000000 | ((u32)(leave - (pad + 1)) & 0x3FFFFFF);
  }
  memcpy(code + CODE - POOL, pattern, POOL);
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(code, CODE);

  stack_t stack = { .ss_sp = malloc(1 << 17), .ss_size = 1 << 17 };
  sigaltstack(&stack, NULL);
  struct sigaction action = { .sa_sigaction = on_signal, .sa_flags = SA_SIGINFO | SA_ONSTACK };
  sigaction(SIGILL, &action, NULL);
  sigaction(SIGBUS, &action, NULL);
  sigaction(SIGSEGV, &action, NULL);

  u64 header[4] = { (u64)page, (u64)(code + CODE - POOL), PAGE, compat };
  fwrite(header, sizeof header, 1, stdout);
  static const char *const names[] = { "integer", "float", "vector", "memory", "branch", "system", "call" };
  int only = -1;
  for (int i = 0; i < 7; i++) if (!strcmp(group, names[i])) only = i;

  for (long i = 0; i < tests; i++) {
    struct record r;
    struct state s;
    memset(&r, 0, sizeof r);
    for (int j = 0; j < 31; j++) s.x[j] = integer();
    if (one_in(4)) s.x[below(8)] = s.x[8 + below(8)];
    s.sp = (u64)page + 4096 + 16 * below(256);
    s.pc = (u64)start;
    s.nzcv = below(16) << 28 | (compat ? below(4) << 26 : 0);
    s.fpcr = one_in(2) ? 0 : (chance() & 0x03C00000) | (one_in(2) ? below(8) : 0);
    s.fpsr = one_in(2) ? 0 : chance() & 0x0800009F;
    for (int j = 0; j < 32; j++) s.v[j][0] = lanes(), s.v[j][1] = lanes();

    int which = only;
    if (which < 0) {
      u64 of = below(100);
      which = of < 20 ? 0 : of < 45 ? 1 : of < 80 ? 2 : of < 95 ? 3 : of < 98 ? 4 : 5;
    }
    r.count = 1;
    u32 w;
    switch (which) {
      case 0:
        if (below(2)) w = FROM(immediate_shapes), w = spare_all(w, immediate_registers(w));
        else w = FROM(register_shapes), w = spare_all(w, register_registers(w));
        r.words[0] = w;
        break;
      case 1: w = FROM(float_shapes), r.words[0] = spare_all(w, float_registers(w)); break;
      case 2:
        w = FROM(vector_shapes);
        if ((w & 0x9FE08400) == 0x0E000400) w = spare(spare(w, 0), 5);
        r.words[0] = w;
        break;
      case 3:
        if (one_in(8)) exclusive(&r, &s);
        else memory(&r, &s);
        break;
      case 4: branch(&r, &s); break;
      case 5: system_(&r, &s); break;
      default: r.words[0] = (below(2) ? 0xD4000001 : 0xD4200000) | (u32)below(1 << 16) << 5;
    }
    memcpy(r.before, &s, sizeof s);
    if (which < 6) run(&r);
    else r.status = 3;
    if (fwrite(&r, sizeof r, 1, stdout) != 1) return 3;
  }
  return 0;
}
