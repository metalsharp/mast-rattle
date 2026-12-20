// Copyright 2026 MetalSharp
// SPDX-License-Identifier: Apache-2.0

// execute: reads the tests that `hardware/run.c` writes, and writes them again with what Arm's specification
// does in place of what the processor did.
//
// The specification is the Sail model of Armv9.4-A that was translated from Arm's own, as C. Nothing in it is
// changed but the monitor of exclusive loads, which it leaves to who uses it. An instruction goes the whole way
// that it would on a processor: it is fetched from memory at `pc` in user mode, through page tables that have
// the test's pages and no others, and an exception goes to EL1, where its syndrome tells what it was.

#include "sail.h"
#include "declarations.h"  // sail.sh takes it out of the generated file

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

struct state { u64 x[31], sp, pc, nzcv, fpcr, fpsr, v[32][2]; };
struct record {
  u32 count, status;
  u32 words[4];
  u8 before[800], after[800];
  u64 changed, number;  // of a call or a breakpoint
  u8 memory[192];
};
_Static_assert(sizeof(struct state) == 800 && sizeof(struct record) == 24 + 1600 + 208, "what run.c has");

enum { PAGE = 16384, POOL = 4096 };

jmp_buf sail_failed;
const char *sail_failure;
bool sail_chance;
static u64 seed;
u64 sail_random(void) {
  seed += 0x9E3779B97F4A7C15;
  u64 z = seed;
  z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9;
  z = (z ^ z >> 27) * 0x94D049BB133111EB;
  return z ^ z >> 31;
}

/* ---- Memory ---- */

static u64 page_at, pool_at, code_at;  // `code_at` is where the test's instructions are
static u8 page[PAGE], pattern[PAGE];
static struct record *now;

// Pages of 16 KB and addresses of 36 bits take two levels of tables. They aren't stored: an entry is worked out
// when the specification reads it.
static const u64 LEVEL2 = 0x700000000000, LEVEL3 = 0x710000000000;

static u64 entry(u64 address) {
  if (address < LEVEL3) {
    u64 i = (address - LEVEL2) / 8;
    bool has = i == page_at >> 25 || i == pool_at >> 25 || i == code_at >> 25;
    return has ? (LEVEL3 + i * PAGE) | 3 : 0;
  }
  u64 at = (address - LEVEL3) / 8 << 14;
  bool data = at == page_at, code = at == (pool_at & ~(u64)(PAGE - 1)) || at == (code_at & ~(u64)(PAGE - 1));
  if (!data && !code) return 0;
  // Accessed, shared, not global, for user mode; the code can't be written, and the data can't be run.
  return at | 1ull << 11 | 1ull << 10 | 3 << 8 | (data ? 1 : 3) << 6 | 3 | 1ull << 53 | (data ? 1ull << 54 : 0);
}

static u8 byte_at(u64 a) {
  if (a - page_at < PAGE) return page[a - page_at];
  if (a - pool_at < POOL) return pattern[a - pool_at];
  if (a - code_at < 16) return (u8)(now->words[(a - code_at) / 4] >> 8 * ((a - code_at) % 4));
  if (a >= LEVEL2 && a < LEVEL3 + (1ull << 40)) return (u8)(entry(a & ~7ull) >> 8 * (a & 7));
  if (getenv("SAIL_TRACE")) fprintf(stderr, "read %llx, page %llx, pool %llx, code %llx\n", a, page_at, pool_at, code_at);
  sail_fail("a read of memory that the tables don't have");
}

void emulator_read_mem(lbits *to, u64 address_size, sbits address, const sail_int count) {
  (void)address_size;
  u64 n = sail_count(count);
  u8 bytes[256];
  if (n > sizeof bytes) sail_fail("a large read");
  for (u64 i = 0; i < n; i++) bytes[i] = byte_at(address.bits + i);
  mpz_import(*to->bits, n, -1, 1, 0, 0, bytes);
  to->len = 8 * n;
}
void emulator_read_mem_ifetch(lbits *to, u64 size, sbits address, const sail_int count) { emulator_read_mem(to, size, address, count); }
void emulator_read_mem_exclusive(lbits *to, u64 size, sbits address, const sail_int count) { emulator_read_mem(to, size, address, count); }
bool emulator_write_mem(u64 address_size, sbits address, const sail_int count, const lbits value) {
  (void)address_size;
  u64 n = sail_count(count), at = address.bits - page_at;
  if (at >= PAGE || at + n > PAGE) sail_fail("a write to memory that the tables don't have");
  for (u64 i = 0; i < n; i++) {
    u8 byte = 0;
    for (int j = 0; j < 8; j++) byte |= (u8)(mpz_tstbit(*value.bits, 8 * i + j) << j);
    page[at + i] = byte;
  }
  return true;
}
bool emulator_write_mem_exclusive(u64 size, sbits address, const sail_int count, const lbits value) {
  return emulator_write_mem(size, address, count, value);
}

/* ---- The monitor ---- */

static struct { bool set; u64 address, size; } monitor;

bool zIsExclusiveLocal(struct zFullAddress a, sail_int processor, sail_int size) {
  (void)processor;
  bool it = monitor.set && monitor.address == a.zaddress && monitor.size == sail_count(size);
  monitor.set = false;
  return it;
}
unit zMarkExclusiveLocal(struct zFullAddress a, sail_int processor, sail_int size) {
  (void)processor;
  monitor.set = true, monitor.address = a.zaddress, monitor.size = sail_count(size);
  return UNIT;
}

/* ---- The processor's state ---- */

static u64 *const x[31] = {
  &zR0, &zR1, &zR2, &zR3, &zR4, &zR5, &zR6, &zR7, &zR8, &zR9, &zR10, &zR11, &zR12, &zR13, &zR14, &zR15,
  &zR16, &zR17, &zR18, &zR19, &zR20, &zR21, &zR22, &zR23, &zR24, &zR25, &zR26, &zR27, &zR28, &zR29, &zR30,
};

static void put(const struct state *s) {
  for (int i = 0; i < 31; i++) *x[i] = s->x[i];
  for (int i = 0; i < 32; i++) mpz_import(*z_Z.data[i].bits, 2, -1, 8, 0, 0, s->v[i]);
  zSP_EL0.zbits = s->sp, z_PC = s->pc, zFPCR.zbits = s->fpcr, zFPSR.zbits = s->fpsr;
  struct zProcState p = { 0 };
  p.zN = s->nzcv >> 31 & 1, p.zZ = s->nzcv >> 30 & 1, p.zC = s->nzcv >> 29 & 1, p.zV = s->nzcv >> 28 & 1;
  p.zD = p.zA = p.zI = p.zF = 1;  // no interrupts
  zPSTATE = p;
  monitor.set = false;
}
static void get(struct state *s) {
  memset(s, 0, sizeof *s);
  for (int i = 0; i < 31; i++) s->x[i] = *x[i];
  for (int i = 0; i < 32; i++) {
    mpz_t low;
    mpz_init(low);
    mpz_fdiv_r_2exp(low, *z_Z.data[i].bits, 128);
    mpz_export(s->v[i], NULL, -1, 8, 0, 0, low);
    mpz_clear(low);
  }
  s->sp = zSP_EL0.zbits, s->pc = z_PC, s->fpcr = zFPCR.zbits, s->fpsr = zFPSR.zbits;
  s->nzcv = zPSTATE.zN << 31 | zPSTATE.zZ << 30 | zPSTATE.zC << 29 | zPSTATE.zV << 28;
}

// As an operating system leaves EL2 and EL3 for a program in user mode.
static void boot(void) {
  model_init();
  z__InitSystem(UNIT);
  if (have_exception) fputs("the specification didn't start\n", stderr), exit(3);
  zSCR_EL3.zbits = 3 << 16 | 1 << 10 | 1 << 8 | 1;       // Address signing, AArch64 below, HVC, not secure
  zHCR_EL2.zbits = 3ull << 40 | 1ull << 31;              // Address signing, and AArch64 at EL1
  zHCRX_EL2.zbits = 0;
  zCPTR_EL3.zbits = 0, zCPTR_EL2.zbits = 0;              // Floating point traps to neither
  zMDCR_EL3.zbits = 0, zMDCR_EL2.zbits = 0, zMDSCR_EL1.zbits = 0;
  zCPACR_EL1.zbits = 3 << 20;                            // Floating point and vectors in user mode, and no SVE
  zSCTLR_EL1.zbits = 1 | 1 << 2 | 1 << 4 | 1 << 12 | 1 << 14 | 1 << 15 | 1 << 16 | 1 << 18 | 1 << 26;
  zMAIR_EL1.zbits = 0xFF;                                // Ordinary memory
  struct zTTBR0_EL1_Type tables;
  CREATE(lbits)(&tables.zbits);
  tables.zbits.len = 128, mpz_set_ui(*tables.zbits.bits, LEVEL2);
  zTTBR0_EL1_write(tables);
  KILL(lbits)(&tables.zbits);
  zTCR_EL1.zbits = 28 | 1 << 8 | 1 << 10 | 3 << 12 | 2 << 14 | 28 << 16 | 1 << 23 | 1ull << 30 | 5ull << 32;
  zVBAR_EL1 = 0x1000;
}

// 0: the instruction is done, 1: undefined, 2: a fault, 3: something else, 4: svc, 5: brk
static u32 step(void) {
  if ((now->words[(z_PC - code_at) / 4] & 0xFFFFF0FF) == 0xD503305F) monitor.set = false;  // clrex
  mpz_set_si(zSEE, -1);  // as the emulator's own loop does before each instruction
  z__TopLevel(UNIT);
  if (have_exception) {
    have_exception = false;
    fprintf(stderr, "%08x: the specification threw %d\n", now->words[0], current_exception->kind);
    return 3;
  }
  if (zPSTATE.zEL == 0) return 0;
  switch (zPSTATE.zEL == 1 ? zESR_EL1.zbits >> 26 & 63 : 64) {
    case 0x00: case 0x07: case 0x0A: case 0x18: case 0x19: case 0x1D: return 1;  // undefined, or a register or set that is off
    case 0x20: case 0x22: case 0x24: case 0x26: return 2;             // memory, and an address that isn't aligned
    case 0x15: now->number = zESR_EL1.zbits & 0xFFFF, z_PC = zELR_EL1; return 4;
    case 0x3C: now->number = zESR_EL1.zbits & 0xFFFF, z_PC = zELR_EL1; return 5;
    default:
      fprintf(stderr, "%08x: an exception to EL%llu, syndrome %llx\n", now->words[0], zPSTATE.zEL, zESR_EL1.zbits);
      return 3;
  }
}

static void run(struct record *r) {
  struct state s;
  memcpy(&s, r->before, sizeof s);
  now = r, code_at = s.pc;
  put(&s);
  r->status = 0;
  if (setjmp(sail_failed)) {
    fprintf(stderr, "%08x: the specification failed at %s\n", r->words[0], sail_failure);
    r->status = 3;
  } else
    for (u32 i = 0; i < r->count && !r->status; i++) r->status = step();
  get(&s);
  memcpy(r->after, &s, sizeof s);

  r->changed = 0;
  if (memcmp(page, pattern, PAGE)) {
    u64 i = 0;
    while (page[i] == pattern[i]) i++;
    r->changed = i < 64 ? 0 : i - 64;
  }
  for (u64 i = 0; i < 192; i++) r->memory[i] = r->changed + i < PAGE ? page[r->changed + i] : 0;
  memcpy(page, pattern, PAGE);
}

int main(void) {
  static struct record r;
  u64 header[4];
  if (fread(header, sizeof header, 1, stdin) != 1) return fputs("no input\n", stderr), 2;
  if (header[2] != PAGE || header[3]) return fputs("pages of another size, or the x86 mode, which is Apple's own\n", stderr), 2;
  page_at = header[0], pool_at = header[1];
  if (page_at >> 36 || pool_at >> 36) return fputs("addresses over 36 bits\n", stderr), 2;
  for (int i = 0; i < PAGE; i++) pattern[i] = (u8)(i * 167 + i / 256 * 59 + 13);
  memcpy(page, pattern, PAGE);
  sail_chance = getenv("SAIL_UNDEFINED") != NULL;
  if (setjmp(sail_failed)) return fprintf(stderr, "the specification failed at %s while it started\n", sail_failure), 3;
  boot();
  fwrite(header, sizeof header, 1, stdout);
  while (fread(&r, sizeof r, 1, stdin) == 1) {
    run(&r);
    if (fwrite(&r, sizeof r, 1, stdout) != 1) return 3;
  }
  return 0;
}
