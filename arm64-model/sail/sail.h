// Copyright 2026 MetalSharp
// SPDX-License-Identifier: Apache-2.0

// What the C that Sail generates calls: bit vectors, whole and rational numbers, and strings, on GMP. This is
// written for the one file that execute.c includes, and it has only what that file uses.
//
// Where the specification leaves a value open ("undefined" in Sail, UNKNOWN in Arm's manual), it is zero, or
// chance if the environment has SAIL_UNDEFINED.

#pragma once

#include <setjmp.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <gmp.h>  // after stdio.h, or it leaves gmp_fprintf out

typedef int unit;
#define UNIT 0

#define CREATE(type) create_##type
#define RECREATE(type) recreate_##type
#define COPY(type) copy_##type
#define KILL(type) kill_##type
#define EQUAL(type) eq_##type
#define UNDEFINED(type) undefined_##type
#define CONVERT_OF(to, from) convert_##to##_of_##from

#define sail_new(type) ((type *)sail_allocate(sizeof(type)))
#define sail_new_array(type, count) ((type *)sail_allocate((count) * sizeof(type)))
#define sail_free(pointer) free(pointer)

static inline void *sail_allocate(size_t size) {
  void *it = calloc(1, size ? size : 1);
  if (!it) abort();
  return it;
}

// Where a failed assertion of the specification goes, and what it was.
extern jmp_buf sail_failed;
extern const char *sail_failure;
extern bool sail_chance;
uint64_t sail_random(void);

static inline _Noreturn void sail_fail(const char *why) {
  sail_failure = why;
  longjmp(sail_failed, 1);
}
static inline unit sail_assert(bool holds, const char *where) {
  if (!holds) sail_fail(where);
  return UNIT;
}
static inline _Noreturn void sail_match_failure(const char *where) { sail_fail(where); }

/* ---- Units, booleans, machine numbers ---- */

typedef int64_t mach_int;
typedef uint64_t fbits;

static inline bool EQUAL(unit)(unit a, unit b) { return a == b; }
static inline bool EQUAL(bool)(bool a, bool b) { return a == b; }
static inline bool EQUAL(fbits)(fbits a, fbits b) { return a == b; }
static inline bool EQUAL(mach_int)(mach_int a, mach_int b) { return a == b; }
static inline bool eq_bit(fbits a, fbits b) { return a == b; }
static inline bool not(bool a) { return !a; }

static inline uint64_t sail_ones(uint64_t count) { return count >= 64 ? UINT64_MAX : (1ull << count) - 1; }
static inline uint64_t safe_rshift(uint64_t x, int64_t by) { return by >= 64 ? 0 : x >> by; }
static inline mach_int shl_mach_int(mach_int x, mach_int by) { return by >= 64 ? 0 : (mach_int)((uint64_t)x << by); }
static inline mach_int shr_mach_int(mach_int x, mach_int by) { return by >= 64 ? (x < 0 ? -1 : 0) : x >> by; }
static inline fbits update_fbits(fbits x, mach_int at, fbits bit) {
  return (x & ~(1ull << at)) | (bit & 1) << at;
}

/* ---- Whole numbers ---- */

typedef mpz_t sail_int;

static inline void CREATE(sail_int)(sail_int *x) { mpz_init(*x); }
static inline void RECREATE(sail_int)(sail_int *x) { mpz_set_ui(*x, 0); }
static inline void KILL(sail_int)(sail_int *x) { mpz_clear(*x); }
static inline void COPY(sail_int)(sail_int *to, const sail_int x) { mpz_set(*to, x); }
static inline bool EQUAL(sail_int)(const sail_int a, const sail_int b) { return !mpz_cmp(a, b); }
static inline void CONVERT_OF(sail_int, mach_int)(sail_int *to, mach_int x) { mpz_set_si(*to, x); }
static inline mach_int CONVERT_OF(mach_int, sail_int)(const sail_int x) {
  if (!mpz_fits_slong_p(x)) sail_fail("a number that is too large");
  return mpz_get_si(x);
}
static inline void CONVERT_OF(sail_int, sail_string)(sail_int *to, const char *text) {
  if (mpz_set_str(*to, text, 0)) sail_fail("text that is no number");
}
static inline uint64_t sail_int_get_ui(const sail_int x) { return mpz_get_ui(x); }

static inline bool eq_int(const sail_int a, const sail_int b) { return !mpz_cmp(a, b); }
static inline bool lt(const sail_int a, const sail_int b) { return mpz_cmp(a, b) < 0; }
static inline bool gt(const sail_int a, const sail_int b) { return mpz_cmp(a, b) > 0; }
static inline bool lteq(const sail_int a, const sail_int b) { return mpz_cmp(a, b) <= 0; }
static inline bool gteq(const sail_int a, const sail_int b) { return mpz_cmp(a, b) >= 0; }

static inline void add_int(sail_int *to, const sail_int a, const sail_int b) { mpz_add(*to, a, b); }
static inline void sub_int(sail_int *to, const sail_int a, const sail_int b) { mpz_sub(*to, a, b); }
static inline void mult_int(sail_int *to, const sail_int a, const sail_int b) { mpz_mul(*to, a, b); }
static inline void neg_int(sail_int *to, const sail_int a) { mpz_neg(*to, a); }
static inline void abs_int(sail_int *to, const sail_int a) { mpz_abs(*to, a); }
static inline void max_int(sail_int *to, const sail_int a, const sail_int b) { mpz_set(*to, mpz_cmp(a, b) < 0 ? b : a); }
static inline void min_int(sail_int *to, const sail_int a, const sail_int b) { mpz_set(*to, mpz_cmp(a, b) > 0 ? b : a); }
// The remainder of Euclid's division is never negative.
static inline void ediv_int(sail_int *to, const sail_int a, const sail_int b) {
  if (!mpz_sgn(b)) sail_fail("a division by zero");
  if (mpz_sgn(b) > 0) mpz_fdiv_q(*to, a, b);
  else mpz_cdiv_q(*to, a, b);
}
static inline void emod_int(sail_int *to, const sail_int a, const sail_int b) {
  if (!mpz_sgn(b)) sail_fail("a remainder by zero");
  mpz_mod(*to, a, b);
}
static inline void tdiv_int(sail_int *to, const sail_int a, const sail_int b) {
  if (!mpz_sgn(b)) sail_fail("a division by zero");
  mpz_tdiv_q(*to, a, b);
}
static inline uint64_t sail_count(const sail_int x) {
  if (mpz_sgn(x) < 0 || !mpz_fits_ulong_p(x)) sail_fail("a count that is negative or too large");
  return mpz_get_ui(x);
}
static inline void shl_int(sail_int *to, const sail_int a, const sail_int by) { mpz_mul_2exp(*to, a, sail_count(by)); }
static inline void shr_int(sail_int *to, const sail_int a, const sail_int by) { mpz_fdiv_q_2exp(*to, a, sail_count(by)); }
static inline void pow2(sail_int *to, const sail_int by) {
  uint64_t count = sail_count(by);
  mpz_set_ui(*to, 0);
  mpz_setbit(*to, count);
}
static inline void undefined_range(sail_int *to, const sail_int low, const sail_int high) {
  (void)high;
  mpz_set(*to, low);
}

/* ---- Bit vectors: `lbits` of any length, `sbits` of up to 64, and `fbits` of a length that the caller knows ---- */

// `bits` is never negative, and never has a bit at `len` or above. It is a pointer because a vector is passed as a
// copy, often of the one that the result goes to, and GMP would move the digits away from a copied `mpz_t`.
typedef struct { uint64_t len; mpz_t *bits; } lbits;
typedef struct { uint64_t len, bits; } sbits;

static inline void CREATE(lbits)(lbits *x) { x->len = 0, x->bits = sail_allocate(sizeof(mpz_t)), mpz_init(*x->bits); }
static inline void RECREATE(lbits)(lbits *x) { x->len = 0, mpz_set_ui(*x->bits, 0); }
static inline void KILL(lbits)(lbits *x) { mpz_clear(*x->bits), free(x->bits); }
static inline void COPY(lbits)(lbits *to, const lbits x) { to->len = x.len, mpz_set(*to->bits, *x.bits); }
static inline void UNDEFINED(lbits)(lbits *to, const sail_int len) {
  to->len = sail_count(len);
  mpz_set_ui(*to->bits, 0);
  if (!sail_chance) return;
  for (uint64_t have = 0; have < to->len; have += 64) {
    mpz_mul_2exp(*to->bits, *to->bits, 64);
    mpz_add_ui(*to->bits, *to->bits, sail_random());
  }
  mpz_fdiv_r_2exp(*to->bits, *to->bits, to->len);
}
static inline void zeros(lbits *to, const sail_int len) { to->len = sail_count(len), mpz_set_ui(*to->bits, 0); }
static inline bool eq_bits(const lbits a, const lbits b) {
  if (a.len != b.len) sail_fail("bit vectors of two lengths");
  return !mpz_cmp(*a.bits, *b.bits);
}
static inline bool neq_bits(const lbits a, const lbits b) { return !eq_bits(a, b); }
static inline bool EQUAL(lbits)(const lbits a, const lbits b) { return eq_bits(a, b); }

static inline void CONVERT_OF(lbits, fbits)(lbits *to, fbits x, uint64_t len, bool direction) {
  (void)direction;
  to->len = len;
  mpz_set_ui(*to->bits, x & sail_ones(len));
}
static inline fbits CONVERT_OF(fbits, lbits)(const lbits x, bool direction) {
  (void)direction;
  return mpz_get_ui(*x.bits);  // The lowest 64
}
static inline void CONVERT_OF(lbits, sbits)(lbits *to, sbits x, bool direction) {
  CONVERT_OF(lbits, fbits)(to, x.bits, x.len, direction);
}
static inline sbits CONVERT_OF(sbits, lbits)(const lbits x, bool direction) {
  (void)direction;
  if (x.len > 64) sail_fail("a bit vector that is too long");
  return (sbits){ x.len, mpz_get_ui(*x.bits) };
}
static inline sbits CONVERT_OF(sbits, fbits)(fbits x, uint64_t len, bool direction) {
  (void)direction;
  return (sbits){ len, x & sail_ones(len) };
}
static inline fbits CONVERT_OF(fbits, sbits)(sbits x, bool direction) {
  (void)direction;
  return x.bits;
}

static inline sbits undefined_sbits(void) { return (sbits){ 0, 0 }; }
static inline sbits sail_of_length(uint64_t len, uint64_t bits) { return (sbits){ len, bits & sail_ones(len) }; }
static inline uint64_t sail_same(sbits a, sbits b) {
  if (a.len != b.len) sail_fail("bit vectors of two lengths");
  return a.len;
}
static inline bool eq_sbits(sbits a, sbits b) { return sail_same(a, b), a.bits == b.bits; }
static inline bool neq_sbits(sbits a, sbits b) { return !eq_sbits(a, b); }
static inline sbits not_sbits(sbits a) { return sail_of_length(a.len, ~a.bits); }
static inline sbits and_sbits(sbits a, sbits b) { return sail_of_length(sail_same(a, b), a.bits & b.bits); }
static inline sbits or_sbits(sbits a, sbits b) { return sail_of_length(sail_same(a, b), a.bits | b.bits); }
static inline sbits xor_sbits(sbits a, sbits b) { return sail_of_length(sail_same(a, b), a.bits ^ b.bits); }
static inline sbits add_sbits(sbits a, sbits b) { return sail_of_length(sail_same(a, b), a.bits + b.bits); }
static inline sbits sub_sbits(sbits a, sbits b) { return sail_of_length(sail_same(a, b), a.bits - b.bits); }
static inline sbits append_ss(sbits high, sbits low) {
  if (high.len + low.len > 64) sail_fail("a bit vector that is too long");
  return (sbits){ high.len + low.len, (low.len < 64 ? high.bits << low.len : 0) | low.bits };
}
static inline sbits append_sf(sbits high, fbits low, uint64_t len) { return append_ss(high, sail_of_length(len, low)); }
static inline sbits append_fs(fbits high, uint64_t len, sbits low) { return append_ss(sail_of_length(len, high), low); }

static inline void length_lbits(sail_int *to, const lbits x) { mpz_set_ui(*to, x.len); }
static inline void sail_unsigned(sail_int *to, const lbits x) { mpz_set(*to, *x.bits); }
static inline void sail_signed(sail_int *to, const lbits x) {
  bool negative = x.len && mpz_tstbit(*x.bits, x.len - 1);
  uint64_t len = x.len;
  mpz_set(*to, *x.bits);
  if (!negative) return;
  mpz_t limit;
  mpz_init(limit);
  mpz_setbit(limit, len);
  mpz_sub(*to, *to, limit);
  mpz_clear(limit);
}

// `x` modulo two to the power of `len`
static inline void sail_wrap(lbits *to, uint64_t len, const mpz_t x) {
  mpz_fdiv_r_2exp(*to->bits, x, len);
  to->len = len;
}
static inline void sail_same_length(const lbits a, const lbits b) {
  if (a.len != b.len) sail_fail("bit vectors of two lengths");
}
static inline void add_bits(lbits *to, const lbits a, const lbits b) {
  sail_same_length(a, b);
  mpz_add(*to->bits, *a.bits, *b.bits), sail_wrap(to, a.len, *to->bits);
}
static inline void sub_bits(lbits *to, const lbits a, const lbits b) {
  sail_same_length(a, b);
  mpz_sub(*to->bits, *a.bits, *b.bits), sail_wrap(to, a.len, *to->bits);
}
static inline void add_bits_int(lbits *to, const lbits a, const sail_int b) {
  mpz_add(*to->bits, *a.bits, b), sail_wrap(to, a.len, *to->bits);
}
static inline void sub_bits_int(lbits *to, const lbits a, const sail_int b) {
  mpz_sub(*to->bits, *a.bits, b), sail_wrap(to, a.len, *to->bits);
}
static inline void and_bits(lbits *to, const lbits a, const lbits b) {
  sail_same_length(a, b);
  mpz_and(*to->bits, *a.bits, *b.bits), to->len = a.len;
}
static inline void or_bits(lbits *to, const lbits a, const lbits b) {
  sail_same_length(a, b);
  mpz_ior(*to->bits, *a.bits, *b.bits), to->len = a.len;
}
static inline void xor_bits(lbits *to, const lbits a, const lbits b) {
  sail_same_length(a, b);
  mpz_xor(*to->bits, *a.bits, *b.bits), to->len = a.len;
}
static inline void not_bits(lbits *to, const lbits a) {
  mpz_com(*to->bits, *a.bits), sail_wrap(to, a.len, *to->bits);
}

static inline void sail_truncate(lbits *to, const lbits x, const sail_int len) { sail_wrap(to, sail_count(len), *x.bits); }
static inline void zero_extend(lbits *to, const lbits x, const sail_int len) {
  uint64_t count = sail_count(len);
  if (count < x.len) sail_fail("an extension to fewer bits");
  mpz_set(*to->bits, *x.bits), to->len = count;
}
static inline void sign_extend(lbits *to, const lbits x, const sail_int len) {
  uint64_t count = sail_count(len);
  if (count < x.len) sail_fail("an extension to fewer bits");
  mpz_t value;
  mpz_init(value);
  sail_signed(&value, x);
  sail_wrap(to, count, value);
  mpz_clear(value);
}

// The `len` bits of `x` from `low` on
static inline void sail_part(lbits *to, const mpz_t x, uint64_t low, uint64_t len) {
  mpz_fdiv_q_2exp(*to->bits, x, low);
  sail_wrap(to, len, *to->bits);
}
// `x` with `part` in place of its bits from `low` on
static inline void sail_replace(mpz_t to, const mpz_t x, uint64_t low, const lbits part) {
  mpz_t old, add;
  mpz_init(old), mpz_init(add);
  mpz_fdiv_q_2exp(old, x, low);
  mpz_fdiv_r_2exp(old, old, part.len);
  mpz_sub(add, *part.bits, old);
  mpz_mul_2exp(add, add, low);
  mpz_add(to, x, add);
  mpz_clear(old), mpz_clear(add);
}
static inline void append(lbits *to, const lbits high, const lbits low) {
  mpz_t all;
  mpz_init(all);
  mpz_mul_2exp(all, *high.bits, low.len);
  mpz_add(*to->bits, all, *low.bits);
  to->len = high.len + low.len;
  mpz_clear(all);
}
static inline void append_64(lbits *to, const lbits high, fbits low) {
  mpz_mul_2exp(*to->bits, *high.bits, 64);
  mpz_add_ui(*to->bits, *to->bits, low);
  to->len = high.len + 64;
}
static inline void replicate_bits(lbits *to, const lbits x, const sail_int times) {
  uint64_t count = sail_count(times), len = x.len;
  mpz_t one, all;
  mpz_init_set(one, *x.bits), mpz_init(all);
  for (uint64_t i = 0; i < count; i++) {
    mpz_mul_2exp(all, all, len);
    mpz_add(all, all, one);
  }
  mpz_set(*to->bits, all), to->len = len * count;
  mpz_clear(one), mpz_clear(all);
}
static inline fbits bitvector_access(const lbits x, const sail_int at) {
  uint64_t place = sail_count(at);
  if (place >= x.len) sail_fail("a bit outside its vector");
  return (fbits)mpz_tstbit(*x.bits, place);
}
static inline void update_lbits(lbits *to, const lbits x, const sail_int at, fbits bit) {
  uint64_t place = sail_count(at);
  if (place >= x.len) sail_fail("a bit outside its vector");
  COPY(lbits)(to, x);
  if (bit & 1) mpz_setbit(*to->bits, place);
  else mpz_clrbit(*to->bits, place);
}
static inline void vector_subrange_lbits(lbits *to, const lbits x, const sail_int high, const sail_int low) {
  uint64_t from = sail_count(low), upto = sail_count(high) + 1;
  if (upto < from || upto > x.len) sail_fail("bits outside their vector");
  sail_part(to, *x.bits, from, upto - from);
}
static inline void vector_update_subrange_lbits(lbits *to, const lbits x, const sail_int high, const sail_int low, const lbits part) {
  uint64_t from = sail_count(low), upto = sail_count(high) + 1;
  if (upto < from || upto > x.len || part.len != upto - from) sail_fail("bits outside their vector");
  sail_replace(*to->bits, *x.bits, from, part);
  to->len = x.len;
}
static inline void slice(lbits *to, const lbits x, const sail_int low, const sail_int len) {
  sail_part(to, *x.bits, sail_count(low), sail_count(len));
}
static inline void set_slice(lbits *to, const sail_int len, const sail_int part_len, const lbits x, const sail_int low, const lbits part) {
  if (sail_count(len) != x.len || sail_count(part_len) != part.len || sail_count(low) + part.len > x.len)
    sail_fail("bits outside their vector");
  sail_replace(*to->bits, *x.bits, sail_count(low), part);
  to->len = x.len;
}
static inline void get_slice_int(lbits *to, const sail_int len, const sail_int x, const sail_int low) {
  sail_part(to, x, sail_count(low), sail_count(len));
}
static inline void set_slice_int(sail_int *to, const sail_int len, const sail_int x, const sail_int low, const lbits part) {
  if (sail_count(len) != part.len) sail_fail("bits of another length");
  sail_replace(*to, x, sail_count(low), part);
}
static inline void shiftl(lbits *to, const lbits x, const sail_int by) {
  uint64_t count = sail_count(by), len = x.len;
  if (count > len) count = len;
  mpz_mul_2exp(*to->bits, *x.bits, count);
  sail_wrap(to, len, *to->bits);
}
static inline void shiftr(lbits *to, const lbits x, const sail_int by) {
  mpz_fdiv_q_2exp(*to->bits, *x.bits, sail_count(by));
  to->len = x.len;
}
static inline void arith_shiftr(lbits *to, const lbits x, const sail_int by) {
  uint64_t len = x.len;
  mpz_t value;
  mpz_init(value);
  sail_signed(&value, x);
  mpz_fdiv_q_2exp(value, value, sail_count(by));
  sail_wrap(to, len, value);
  mpz_clear(value);
}

/* ---- Rational numbers, for floating point ---- */

typedef mpq_t real;

static inline void CREATE(real)(real *x) { mpq_init(*x); }
static inline void RECREATE(real)(real *x) { mpq_set_ui(*x, 0, 1); }
static inline void KILL(real)(real *x) { mpq_clear(*x); }
static inline void COPY(real)(real *to, const real x) { mpq_set(*to, x); }
static inline bool EQUAL(real)(const real a, const real b) { return mpq_equal(a, b); }
static inline void undefined_real(real *to, unit u) { (void)u, mpq_set_ui(*to, 0, 1); }
static inline bool lt_real(const real a, const real b) { return mpq_cmp(a, b) < 0; }
static inline bool gt_real(const real a, const real b) { return mpq_cmp(a, b) > 0; }
static inline bool gteq_real(const real a, const real b) { return mpq_cmp(a, b) >= 0; }
static inline void add_real(real *to, const real a, const real b) { mpq_add(*to, a, b); }
static inline void sub_real(real *to, const real a, const real b) { mpq_sub(*to, a, b); }
static inline void mult_real(real *to, const real a, const real b) { mpq_mul(*to, a, b); }
static inline void div_real(real *to, const real a, const real b) {
  if (!mpq_sgn(b)) sail_fail("a division by zero");
  mpq_div(*to, a, b);
}
static inline void neg_real(real *to, const real a) { mpq_neg(*to, a); }
static inline void abs_real(real *to, const real a) { mpq_abs(*to, a); }
static inline void to_real(real *to, const sail_int x) { mpq_set_z(*to, x); }
static inline void round_down(sail_int *to, const real x) { mpz_fdiv_q(*to, mpq_numref(x), mpq_denref(x)); }
static inline void round_up(sail_int *to, const real x) { mpz_cdiv_q(*to, mpq_numref(x), mpq_denref(x)); }
static inline void real_power(real *to, const real x, const sail_int by) {
  if (!mpz_fits_slong_p(by)) sail_fail("a power that is too large");
  long power = mpz_get_si(by);
  unsigned long count = power < 0 ? -(unsigned long)power : (unsigned long)power;
  mpq_t all;
  mpq_init(all);
  mpz_pow_ui(mpq_numref(all), mpq_numref(x), count);
  mpz_pow_ui(mpq_denref(all), mpq_denref(x), count);
  mpq_canonicalize(all);
  if (power < 0) {
    if (!mpq_sgn(all)) sail_fail("a division by zero");
    mpq_inv(all, all);
  }
  mpq_set(*to, all);
  mpq_clear(all);
}
// Exact for the square of a rational number. Otherwise 256 bits or more, rounded down, so no format that the
// specification rounds to can take it for a number of its own.
static inline void sqrt_real(real *to, const real x) {
  if (mpq_sgn(x) < 0) sail_fail("the root of a negative number");
  mpz_t product, below;
  mpz_init(product), mpz_init(below);
  mpz_mul(product, mpq_numref(x), mpq_denref(x));  // root(n / d) = root(n * d) / d
  mp_bitcnt_t places = mpz_perfect_square_p(product) ? 0 : 256;
  mpz_mul_2exp(product, product, 2 * places);
  mpz_sqrt(product, product);
  mpz_mul_2exp(below, mpq_denref(x), places);
  mpq_set_num(*to, product), mpq_set_den(*to, below);
  mpq_canonicalize(*to);
  mpz_clear(product), mpz_clear(below);
}
// "0.5" and so on
static inline void CONVERT_OF(real, sail_string)(real *to, const char *text) {
  const char *point = strchr(text, '.');
  size_t places = point ? strlen(point + 1) : 0, n = 0;
  char digits[256];
  if (strlen(text) >= sizeof digits) sail_fail("a number with too many digits");
  for (const char *c = text; *c; c++) if (*c != '.') digits[n++] = *c;
  digits[n] = 0;
  mpz_t numerator, denominator;
  mpz_init(numerator), mpz_init(denominator);
  if (mpz_set_str(numerator, digits, 10)) sail_fail("text that is no number");
  mpz_ui_pow_ui(denominator, 10, places);
  mpq_set_num(*to, numerator), mpq_set_den(*to, denominator);
  mpq_canonicalize(*to);
  mpz_clear(numerator), mpz_clear(denominator);
}

/* ---- Text, which only messages need ---- */

typedef char *sail_string;
typedef const char *const_sail_string;

static inline void sail_set_text(sail_string *to, const char *text) {
  char *copy = strdup(text);
  if (!copy) abort();
  free(*to);
  *to = copy;
}
static inline void CREATE(sail_string)(sail_string *x) { *x = NULL, sail_set_text(x, ""); }
static inline void RECREATE(sail_string)(sail_string *x) { sail_set_text(x, ""); }
static inline void KILL(sail_string)(sail_string *x) { free(*x), *x = NULL; }
static inline void COPY(sail_string)(sail_string *to, const_sail_string x) { sail_set_text(to, x); }
static inline bool EQUAL(sail_string)(const_sail_string a, const_sail_string b) { return !strcmp(a, b); }
static inline bool eq_string(const_sail_string a, const_sail_string b) { return !strcmp(a, b); }
static inline void concat_str(sail_string *to, const_sail_string a, const_sail_string b) {
  char *both = sail_allocate(strlen(a) + strlen(b) + 1);
  strcpy(both, a), strcat(both, b);
  free(*to);
  *to = both;
}
static inline void sail_number_text(sail_string *to, const char *before, const mpz_t x, int base) {
  char *digits = mpz_get_str(NULL, base, x);
  concat_str(to, before, digits);
  free(digits);
}
static inline void dec_str(sail_string *to, const sail_int x) { sail_number_text(to, "", x, 10); }
static inline void hex_str(sail_string *to, const sail_int x) { sail_number_text(to, "0x", x, 16); }
static inline void string_of_lbits(sail_string *to, const lbits x) { sail_number_text(to, "0x", *x.bits, 16); }
static inline unit print_endline(const_sail_string text) { return fprintf(stderr, "%s\n", text), UNIT; }
static inline unit prerr_bits(const_sail_string before, const lbits x) { return gmp_fprintf(stderr, "%s0x%Zx\n", before, *x.bits), UNIT; }
static inline unit prerr_int(const_sail_string before, const sail_int x) { return gmp_fprintf(stderr, "%s%Zd\n", before, x), UNIT; }
static inline unit sail_putchar(const sail_int x) { return fputc((int)mpz_get_si(x), stderr), UNIT; }

/* ---- What execute.c gives: memory, and the things that a whole emulator would have ---- */

void emulator_read_mem(lbits *to, uint64_t address_size, sbits address, const sail_int count);
void emulator_read_mem_ifetch(lbits *to, uint64_t address_size, sbits address, const sail_int count);
void emulator_read_mem_exclusive(lbits *to, uint64_t address_size, sbits address, const sail_int count);
bool emulator_write_mem(uint64_t address_size, sbits address, const sail_int count, const lbits value);
bool emulator_write_mem_exclusive(uint64_t address_size, sbits address, const sail_int count, const lbits value);
static inline bool emulator_read_tag(uint64_t address_size, sbits address) { return (void)address_size, (void)address, false; }
static inline unit emulator_write_tag(uint64_t address_size, sbits address, bool tag) {
  return (void)address_size, (void)address, (void)tag, UNIT;
}
static inline unit sleep_request(unit u) { return u; }
static inline unit wakeup_request(unit u) { return u; }
static inline unit cycle_count(unit u) { return u; }
static inline void get_cycle_count(sail_int *to, unit u) { (void)u, mpz_set_ui(*to, 0); }
static inline fbits sail_get_verbosity(unit u) { return (void)u, 0; }
static inline void setup_rts(void) {}
static inline void cleanup_rts(void) {}
static inline int process_arguments(int count, char **arguments) { return (void)count, (void)arguments, 1; }
