// Copyright 2026 MetalSharp
// SPDX-License-Identifier: Apache-2.0

// litmus ROUNDS [compat]: runs the small programs of `arm64-litmus source` many times, each thread on a core of
// its own, and writes which outcomes there were. `compat` asks macOS for the order of x86 first.

#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef void thread_code(u64 *, u64 *, u64 *, u64 *, u64 *, u64 *, u64 *, u64 *);
struct test { const char *name; int threads, locations, reads[4]; thread_code *run[4]; };

#include "litmus-tests.h"

enum { BATCH = 2048, STRIDE = 24, TESTS = sizeof tests / sizeof *tests, OUTCOMES = 256 };

extern int thread_set_x86_64_compat(int) __attribute__((weak_import));

static _Alignas(16384) u64 memory[3][BATCH * STRIDE + 4096];
static u64 out[4][BATCH][4];
static _Atomic unsigned arrived, turn;
static const struct test *test;
static int rounds;
static bool compat;

static void meet(int threads) {
  unsigned now = atomic_load(&turn);
  if (atomic_fetch_add(&arrived, 1) + 1 == (unsigned)threads) {
    atomic_store(&arrived, 0);
    atomic_fetch_add(&turn, 1);
  } else while (atomic_load(&turn) == now) __asm__ volatile("yield");
}

static struct outcome { u64 key, count; } seen[OUTCOMES];

static void count_outcomes(void) {
  for (int i = 0; i < BATCH; i++) {
    u64 key = 1;
    for (int t = 0; t < test->threads; t++)
      for (int r = 0; r < test->reads[t]; r++) key = key * 4 + out[t][i][r];
    for (int l = 0; l < test->locations; l++) key = key * 4 + memory[l][i * STRIDE + 64 * l];
    int at = 0;
    while (seen[at].count && seen[at].key != key) at++;
    seen[at].key = key, seen[at].count++;
  }
  memset(memory, 0, sizeof memory);
}

static void *work(void *number) {
  int me = (int)(intptr_t)number;
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
  if (compat && thread_set_x86_64_compat(1)) return (void *)1;
  thread_code *run = test->run[me];
  for (int round = 0; round < rounds; round++) {
    meet(test->threads);
    // The threads start a little apart, by another amount in each round.
    for (volatile int wait = (round * (me + 3) * 7) % 64; wait > 0; wait--) {}
    for (int i = 0; i < BATCH; i++) {
      u64 *a = &memory[0][i * STRIDE], *b = &memory[1][i * STRIDE + 64], *c = &memory[2][i * STRIDE + 128];
      run(a, b, c, a, a, a, a, out[me][i]);
    }
    meet(test->threads);
    if (me == 0) count_outcomes();
    meet(test->threads);
  }
  return NULL;
}

int main(int count, char **arguments) {
  rounds = count > 1 ? atoi(arguments[1]) : 1000;
  compat = count > 2 && !strcmp(arguments[2], "compat");
  for (int i = 0; i < (int)TESTS; i++) {
    test = &tests[i];
    memset(seen, 0, sizeof seen);
    pthread_t threads[4];
    for (int t = 0; t < test->threads; t++) pthread_create(&threads[t], NULL, work, (void *)(intptr_t)t);
    for (int t = 0; t < test->threads; t++) {
      void *failed;
      pthread_join(threads[t], &failed);
      if (failed) return fputs("this program may not turn the x86 mode on\n", stderr), 2;
    }
    int values = test->locations;
    for (int t = 0; t < test->threads; t++) values += test->reads[t];
    for (struct outcome *it = seen; it->count; it++) {
      printf("%s\t", test->name);
      for (int v = values - 1; v >= 0; v--) printf("%llu%s", it->key >> (2 * v) & 3, v ? " " : "");
      printf("\t%llu\n", it->count);
    }
  }
  return 0;
}
