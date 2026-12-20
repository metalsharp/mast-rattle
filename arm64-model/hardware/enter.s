// Copyright 2026 MetalSharp
// SPDX-License-Identifier: Apache-2.0

// void mast_enter(struct record *record, void *code)
//
// Gives the processor the state `record->before`, runs the code, and stores the state in `record->after`.
// The code comes back through `_mast_leave`, with which place it came to in x17. x16 to x18, x28 and x29 are
// the test's own.

.equ BEFORE, 24
.equ AFTER, 24 + 800
.equ SP, 248
.equ PC, 256
.equ NZCV, 264
.equ FPCR, 272
.equ FPSR, 280
.equ V, 288

.text
.globl _mast_enter
.p2align 2
_mast_enter:
  stp x29, x30, [sp, #-176]!
  stp x19, x20, [sp, #16]
  stp x21, x22, [sp, #32]
  stp x23, x24, [sp, #48]
  stp x25, x26, [sp, #64]
  stp x27, x28, [sp, #80]
  stp d8, d9, [sp, #96]
  stp d10, d11, [sp, #112]
  stp d12, d13, [sp, #128]
  stp d14, d15, [sp, #144]
  mov x29, sp
  mov x28, x0
  mov x16, x1

  add x17, x28, #(BEFORE + V)
  ldp q0, q1, [x17, #0]
  ldp q2, q3, [x17, #32]
  ldp q4, q5, [x17, #64]
  ldp q6, q7, [x17, #96]
  ldp q8, q9, [x17, #128]
  ldp q10, q11, [x17, #160]
  ldp q12, q13, [x17, #192]
  ldp q14, q15, [x17, #224]
  ldp q16, q17, [x17, #256]
  ldp q18, q19, [x17, #288]
  ldp q20, q21, [x17, #320]
  ldp q22, q23, [x17, #352]
  ldp q24, q25, [x17, #384]
  ldp q26, q27, [x17, #416]
  ldp q28, q29, [x17, #448]
  ldp q30, q31, [x17, #480]
  ldr x17, [x28, #(BEFORE + FPCR)]
  msr fpcr, x17
  ldr x17, [x28, #(BEFORE + FPSR)]
  msr fpsr, x17
  ldr x17, [x28, #(BEFORE + SP)]
  mov sp, x17
  ldr x17, [x28, #(BEFORE + NZCV)]
  msr nzcv, x17
  ldp x0, x1, [x28, #(BEFORE + 0)]
  ldp x2, x3, [x28, #(BEFORE + 16)]
  ldp x4, x5, [x28, #(BEFORE + 32)]
  ldp x6, x7, [x28, #(BEFORE + 48)]
  ldp x8, x9, [x28, #(BEFORE + 64)]
  ldp x10, x11, [x28, #(BEFORE + 80)]
  ldp x12, x13, [x28, #(BEFORE + 96)]
  ldp x14, x15, [x28, #(BEFORE + 112)]
  ldp x19, x20, [x28, #(BEFORE + 152)]
  ldp x21, x22, [x28, #(BEFORE + 168)]
  ldp x23, x24, [x28, #(BEFORE + 184)]
  ldp x25, x26, [x28, #(BEFORE + 200)]
  ldr x27, [x28, #(BEFORE + 216)]
  ldr x30, [x28, #(BEFORE + 240)]
  clrex
  br x16

.globl _mast_leave
.p2align 2
_mast_leave:
  add x16, x28, #AFTER
  stp x0, x1, [x16, #0]
  stp x2, x3, [x16, #16]
  stp x4, x5, [x16, #32]
  stp x6, x7, [x16, #48]
  mov x0, x16
  stp x8, x9, [x0, #64]
  stp x10, x11, [x0, #80]
  stp x12, x13, [x0, #96]
  stp x14, x15, [x0, #112]
  stp x19, x20, [x0, #152]
  stp x21, x22, [x0, #168]
  stp x23, x24, [x0, #184]
  stp x25, x26, [x0, #200]
  str x27, [x0, #216]
  str x30, [x0, #240]
  mov x1, sp
  mrs x2, nzcv
  mrs x3, fpcr
  mrs x4, fpsr
  stp x1, x17, [x0, #SP]
  str x2, [x0, #NZCV]
  stp x3, x4, [x0, #FPCR]
  add x0, x0, #V
  stp q0, q1, [x0, #0]
  stp q2, q3, [x0, #32]
  stp q4, q5, [x0, #64]
  stp q6, q7, [x0, #96]
  stp q8, q9, [x0, #128]
  stp q10, q11, [x0, #160]
  stp q12, q13, [x0, #192]
  stp q14, q15, [x0, #224]
  stp q16, q17, [x0, #256]
  stp q18, q19, [x0, #288]
  stp q20, q21, [x0, #320]
  stp q22, q23, [x0, #352]
  stp q24, q25, [x0, #384]
  stp q26, q27, [x0, #416]
  stp q28, q29, [x0, #448]
  stp q30, q31, [x0, #480]
  msr fpcr, xzr
  msr fpsr, xzr

  mov sp, x29
  ldp x19, x20, [sp, #16]
  ldp x21, x22, [sp, #32]
  ldp x23, x24, [sp, #48]
  ldp x25, x26, [sp, #64]
  ldp x27, x28, [sp, #80]
  ldp d8, d9, [sp, #96]
  ldp d10, d11, [sp, #112]
  ldp d12, d13, [sp, #128]
  ldp d14, d15, [sp, #144]
  ldp x29, x30, [sp], #176
  ret
