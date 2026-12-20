-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Float

/-! The state of one processor in user mode, as macOS gives it to a thread. -/

namespace Arm64

structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving DecidableEq, Repr

/-- Apple's extension for translated x86 code. `thread_set_x86_64_compat` turns it on for a thread, and
Mast's entitlement allows that call. -/
structure Compat where
  /-- Loads and stores are in the order of x86. -/
  tso : Bool := false
  /-- An instruction that sets NZCV from a sum or a difference also sets `pf` and `af`. -/
  flags : Bool := false
  deriving DecidableEq, Repr

/-- Memory as a thread sees it. An address without a byte faults. -/
abbrev Memory := BitVec 64 → Option (BitVec 8)

structure State where
  x : Vector (BitVec 64) 31
  sp : BitVec 64
  pc : BitVec 64
  flags : Flags := {}
  /-- NZCV's bits 26 and 27: x86's parity and adjust flags. -/
  pf : Bool := false
  af : Bool := false
  v : Vector (BitVec 128) 32
  fpcr : Fpcr := {}
  fpsr : Fpsr := {}
  compat : Compat := {}
  /-- What an exclusive load has marked: an address and a number of bytes. -/
  monitor : Option (BitVec 64 × Nat) := none
  memory : Memory

abbrev Reg := BitVec 5

namespace State

/-- A register, where 31 is zero. -/
def get (s : State) (r : Reg) : BitVec 64 :=
  if h : r.toNat < 31 then s.x[r.toNat] else 0

/-- A register, where 31 is the stack pointer. -/
def getSp (s : State) (r : Reg) : BitVec 64 :=
  if h : r.toNat < 31 then s.x[r.toNat] else s.sp

def set (s : State) (r : Reg) (value : BitVec 64) : State :=
  if h : r.toNat < 31 then { s with x := s.x.set r.toNat value } else s

def setSp (s : State) (r : Reg) (value : BitVec 64) : State :=
  if h : r.toNat < 31 then { s with x := s.x.set r.toNat value } else { s with sp := value }

def getV (s : State) (r : Reg) : BitVec 128 := s.v[r.toNat]
def setV (s : State) (r : Reg) (value : BitVec 128) : State :=
  { s with v := s.v.set r.toNat value }

def raise (s : State) (raised : Fpsr) : State := { s with fpsr := s.fpsr ++ raised }

def next (s : State) : State := { s with pc := s.pc + 4 }

/-- The `size` bytes at an address, lowest first. -/
def read (s : State) (address : BitVec 64) : (size : Nat) → Option (BitVec (8 * size))
  | 0 => some 0
  | size + 1 => do
    let first ← s.memory address
    let rest ← read s (address + 1) size
    some ((rest.setWidth (8 * (size + 1)) <<< 8) ||| first.setWidth (8 * (size + 1)))

/-- All the bytes of a store have to be mapped, or none is written. -/
def write (s : State) (address : BitVec 64) (size : Nat) (value : BitVec (8 * size)) : Option State :=
  if (List.range size).all fun i => (s.memory (address + BitVec.ofNat 64 i)).isSome then
    some { s with memory := fun a =>
      let i := (a - address).toNat
      if i < size then some (value.extractLsb' (8 * i) 8) else s.memory a }
  else none

end State

/-- What one instruction does. -/
inductive Outcome
  | next (s : State)
  /-- The word is no instruction, or none of this model. -/
  | undefined
  /-- It reads or writes memory that isn't there. -/
  | fault
  | supervisorCall (number : BitVec 16) (s : State)
  | breakpoint (number : BitVec 16)

end Arm64
