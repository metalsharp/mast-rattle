-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Syntax

/-! What the instructions compute from general registers. -/

namespace Arm64

def Shift.apply {n : Nat} (shift : Shift) (x : BitVec n) (amount : Nat) : BitVec n :=
  match shift with
  | .lsl => x <<< amount
  | .lsr => x >>> amount
  | .asr => x.sshiftRight amount
  | .ror => x.rotateRight (amount % n)

def Extend.apply (extend : Extend) (x : BitVec 64) : BitVec 64 :=
  match extend with
  | .uxtb => (x.setWidth 8).setWidth 64 | .uxth => (x.setWidth 16).setWidth 64
  | .uxtw => (x.setWidth 32).setWidth 64 | .uxtx | .sxtx => x
  | .sxtb => (x.setWidth 8).signExtend 64 | .sxth => (x.setWidth 16).signExtend 64
  | .sxtw => (x.setWidth 32).signExtend 64

/-- The low 32 bits with zeros above, unless `wide`. -/
def narrowed (wide : Bool) (x : BitVec 64) : BitVec 64 := if wide then x else (x.setWidth 32).setWidth 64

def widthOf (wide : Bool) : Nat := if wide then 64 else 32

/-- A shift in the width of the operation. -/
def shiftedIn (wide : Bool) (shift : Shift) (x : BitVec 64) (amount : Nat) : BitVec 64 :=
  if wide then shift.apply x amount else (shift.apply (x.setWidth 32) amount).setWidth 64

def Operand.value (wide : Bool) (s : State) : Operand → BitVec 64
  | .immediate value => narrowed wide value
  | .shifted m shift amount => shiftedIn wide shift (s.get m) amount
  | .extended m extend amount => narrowed wide (extend.apply (s.get m) <<< amount)

structure Sum where
  value : BitVec 64
  flags : Flags
  /-- x86's parity and adjust flags. -/
  (pf af : Bool)

def evenParity (x : BitVec 64) : Bool :=
  (List.range 8).foldl (fun even i => even != x.getLsbD i) true

/-- `x + y + carry`, with the flags. A difference is a sum with the inverse. -/
def addWithCarry (wide sub : Bool) (x y : BitVec 64) (carry : Bool) : Sum :=
  let sum {n : Nat} (x y : BitVec n) : Sum :=
    let other := if sub then ~~~y else y
    let unsigned := x.toNat + other.toNat + carry.toNat
    let result := BitVec.ofNat n unsigned
    let overflows := x.toInt + other.toInt + carry.toNat != result.toInt
    let half := x.toNat % 16 + other.toNat % 16 + carry.toNat
    ⟨result.setWidth 64, ⟨result.msb, result == 0, 2 ^ n ≤ unsigned, overflows⟩,
      evenParity (result.setWidth 64), (16 ≤ half) != sub⟩
  if wide then sum x y else sum (x.setWidth 32) (y.setWidth 32)

def Logic.apply : Logic → BitVec 64 → BitVec 64 → BitVec 64
  | .and, x, y | .ands, x, y => x &&& y
  | .orr, x, y => x ||| y
  | .eor, x, y => x ^^^ y

def flagsOfLogic (wide : Bool) (x : BitVec 64) : Flags :=
  ⟨x.getLsbD (widthOf wide - 1), x == 0, false, false⟩

def Flags.holds (f : Flags) (cond : BitVec 4) : Bool :=
  let base := match cond.toNat / 2 with
    | 0 => f.z | 1 => f.c | 2 => f.n | 3 => f.v
    | 4 => f.c && !f.z | 5 => f.n == f.v | 6 => f.n == f.v && !f.z | _ => true
  if cond.getLsbD 0 && cond != 15 then !base else base

def ones (n : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ n - 1)

/-- The bits `r` to `s` of `x` go to the bottom, or its low `s + 1` bits go up to `size - r`. -/
def bitfieldOf (wide signed inserts : Bool) (r s : Nat) (x old : BitVec 64) : BitVec 64 :=
  let size := widthOf wide
  let (length, target) := if r ≤ s then (s + 1 - r, 0) else (s + 1, size - r)
  let bits := (if r ≤ s then x >>> r else x) &&& ones length
  let moved := bits <<< target
  let mask := ones length <<< target
  narrowed wide <|
    if inserts then (old &&& ~~~mask) ||| moved
    else if signed && x.getLsbD s then moved ||| ~~~(ones (length + target))
    else moved

def reversedBits {n : Nat} (x : BitVec n) : BitVec n := x.reverse

/-- Reverses the bytes in each group of `group` bytes. -/
def reversedBytes (n group : Nat) (x : BitVec n) : BitVec n :=
  (List.range (n / 8)).foldl (fun all i =>
    let from_ := i / group * group + (group - 1 - i % group)
    all ||| (x.extractLsb' (8 * from_) 8).setWidth n <<< (8 * i)) 0

def leadingZeros {n : Nat} (x : BitVec n) : Nat := if x == 0 then n else n - 1 - Nat.log2 x.toNat

def leadingSigns {n : Nat} (x : BitVec n) : Nat :=
  leadingZeros (if x.msb then ~~~x else x) - 1

def Unary.apply (wide : Bool) (op : Unary) (x : BitVec 64) : BitVec 64 :=
  let of {n : Nat} (x : BitVec n) : BitVec 64 := match op with
    | .rbit => (reversedBits x).setWidth 64
    | .rev16 => (reversedBytes n 2 x).setWidth 64
    | .rev32 => (reversedBytes n 4 x).setWidth 64
    | .rev64 => (reversedBytes n 8 x).setWidth 64
    | .clz => BitVec.ofNat 64 (leadingZeros x)
    | .cls => BitVec.ofNat 64 (leadingSigns x)
  if wide then of x else of (x.setWidth 32)

/-- The remainder by a polynomial, with the bits in reverse. -/
def crcSum (castagnoli : Bool) (bytes : Nat) (sum value : BitVec 64) : BitVec 64 :=
  let polynomial : BitVec 32 := if castagnoli then 0x82F63B78 else 0xEDB88320
  let step (sum : BitVec 32) (byte : Nat) : BitVec 32 :=
    (List.range 8).foldl (fun sum _ => if sum.getLsbD 0 then (sum >>> 1) ^^^ polynomial else sum >>> 1)
      (sum ^^^ ((value >>> (8 * byte)).setWidth 8).setWidth 32)
  ((List.range bytes).foldl step (sum.setWidth 32)).setWidth 64

def Binary.apply (wide : Bool) (op : Binary) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .shift kind => shiftedIn wide kind x (y.toNat % widthOf wide)
  | .crc castagnoli bytes => crcSum castagnoli bytes x y
  | .udiv => let (x, y) := (narrowed wide x, narrowed wide y); if y == 0 then 0 else x / y
  | .sdiv =>
    if wide then (if y == 0 then 0 else x.sdiv y)
    else (if y.setWidth 32 == 0 then 0 else ((x.setWidth 32).sdiv (y.setWidth 32)).setWidth 64)

def Multiply.apply (wide : Bool) (op : Multiply) (x y a : BitVec 64) : BitVec 64 :=
  let sx := (x.setWidth 32).signExtend 64
  let sy := (y.setWidth 32).signExtend 64
  let ux := (x.setWidth 32).setWidth 64
  let uy := (y.setWidth 32).setWidth 64
  match op with
  | .madd => narrowed wide (a + x * y)
  | .msub => narrowed wide (a - x * y)
  | .smaddl => a + sx * sy
  | .smsubl => a - sx * sy
  | .umaddl => a + ux * uy
  | .umsubl => a - ux * uy
  | .smulh => (x.signExtend 128 * y.signExtend 128).extractLsb' 64 64
  | .umulh => (x.setWidth 128 * y.setWidth 128).extractLsb' 64 64

def SelectOp.apply (op : SelectOp) (y : BitVec 64) : BitVec 64 :=
  match op with
  | .csel => y | .csinc => y + 1 | .csinv => ~~~y | .csneg => -y

def AtomicOp.apply {n : Nat} (op : AtomicOp) (old value : BitVec n) : BitVec n :=
  match op with
  | .add => old + value | .clear => old &&& ~~~value | .eor => old ^^^ value | .set => old ||| value
  | .smax => if old.slt value then value else old
  | .smin => if old.slt value then old else value
  | .umax => if old.ult value then value else old
  | .umin => if old.ult value then old else value
  | .swap => value

/-- The flags of a floating-point comparison. -/
def flagsOfOrder : Order → Flags
  | .less => ⟨true, false, false, false⟩
  | .equal => ⟨false, true, true, false⟩
  | .greater => ⟨false, false, true, false⟩
  | .unordered => ⟨false, false, true, true⟩

end Arm64
