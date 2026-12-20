-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.State

/-! The instructions that Mast emits, and those near them. `wide` is whether the registers are `x`. -/

namespace Arm64

inductive Shift | lsl | lsr | asr | ror
  deriving DecidableEq, Repr

inductive Extend | uxtb | uxth | uxtw | uxtx | sxtb | sxth | sxtw | sxtx
  deriving DecidableEq, Repr

inductive Logic | and | orr | eor | ands
  deriving DecidableEq, Repr

inductive SelectOp | csel | csinc | csinv | csneg
  deriving DecidableEq, Repr

inductive Unary | rbit | rev16 | rev32 | rev64 | clz | cls
  deriving DecidableEq, Repr

inductive Binary
  | udiv | sdiv | shift (by_ : Shift)
  | crc (castagnoli : Bool) (bytes : Nat)
  deriving DecidableEq, Repr

inductive Multiply | madd | msub | smaddl | smsubl | umaddl | umsubl | smulh | umulh
  deriving DecidableEq, Repr

/-- The second operand of `add`, `and` and so on. -/
inductive Operand
  | immediate (value : BitVec 64)
  | shifted (m : Reg) (shift : Shift) (amount : Nat)
  | extended (m : Reg) (extend : Extend) (amount : Nat)
  deriving Repr

/-- How a load or a store finds its address, and what it leaves in the base. -/
inductive Addressing
  | offset (n : Reg) (value : BitVec 64)
  | pre (n : Reg) (value : BitVec 64)
  | post (n : Reg) (value : BitVec 64)
  | register (n m : Reg) (extend : Extend) (amount : Nat)
  | literal (value : BitVec 64)
  deriving Repr

/-- What a load puts in its register. -/
inductive Loaded | zero | signed32 | signed64
  deriving DecidableEq, Repr

/-- The order that a load or a store asks for. `acquirePc` is that of `ldapr`. -/
inductive Ordering | plain | acquire | acquirePc | release
  deriving DecidableEq, Repr

inductive AtomicOp | add | clear | eor | set | smax | smin | umax | umin | swap
  deriving DecidableEq, Repr

inductive Barrier | dmbAll | dmbLoad | dmbStore | dsb | isb
  deriving DecidableEq, Repr

inductive SystemRegister | nzcv | fpcr | fpsr
  deriving DecidableEq, Repr

/-! ## Vectors -/

/-- `lanes` lanes of `size` bits. What is above them in a destination becomes zero. -/
structure Shape where
  (size lanes : Nat)
  deriving DecidableEq, Repr

inductive Bitwise | and | bic | orr | orn | eor | bsl | bit | bif
  deriving DecidableEq, Repr

/-- Of two lanes, and for some the destination's. -/
inductive Lane2
  | add | sub | mul | mla | mls | pmul
  | cmgt | cmge | cmhi | cmhs | cmtst | cmeq
  | max (signed : Bool) | min (signed : Bool)
  | abd (signed : Bool) | aba (signed : Bool)
  | halvingAdd (signed rounding : Bool) | halvingSub (signed : Bool)
  | saturatingAdd (signed : Bool) | saturatingSub (signed : Bool)
  | shl (signed saturating rounding : Bool)
  | sqdmulh (rounding : Bool)
  | fadd | fsub | fmul | fdiv | fmulx | fmla | fmls | fabd
  | fmax | fmin | fmaxnm | fminnm
  | fcmeq | fcmge | fcmgt | facge | facgt
  deriving DecidableEq, Repr

inductive Rounding | tieEven | up | down | zero | tieAway | current | currentExact
  deriving DecidableEq, Repr

inductive Lane1
  | rev (within : Nat) | cls | clz | cnt | not | rbit
  | abs | neg | sqabs | sqneg
  | suqadd | usqadd
  | cmgt0 | cmge0 | cmeq0 | cmle0 | cmlt0
  | fcmgt0 | fcmge0 | fcmeq0 | fcmle0 | fcmlt0
  | fabs | fneg | fsqrt
  | frint (mode : Rounding)
  | frintWithin (bits : Nat) (current : Bool)
  | toInt (mode : Rounding) (signed : Bool) (places : Nat)
  | ofInt (signed : Bool) (places : Nat)
  | addPairsLong (signed accumulate : Bool)
  deriving DecidableEq, Repr

/-- To lanes of half the size. -/
inductive Narrow | xtn | sqxtn | uqxtn | sqxtun | fcvtn
  deriving DecidableEq, Repr

/-- A shift to the right to half the size. -/
structure NarrowShift where
  (rounding : Bool) (saturation : Option (Bool × Bool))  -- of signed operands, to signed results
  deriving DecidableEq, Repr

/-- Of two lanes, to one of twice the size. -/
inductive Long
  | add (signed : Bool) | sub (signed : Bool) | abd (signed accumulate : Bool)
  | mul (signed : Bool) | mla (signed : Bool) | mls (signed : Bool)
  | sqdmull | sqdmlal | sqdmlsl | pmull
  deriving DecidableEq, Repr

inductive Across | add | max (signed : Bool) | min (signed : Bool) | addLong (signed : Bool)
  | fmax | fmin | fmaxnm | fminnm
  deriving DecidableEq, Repr

inductive ShiftRight | plain | accumulate | insert
  deriving DecidableEq, Repr

inductive ShiftLeft | plain | insert | saturating (signed : Bool) | toUnsigned
  deriving DecidableEq, Repr

inductive Permute | uzp1 | uzp2 | trn1 | trn2 | zip1 | zip2
  deriving DecidableEq, Repr

inductive Aes | encrypt | decrypt | mix | unmix
  deriving DecidableEq, Repr

inductive FloatUnary | mov | abs | neg | sqrt | round (mode : Rounding) | roundWithin (bits : Nat) (current : Bool)
  deriving DecidableEq, Repr

inductive FloatBinary | mul | div | add | sub | max | min | maxnm | minnm | nmul
  deriving DecidableEq, Repr

inductive Instr
  | addSub (wide sub setsFlags : Bool) (n : Reg) (m : Operand) (d : Reg)
  | addSubCarry (wide sub setsFlags : Bool) (n m d : Reg)
  | logic (wide : Bool) (op : Logic) (inverted : Bool) (n : Reg) (m : Operand) (d : Reg)
  | movz (wide : Bool) (value : BitVec 64) (d : Reg)
  | movk (wide : Bool) (value : BitVec 16) (shift : Nat) (d : Reg)
  /-- `sbfm`, `bfm` and `ubfm`. -/
  | bitfield (wide signed inserts : Bool) (r s : Nat) (n d : Reg)
  | extract (wide : Bool) (lsb : Nat) (n m d : Reg)
  | adr (page : Bool) (offset : BitVec 64) (d : Reg)
  | select (wide : Bool) (op : SelectOp) (cond : BitVec 4) (n m d : Reg)
  | compareIf (wide sub : Bool) (cond : BitVec 4) (n : Reg) (m : Reg ⊕ BitVec 64) (otherwise : Flags)
  | unary (wide : Bool) (op : Unary) (n d : Reg)
  | binary (wide : Bool) (op : Binary) (n m d : Reg)
  | multiply (wide : Bool) (op : Multiply) (n m a d : Reg)
  | rmif (n : Reg) (rotate : Nat) (mask : BitVec 4)
  | setf (bits : Nat) (n : Reg)
  | cfinv | axflag | xaflag
  | branch (link : Bool) (offset : BitVec 64)
  | branchIf (cond : BitVec 4) (offset : BitVec 64)
  | branchZero (wide nonzero : Bool) (t : Reg) (offset : BitVec 64)
  | branchBit (nonzero : Bool) (bit : Nat) (t : Reg) (offset : BitVec 64)
  | branchRegister (link : Bool) (n : Reg)
  | load (bytes : Nat) (loaded : Loaded) (ordering : Ordering) (from_ : Addressing) (t : Reg)
  | store (bytes : Nat) (ordering : Ordering) (to : Addressing) (t : Reg)
  | loadPair (bytes : Nat) (signed : Bool) (from_ : Addressing) (t t2 : Reg)
  | storePair (bytes : Nat) (to : Addressing) (t t2 : Reg)
  | loadV (bytes : Nat) (from_ : Addressing) (t : Reg)
  | storeV (bytes : Nat) (to : Addressing) (t : Reg)
  | loadPairV (bytes : Nat) (from_ : Addressing) (t t2 : Reg)
  | storePairV (bytes : Nat) (to : Addressing) (t t2 : Reg)
  | loadExclusive (bytes : Nat) (acquire : Bool) (n t : Reg)
  | storeExclusive (bytes : Nat) (release : Bool) (n t status : Reg)
  | loadExclusivePair (bytes : Nat) (acquire : Bool) (n t t2 : Reg)
  | storeExclusivePair (bytes : Nat) (release : Bool) (n t t2 status : Reg)
  | clearExclusive
  | atomic (bytes : Nat) (op : AtomicOp) (acquire release : Bool) (n s t : Reg)
  | compareSwap (bytes : Nat) (acquire release : Bool) (n s t : Reg)
  | compareSwapPair (bytes : Nat) (acquire release : Bool) (n s t : Reg)
  | barrier (kind : Barrier)
  | hint
  | readSystem (r : SystemRegister) (t : Reg)
  | writeSystem (r : SystemRegister) (t : Reg)
  | supervisorCall (number : BitVec 16)
  | breakpoint (number : BitVec 16)
  -- Scalar floating point. `size` is 16, 32 or 64.
  | fmovImmediate (size : Nat) (value : BitVec 64) (d : Reg)
  | floatUnary (size : Nat) (op : FloatUnary) (n d : Reg)
  | floatConvert (source target : Nat) (n d : Reg)
  | floatBinary (size : Nat) (op : FloatBinary) (n m d : Reg)
  | floatFused (size : Nat) (negateProduct negateAddend : Bool) (n m a d : Reg)
  | floatCompare (size : Nat) (signals : Bool) (n : Reg) (m : Option Reg)
  | floatCompareIf (size : Nat) (signals : Bool) (cond : BitVec 4) (n m : Reg) (otherwise : Flags)
  | floatSelect (size : Nat) (cond : BitVec 4) (n m d : Reg)
  | floatToInt (size : Nat) (wide : Bool) (mode : Rounding) (signed : Bool) (places : Nat) (n d : Reg)
  | intToFloat (size : Nat) (wide signed : Bool) (places : Nat) (n d : Reg)
  /-- The bits of a lane, to or from a general register. -/
  | fmovToGeneral (bits lane : Nat) (n d : Reg)
  | fmovFromGeneral (bits lane : Nat) (n d : Reg)
  -- Vectors
  | bitwise (op : Bitwise) (bits : Nat) (n m d : Reg)
  | lanes2 (op : Lane2) (shape : Shape) (n m d : Reg)
  | lanesByElement (op : Lane2) (shape : Shape) (n m : Reg) (index : Nat) (d : Reg)
  | pairwise (op : Lane2) (shape : Shape) (n m d : Reg)
  | pairwiseScalar (op : Lane2) (size : Nat) (n d : Reg)
  | lanes1 (op : Lane1) (shape : Shape) (n d : Reg)
  | narrow (op : Narrow) (size : Nat) (high scalar : Bool) (n d : Reg)
  | fcvtl (size : Nat) (high : Bool) (n d : Reg)
  | long (op : Long) (size lanes : Nat) (high : Bool) (n m d : Reg)
  | longByElement (op : Long) (size lanes : Nat) (high : Bool) (n m : Reg) (index : Nat) (d : Reg)
  | addWide (sub signed : Bool) (size : Nat) (high : Bool) (n m d : Reg)
  | narrowHigh (sub rounding : Bool) (size : Nat) (high : Bool) (n m d : Reg)
  | across (op : Across) (shape : Shape) (n d : Reg)
  | shiftRight (op : ShiftRight) (signed rounding : Bool) (shape : Shape) (amount : Nat) (n d : Reg)
  | shiftLeft (op : ShiftLeft) (shape : Shape) (amount : Nat) (n d : Reg)
  | shiftNarrow (op : NarrowShift) (size : Nat) (high scalar : Bool) (amount : Nat) (n d : Reg)
  | shiftLong (signed : Bool) (size : Nat) (high : Bool) (amount : Nat) (n d : Reg)
  | permute (op : Permute) (shape : Shape) (n m d : Reg)
  | extractV (bytes start : Nat) (n m d : Reg)
  | table (bytes registers : Nat) (keeps : Bool) (n m d : Reg)
  | dupElement (shape : Shape) (index : Nat) (n d : Reg)
  | dupGeneral (shape : Shape) (n d : Reg)
  | insElement (size target source : Nat) (n d : Reg)
  | insGeneral (size index : Nat) (n d : Reg)
  | moveLane (wide signed : Bool) (size index : Nat) (n d : Reg)
  | moveImmediate (bits : Nat) (value : BitVec 64) (d : Reg)
  | orImmediate (bits : Nat) (clears : Bool) (value : BitVec 64) (d : Reg)
  | dot (signed : Bool) (shape : Shape) (n m d : Reg)
  | aes (op : Aes) (n d : Reg)
  /-- `ld1` to `ld4` and `st1` to `st4`, of whole registers. -/
  | structures (loads : Bool) (shape : Shape) (registers repeats : Nat) (n t : Reg) (post : Option Reg)
  /-- The same for one lane, or with no index a load that fills every lane. -/
  | structure1 (loads : Bool) (shape : Shape) (registers : Nat) (index : Option Nat) (n t : Reg) (post : Option Reg)
  deriving Repr

end Arm64
