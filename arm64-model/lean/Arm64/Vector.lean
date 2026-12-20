-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Integer

/-! What the instructions compute from vector registers, a lane at a time. -/

namespace Arm64

abbrev Vec := BitVec 128

def lane (e : Nat) (x : Vec) (i : Nat) : BitVec e := x.extractLsb' (e * i) e

/-- The lanes that `f` gives, with zeros above. -/
def ofLanes (e n : Nat) (f : Nat → BitVec e) : Vec :=
  (List.range n).foldl (fun all i => all ||| (f i).setWidth 128 <<< (e * i)) 0

/-- A lane's result, and what finding it raised. -/
structure LaneResult (e : Nat) where
  value : BitVec e
  raised : Fpsr := {}

def ofResults (e n : Nat) (f : Nat → LaneResult e) : Vec × Fpsr :=
  (List.range n).foldl (fun (all, raised) i =>
    let it := f i
    (all ||| it.value.setWidth 128 <<< (e * i), raised ++ it.raised)) (0, {})

def formatOf (e : Nat) : Format := if e == 16 then Ieee.half else if e == 32 then Ieee.single else Ieee.double

def Rounded.at {n : Nat} (e : Nat) (r : Rounded n) : LaneResult e := ⟨r.value.setWidth e, r.raised⟩

def allIf {e : Nat} (b : Bool) : BitVec e := if b then BitVec.allOnes e else 0

/-- A number as a lane, or the nearest that one can hold. -/
def saturated (e : Nat) (signed : Bool) (x : Int) : LaneResult e :=
  let (low, high) : Int × Int := if signed then (-2 ^ (e - 1), 2 ^ (e - 1) - 1) else (0, 2 ^ e - 1)
  if x < low then ⟨BitVec.ofInt e low, { qc := true }⟩
  else if high < x then ⟨BitVec.ofInt e high, { qc := true }⟩
  else ⟨BitVec.ofInt e x, {}⟩

def numberOf {e : Nat} (signed : Bool) (x : BitVec e) : Int := if signed then x.toInt else x.toNat

/-- A shift to the left, or by a negative amount to the right. -/
def shiftBy (x amount : Int) (rounding : Bool) : Int :=
  if 0 ≤ amount then x * 2 ^ amount.toNat
  else
    let n := (-amount).toNat
    (x + if rounding then 2 ^ (n - 1) else 0) / 2 ^ n

def polynomialProduct (x y : Nat) (bits : Nat) : Nat :=
  (List.range bits).foldl (fun all i => if y.testBit i then all ^^^ (x <<< i) else all) 0

def Rounding.mode (c : Fpcr) : Rounding → RoundMode
  | .tieEven => .nearest | .up => .up | .down => .down | .zero => .zero | .tieAway => .away
  | .current | .currentExact => c.mode

section Floats
variable (e : Nat) (c : Fpcr)
open Ieee

def floatNegate {e : Nat} (x : BitVec e) : BitVec e := x ^^^ BitVec.ofNat e (2 ^ (e - 1))
def floatAbs {e : Nat} (x : BitVec e) : BitVec e := x &&& BitVec.ofNat e (2 ^ (e - 1) - 1)

/-- With `ah`, an instruction that negates leaves a NaN as it is. -/
def floatNegateUnlessNan (x : BitVec e) : BitVec e :=
  let t := formatOf e
  if c.ah && isNan (unpack t c (x.setWidth t.width)) then x else floatNegate x

def floatBinary (op : Lane2) (old x y : BitVec e) : LaneResult e :=
  let t := formatOf e
  let (a, b, d) := (x.setWidth t.width, y.setWidth t.width, old.setWidth t.width)
  let test (signals : Bool) (holds : Order → Bool) (a b : BitVec t.width) : LaneResult e :=
    let (o, raised) := order t c signals a b
    ⟨allIf (holds o), raised⟩
  let positive (x : BitVec e) : BitVec t.width := (floatAbs x).setWidth t.width
  match op with
  | .fadd => (binary t c (add c.mode) a b).at e
  | .fsub => (binary t c (sub c.mode) a b).at e
  | .fmul => (binary t c (mul t) a b).at e
  | .fmulx => (binary t c (mulExtended t) a b).at e
  | .fdiv => (binary t c (div t) a b).at e
  | .fmla => (fused t c a b d).at e
  | .fmls => (fused t c ((floatNegateUnlessNan e c x).setWidth t.width) b d).at e
  | .fabd =>
    let r := (binary t c (sub c.mode) a b).at e
    if c.ah && isNan (unpack t c (r.value.setWidth t.width)) then r else ⟨floatAbs r.value, r.raised⟩
  | .fmax => (extreme t c true a b).at e
  | .fmin => (extreme t c false a b).at e
  | .fmaxnm => (extremeNumber t c true a b).at e
  | .fminnm => (extremeNumber t c false a b).at e
  | .fcmeq => test false (· == .equal) a b
  | .fcmge => test true (fun o => o == .equal || o == .greater) a b
  | .fcmgt => test true (· == .greater) a b
  | .facge => test true (fun o => o == .equal || o == .greater) (positive x) (positive y)
  | _ => test true (· == .greater) (positive x) (positive y)

end Floats

def Lane2.isFloat : Lane2 → Bool
  | .fadd | .fsub | .fmul | .fdiv | .fmulx | .fmla | .fmls | .fabd | .fmax | .fmin | .fmaxnm
  | .fminnm | .fcmeq | .fcmge | .fcmgt | .facge | .facgt => true
  | _ => false

def Lane2.compares : Lane2 → Bool
  | .fcmeq | .fcmge | .fcmgt | .facge | .facgt => true
  | _ => false

def Lane2.apply (op : Lane2) (e : Nat) (c : Fpcr) (old x y : BitVec e) : LaneResult e :=
  let n (signed : Bool) := numberOf (e := e) signed
  match op with
  | .add => ⟨x + y, {}⟩ | .sub => ⟨x - y, {}⟩ | .mul => ⟨x * y, {}⟩
  | .mla => ⟨old + x * y, {}⟩ | .mls => ⟨old - x * y, {}⟩
  | .pmul => ⟨BitVec.ofNat e (polynomialProduct x.toNat y.toNat e), {}⟩
  | .cmgt => ⟨allIf (y.slt x), {}⟩ | .cmge => ⟨allIf (y.sle x), {}⟩
  | .cmhi => ⟨allIf (y.ult x), {}⟩ | .cmhs => ⟨allIf (y.ule x), {}⟩
  | .cmtst => ⟨allIf (x &&& y != 0), {}⟩ | .cmeq => ⟨allIf (x == y), {}⟩
  | .max s => ⟨if n s x < n s y then y else x, {}⟩
  | .min s => ⟨if n s x < n s y then x else y, {}⟩
  | .abd s => ⟨BitVec.ofNat e (n s x - n s y).natAbs, {}⟩
  | .aba s => ⟨old + BitVec.ofNat e (n s x - n s y).natAbs, {}⟩
  | .halvingAdd s rounding => ⟨BitVec.ofInt e ((n s x + n s y + if rounding then 1 else 0) / 2), {}⟩
  | .halvingSub s => ⟨BitVec.ofInt e ((n s x - n s y) / 2), {}⟩
  | .saturatingAdd s => saturated e s (n s x + n s y)
  | .saturatingSub s => saturated e s (n s x - n s y)
  | .shl s saturating rounding =>
    let shifted := shiftBy (n s x) (y.setWidth 8).toInt rounding
    if saturating then saturated e s shifted else ⟨BitVec.ofInt e shifted, {}⟩
  | .sqdmulh rounding =>
    saturated e true ((2 * x.toInt * y.toInt + if rounding then 2 ^ (e - 1) else 0) / 2 ^ e)
  | op => floatBinary e c op old x y

def Lane1.apply (op : Lane1) (e : Nat) (c : Fpcr) (old x : BitVec e) : LaneResult e :=
  let t := formatOf e
  let a := x.setWidth t.width
  let compareZero (signals : Bool) (holds : Order → Bool) : LaneResult e :=
    let (o, raised) := Ieee.order t c signals a 0
    ⟨allIf (holds o), raised⟩
  match op with
  | .rev _ | .addPairsLong _ _ => ⟨x, {}⟩  -- these are in `lanes1`
  | .cls => ⟨BitVec.ofNat e (leadingSigns x), {}⟩
  | .clz => ⟨BitVec.ofNat e (leadingZeros x), {}⟩
  | .cnt => ⟨BitVec.ofNat e ((List.range e).filter x.getLsbD).length, {}⟩
  | .not => ⟨~~~x, {}⟩
  | .rbit => ⟨reversedBits x, {}⟩
  | .abs => ⟨if x.msb then -x else x, {}⟩
  | .neg => ⟨-x, {}⟩
  | .sqabs => saturated e true x.toInt.natAbs
  | .sqneg => saturated e true (-x.toInt)
  | .suqadd => saturated e true (old.toInt + x.toNat)
  | .usqadd => saturated e false (old.toNat + x.toInt)
  | .cmgt0 => ⟨allIf (0 < x.toInt), {}⟩ | .cmge0 => ⟨allIf (0 ≤ x.toInt), {}⟩
  | .cmeq0 => ⟨allIf (x == 0), {}⟩
  | .cmle0 => ⟨allIf (x.toInt ≤ 0), {}⟩ | .cmlt0 => ⟨allIf x.msb, {}⟩
  | .fcmgt0 => compareZero true (· == .greater)
  | .fcmge0 => compareZero true (fun o => o == .equal || o == .greater)
  | .fcmeq0 => compareZero false (· == .equal)
  | .fcmle0 => compareZero true (fun o => o == .equal || o == .less)
  | .fcmlt0 => compareZero true (· == .less)
  | .fabs => ⟨if c.ah && Ieee.isNan (Ieee.unpack t c a) then x else floatAbs x, {}⟩
  | .fneg => ⟨floatNegateUnlessNan e c x, {}⟩
  | .fsqrt => (Ieee.unary t c (Ieee.sqrt t) a).at e
  | .frint mode => (Ieee.toWhole t c (mode.mode c) (mode == .currentExact) a).at e
  | .frintWithin bits current =>
    (Ieee.toWholeWithin t c (if current then c.mode else .zero) bits a).at e
  | .toInt mode signed places => (Ieee.toInt t c (mode.mode c) signed places e a).at e
  | .ofInt signed places => (Ieee.ofInt t c places (numberOf signed x)).at e

def lanes1 (op : Lane1) (shape : Shape) (c : Fpcr) (old x : Vec) : Vec × Fpsr :=
  let e := shape.size
  match op with
  | .rev within =>
    let group := within / e
    (ofLanes e shape.lanes fun i => lane e x (i / group * group + (group - 1 - i % group)), {})
  | .addPairsLong signed accumulate =>
    (ofLanes (2 * e) (shape.lanes / 2) fun i =>
      let sum := numberOf signed (lane e x (2 * i)) + numberOf signed (lane e x (2 * i + 1))
      BitVec.ofInt (2 * e) sum + if accumulate then lane (2 * e) old i else 0, {})
  | op => ofResults e shape.lanes fun i => op.apply e c (lane e old i) (lane e x i)

def Bitwise.apply (op : Bitwise) (old x y : Vec) : Vec :=
  match op with
  | .and => x &&& y | .bic => x &&& ~~~y | .orr => x ||| y | .orn => x ||| ~~~y | .eor => x ^^^ y
  | .bsl => (old &&& x) ||| (~~~old &&& y)
  | .bit => (old &&& ~~~y) ||| (x &&& y)
  | .bif => (old &&& y) ||| (x &&& ~~~y)

/-- The low lanes of `x` and then those of `y`, in pairs. -/
def pairwise (op : Lane2) (shape : Shape) (c : Fpcr) (x y : Vec) : Vec × Fpsr :=
  let (e, n) := (shape.size, shape.lanes)
  let both (i : Nat) : BitVec e := if i < n then lane e x i else lane e y (i - n)
  ofResults e n fun i => op.apply e c 0 (both (2 * i)) (both (2 * i + 1))

/-- The new half goes above the old one if `high`, and else below zeros. -/
def intoHalf (high : Bool) (old half : Vec) : Vec :=
  let half := half &&& BitVec.ofNat 128 (2 ^ 64 - 1)
  if high then (old &&& BitVec.ofNat 128 (2 ^ 64 - 1)) ||| half <<< 64 else half

def Narrow.apply (op : Narrow) (e : Nat) (c : Fpcr) (x : BitVec (2 * e)) : LaneResult e :=
  match op with
  | .xtn => ⟨x.setWidth e, {}⟩
  | .sqxtn => saturated e true x.toInt
  | .uqxtn => saturated e false x.toNat
  | .sqxtun => saturated e false x.toInt
  | .fcvtn =>
    let (source, target) := (formatOf (2 * e), formatOf e)
    (Ieee.convert c source target (x.setWidth _)).at e

def narrow (op : Narrow) (e : Nat) (high scalar : Bool) (c : Fpcr) (old x : Vec) : Vec × Fpsr :=
  let (half, raised) := ofResults e (if scalar then 1 else 64 / e) fun i => op.apply e c (lane (2 * e) x i)
  (intoHalf high old half, raised)

/-- Lane `i` of the low or the high half. -/
def halfLane (e : Nat) (high : Bool) (x : Vec) (i : Nat) : BitVec e :=
  lane e x (if high then i + 64 / e else i)

def fcvtl (e : Nat) (high : Bool) (c : Fpcr) (x : Vec) : Vec × Fpsr :=
  ofResults (2 * e) (64 / e) fun i =>
    (Ieee.convert c (formatOf e) (formatOf (2 * e)) ((halfLane e high x i).setWidth _)).at (2 * e)

def Long.apply (op : Long) (e : Nat) (old : BitVec (2 * e)) (x y : BitVec e) : LaneResult (2 * e) :=
  let n (signed : Bool) := numberOf (e := e) signed
  let whole (i : Int) : BitVec (2 * e) := BitVec.ofInt (2 * e) i
  let doubled := saturated (2 * e) true (2 * x.toInt * y.toInt)
  match op with
  | .add s => ⟨whole (n s x + n s y), {}⟩
  | .sub s => ⟨whole (n s x - n s y), {}⟩
  | .abd s accumulate => ⟨whole (n s x - n s y).natAbs + if accumulate then old else 0, {}⟩
  | .mul s => ⟨whole (n s x * n s y), {}⟩
  | .mla s => ⟨old + whole (n s x * n s y), {}⟩
  | .mls s => ⟨old - whole (n s x * n s y), {}⟩
  | .sqdmull => doubled
  | .sqdmlal =>
    let sum := saturated (2 * e) true (old.toInt + doubled.value.toInt)
    ⟨sum.value, doubled.raised ++ sum.raised⟩
  | .sqdmlsl =>
    let sum := saturated (2 * e) true (old.toInt - doubled.value.toInt)
    ⟨sum.value, doubled.raised ++ sum.raised⟩
  | .pmull => ⟨BitVec.ofNat (2 * e) (polynomialProduct x.toNat y.toNat e), {}⟩

/-- A scalar form is the one lane `i = 0`, and only the saturating ones have it. -/
def long (op : Long) (e lanes : Nat) (high : Bool) (old x : Vec) (y : Nat → BitVec e) : Vec × Fpsr :=
  ofResults (2 * e) lanes fun i => op.apply e (lane (2 * e) old i) (halfLane e high x i) (y i)

def wideSum (sub signed : Bool) (e : Nat) (high : Bool) (x y : Vec) : Vec :=
  ofLanes (2 * e) (64 / e) fun i =>
    let other : BitVec (2 * e) := BitVec.ofInt (2 * e) (numberOf signed (halfLane e high y i))
    if sub then lane (2 * e) x i - other else lane (2 * e) x i + other

def narrowHigh (sub rounding : Bool) (e : Nat) (x y : Vec) : Vec :=
  ofLanes e (64 / e) fun i =>
    let (a, b) := (lane (2 * e) x i, lane (2 * e) y i)
    let sum := (if sub then a - b else a + b) + if rounding then BitVec.ofNat (2 * e) (2 ^ (e - 1)) else 0
    (sum >>> e).setWidth e

def Across.apply (op : Across) (shape : Shape) (c : Fpcr) (x : Vec) : Vec × Fpsr :=
  let (e, n) := (shape.size, shape.lanes)
  let numbers (signed : Bool) : List Int := (List.range n).map fun i => numberOf signed (lane e x i)
  let sum (signed : Bool) : Int := (numbers signed).foldl (· + ·) 0
  let best (signed : Bool) (pick : Int → Int → Int) : Vec × Fpsr :=
    let all := numbers signed
    ((BitVec.ofInt e (all.foldl pick (all.headD 0))).setWidth 128, {})
  let floats (op : Lane2) : Vec × Fpsr :=
    let low := op.apply e c 0 (lane e x 0) (lane e x 1)
    let high := op.apply e c 0 (lane e x 2) (lane e x 3)
    let all := op.apply e c 0 low.value high.value
    (all.value.setWidth 128, low.raised ++ high.raised ++ all.raised)
  match op with
  | .add => ((BitVec.ofInt e (sum false)).setWidth 128, {})
  | .addLong signed => ((BitVec.ofInt (2 * e) (sum signed)).setWidth 128, {})
  | .max signed => best signed fun x y => if x < y then y else x
  | .min signed => best signed fun x y => if x < y then x else y
  | .fmax => floats .fmax | .fmin => floats .fmin | .fmaxnm => floats .fmaxnm | .fminnm => floats .fminnm

def shiftRight (op : ShiftRight) (signed rounding : Bool) (shape : Shape) (amount : Nat) (old x : Vec) : Vec :=
  let e := shape.size
  ofLanes e shape.lanes fun i =>
    let before := lane e old i
    let moved := BitVec.ofInt e (shiftBy (numberOf signed (lane e x i)) (-amount) rounding)
    match op with
    | .plain => moved
    | .accumulate => before + moved
    | .insert =>
      let mask : BitVec e := BitVec.ofNat e (2 ^ (e - amount) - 1)
      (before &&& ~~~mask) ||| (moved &&& mask)

def shiftLeft (op : ShiftLeft) (shape : Shape) (amount : Nat) (old x : Vec) : Vec × Fpsr :=
  let e := shape.size
  ofResults e shape.lanes fun i =>
    let it := lane e x i
    match op with
    | .plain => ⟨it <<< amount, {}⟩
    | .insert => ⟨(lane e old i &&& BitVec.ofNat e (2 ^ amount - 1)) ||| it <<< amount, {}⟩
    | .saturating signed => saturated e signed (numberOf signed it * 2 ^ amount)
    | .toUnsigned => saturated e false (it.toInt * 2 ^ amount)

def shiftNarrow (op : NarrowShift) (e : Nat) (high scalar : Bool) (amount : Nat) (old x : Vec) : Vec × Fpsr :=
  let (half, raised) := ofResults e (if scalar then 1 else 64 / e) fun i =>
    let it := lane (2 * e) x i
    let moved (signed : Bool) := shiftBy (numberOf signed it) (-amount) op.rounding
    match op.saturation with
    | none => ⟨BitVec.ofInt e (moved false), {}⟩
    | some (signed, toSigned) => saturated e toSigned (moved signed)
  (intoHalf high old half, raised)

def shiftLong (signed : Bool) (e : Nat) (high : Bool) (amount : Nat) (x : Vec) : Vec :=
  ofLanes (2 * e) (64 / e) fun i =>
    BitVec.ofInt (2 * e) (numberOf signed (halfLane e high x i) * 2 ^ amount)

def Permute.apply (op : Permute) (shape : Shape) (x y : Vec) : Vec :=
  let (e, n) := (shape.size, shape.lanes)
  let both (i : Nat) : BitVec e := if i < n then lane e x i else lane e y (i - n)
  ofLanes e n fun i => match op with
    | .uzp1 => both (2 * i)
    | .uzp2 => both (2 * i + 1)
    | .trn1 => if i % 2 == 0 then lane e x i else lane e y (i - 1)
    | .trn2 => if i % 2 == 0 then lane e x (i + 1) else lane e y i
    | .zip1 => if i % 2 == 0 then lane e x (i / 2) else lane e y (i / 2)
    | .zip2 => if i % 2 == 0 then lane e x (n / 2 + i / 2) else lane e y (n / 2 + i / 2)

def extractFrom (bytes start : Nat) (x y : Vec) : Vec :=
  ofLanes 8 bytes fun i => if start + i < bytes then lane 8 x (start + i) else lane 8 y (start + i - bytes)

def dotProduct (signed : Bool) (shape : Shape) (old x y : Vec) : Vec :=
  ofLanes 32 shape.lanes fun i =>
    let sum := (List.range 4).foldl (fun sum j =>
      sum + numberOf signed (lane 8 x (4 * i + j)) * numberOf signed (lane 8 y (4 * i + j))) 0
    lane 32 old i + BitVec.ofInt 32 sum

/-! ## AES -/

namespace Aes

def double (x : BitVec 8) : BitVec 8 := (x <<< 1) ^^^ if x.msb then 0x1B else 0

def times (x y : BitVec 8) : BitVec 8 :=
  ((List.range 8).foldl (fun (all, x) i => (if y.getLsbD i then all ^^^ x else all, double x)) ((0 : BitVec 8), x)).1

/-- The 254th power, which is the inverse. -/
def inverse (x : BitVec 8) : BitVec 8 :=
  ((List.range 7).foldl (fun (all, x) _ => let x := times x x; (times all x, x)) ((1 : BitVec 8), x)).1

def substitute (x : BitVec 8) : BitVec 8 :=
  let i := inverse x
  i ^^^ i.rotateLeft 1 ^^^ i.rotateLeft 2 ^^^ i.rotateLeft 3 ^^^ i.rotateLeft 4 ^^^ 0x63

def unsubstitute (x : BitVec 8) : BitVec 8 :=
  inverse (x.rotateLeft 1 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 6 ^^^ 0x05)

def mixWith (factors : List (BitVec 8)) (x : Vec) : Vec :=
  ofLanes 8 16 fun i =>
    let column := i / 4 * 4
    (factors.zipIdx).foldl (fun all (f, j) => all ^^^ times f (lane 8 x (column + (i + j) % 4))) 0

def apply (op : Aes) (old x : Vec) : Vec :=
  match op with
  | .encrypt => let s := old ^^^ x; ofLanes 8 16 fun i => substitute (lane 8 s ((i + 4 * (i % 4)) % 16))
  | .decrypt => let s := old ^^^ x; ofLanes 8 16 fun i => unsubstitute (lane 8 s ((i + 12 * (i % 4)) % 16))
  | .mix => mixWith [2, 3, 1, 1] x
  | .unmix => mixWith [14, 11, 13, 9] x

end Aes

end Arm64
