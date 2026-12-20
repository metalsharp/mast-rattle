-- Copyright 2026 Anthropic PBC
-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0
-- Modified by MetalSharp, 2026: from `x86-model/x86/lean/X86/Arith/Ieee.lean`, with Arm's rules for
-- NaNs, denormals, tininess and conversions, and those of `FPCR.AH`.

/-! Binary floating point. An operation unpacks its operands, computes the exact rational result, and
rounds it once. The controls are those of FPCR, and what an operation raises is for FPSR. -/

namespace Arm64

/-- Widths of the exponent and fraction fields. -/
structure Format where
  (exponent fraction : Nat)

abbrev Format.width (t : Format) : Nat := 1 + t.exponent + t.fraction

inductive RoundMode | nearest | up | down | zero | away
  deriving DecidableEq, Repr

/-- FPCR, as far as Mast uses it. `ah` is the alternate handling, which gives x86's results. -/
structure Fpcr where
  mode : RoundMode := .nearest
  fz : Bool := false
  dn : Bool := false
  ah : Bool := false
  /-- Flushes inputs. -/
  fiz : Bool := false
  /-- A scalar operation keeps the rest of its destination. -/
  nep : Bool := false
  deriving DecidableEq, Repr

/-- The cumulative bits of FPSR. -/
structure Fpsr where
  ioc : Bool := false
  dzc : Bool := false
  ofc : Bool := false
  ufc : Bool := false
  ixc : Bool := false
  idc : Bool := false
  qc : Bool := false
  deriving DecidableEq, Repr

def Fpsr.or (a b : Fpsr) : Fpsr :=
  ⟨a.ioc || b.ioc, a.dzc || b.dzc, a.ofc || b.ofc, a.ufc || b.ufc, a.ixc || b.ixc, a.idc || b.idc,
    a.qc || b.qc⟩

instance : Append Fpsr := ⟨Fpsr.or⟩

structure Rounded (n : Nat) where
  value : BitVec n
  raised : Fpsr := {}

/-- A finite magnitude is a number of units; the unit is the smallest subnormal. -/
inductive Value
  | finite (negative : Bool) (units : Nat)
  | infinity (negative : Bool)
  | nan (signaling : Bool)
  deriving DecidableEq

/-- The exact result of an operation on operands that are not NaN. A ratio counts units. -/
inductive Exact
  | ratio (negative : Bool) (numerator denominator : Nat)
  | infinite (negative : Bool)
  | dividedByZero (negative : Bool)
  | invalid

inductive Order | less | equal | greater | unordered
  deriving DecidableEq

namespace Ieee

abbrev half : Format := ⟨5, 10⟩
abbrev single : Format := ⟨8, 23⟩
abbrev double : Format := ⟨11, 52⟩

variable (t : Format) (c : Fpcr)

/-- The number one, in units. -/
def one : Nat := 2 ^ (2 ^ (t.exponent - 1) - 2 + t.fraction)
def smallestNormal : Nat := 2 ^ t.fraction
/-- The encoding of infinity without its sign. -/
def infinityCode : Nat := (2 ^ t.exponent - 1) * 2 ^ t.fraction

def pack (negative : Bool) (code : Nat) : BitVec t.width :=
  BitVec.ofNat t.width (code + if negative then 2 ^ (t.width - 1) else 0)

def quiet (x : BitVec t.width) : BitVec t.width := x ||| BitVec.ofNat t.width (2 ^ (t.fraction - 1))

/-- Its sign is that of x86's if `ah` is set. -/
def defaultNan : BitVec t.width := quiet t (pack t c.ah (infinityCode t))

def isHalf : Bool := t.exponent == 5

/-- Half precision has its own control, `FZ16`, which is always clear here. -/
def flushesInput : Bool := !isHalf t && (c.fiz || (c.fz && !c.ah))

def exponentOf (x : BitVec t.width) : Nat := x.toNat / 2 ^ t.fraction % 2 ^ t.exponent
def fractionOf (x : BitVec t.width) : Nat := x.toNat % 2 ^ t.fraction

def isDenormal (x : BitVec t.width) : Bool := exponentOf t x == 0 && fractionOf t x != 0

def unpack (x : BitVec t.width) : Value :=
  let e := exponentOf t x
  let m := fractionOf t x
  if e == 0 then .finite x.msb (if flushesInput t c then 0 else m)
  else if e + 1 != 2 ^ t.exponent then .finite x.msb ((smallestNormal t + m) * 2 ^ (e - 1))
  else if m == 0 then .infinity x.msb
  else .nan (m < 2 ^ (t.fraction - 1))

/-- What reading this operand raises. With `ah`, an operation raises IDC only for denormals that it uses. -/
def reading (x : BitVec t.width) : Fpsr :=
  { idc := isDenormal t x && !c.ah && c.fz && !isHalf t }

/-- What an arithmetic operation raises for its operands, unless one is a NaN. -/
def consuming (x : BitVec t.width) : Fpsr :=
  { idc := isDenormal t x && c.ah && !c.fiz && !isHalf t }

def isNan : Value → Bool
  | .nan _ => true
  | _ => false

def isSignaling : Value → Bool
  | .nan signaling => signaling
  | _ => false

/-- The mode rounds every inexact magnitude of this sign up. -/
def away (negative : Bool) : RoundMode → Bool
  | .down => negative
  | .up => !negative
  | _ => false

/-- `a / b` rounded to a whole number. -/
def roundDiv (mode : RoundMode) (negative : Bool) (a b : Nat) : Nat :=
  let twice := 2 * (a % b)
  let up := match mode with
    | .nearest => b < twice || (b == twice && a / b % 2 == 1)
    | .away => b ≤ twice && twice != 0
    | _ => away negative mode && twice != 0
  if up then a / b + 1 else a / b

/-- How many low bits of `a / b` do not fit in the significand. -/
def excess (a b : Nat) : Nat := Nat.log2 (a / b) - t.fraction

def overflowCode (negative : Bool) : RoundMode → Nat
  | .nearest | .away => infinityCode t
  | mode => if away negative mode then infinityCode t else infinityCode t - 1

/-- Round `a / b` units. Tininess is detected before rounding, or after it with `ah`. -/
def round (negative : Bool) (a b : Nat) : Rounded t.width :=
  let shift := excess t a b
  let code := shift * smallestNormal t + roundDiv c.mode negative a (b * 2 ^ shift)
  let lost := a % (b * 2 ^ shift) != 0
  let before := a != 0 && a < smallestNormal t * b
  let after := a != 0 && roundDiv c.mode negative (2 * a) b < 2 * smallestNormal t
  let tiny := if c.ah then after else before
  if tiny && c.fz && !isHalf t then
    ⟨pack t negative 0, { ufc := true, ixc := c.ah }⟩
  else if infinityCode t ≤ code then
    ⟨pack t negative (overflowCode t negative c.mode), { ofc := true, ixc := true }⟩
  else ⟨pack t negative code, { ufc := tiny && lost, ixc := lost }⟩

def negate : Value → Value
  | .finite s u => .finite (!s) u
  | .infinity s => .infinity (!s)
  | .nan q => .nan q

/-- The mode decides only the sign of a zero sum. -/
def add (mode : RoundMode) : Value → Value → Exact
  | .finite s u, .finite s' v =>
    if s == s' then .ratio s (u + v) 1
    else if u == v then .ratio (away true mode) 0 1
    else if v < u then .ratio s (u - v) 1
    else .ratio s' (v - u) 1
  | .infinity s, .infinity s' => if s == s' then .infinite s else .invalid
  | .infinity s, .finite _ _ | .finite _ _, .infinity s => .infinite s
  | _, _ => .invalid

def sub (mode : RoundMode) (a b : Value) : Exact := add mode a (negate b)

def mul : Value → Value → Exact
  | .finite s u, .finite s' v => .ratio (s != s') (u * v) (one t)
  | .infinity s, .infinity s' => .infinite (s != s')
  | .infinity s, .finite s' u | .finite s' u, .infinity s =>
    if u == 0 then .invalid else .infinite (s != s')
  | _, _ => .invalid

/-- It gives 2 where `mul` is invalid. -/
def mulExtended (a b : Value) : Exact :=
  match mul t a b, a, b with
  | .invalid, .infinity s, .finite s' _ | .invalid, .finite s' _, .infinity s =>
    .ratio (s != s') (2 * one t) 1
  | e, _, _ => e

def div : Value → Value → Exact
  | .finite s u, .finite s' v =>
    if v != 0 then .ratio (s != s') (u * one t) v
    else if u != 0 then .dividedByZero (s != s')
    else .invalid
  | .infinity s, .finite s' _ => .infinite (s != s')
  | .finite s _, .infinity s' => .ratio (s != s') 0 1
  | _, _ => .invalid

/-- Multiply by `a / b`. -/
def scale (a b : Nat) : Exact → Exact
  | .ratio s u v => .ratio s (u * a) (v * b)
  | e => e

/-- The same number in the units of another format. -/
def inUnitsOf (source target : Format) : Exact → Exact := scale (one target) (one source)

def exactly : Value → Exact
  | .finite s u => .ratio s u 1
  | .infinity s => .infinite s
  | .nan _ => .invalid

/-- `a * b + c`. -/
def mulAdd (mode : RoundMode) (a b c : Value) : Exact :=
  match mul t a b, c with
  | .ratio s u v, .finite s' w => scale 1 v (add mode (.finite s u) (.finite s' (w * v)))
  | .ratio _ _ _, _ => exactly c
  | .infinite s, _ => add mode (.infinity s) c
  | e, _ => e

def natSqrt (n : Nat) : Nat :=
  if n == 0 then 0 else
    let rec go : Nat → Nat → Nat
      | 0, x => x
      | fuel + 1, x => let y := (x + n / x) / 2; if y < x then go fuel y else x
    go (Nat.log2 n + 2) (2 ^ (Nat.log2 n / 2 + 1))

/-- An irrational root is replaced by a ratio that no rounding can tell from it. -/
def sqrt : Value → Exact
  | .finite s u =>
    let square := 4 * u * one t
    let root := natSqrt square
    if s && u != 0 then .invalid
    else .ratio s (if root * root == square then 2 * root else 2 * root + 1) 4
  | .infinity false => .infinite false
  | _ => .invalid

def compare (a b : Value) : Order :=
  if isNan a || isNan b then .unordered
  else match sub .nearest a b with
    | .ratio s u _ => if u == 0 then .equal else if s then .less else .greater
    | .infinite s => if s then .less else .greater
    | _ => .equal

def finish : Exact → Rounded t.width
  | .ratio s a b => round t c s a b
  | .infinite s => ⟨pack t s (infinityCode t), {}⟩
  | .dividedByZero s => ⟨pack t s (infinityCode t), { dzc := true }⟩
  | .invalid => ⟨defaultNan t c, { ioc := true }⟩

/-- Which NaN an operation gives: a signaling one if there is any, and then the first. With `ah`, it is
just the first, as on x86. -/
def chosen (xs : List (BitVec t.width)) : Option (BitVec t.width) :=
  let nan := xs.find? fun x => isNan (unpack t c x)
  if c.ah then nan else (xs.find? fun x => isSignaling (unpack t c x)) <|> nan

def raisedBy (f : BitVec t.width → Fpsr) (xs : List (BitVec t.width)) : Fpsr :=
  xs.foldl (fun all x => all ++ f x) {}

/-- The result for operands of which one is a NaN. -/
def fromNan (xs : List (BitVec t.width)) (x : BitVec t.width) : Rounded t.width :=
  ⟨if c.dn then defaultNan t c else quiet t x,
   raisedBy t (reading t c) xs ++ { ioc := xs.any fun x => isSignaling (unpack t c x) }⟩

def operate (xs : List (BitVec t.width)) (result : Exact) : Rounded t.width :=
  match chosen t c xs with
  | some x => fromNan t c xs x
  | none =>
    let r := finish t c result
    let hidden := match result with | .invalid | .dividedByZero _ => true | _ => false
    ⟨r.value, raisedBy t (reading t c) xs
      ++ (if hidden then {} else raisedBy t (consuming t c) xs) ++ r.raised⟩

def unary (op : Value → Exact) (x : BitVec t.width) : Rounded t.width :=
  operate t c [x] (op (unpack t c x))

def binary (op : Value → Value → Exact) (x y : BitVec t.width) : Rounded t.width :=
  operate t c [x, y] (op (unpack t c x) (unpack t c y))

/-- `x * y + z`. The addend's NaN comes before the factors', but after them with `ah`. If the product is
invalid, a quiet NaN that is added does not hide it, except with `ah`. -/
def fused (x y z : BitVec t.width) : Rounded t.width :=
  let (a, b, d) := (unpack t c x, unpack t c y, unpack t c z)
  let invalid := match mul t a b with | .invalid => !isNan a && !isNan b | _ => false
  if invalid && !c.ah && isNan d && !isSignaling d then
    ⟨defaultNan t c, raisedBy t (reading t c) [x, y, z] ++ { ioc := true }⟩
  else operate t c (if c.ah then [x, y, z] else [z, x, y]) (mulAdd t c.mode a b d)

/-- The greater or the lesser. NaNs win, and -0 is less than +0. With `ah`, the second operand is given if
they are both zero or one is a NaN. -/
def extreme (greatest : Bool) (x y : BitVec t.width) : Rounded t.width :=
  let (a, b) := (unpack t c x, unpack t c y)
  let zero : Value → Bool := fun v => match v with | .finite _ u => u == 0 | _ => false
  let second := if flushesInput t c && isDenormal t y then pack t y.msb 0 else y
  let first := if flushesInput t c && isDenormal t x then pack t x.msb 0 else x
  let read := raisedBy t (reading t c) [x, y]
  let used := raisedBy t (consuming t c) [x, y]
  if c.ah && (isNan a || isNan b) then ⟨second, read ++ { ioc := true }⟩
  else if c.ah && zero a && zero b then ⟨second, read ++ used⟩
  else match chosen t c [x, y] with
    | some nan => fromNan t c [x, y] nan
    | none =>
      let takesFirst := match compare a b with
        | .greater => greatest
        | .less => !greatest
        | _ => x.msb != greatest || !zero a
      let r := finish t c (exactly (if takesFirst then a else b))
      if c.ah then ⟨if takesFirst then first else second, read ++ used⟩
      else ⟨r.value, read ++ used ++ r.raised⟩

/-- The same, but a number wins over a quiet NaN. Without `ah`, so does a signaling NaN. -/
def extremeNumber (greatest : Bool) (x y : BitVec t.width) : Rounded t.width :=
  let quietNan := fun x => match unpack t c x with | .nan false => true | _ => false
  let least := pack t greatest (infinityCode t)
  let both := isNan (unpack t c x) && isNan (unpack t c y)
  match quietNan x && !(c.ah && both), quietNan y && !(c.ah && both) with
  | true, false => best least y
  | false, true => best x least
  | _, _ => best x y
where
  best (x y : BitVec t.width) : Rounded t.width :=
    let (a, b) := (unpack t c x, unpack t c y)
    match chosen t c [x, y] with
    | some nan => fromNan t c [x, y] nan
    | none =>
      let zero : Value → Bool := fun v => match v with | .finite _ u => u == 0 | _ => false
      let takesFirst := match compare a b with
        | .greater => greatest
        | .less => !greatest
        | _ => x.msb != greatest || !zero a
      let r := finish t c (exactly (if takesFirst then a else b))
      ⟨r.value, raisedBy t (reading t c) [x, y] ++ raisedBy t (consuming t c) [x, y] ++ r.raised⟩

/-- A comparison. `signals` is whether a quiet NaN is invalid too. -/
def order (signals : Bool) (x y : BitVec t.width) : Order × Fpsr :=
  let (a, b) := (unpack t c x, unpack t c y)
  let invalid := isSignaling a || isSignaling b || (signals && (isNan a || isNan b))
  let used := if isNan a || isNan b then {} else raisedBy t (consuming t c) [x, y]
  (compare a b, raisedBy t (reading t c) [x, y] ++ used ++ { ioc := invalid })

/-- A NaN keeps its sign and the high bits of its fraction. -/
def convert (source target : Format) (x : BitVec source.width) : Rounded target.width :=
  let v := unpack source c x
  let payload := fractionOf source x * smallestNormal target / smallestNormal source
  if isNan v then
    ⟨if c.dn then defaultNan target c else quiet target (pack target x.msb (infinityCode target + payload)),
     reading source c x ++ { ioc := isSignaling v }⟩
  else
    let r := finish target c (inUnitsOf source target (exactly v))
    ⟨r.value, reading source c x ++ consuming source c x ++ r.raised⟩

/-- The nearest to `v / 2 ^ places`. -/
def ofInt (places : Nat) (v : Int) : Rounded t.width :=
  round t c (v < 0) (v.natAbs * one t) (2 ^ places)

/-- To an integer of `n` bits, after multiplying by `2 ^ places`. It saturates, and a NaN gives 0. -/
def toInt (mode : RoundMode) (signed : Bool) (places n : Nat) (x : BitVec t.width) : Rounded n :=
  let read := reading t c x
  let low : Nat := if signed then 2 ^ (n - 1) else 0
  let high : Nat := if signed then 2 ^ (n - 1) - 1 else 2 ^ n - 1
  let limit := fun (s : Bool) => if s then 0#n - BitVec.ofNat n low else BitVec.ofNat n high
  match unpack t c x with
  | .nan _ => ⟨0#n, reading t c x ++ { ioc := true }⟩
  | .infinity s => ⟨limit s, { ioc := true }⟩
  | .finite s u =>
    let whole := roundDiv mode s (u * 2 ^ places) (one t)
    if (if s then low else high) < whole then ⟨limit s, read ++ { ioc := true }⟩
    else ⟨if s then 0#n - BitVec.ofNat n whole else BitVec.ofNat n whole,
          read ++ { ixc := u * 2 ^ places % one t != 0 }⟩

/-- To a whole number in the same format. `exact` reports what is lost. -/
def toWhole (mode : RoundMode) (exact : Bool) (x : BitVec t.width) : Rounded t.width :=
  match unpack t c x with
  | .nan _ => operate t c [x] .invalid
  | .infinity _ => ⟨x, {}⟩
  | .finite s u =>
    let whole := roundDiv mode s u (one t)
    ⟨(round t {} s (whole * one t) 1).value,
     reading t c x ++ { ixc := exact && u % one t != 0 }⟩

/-- To a whole number that fits a signed integer of `n` bits, or else the least of those. -/
def toWholeWithin (mode : RoundMode) (n : Nat) (x : BitVec t.width) : Rounded t.width :=
  let least := (round t {} true (2 ^ (n - 1) * one t) 1).value
  let read := reading t c x
  match unpack t c x with
  | .finite s u =>
    let whole := roundDiv mode s u (one t)
    if (if s then 2 ^ (n - 1) else 2 ^ (n - 1) - 1) < whole then ⟨least, read ++ { ioc := true }⟩
    else ⟨(round t {} s (whole * one t) 1).value, read ++ { ixc := u % one t != 0 }⟩
  | _ => ⟨least, read ++ { ioc := true }⟩

end Ieee
end Arm64
