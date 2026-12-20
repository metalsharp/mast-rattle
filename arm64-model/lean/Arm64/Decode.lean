-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Syntax

/-! From a 32-bit word to an instruction. `none` is a word that is undefined or not in this model. The
sections follow the index of the A64 encodings in the Arm Architecture Reference Manual. -/

namespace Arm64.Decode

variable (w : BitVec 32)

abbrev field (low size : Nat) : Nat := (w.extractLsb' low size).toNat
abbrev bit (i : Nat) : Bool := w.getLsbD i
abbrev reg (low : Nat) : Reg := w.extractLsb' low 5
abbrev signed (low size shift : Nat) : BitVec 64 := (w.extractLsb' low size).signExtend 64 <<< shift

abbrev rd : Reg := reg w 0
abbrev rn : Reg := reg w 5
abbrev ra : Reg := reg w 10
abbrev rm : Reg := reg w 16
abbrev cond : BitVec 4 := w.extractLsb' 12 4

def flagsOf (n : BitVec 4) : Flags := ⟨n.getLsbD 3, n.getLsbD 2, n.getLsbD 1, n.getLsbD 0⟩

def only {α : Type} (b : Bool) (a : α) : Option α := if b then some a else none

/-- The value that a logical immediate stands for. -/
def bitmask (wide : Bool) (n immr imms : Nat) : Option (BitVec 64) := do
  let length := Nat.log2 (n * 64 + (63 - imms))
  if n * 64 + (63 - imms) < 2 || (n == 1 && !wide) then none
  let size := 2 ^ length
  let s := imms % size
  let r := immr % size
  if s + 1 == size then none
  let ones := 2 ^ (s + 1) - 1
  let turned := (ones / 2 ^ r + ones * 2 ^ (size - r)) % 2 ^ size
  let all := (List.range (64 / size)).foldl (fun sum i => sum + turned * 2 ^ (size * i)) 0
  some (BitVec.ofNat 64 (if wide then all else all % 2 ^ 32))

def shiftOf : Nat → Shift
  | 0 => .lsl | 1 => .lsr | 2 => .asr | _ => .ror

def extendOf : Nat → Extend
  | 0 => .uxtb | 1 => .uxth | 2 => .uxtw | 3 => .uxtx | 4 => .sxtb | 5 => .sxth | 6 => .sxtw | _ => .sxtx

def logicOf : Nat → Logic
  | 0 => .and | 1 => .orr | 2 => .eor | _ => .ands

/-! ## Immediates -/

def immediates : Option Instr :=
  let wide := bit w 31
  match field w 23 3 with
  | 0 | 1 =>
    let value := (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64
    some (.adr wide (if wide then value <<< 12 else value) (rd w))
  | 2 => some (.addSub wide (bit w 30) (bit w 29) (rn w)
      (.immediate (BitVec.ofNat 64 (field w 10 12 * if bit w 22 then 4096 else 1))) (rd w))
  | 4 => do
    let value ← bitmask wide (field w 22 1) (field w 16 6) (field w 10 6)
    some (.logic wide (logicOf (field w 29 2)) false (rn w) (.immediate value) (rd w))
  | 5 =>
    let shift := 16 * field w 21 2
    let value := BitVec.ofNat 64 (field w 5 16 * 2 ^ shift)
    if !wide && 32 ≤ shift then none else match field w 29 2 with
    | 0 => some (.movz wide (~~~value) (rd w))
    | 2 => some (.movz wide value (rd w))
    | 3 => some (.movk wide (w.extractLsb' 5 16) shift (rd w))
    | _ => none
  | 6 =>
    let (r, s) := (field w 16 6, field w 10 6)
    if bit w 22 != wide || (!wide && (32 ≤ r || 32 ≤ s)) then none else match field w 29 2 with
    | 0 => some (.bitfield wide true false r s (rn w) (rd w))
    | 1 => some (.bitfield wide false true r s (rn w) (rd w))
    | 2 => some (.bitfield wide false false r s (rn w) (rd w))
    | _ => none
  | 7 =>
    let s := field w 10 6
    only (field w 29 2 == 0 && bit w 22 == wide && !bit w 21 && (wide || s < 32))
      (.extract wide s (rn w) (rm w) (rd w))
  | _ => none

/-! ## Branches and system -/

def systemRegister : Nat → Option SystemRegister
  | 0xDA10 => some .nzcv | 0xDA20 => some .fpcr | 0xDA21 => some .fpsr | _ => none

/-- The hints that sign, check or strip an address, or report on features. They change registers on a processor that
has them, so they aren't in this model. -/
def changesRegisters (hint : Nat) : Bool :=
  [7, 8, 10, 12, 14, 39, 40].contains hint || (24 ≤ hint && hint < 32)

def system : Option Instr :=
  if w == 0xD500401F#32 then some .cfinv
  else if w == 0xD500403F#32 then some .xaflag
  else if w == 0xD500405F#32 then some .axflag
  else if field w 12 20 == 0xD5032 && field w 0 5 == 31 then only (!changesRegisters (field w 5 7)) .hint
  else if field w 12 20 == 0xD5033 && field w 0 5 == 31 then match field w 5 3 with
    | 2 => some .clearExclusive
    | 4 => some (.barrier .dsb)
    | 5 => match field w 8 2 with
      | 1 => some (.barrier .dmbLoad)
      | 2 => some (.barrier .dmbStore)
      | _ => some (.barrier .dmbAll)
    | 6 => some (.barrier .isb)
    | _ => none
  else if field w 20 12 == 0xD53 then (systemRegister (field w 5 16 + if field w 5 16 < 0x8000 then 0x8000 else 0)).map (.readSystem · (rd w))
  else if field w 20 12 == 0xD51 then (systemRegister (field w 5 16 + if field w 5 16 < 0x8000 then 0x8000 else 0)).map (.writeSystem · (rd w))
  else none

def branches : Option Instr :=
  if field w 26 5 == 5 then some (.branch (bit w 31) (signed w 0 26 2))
  else if field w 25 6 == 0b011010 then
    some (.branchZero (bit w 31) (bit w 24) (rd w) (signed w 5 19 2))
  else if field w 25 6 == 0b011011 then
    some (.branchBit (bit w 24) (field w 19 5 + 32 * field w 31 1) (rd w) (signed w 5 14 2))
  else if field w 24 8 == 0x54 && !bit w 4 then some (.branchIf (w.extractLsb' 0 4) (signed w 5 19 2))
  else if field w 24 8 == 0xD6 && field w 10 11 == 0b11111000000 && field w 0 5 == 0 then
    match field w 21 3 with
    | 0 | 2 => some (.branchRegister false (rn w))
    | 1 => some (.branchRegister true (rn w))
    | _ => none
  else if field w 21 11 == 0b11010100000 && field w 0 5 == 1 then
    some (.supervisorCall (w.extractLsb' 5 16))
  else if field w 21 11 == 0b11010100001 && field w 0 5 == 0 then
    some (.breakpoint (w.extractLsb' 5 16))
  else if field w 22 10 == 0b1101010100 then system w
  else none

/-! ## Loads and stores -/

def ordered : Option Instr :=
  let bytes := 2 ^ field w 30 2
  let load := bit w 22
  let (s, t, t2, n) := (rm w, rd w, ra w, rn w)
  match bit w 23, bit w 21 with
  | false, false =>
    if load then only (s == 31 && t2 == 31) (.loadExclusive bytes (bit w 15) n t)
    else only (t2 == 31) (.storeExclusive bytes (bit w 15) n t s)
  | false, true =>
    if bit w 31 then
      if load then only (s == 31) (.loadExclusivePair bytes (bit w 15) n t t2)
      else some (.storeExclusivePair bytes (bit w 15) n t t2 s)
    else only (t2 == 31 && !s.getLsbD 0 && !t.getLsbD 0)
      (.compareSwapPair (if bit w 30 then 8 else 4) load (bit w 15) n s t)
  | true, false =>
    if s != 31 || t2 != 31 then none
    else if load then some (.load bytes .zero .acquire (.offset n 0) t)
    else some (.store bytes .release (.offset n 0) t)
  | true, true => only (t2 == 31) (.compareSwap bytes load (bit w 15) n s t)

/-- A load or a store of one register, of 2 ^ size bytes. -/
def single (vector : Bool) (size opc : Nat) (at_ : Addressing) : Option Instr :=
  let t := rd w
  if vector then match opc with
    | 0 => some (.storeV (2 ^ size) at_ t)
    | 1 => some (.loadV (2 ^ size) at_ t)
    | 2 => only (size == 0) (.storeV 16 at_ t)
    | _ => only (size == 0) (.loadV 16 at_ t)
  else match opc with
    | 0 => some (.store (2 ^ size) .plain at_ t)
    | 1 => some (.load (2 ^ size) .zero .plain at_ t)
    | 2 => if size == 3 then some .hint else some (.load (2 ^ size) .signed64 .plain at_ t)
    | _ => only (size < 2) (.load (2 ^ size) .signed32 .plain at_ t)

def atomics (size : Nat) : Option Instr :=
  let (acquire, release, s, n, t) := (bit w 23, bit w 22, rm w, rn w, rd w)
  let op (o : AtomicOp) := some (Instr.atomic (2 ^ size) o acquire release n s t)
  if bit w 15 then match field w 12 3 with
    | 0 => op .swap
    | 4 => only (s == 31 && acquire && !release) (.load (2 ^ size) .zero .acquirePc (.offset n 0) t)
    | _ => none
  else match field w 12 3 with
    | 0 => op .add | 1 => op .clear | 2 => op .eor | 3 => op .set
    | 4 => op .smax | 5 => op .smin | 6 => op .umax | _ => op .umin

def registerForms : Option Instr :=
  let (vector, size, opc, n) := (bit w 26, field w 30 2, field w 22 2, rn w)
  let scale := if vector && 2 ≤ opc then 4 else size
  let near := signed w 12 9 0
  if bit w 24 then single w vector size opc (.offset n (BitVec.ofNat 64 (field w 10 12 * 2 ^ scale)))
  else if bit w 21 then match field w 10 2 with
    | 0 => if vector then none else atomics w size
    | 2 =>
      if !bit w 14 then none
      else single w vector size opc
        (.register n (rm w) (extendOf (field w 13 3)) (if bit w 12 then scale else 0))
    | _ => none
  else
    let prefetch := !vector && size == 3 && opc == 2
    match field w 10 2 with
    | 0 => single w vector size opc (.offset n near)
    | 1 => if prefetch then none else single w vector size opc (.post n near)
    | 3 => if prefetch then none else single w vector size opc (.pre n near)
    | _ => none

def pairForms : Option Instr :=
  let (vector, opc, load, t, t2, n) := (bit w 26, field w 30 2, bit w 22, rd w, ra w, rn w)
  let mode := field w 23 3
  let pair? : Option Nat := if vector then only (opc < 3) (4 * 2 ^ opc)
    else match opc with
      | 0 => some 4 | 2 => some 8 | 1 => only (load && mode != 0) 4 | _ => none
  do
    let bytes ← pair?
    let value := signed w 15 7 0 * BitVec.ofNat 64 bytes
    let at_ : Addressing := match mode with | 1 => .post n value | 3 => .pre n value | _ => .offset n value
    some <| match vector, load with
      | true, true => .loadPairV bytes at_ t t2
      | true, false => .storePairV bytes at_ t t2
      | false, true => .loadPair bytes (opc == 1) at_ t t2
      | false, false => .storePair bytes at_ t t2

def literals : Option Instr :=
  let at_ := Addressing.literal (signed w 5 19 2)
  let t := rd w
  match bit w 26, field w 30 2 with
  | false, 0 => some (.load 4 .zero .plain at_ t)
  | false, 1 => some (.load 8 .zero .plain at_ t)
  | false, 2 => some (.load 4 .signed64 .plain at_ t)
  | false, _ => some .hint
  | true, 3 => none
  | true, opc => some (.loadV (4 * 2 ^ opc) at_ t)

/-- `stlur` and `ldapur`. -/
def unscaledOrdered : Option Instr :=
  let size := field w 30 2
  let at_ := Addressing.offset (rn w) (signed w 12 9 0)
  match field w 22 2 with
  | 0 => some (.store (2 ^ size) .release at_ (rd w))
  | 1 => some (.load (2 ^ size) .zero .acquirePc at_ (rd w))
  | 2 => only (size < 3) (.load (2 ^ size) .signed64 .acquirePc at_ (rd w))
  | _ => only (size < 2) (.load (2 ^ size) .signed32 .acquirePc at_ (rd w))

def structureForms : Option Instr :=
  let (q, load, post, m, n, t) := (bit w 30, bit w 22, bit w 23, rm w, rn w, rd w)
  let size := field w 10 2
  let after := if post then some m else none
  let width := if q then 128 else 64
  if !post && m != 0 then (none : Option Instr)
  else if !bit w 24 then
    if bit w 21 then none else
    let make (registers repeats : Nat) : Option Instr :=
      only (registers == 1 || size != 3 || q)
        (.structures load ⟨8 * 2 ^ size, width / (8 * 2 ^ size)⟩ registers repeats n t after)
    match field w 12 4 with
    | 0 => make 4 1 | 2 => make 1 4 | 4 => make 3 1 | 6 => make 1 3
    | 7 => make 1 1 | 8 => make 2 1 | 10 => make 1 2 | _ => none
  else
    let registers := 1 + field w 21 1 + 2 * field w 13 1
    let s := field w 12 1
    let qn := field w 30 1
    let one (scale index : Nat) : Option Instr :=
      some (.structure1 load ⟨8 * 2 ^ scale, width / (8 * 2 ^ scale)⟩ registers (some index) n t after)
    match field w 14 2 with
    | 0 => one 0 (qn * 8 + s * 4 + size)
    | 1 => if size % 2 == 1 then none else one 1 (qn * 4 + s * 2 + size / 2)
    | 2 => if size == 0 then one 2 (qn * 2 + s)
      else if size == 1 && s == 0 then one 3 qn else none
    | _ => if !load || s == 1 then none
      else some (.structure1 true ⟨8 * 2 ^ size, width / (8 * 2 ^ size)⟩ registers none n t after)

def loadsAndStores : Option Instr :=
  if field w 24 6 == 0b001000 then ordered w
  else if field w 24 6 == 0b011001 && !bit w 21 && field w 10 2 == 0 then unscaledOrdered w
  else if field w 27 3 == 0b011 && field w 24 2 == 0 then literals w
  else if field w 27 3 == 0b101 && !bit w 25 then pairForms w
  else if field w 27 3 == 0b101 then pairForms w
  else if field w 27 3 == 0b111 && !bit w 25 then registerForms w
  else if !bit w 31 && field w 25 5 == 0b00110 then structureForms w
  else none

/-! ## Registers -/

def oneSource : Option Instr :=
  let wide := bit w 31
  if bit w 29 || rm w != 0 then none else
  let op (o : Unary) := some (Instr.unary wide o (rn w) (rd w))
  match field w 10 6 with
  | 0 => op .rbit | 1 => op .rev16
  | 2 => op .rev32
  | 3 => if wide then op .rev64 else none
  | 4 => op .clz | 5 => op .cls | _ => none

def twoSources : Option Instr :=
  let wide := bit w 31
  if bit w 29 then none else
  let op (o : Binary) := some (Instr.binary wide o (rn w) (rm w) (rd w))
  match field w 10 6 with
  | 2 => op .udiv | 3 => op .sdiv
  | 8 => op (.shift .lsl) | 9 => op (.shift .lsr) | 10 => op (.shift .asr) | 11 => op (.shift .ror)
  | o =>
    if 16 ≤ o && o < 24 then
      let bytes := 2 ^ (o % 4)
      only (wide == (bytes == 8)) (.binary wide (.crc (20 ≤ o) bytes) (rn w) (rm w) (rd w))
    else none

def threeSources : Option Instr :=
  let wide := bit w 31
  let op (o : Multiply) := some (Instr.multiply wide o (rn w) (rm w) (ra w) (rd w))
  if field w 29 2 != 0 then none else match field w 21 3, bit w 15 with
  | 0, false => op .madd
  | 0, true => op .msub
  | 1, false => if wide then op .smaddl else none
  | 1, true => if wide then op .smsubl else none
  | 2, false => if wide && ra w == 31 then op .smulh else none
  | 5, false => if wide then op .umaddl else none
  | 5, true => if wide then op .umsubl else none
  | 6, false => if wide && ra w == 31 then op .umulh else none
  | _, _ => none

def carries : Option Instr :=
  if field w 10 6 == 0 then
    some (.addSubCarry (bit w 31) (bit w 30) (bit w 29) (rn w) (rm w) (rd w))
  else if field w 29 3 == 0b101 && field w 10 5 == 1 && !bit w 4 then
    some (.rmif (rn w) (field w 15 6) (w.extractLsb' 0 4))
  else if field w 29 3 == 0b001 && field w 15 6 == 0 && field w 10 4 == 2 && field w 0 5 == 13 then
    some (.setf (if bit w 14 then 16 else 8) (rn w))
  else none

def registers : Option Instr :=
  let wide := bit w 31
  let amount := field w 10 6
  if field w 24 5 == 0b01010 then
    only (wide || amount < 32) (.logic wide (logicOf (field w 29 2)) (bit w 21) (rn w)
      (.shifted (rm w) (shiftOf (field w 22 2)) amount) (rd w))
  else if field w 24 5 == 0b01011 then
    if bit w 21 then
      only (field w 22 2 == 0 && field w 10 3 ≤ 4) (.addSub wide (bit w 30) (bit w 29) (rn w)
        (.extended (rm w) (extendOf (field w 13 3)) (field w 10 3)) (rd w))
    else
      only (field w 22 2 != 3 && (wide || amount < 32)) (.addSub wide (bit w 30) (bit w 29) (rn w)
        (.shifted (rm w) (shiftOf (field w 22 2)) amount) (rd w))
  else if field w 24 5 == 0b11011 then threeSources w
  else match field w 21 8 with
    | 0b11010000 => carries w
    | 0b11010010 =>
      only (bit w 29 && !bit w 10 && !bit w 4) (.compareIf wide (bit w 30) (cond w) (rn w)
        (if bit w 11 then .inr (BitVec.ofNat 64 (field w 16 5)) else .inl (rm w))
        (flagsOf (w.extractLsb' 0 4)))
    | 0b11010100 =>
      if bit w 29 || bit w 11 then none else
      let op := match bit w 30, bit w 10 with
        | false, false => SelectOp.csel | false, true => .csinc
        | true, false => .csinv | true, true => .csneg
      some (.select wide op (cond w) (rn w) (rm w) (rd w))
    | 0b11010110 => if bit w 30 then oneSource w else twoSources w
    | _ => none

/-! ## Scalar floating point -/

def sizeOf : Nat → Option Nat
  | 0 => some 32 | 1 => some 64 | 3 => some 16 | _ => none

/-- The floating-point number that 8 bits stand for. -/
def expandFloat (size value : Nat) : BitVec 64 :=
  let (exponent, fraction) := if size == 16 then (5, 10) else if size == 32 then (8, 23) else (11, 52)
  let top := value / 64 % 2
  let high := if top == 1 then 2 ^ (exponent - 1) - 4 else 2 ^ (exponent - 1)
  BitVec.ofNat 64 (value / 128 * 2 ^ (size - 1) + (high + value / 16 % 4) * 2 ^ fraction
    + value % 16 * 2 ^ (fraction - 4))

def roundingOf : Nat → Rounding
  | 0 => .tieEven | 1 => .up | 2 => .down | _ => .zero

def floatAndInteger : Option Instr := do
  let wide := bit w 31
  let (mode, op) := (field w 19 2, field w 16 3)
  if op == 7 || op == 6 then
    let load := op == 7
    let make (bits lane : Nat) : Option Instr :=
      some (if load then .fmovFromGeneral bits lane (rn w) (rd w) else .fmovToGeneral bits lane (rn w) (rd w))
    match wide, field w 22 2, mode with
    | false, 0, 0 => make 32 0
    | true, 1, 0 => make 64 0
    | true, 2, 1 => make 64 1
    | _, 3, 0 => make 16 0
    | _, _, _ => none
  else
    let size ← sizeOf (field w 22 2)
    match op with
    | 0 | 1 => some (.floatToInt size wide (roundingOf mode) (op == 0) 0 (rn w) (rd w))
    | 2 | 3 => only (mode == 0) (.intToFloat size wide (op == 2) 0 (rn w) (rd w))
    | 4 | 5 => only (mode == 0) (.floatToInt size wide .tieAway (op == 4) 0 (rn w) (rd w))
    | _ => none

def floatOneSource (size : Nat) : Option Instr :=
  let op (o : FloatUnary) := some (Instr.floatUnary size o (rn w) (rd w))
  match field w 15 6 with
  | 0 => op .mov | 1 => op .abs | 2 => op .neg | 3 => op .sqrt
  | 4 => only (size != 32) (.floatConvert size 32 (rn w) (rd w))
  | 5 => only (size != 64) (.floatConvert size 64 (rn w) (rd w))
  | 7 => only (size != 16) (.floatConvert size 16 (rn w) (rd w))
  | 8 => op (.round .tieEven) | 9 => op (.round .up) | 10 => op (.round .down) | 11 => op (.round .zero)
  | 12 => op (.round .tieAway) | 14 => op (.round .currentExact) | 15 => op (.round .current)
  | 16 => if size == 16 then none else op (.roundWithin 32 false)
  | 17 => if size == 16 then none else op (.roundWithin 32 true)
  | 18 => if size == 16 then none else op (.roundWithin 64 false)
  | 19 => if size == 16 then none else op (.roundWithin 64 true)
  | _ => none

def floatBinaryOf : Nat → Option FloatBinary
  | 0 => some .mul | 1 => some .div | 2 => some .add | 3 => some .sub | 4 => some .max | 5 => some .min
  | 6 => some .maxnm | 7 => some .minnm | 8 => some .nmul | _ => none

def scalarFloat : Option Instr := do
  if field w 24 5 == 0b11111 then
    let size ← sizeOf (field w 22 2)
    only (!bit w 31) (.floatFused size (bit w 21 != bit w 15) (bit w 21) (rn w) (rm w) (ra w) (rd w))
  else if !bit w 21 then
    let size ← sizeOf (field w 22 2)
    let (wide, places) := (bit w 31, 64 - field w 10 6)
    if !wide && 32 < places then none
    match field w 16 5 with
    | 0b00010 => some (.intToFloat size wide true places (rn w) (rd w))
    | 0b00011 => some (.intToFloat size wide false places (rn w) (rd w))
    | 0b11000 => some (.floatToInt size wide .zero true places (rn w) (rd w))
    | 0b11001 => some (.floatToInt size wide .zero false places (rn w) (rd w))
    | _ => none
  else if field w 10 6 == 0 then floatAndInteger w
  else if bit w 31 then none
  else
    let size ← sizeOf (field w 22 2)
    if field w 10 5 == 0b10000 then floatOneSource w size
    else if field w 10 4 == 0b1000 then
      if field w 14 2 != 0 then none else match field w 0 5 with
      | 0 => some (.floatCompare size false (rn w) (some (rm w)))
      | 8 => only (rm w == 0) (.floatCompare size false (rn w) none)
      | 16 => some (.floatCompare size true (rn w) (some (rm w)))
      | 24 => only (rm w == 0) (.floatCompare size true (rn w) none)
      | _ => none
    else if field w 10 3 == 0b100 then
      only (rn w == 0) (.fmovImmediate size (expandFloat size (field w 13 8)) (rd w))
    else match field w 10 2 with
      | 1 => some (.floatCompareIf size (bit w 4) (cond w) (rn w) (rm w) (flagsOf (w.extractLsb' 0 4)))
      | 2 => (floatBinaryOf (field w 12 4)).map (.floatBinary size · (rn w) (rm w) (rd w))
      | 3 => some (.floatSelect size (cond w) (rn w) (rm w) (rd w))
      | _ => none

/-! ## Vectors -/

/-- A shape for `q`, or none for a lane that is as wide as the vector. -/
def shapeFor (q : Bool) (bits : Nat) : Option Shape :=
  only (q || bits < 64) ⟨bits, (if q then 128 else 64) / bits⟩

def floatLane3 (u high : Bool) : Nat → Option Lane2
  | 24 => some (match u, high with | false, false => .fmaxnm | false, true => .fminnm | true, false => .fmaxnm | true, true => .fminnm)
  | 25 => if u then none else some (if high then .fmls else .fmla)
  | 26 => match u, high with | false, false => some .fadd | false, true => some .fsub | true, false => some .fadd | true, true => some .fabd
  | 27 => match u, high with | false, false => some .fmulx | true, false => some .fmul | _, _ => none
  | 28 => match u, high with | false, false => some .fcmeq | true, false => some .fcmge | true, true => some .fcmgt | _, _ => none
  | 29 => match u, high with | true, false => some .facge | true, true => some .facgt | _, _ => none
  | 30 => some (if high then .fmin else .fmax)
  | 31 => match u, high with | true, false => some .fdiv | _, _ => none
  | _ => none

def isFloatPairwise (u : Bool) (high : Bool) (op : Nat) : Bool :=
  u && (op == 24 || op == 30 || (op == 26 && !high))

def intLane3 (u : Bool) (size : Nat) : Nat → Option Lane2
  | 0 => only (size != 3) (.halvingAdd (!u) false)
  | 1 => some (.saturatingAdd (!u))
  | 2 => only (size != 3) (.halvingAdd (!u) true)
  | 4 => only (size != 3) (.halvingSub (!u))
  | 5 => some (.saturatingSub (!u))
  | 6 => some (if u then .cmhi else .cmgt)
  | 7 => some (if u then .cmhs else .cmge)
  | 8 => some (.shl (!u) false false)
  | 9 => some (.shl (!u) true false)
  | 10 => some (.shl (!u) false true)
  | 11 => some (.shl (!u) true true)
  | 12 => only (size != 3) (.max (!u))
  | 13 => only (size != 3) (.min (!u))
  | 14 => only (size != 3) (.abd (!u))
  | 15 => only (size != 3) (.aba (!u))
  | 16 => some (if u then .sub else .add)
  | 17 => some (if u then .cmeq else .cmtst)
  | 18 => only (size != 3) (if u then .mls else .mla)
  | 19 => if u then only (size == 0) .pmul else only (size != 3) .mul
  | 22 => only (size == 1 || size == 2) (.sqdmulh u)
  | _ => none

def threeSame (scalar : Bool) : Option Instr := do
  let (q, u, size, op) := (bit w 30, bit w 29, field w 22 2, field w 11 5)
  let (n, m, d) := (rn w, rm w, rd w)
  if 24 ≤ op then
    let bits := if size % 2 == 1 then 64 else 32
    let high := 2 ≤ size
    let f ← floatLane3 u high op
    if scalar then
      only (!isFloatPairwise u high op && (f == .fmulx || f == .fabd || f == .fcmeq || f == .fcmge
        || f == .fcmgt || f == .facge || f == .facgt)) (.lanes2 f ⟨bits, 1⟩ n m d)
    else
      let shape ← shapeFor q bits
      some (if isFloatPairwise u high op then .pairwise f shape n m d else .lanes2 f shape n m d)
  else if op == 3 then
    if scalar then none else
    let o := match u, size with
      | false, 0 => Bitwise.and | false, 1 => .bic | false, 2 => .orr | false, _ => .orn
      | true, 0 => .eor | true, 1 => .bsl | true, 2 => .bit | true, _ => .bif
    some (.bitwise o (if q then 128 else 64) n m d)
  else if scalar then
    let o ← intLane3 u size op
    let anySize := match o with | .saturatingAdd _ | .saturatingSub _ | .shl _ true _ => true | .sqdmulh _ => true | _ => false
    let onlyWide := match o with | .add | .sub | .cmgt | .cmge | .cmhi | .cmhs | .cmeq | .cmtst | .shl _ false _ => true | _ => false
    only (anySize || (onlyWide && size == 3)) (.lanes2 o ⟨8 * 2 ^ size, 1⟩ n m d)
  else
    let shape ← shapeFor q (8 * 2 ^ size)
    match op with
    | 20 => only (size != 3) (.pairwise (.max (!u)) shape n m d)
    | 21 => only (size != 3) (.pairwise (.min (!u)) shape n m d)
    | 23 => only (!u) (.pairwise .add shape n m d)
    | _ => some (.lanes2 (← intLane3 u size op) shape n m d)

def threeDifferent (scalar : Bool) : Option Instr := do
  let (q, u, size, op) := (bit w 30, bit w 29, field w 22 2, field w 12 4)
  let (n, m, d) := (rn w, rm w, rd w)
  let bits := 8 * 2 ^ size
  let high := q && !scalar
  let long (o : Long) : Option Instr := some (.long o bits (64 / bits) high n m d)
  let doubling := size == 1 || size == 2
  if scalar then
    if u || !doubling then none else match op with
    | 9 => some (.long .sqdmlal bits 1 false n m d)
    | 11 => some (.long .sqdmlsl bits 1 false n m d)
    | 13 => some (.long .sqdmull bits 1 false n m d)
    | _ => none
  else if op == 14 then only (!u && (size == 0 || size == 3)) (.long .pmull bits (64 / bits) high n m d)
  else if size == 3 then none else match op with
    | 0 => long (.add (!u)) | 1 => some (.addWide false (!u) bits high n m d)
    | 2 => long (.sub (!u)) | 3 => some (.addWide true (!u) bits high n m d)
    | 4 => some (.narrowHigh false u bits high n m d)
    | 5 => long (.abd (!u) true)
    | 6 => some (.narrowHigh true u bits high n m d)
    | 7 => long (.abd (!u) false)
    | 8 => long (.mla (!u))
    | 9 => if u || !doubling then none else long .sqdmlal
    | 10 => long (.mls (!u))
    | 11 => if u || !doubling then none else long .sqdmlsl
    | 12 => long (.mul (!u))
    | 13 => if u || !doubling then none else long .sqdmull
    | _ => none

def floatLane1 (u high : Bool) : Nat → Option Lane1
  | 12 => some (if u then .fcmge0 else .fcmgt0)
  | 13 => some (if u then .fcmle0 else .fcmeq0)
  | 14 => if u then none else some .fcmlt0
  | 15 => some (if u then .fneg else .fabs)
  | 24 => match u, high with | false, false => some (.frint .tieEven) | false, true => some (.frint .up) | true, false => some (.frint .tieAway) | _, _ => none
  | 25 => match u, high with | false, false => some (.frint .down) | false, true => some (.frint .zero) | true, false => some (.frint .currentExact) | true, true => some (.frint .current)
  | 26 => some (.toInt (if high then .up else .tieEven) (!u) 0)
  | 27 => some (.toInt (if high then .zero else .down) (!u) 0)
  | 28 => if high then none else some (.toInt .tieAway (!u) 0)
  | 29 => if high then none else some (.ofInt (!u) 0)
  | 30 => if high then none else some (.frintWithin 32 u)
  | 31 => if high then (if u then some .fsqrt else none) else some (.frintWithin 64 u)
  | _ => none

/-- The opcodes 12 to 15 are only for the high half, so `size` 2 and 3. -/
def twoMisc (scalar : Bool) : Option Instr := do
  let (q, u, size, op) := (bit w 30, bit w 29, field w 22 2, field w 12 5)
  let (n, d) := (rn w, rd w)
  let bits := 8 * 2 ^ size
  let high := 2 ≤ size
  let isFloat := 24 ≤ op || (12 ≤ op && op ≤ 15 && high) || op == 22 || op == 23
  if op == 22 then
    if scalar then none
    else only (!u && size < 2) (.narrow .fcvtn (16 * 2 ^ size) q false n d)
  else if op == 23 then
    if scalar then none else only (!u && size < 2) (.fcvtl (16 * 2 ^ size) q n d)
  else if isFloat then
    let bits := if size % 2 == 1 then 64 else 32
    let o ← floatLane1 u high op
    if scalar then
      let allowed := match o with
        | .fcmgt0 | .fcmge0 | .fcmeq0 | .fcmle0 | .fcmlt0 | .toInt .. | .ofInt .. => true | _ => false
      only allowed (.lanes1 o ⟨bits, 1⟩ n d)
    else some (.lanes1 o (← shapeFor q bits) n d)
  else
    let same (o : Lane1) (allowed : Bool) (inScalar : Bool) : Option Instr :=
      if scalar then only inScalar (.lanes1 o ⟨bits, 1⟩ n d)
      else if allowed then (shapeFor q bits).map (.lanes1 o · n d) else none
    let d64 := size == 3
    match op, u with
    | 0, false => same (.rev 64) (size < 3) false
    | 0, true => same (.rev 32) (size < 2) false
    | 1, false => same (.rev 16) (size == 0) false
    | 2, _ => same (.addPairsLong (!u) false) (size != 3) false
    | 3, false => same .suqadd true true
    | 3, true => same .usqadd true true
    | 4, false => same .cls (size != 3) false
    | 4, true => same .clz (size != 3) false
    | 5, false => same .cnt (size == 0) false
    | 5, true => if scalar then none else match size with
      | 0 => (shapeFor q 8).map (.lanes1 .not · n d)
      | 1 => (shapeFor q 8).map (.lanes1 .rbit · n d)
      | _ => none
    | 6, _ => same (.addPairsLong (!u) true) (size != 3) false
    | 7, false => same .sqabs true true
    | 7, true => same .sqneg true true
    | 8, false => same .cmgt0 true d64
    | 8, true => same .cmge0 true d64
    | 9, false => same .cmeq0 true d64
    | 9, true => same .cmle0 true d64
    | 10, false => same .cmlt0 true d64
    | 11, false => same .abs true d64
    | 11, true => same .neg true d64
    | 18, false => if scalar then none else only (size != 3) (.narrow .xtn bits q false n d)
    | 18, true => only (size != 3) (.narrow .sqxtun bits (q && !scalar) scalar n d)
    | 19, true => if scalar then none else only (size != 3) (.shiftLong false bits q bits n d)
    | 20, false => only (size != 3) (.narrow .sqxtn bits (q && !scalar) scalar n d)
    | 20, true => only (size != 3) (.narrow .uqxtn bits (q && !scalar) scalar n d)
    | _, _ => none

def acrossLanes : Option Instr := do
  let (q, u, size, op) := (bit w 30, bit w 29, field w 22 2, field w 12 5)
  let (n, d) := (rn w, rd w)
  if op == 12 || op == 15 then
    only (u && q && size % 2 == 0) (.across (match op, decide (2 ≤ size) with
      | 12, false => .fmaxnm | 12, true => .fminnm | _, false => .fmax | _, true => .fmin) ⟨32, 4⟩ n d)
  else if size == 3 || (size == 2 && !q) then none
  else
    let shape ← shapeFor q (8 * 2 ^ size)
    match op, u with
    | 3, _ => some (.across (.addLong (!u)) shape n d)
    | 10, _ => some (.across (.max (!u)) shape n d)
    | 26, _ => some (.across (.min (!u)) shape n d)
    | 27, false => some (.across .add shape n d)
    | _, _ => none

def scalarPairwise : Option Instr :=
  let (u, size, op) := (bit w 29, field w 22 2, field w 12 5)
  let (n, d) := (rn w, rd w)
  let bits := if size % 2 == 1 then 64 else 32
  let high := 2 ≤ size
  match u, op with
  | false, 27 => only (size == 3) (.pairwiseScalar .add 64 n d)
  | true, 12 => some (.pairwiseScalar (if high then .fminnm else .fmaxnm) bits n d)
  | true, 13 => only (!high) (.pairwiseScalar .fadd bits n d)
  | true, 15 => some (.pairwiseScalar (if high then .fmin else .fmax) bits n d)
  | _, _ => none

def copies : Option Instr := do
  let (q, op, imm5, imm4) := (bit w 30, bit w 29, field w 16 5, field w 11 4)
  let (n, d) := (rn w, rd w)
  if imm5 % 16 == 0 then none
  let scale := if imm5 % 2 == 1 then 0 else if imm5 % 4 == 2 then 1 else if imm5 % 8 == 4 then 2 else 3
  let (size, index) := (8 * 2 ^ scale, imm5 / 2 ^ (scale + 1))
  if op then only q (.insElement size index (imm4 / 2 ^ scale) n d)
  else match imm4 with
    | 0 => some (.dupElement (← shapeFor q size) index n d)
    | 1 => some (.dupGeneral (← shapeFor q size) n d)
    | 3 => only q (.insGeneral size index n d)
    | 5 => only (scale < 2 || (q && scale == 2)) (.moveLane q true size index n d)
    | 7 => only (q == (scale == 3)) (.moveLane q false size index n d)
    | _ => none

def permutes : Option Instr := do
  let shape ← shapeFor (bit w 30) (8 * 2 ^ field w 22 2)
  let op (o : Permute) := some (Instr.permute o shape (rn w) (rm w) (rd w))
  match field w 12 3 with
  | 1 => op .uzp1 | 2 => op .trn1 | 3 => op .zip1 | 5 => op .uzp2 | 6 => op .trn2 | 7 => op .zip2
  | _ => none

def modifiedImmediate : Option Instr :=
  let (q, op, cmode) := (bit w 30, bit w 29, field w 12 4)
  let imm8 := field w 16 3 * 32 + field w 5 5
  let d := rd w
  let bits := if q then 128 else 64
  let twice (n : Nat) : BitVec 64 := BitVec.ofNat 64 (n + n * 2 ^ 32)
  let halves (n : Nat) : BitVec 64 := twice (n + n * 2 ^ 16)
  if bit w 11 then none else
  let shifted (value : BitVec 64) : Option Instr :=
    if cmode % 2 == 1 && cmode < 12 then some (.orImmediate bits op value d)
    else some (.moveImmediate bits (if op then ~~~value else value) d)
  if cmode < 8 then shifted (twice (imm8 * 2 ^ (8 * (cmode / 2))))
  else if cmode < 12 then shifted (halves (imm8 * 2 ^ (8 * (cmode / 2 % 2))))
  else match cmode, op with
    | 12, _ => shifted (twice (imm8 * 2 ^ 8 + 0xFF))
    | 13, _ =>
      let value := twice (imm8 * 2 ^ 16 + 0xFFFF)
      some (.moveImmediate bits (if op then ~~~value else value) d)
    | 14, false => some (.moveImmediate bits (BitVec.ofNat 64 (imm8 * 0x0101010101010101)) d)
    | 14, true => some (.moveImmediate bits (BitVec.ofNat 64
        ((List.range 8).foldl (fun sum i => sum + if imm8 / 2 ^ i % 2 == 1 then 255 * 2 ^ (8 * i) else 0) 0)) d)
    | _, false => some (.moveImmediate bits (twice (expandFloat 32 imm8).toNat) d)
    | _, true => only q (.moveImmediate bits (expandFloat 64 imm8) d)

def shiftImmediate (scalar : Bool) : Option Instr := do
  let (q, u, immh, op) := (bit w 30, bit w 29, field w 19 4, field w 11 5)
  let (n, d) := (rn w, rd w)
  if immh == 0 then none
  let size := 8 * 2 ^ Nat.log2 immh
  let value := field w 16 7
  let (right, left) := (2 * size - value, value - size)
  let shape ← if scalar then some ⟨size, 1⟩ else if op < 16 || 28 ≤ op then shapeFor q size else some ⟨size, 1⟩
  let d64 := !scalar || size == 64
  let half := size ≤ 32
  let high := q && !scalar
  match op, u with
  | 0, _ => only d64 (.shiftRight .plain (!u) false shape right n d)
  | 2, _ => only d64 (.shiftRight .accumulate (!u) false shape right n d)
  | 4, _ => only d64 (.shiftRight .plain (!u) true shape right n d)
  | 6, _ => only d64 (.shiftRight .accumulate (!u) true shape right n d)
  | 8, true => only d64 (.shiftRight .insert false false shape right n d)
  | 10, false => only d64 (.shiftLeft .plain shape left n d)
  | 10, true => only d64 (.shiftLeft .insert shape left n d)
  | 12, true => some (.shiftLeft .toUnsigned shape left n d)
  | 14, _ => some (.shiftLeft (.saturating (!u)) shape left n d)
  | 16, false => only (half && !scalar) (.shiftNarrow ⟨false, none⟩ size high false right n d)
  | 17, false => only (half && !scalar) (.shiftNarrow ⟨true, none⟩ size high false right n d)
  | 16, true => only half (.shiftNarrow ⟨false, some (true, false)⟩ size high scalar right n d)
  | 17, true => only half (.shiftNarrow ⟨true, some (true, false)⟩ size high scalar right n d)
  | 18, _ => only half (.shiftNarrow ⟨false, some (!u, !u)⟩ size high scalar right n d)
  | 19, _ => only half (.shiftNarrow ⟨true, some (!u, !u)⟩ size high scalar right n d)
  | 20, _ => only (half && !scalar) (.shiftLong (!u) size high left n d)
  | 28, _ => only (size == 32 || size == 64) (.lanes1 (.ofInt (!u) right) shape n d)
  | 31, _ => only (size == 32 || size == 64) (.lanes1 (.toInt .zero (!u) right) shape n d)
  | _, _ => none

def byElement (scalar : Bool) : Option Instr := do
  let (q, u, size, op) := (bit w 30, bit w 29, field w 22 2, field w 12 4)
  let (l, m1, h) := (field w 21 1, field w 20 1, field w 11 1)
  let (n, d) := (rn w, rd w)
  let low : Reg := (w.extractLsb' 16 4).setWidth 5
  let high := q && !scalar
  let shape (bits : Nat) : Option Shape := if scalar then some ⟨bits, 1⟩ else shapeFor q bits
  let isFloat := (!u && (op == 1 || op == 5 || op == 9)) || (u && op == 9)
  if isFloat then
    let o := match u, op with | false, 1 => Lane2.fmla | false, 5 => .fmls | false, _ => .fmul | true, _ => .fmulx
    if size == 2 then
      (shape 32).map (.lanesByElement o · n (rm w) (h * 2 + l) d)
    else if size == 3 then
      if l == 1 then none
      else (shape 64).map (.lanesByElement o · n (rm w) h d)
    else none
  else if size == 0 || size == 3 then none
  else
    let bits := 8 * 2 ^ size
    let (m, index) := if size == 1 then (low, h * 4 + l * 2 + m1) else (rm w, h * 2 + l)
    let same (o : Lane2) : Option Instr := (shape bits).map (.lanesByElement o · n m index d)
    let long (o : Long) : Option Instr := some (.longByElement o bits (if scalar then 1 else 64 / bits) high n m index d)
    let vector (i : Option Instr) : Option Instr := if scalar then none else i
    match u, op with
    | true, 0 => vector (same .mla) | true, 4 => vector (same .mls) | false, 8 => vector (same .mul)
    | _, 2 => vector (long (.mla (!u))) | _, 6 => vector (long (.mls (!u)))
    | _, 10 => vector (long (.mul (!u)))
    | false, 3 => long .sqdmlal | false, 7 => long .sqdmlsl | false, 11 => long .sqdmull
    | false, 12 => same (.sqdmulh false) | false, 13 => same (.sqdmulh true)
    | _, _ => none

def vectors : Option Instr :=
  let (n, m, d) := (rn w, rm w, rd w)
  if field w 24 8 == 0x4E && field w 17 7 == 0b0010100 && field w 10 2 == 2 then match field w 12 5 with
    | 4 => some (.aes .encrypt n d) | 5 => some (.aes .decrypt n d)
    | 6 => some (.aes .mix n d) | 7 => some (.aes .unmix n d) | _ => none
  else if bit w 31 then none
  else
  let scalar := bit w 28
  if scalar && !bit w 30 then none
  else if field w 24 4 == 0b1110 then
    if bit w 21 then
      if bit w 10 then threeSame w scalar
      else if !bit w 11 then threeDifferent w scalar
      else match field w 17 4 with
        | 0 => twoMisc w scalar
        | 8 => if scalar then scalarPairwise w else acrossLanes w
        | _ => none
    else if bit w 15 then
      only (!scalar && bit w 10 && field w 11 4 == 2 && field w 22 2 == 2)
        (.dot (!bit w 29) ⟨32, if bit w 30 then 4 else 2⟩ n m d)
    else if field w 22 2 == 0 && bit w 10 then
      if scalar then
        if bit w 29 || field w 11 4 != 0 then none else do
          let imm5 := field w 16 5
          if imm5 % 16 == 0 then none
          let scale := if imm5 % 2 == 1 then 0 else if imm5 % 4 == 2 then 1 else if imm5 % 8 == 4 then 2 else 3
          some (.dupElement ⟨8 * 2 ^ scale, 1⟩ (imm5 / 2 ^ (scale + 1)) n d)
      else copies w
    else if scalar || bit w 10 then none
    else if bit w 29 then
      only (field w 22 2 == 0 && !bit w 11 && (bit w 30 || !bit w 14))
        (.extractV (if bit w 30 then 16 else 8) (field w 11 4) n m d)
    else if bit w 11 then permutes w
    else only (field w 22 2 == 0)
      (.table (if bit w 30 then 16 else 8) (field w 13 2 + 1) (bit w 12) n m d)
  else if !bit w 10 then byElement w scalar
  else if bit w 23 then none
  else if field w 19 4 == 0 then if scalar then none else modifiedImmediate w
  else shiftImmediate w scalar

def floatAndVectors : Option Instr :=
  if field w 24 5 == 0b11110 && !bit w 29 && !bit w 30 || field w 24 5 == 0b11111 && field w 29 2 == 0 then scalarFloat w
  else vectors w

end Decode

open Decode in
/-- The instruction that a word is. -/
def decode (w : BitVec 32) : Option Instr :=
  match field w 25 4 with
  | 0b1000 | 0b1001 => immediates w
  | 0b1010 | 0b1011 => branches w
  | 0b0100 | 0b0110 | 0b1100 | 0b1110 => loadsAndStores w
  | 0b0101 | 0b1101 => registers w
  | 0b0111 | 0b1111 => floatAndVectors w
  | _ => none

end Arm64
