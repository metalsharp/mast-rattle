-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Decode
import Arm64.Vector

/-! What one instruction does to one thread's state. `Arm64.Concurrency` says how threads see each other's
memory. -/

namespace Arm64

namespace State

/-- Sets the flags of a sum, with x86's two in the mode that has them. -/
def setSum (s : State) (sum : Sum) : State :=
  let s := { s with flags := sum.flags }
  if s.compat.flags then { s with pf := sum.pf, af := sum.af } else s

/-- The same for flags that aren't of a sum. -/
def setFlags (s : State) (flags : Flags) (pf : Bool := false) (af : Bool := false) : State :=
  { s with flags := flags, pf := s.compat.flags && pf, af := s.compat.flags && af }

def toGeneral (s : State) (wide : Bool) (d : Reg) (x : BitVec 64) : State := (s.set d (narrowed wide x)).next

/-- A vector register as a whole, with what computing it raised. -/
def toVector (s : State) (d : Reg) (r : Vec × Fpsr) : State := ((s.setV d r.1).raise r.2).next

/-- A scalar result. Above it are zeros or, with `nep`, what `rest` has there. -/
def toScalar {e : Nat} (s : State) (d : Reg) (rest : Vec) (r : LaneResult e) : State :=
  let low := r.value.setWidth 128
  let value := if s.fpcr.nep then low ||| (rest >>> e <<< e) else low
  s.toVector d (value, r.raised)

/-- The address, and the state after the base has changed. -/
def address (s : State) : Addressing → BitVec 64 × State
  | .offset n value => (s.getSp n + value, s)
  | .pre n value => (s.getSp n + value, s.setSp n (s.getSp n + value))
  | .post n value => (s.getSp n, s.setSp n (s.getSp n + value))
  | .register n m extend amount => (s.getSp n + extend.apply (s.get m) <<< amount, s)
  | .literal value => (s.pc + value, s)

end State

def orFault (s : Option State) : Outcome :=
  match s with | some s => .next s.next | none => .fault

def Loaded.extend {n : Nat} (loaded : Loaded) (x : BitVec n) : BitVec 64 :=
  match loaded with
  | .zero => x.setWidth 64
  | .signed32 => (x.signExtend 32).setWidth 64
  | .signed64 => x.signExtend 64

/-- FPCR's fields, by their bits in the register. -/
def Fpcr.ofBits (x : BitVec 64) : Fpcr :=
  { mode := match (x.extractLsb' 22 2).toNat with | 0 => .nearest | 1 => .up | 2 => .down | _ => .zero
    fz := x.getLsbD 24, dn := x.getLsbD 25, fiz := x.getLsbD 0, ah := x.getLsbD 1, nep := x.getLsbD 2 }

def bitsOf (bits : List (Bool × Nat)) : BitVec 64 :=
  bits.foldl (fun all (b, i) => if b then all ||| 1#64 <<< i else all) 0

def Fpcr.toBits (c : Fpcr) : BitVec 64 :=
  let mode : BitVec 64 := match c.mode with | .up => 1 | .down => 2 | .zero => 3 | _ => 0
  mode <<< 22 ||| bitsOf [(c.fz, 24), (c.dn, 25), (c.fiz, 0), (c.ah, 1), (c.nep, 2)]

def Fpsr.ofBits (x : BitVec 64) : Fpsr :=
  ⟨x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3, x.getLsbD 4, x.getLsbD 7, x.getLsbD 27⟩

def Fpsr.toBits (f : Fpsr) : BitVec 64 :=
  bitsOf [(f.ioc, 0), (f.dzc, 1), (f.ofc, 2), (f.ufc, 3), (f.ixc, 4), (f.idc, 7), (f.qc, 27)]

def State.nzcvBits (s : State) : BitVec 64 :=
  bitsOf [(s.flags.n, 31), (s.flags.z, 30), (s.flags.c, 29), (s.flags.v, 28), (s.af, 27), (s.pf, 26)]

def State.withNzcvBits (s : State) (x : BitVec 64) : State :=
  { s with flags := ⟨x.getLsbD 31, x.getLsbD 30, x.getLsbD 29, x.getLsbD 28⟩
           af := s.compat.flags && x.getLsbD 27, pf := s.compat.flags && x.getLsbD 26 }

/-- A branch that is taken, or the next instruction. -/
def branchTo (s : State) (taken : Bool) (offset : BitVec 64) : Outcome :=
  .next { s with pc := if taken then s.pc + offset else s.pc + 4 }

def floatResult (s : State) (size : Nat) (op : Lane2) (n m d : Reg) : Outcome :=
  let x := s.getV n
  .next (s.toScalar d x (op.apply size s.fpcr 0 (lane size x 0) (lane size (s.getV m) 0)))

/-- Where the parts of a structure go: each has a register, a lane and its place in memory. -/
structure Part where
  (register : Reg) (index place : Nat)

def structureParts (shape : Shape) (registers repeats : Nat) (t : Reg) : List Part :=
  (List.range repeats).flatMap fun r => (List.range shape.lanes).flatMap fun i =>
    (List.range registers).map fun j =>
      ⟨t + BitVec.ofNat 5 (r + j), i, (r * shape.lanes + i) * registers + j⟩

def putLane (e : Nat) (x : Vec) (index : Nat) (value : BitVec e) : Vec :=
  (x &&& ~~~((BitVec.allOnes e).setWidth 128 <<< (e * index))) ||| value.setWidth 128 <<< (e * index)

def afterStructure (s : State) (n : Reg) (post : Option Reg) (bytes : Nat) : State :=
  match post with
  | none => s
  | some m => s.setSp n (s.getSp n + if m == 31 then BitVec.ofNat 64 bytes else s.get m)

/-- A read, a computation and a write of memory that no other thread comes between. -/
def readModifyWrite (s : State) (bytes : Nat) (n t : Reg)
    (f : BitVec (8 * bytes) → BitVec (8 * bytes)) : Outcome :=
  let a := s.getSp n
  match s.read a bytes with
  | none => .fault
  | some old => orFault ((s.write a bytes (f old)).map (State.set · t (old.setWidth 64)))

/-- An instruction at `s.pc`. -/
def Instr.run (i : Instr) (s : State) : Outcome :=
  let c := s.fpcr
  match i with
  | .addSub wide sub setsFlags n m d =>
    let x := match m with
      | .shifted .. => s.get n
      | _ => s.getSp n
    let sum := addWithCarry wide sub x (m.value wide s) sub
    if setsFlags then .next ((s.setSum sum).toGeneral wide d sum.value)
    else match m with
      | .shifted .. => .next (s.toGeneral wide d sum.value)
      | _ => .next (s.setSp d (narrowed wide sum.value)).next
  | .addSubCarry wide sub setsFlags n m d =>
    let sum := addWithCarry wide sub (s.get n) (s.get m) s.flags.c
    .next ((if setsFlags then s.setSum sum else s).toGeneral wide d sum.value)
  | .logic wide op inverted n m d =>
    let y := m.value wide s
    let result := narrowed wide (op.apply (s.get n) (if inverted then ~~~y else y))
    match op, m with
    | .ands, _ => .next ((s.setFlags (flagsOfLogic wide result) (pf := evenParity result)).toGeneral wide d result)
    | _, .immediate _ => .next (s.setSp d result).next
    | _, _ => .next (s.toGeneral wide d result)
  | .movz wide value d => .next (s.toGeneral wide d value)
  | .movk wide value shift d =>
    .next (s.toGeneral wide d ((s.get d &&& ~~~(0xFFFF#64 <<< shift)) ||| value.setWidth 64 <<< shift))
  | .bitfield wide signed inserts r a n d =>
    .next (s.toGeneral wide d (bitfieldOf wide signed inserts r a (s.get n) (s.get d)))
  | .extract wide lsb n m d =>
    let (x, y) := (s.get n, s.get m)
    let both {w : Nat} (x y : BitVec w) : BitVec 64 := ((x ++ y) >>> lsb).setWidth w |>.setWidth 64
    .next (s.toGeneral wide d (if wide then both x y else both (x.setWidth 32) (y.setWidth 32)))
  | .adr page offset d =>
    .next (s.toGeneral true d ((if page then s.pc >>> 12 <<< 12 else s.pc) + offset))
  | .select wide op cond n m d =>
    .next (s.toGeneral wide d (if s.flags.holds cond then s.get n else op.apply (s.get m)))
  | .compareIf wide sub cond n m otherwise =>
    if s.flags.holds cond then
      let y := match m with | .inl m => s.get m | .inr value => value
      .next (s.setSum (addWithCarry wide sub (s.get n) y sub)).next
    else .next { s with flags := otherwise }.next
  | .unary wide op n d => .next (s.toGeneral wide d (op.apply wide (s.get n)))
  | .binary wide op n m d => .next (s.toGeneral wide d (op.apply wide (s.get n) (s.get m)))
  | .multiply wide op n m a d =>
    .next (s.toGeneral wide d (op.apply wide (s.get n) (s.get m) (s.get a)))
  | .rmif n rotate mask =>
    let x := (s.get n).rotateRight rotate
    let pick (i : Nat) (old : Bool) : Bool := if mask.getLsbD i then x.getLsbD i else old
    let f := s.flags
    .next { s with flags := ⟨pick 3 f.n, pick 2 f.z, pick 1 f.c, pick 0 f.v⟩ }.next
  | .setf bits n =>
    let x := s.get n
    .next (s.setFlags ⟨x.getLsbD (bits - 1), x.extractLsb' 0 bits == 0, s.flags.c,
      x.getLsbD bits != x.getLsbD (bits - 1)⟩ (pf := evenParity x) (af := s.af)).next
  | .cfinv => .next { s with flags := { s.flags with c := !s.flags.c } }.next
  | .axflag =>
    let f := s.flags
    .next (s.setFlags ⟨false, f.z || f.v, f.c && !f.v, false⟩ (pf := f.v)).next
  | .xaflag =>
    let f := s.flags
    .next (s.setFlags ⟨!f.c && !f.z, f.z && f.c, f.c || f.z, !f.c && f.z⟩).next
  | .branch link offset => branchTo (if link then s.set 30 (s.pc + 4) else s) true offset
  | .branchIf cond offset => branchTo s (s.flags.holds cond) offset
  | .branchZero wide nonzero t offset => branchTo s ((narrowed wide (s.get t) == 0) != nonzero) offset
  | .branchBit nonzero bit t offset => branchTo s ((s.get t).getLsbD bit == nonzero) offset
  | .branchRegister link n =>
    .next { (if link then s.set 30 (s.pc + 4) else s) with pc := s.get n }
  | .load bytes loaded _ from_ t =>
    let (a, s') := s.address from_
    match s.read a bytes with
    | some value => .next (s'.set t (loaded.extend value)).next
    | none => .fault
  | .store bytes _ to t =>
    let (a, s') := s.address to
    orFault (s'.write a bytes ((s.get t).setWidth _))
  | .loadPair bytes signed from_ t t2 =>
    let (a, s') := s.address from_
    let loaded := if signed then Loaded.signed64 else .zero
    match s.read a bytes, s.read (a + BitVec.ofNat 64 bytes) bytes with
    | some x, some y => .next ((s'.set t (loaded.extend x)).set t2 (loaded.extend y)).next
    | _, _ => .fault
  | .storePair bytes to t t2 =>
    let (a, s') := s.address to
    orFault (s'.write a (2 * bytes)
      (((s.get t).setWidth (8 * bytes)).setWidth _ ||| ((s.get t2).setWidth (8 * bytes)).setWidth _ <<< (8 * bytes)))
  | .loadV bytes from_ t =>
    let (a, s') := s.address from_
    match s.read a bytes with
    | some value => .next (s'.setV t (value.setWidth 128)).next
    | none => .fault
  | .storeV bytes to t =>
    let (a, s') := s.address to
    orFault (s'.write a bytes ((s.getV t).setWidth _))
  | .loadPairV bytes from_ t t2 =>
    let (a, s') := s.address from_
    match s.read a bytes, s.read (a + BitVec.ofNat 64 bytes) bytes with
    | some x, some y => .next ((s'.setV t (x.setWidth 128)).setV t2 (y.setWidth 128)).next
    | _, _ => .fault
  | .storePairV bytes to t t2 =>
    let (a, s') := s.address to
    orFault (s'.write a (2 * bytes)
      (((s.getV t).setWidth (8 * bytes)).setWidth _ ||| ((s.getV t2).setWidth (8 * bytes)).setWidth _ <<< (8 * bytes)))
  | .loadExclusive bytes _ n t =>
    let a := s.getSp n
    match s.read a bytes with
    | some value => .next ({ s with monitor := some (a, bytes) }.set t (value.setWidth 64)).next
    | none => .fault
  | .storeExclusive bytes _ n t status =>
    -- A store that has a mark may still fail, but Apple's processors don't make it without a cause.
    let a := s.getSp n
    if s.monitor == some (a, bytes) then
      orFault (({ s with monitor := none }.write a bytes ((s.get t).setWidth _)).map (State.set · status 0))
    else .next ({ s with monitor := none }.set status 1).next
  | .loadExclusivePair bytes _ n t t2 =>
    let a := s.getSp n
    match s.read a bytes, s.read (a + BitVec.ofNat 64 bytes) bytes with
    | some x, some y =>
      .next (({ s with monitor := some (a, 2 * bytes) }.set t (x.setWidth 64)).set t2 (y.setWidth 64)).next
    | _, _ => .fault
  | .storeExclusivePair bytes _ n t t2 status =>
    let a := s.getSp n
    if s.monitor == some (a, 2 * bytes) then
      orFault (({ s with monitor := none }.write a (2 * bytes)
        (((s.get t).setWidth (8 * bytes)).setWidth _ ||| ((s.get t2).setWidth (8 * bytes)).setWidth _ <<< (8 * bytes))).map
          (State.set · status 0))
    else .next ({ s with monitor := none }.set status 1).next
  | .clearExclusive => .next { s with monitor := none }.next
  | .atomic bytes op _ _ n r t =>
    readModifyWrite s bytes n t fun old => op.apply old ((s.get r).setWidth _)
  | .compareSwap bytes _ _ n r t =>
    readModifyWrite s bytes n r fun old =>
      if old == (s.get r).setWidth _ then (s.get t).setWidth _ else old
  | .compareSwapPair bytes _ _ n r t =>
    let a := s.getSp n
    let a2 := a + BitVec.ofNat 64 bytes
    match s.read a bytes, s.read a2 bytes with
    | some x, some y =>
      let same := x == (s.get r).setWidth _ && y == (s.get (r + 1)).setWidth _
      let after := if same then
          (s.write a bytes ((s.get t).setWidth _)).bind (·.write a2 bytes ((s.get (t + 1)).setWidth _))
        else some s
      orFault (after.map fun s => (s.set r (x.setWidth 64)).set (r + 1) (y.setWidth 64))
    | _, _ => .fault
  | .barrier _ | .hint => .next s.next
  | .readSystem r t =>
    .next (s.toGeneral true t (match r with
      | .nzcv => s.nzcvBits | .fpcr => s.fpcr.toBits | .fpsr => s.fpsr.toBits))
  | .writeSystem r t =>
    let x := s.get t
    .next (match r with
      | .nzcv => s.withNzcvBits x
      | .fpcr => { s with fpcr := .ofBits x }
      | .fpsr => { s with fpsr := .ofBits x }).next
  | .supervisorCall number => .supervisorCall number s.next
  | .breakpoint number => .breakpoint number
  | .fmovImmediate _ value d => .next (s.toVector d (value.setWidth 128, {}))
  | .floatUnary size op n d =>
    let old := s.getV d
    let x := lane size (s.getV n) 0
    let by1 (op : Lane1) : Outcome := .next (s.toScalar d old (op.apply size c 0 x))
    match op with
    | .mov => .next (s.toVector d (x.setWidth 128, {}))
    | .abs => by1 .fabs | .neg => by1 .fneg | .sqrt => by1 .fsqrt
    | .round mode => by1 (.frint mode)
    | .roundWithin bits current => by1 (.frintWithin bits current)
  | .floatConvert source target n d =>
    let (from_, to) := (formatOf source, formatOf target)
    .next (s.toScalar d (s.getV d)
      ((Ieee.convert c from_ to ((lane source (s.getV n) 0).setWidth _)).at target))
  | .floatBinary size op n m d =>
    match op with
    | .mul => floatResult s size .fmul n m d | .div => floatResult s size .fdiv n m d
    | .add => floatResult s size .fadd n m d | .sub => floatResult s size .fsub n m d
    | .max => floatResult s size .fmax n m d | .min => floatResult s size .fmin n m d
    | .maxnm => floatResult s size .fmaxnm n m d | .minnm => floatResult s size .fminnm n m d
    | .nmul =>
      let x := s.getV n
      let r := Lane2.fmul.apply size c 0 (lane size x 0) (lane size (s.getV m) 0)
      .next (s.toScalar d x ⟨floatNegateUnlessNan size c r.value, r.raised⟩)
  | .floatFused size negateProduct negateAddend n m a d =>
    let t := formatOf size
    let low (r : Reg) := lane size (s.getV r) 0
    let x := if negateProduct then floatNegateUnlessNan size c (low n) else low n
    let z := if negateAddend then floatNegateUnlessNan size c (low a) else low a
    .next (s.toScalar d (s.getV a)
      ((Ieee.fused t c (x.setWidth _) ((low m).setWidth _) (z.setWidth _)).at size))
  | .floatCompare size signals n m =>
    let t := formatOf size
    let y := match m with | some m => lane size (s.getV m) 0 | none => 0
    let (o, raised) := Ieee.order t c signals ((lane size (s.getV n) 0).setWidth _) (y.setWidth _)
    .next ((s.setFlags (flagsOfOrder o)).raise raised).next
  | .floatCompareIf size signals cond n m otherwise =>
    if s.flags.holds cond then
      let t := formatOf size
      let (o, raised) := Ieee.order t c signals ((lane size (s.getV n) 0).setWidth _)
        ((lane size (s.getV m) 0).setWidth _)
      .next ((s.setFlags (flagsOfOrder o)).raise raised).next
    else .next (s.setFlags otherwise).next
  | .floatSelect size cond n m d =>
    .next (s.toVector d ((lane size (s.getV (if s.flags.holds cond then n else m)) 0).setWidth 128, {}))
  | .floatToInt size wide mode signed places n d =>
    let t := formatOf size
    let x := (lane size (s.getV n) 0).setWidth t.width
    let r := Ieee.toInt t c (mode.mode c) signed places (widthOf wide) x
    .next ((s.raise r.raised).toGeneral wide d (r.value.setWidth 64))
  | .intToFloat size wide signed places n d =>
    let x := s.get n
    let number := if wide then numberOf signed x else numberOf signed (x.setWidth 32)
    .next (s.toScalar d (s.getV d) ((Ieee.ofInt (formatOf size) c places number).at size))
  | .fmovToGeneral bits i n d => .next (s.toGeneral true d ((lane bits (s.getV n) i).setWidth 64))
  | .fmovFromGeneral bits i n d =>
    let value := (s.get n).setWidth bits
    .next (s.toVector d (if i == 0 then value.setWidth 128 else putLane bits (s.getV d) i value, {}))
  | .bitwise op bits n m d =>
    .next (s.toVector d (((op.apply (s.getV d) (s.getV n) (s.getV m)).setWidth bits).setWidth 128, {}))
  | .lanes2 op shape n m d =>
    let (x, y, old) := (s.getV n, s.getV m, s.getV d)
    let e := shape.size
    let at_ (i : Nat) := op.apply e c (lane e old i) (lane e x i) (lane e y i)
    if shape.lanes == 1 && op.isFloat then .next (s.toScalar d (if op.compares then y else x) (at_ 0))
    else .next (s.toVector d (ofResults e shape.lanes at_))
  | .lanesByElement op shape n m index d =>
    let (x, old) := (s.getV n, s.getV d)
    let e := shape.size
    let y := lane e (s.getV m) index
    let at_ (i : Nat) := op.apply e c (lane e old i) (lane e x i) y
    let accumulates := op == .fmla || op == .fmls
    if shape.lanes == 1 && op.isFloat then .next (s.toScalar d (if accumulates then old else x) (at_ 0))
    else .next (s.toVector d (ofResults e shape.lanes at_))
  | .pairwise op shape n m d => .next (s.toVector d (Arm64.pairwise op shape c (s.getV n) (s.getV m)))
  | .pairwiseScalar op size n d =>
    let x := s.getV n
    .next (s.toVector d (ofResults size 1 fun _ => op.apply size c 0 (lane size x 0) (lane size x 1)))
  | .lanes1 op shape n d =>
    let (old, x) := (s.getV d, s.getV n)
    match op, shape.lanes with
    | .toInt .., 1 | .ofInt .., 1 =>
      .next (s.toScalar d old (op.apply shape.size c 0 (lane shape.size x 0)))
    | _, _ => .next (s.toVector d (Arm64.lanes1 op shape c old x))
  | .narrow op size high scalar n d =>
    .next (s.toVector d (Arm64.narrow op size high scalar c (s.getV d) (s.getV n)))
  | .fcvtl size high n d => .next (s.toVector d (Arm64.fcvtl size high c (s.getV n)))
  | .long op size lanes high n m d =>
    let y := s.getV m
    .next (s.toVector d (Arm64.long op size lanes high (s.getV d) (s.getV n)
      (halfLane size high y)))
  | .longByElement op size lanes high n m index d =>
    let y := lane size (s.getV m) index
    .next (s.toVector d (Arm64.long op size lanes high (s.getV d) (s.getV n) fun _ => y))
  | .addWide sub signed size high n m d =>
    .next (s.toVector d (wideSum sub signed size high (s.getV n) (s.getV m), {}))
  | .narrowHigh sub rounding size high n m d =>
    .next (s.toVector d
      (intoHalf high (s.getV d) (Arm64.narrowHigh sub rounding size (s.getV n) (s.getV m)), {}))
  | .across op shape n d => .next (s.toVector d (op.apply shape c (s.getV n)))
  | .shiftRight op signed rounding shape amount n d =>
    .next (s.toVector d (Arm64.shiftRight op signed rounding shape amount (s.getV d) (s.getV n), {}))
  | .shiftLeft op shape amount n d =>
    .next (s.toVector d (Arm64.shiftLeft op shape amount (s.getV d) (s.getV n)))
  | .shiftNarrow op size high scalar amount n d =>
    .next (s.toVector d (Arm64.shiftNarrow op size high scalar amount (s.getV d) (s.getV n)))
  | .shiftLong signed size high amount n d =>
    .next (s.toVector d (Arm64.shiftLong signed size high amount (s.getV n), {}))
  | .permute op shape n m d => .next (s.toVector d (op.apply shape (s.getV n) (s.getV m), {}))
  | .extractV bytes start n m d => .next (s.toVector d (extractFrom bytes start (s.getV n) (s.getV m), {}))
  | .table bytes registers keeps n m d =>
    let (indices, old) := (s.getV m, s.getV d)
    .next (s.toVector d (ofLanes 8 bytes fun i =>
      let at_ := (lane 8 indices i).toNat
      if at_ < 16 * registers then lane 8 (s.getV (n + BitVec.ofNat 5 (at_ / 16))) (at_ % 16)
      else if keeps then lane 8 old i else 0, {}))
  | .dupElement shape index n d =>
    let x := lane shape.size (s.getV n) index
    .next (s.toVector d (ofLanes shape.size shape.lanes fun _ => x, {}))
  | .dupGeneral shape n d =>
    let x := (s.get n).setWidth shape.size
    .next (s.toVector d (ofLanes shape.size shape.lanes fun _ => x, {}))
  | .insElement size target source n d =>
    .next (s.toVector d (putLane size (s.getV d) target (lane size (s.getV n) source), {}))
  | .insGeneral size index n d =>
    .next (s.toVector d (putLane size (s.getV d) index ((s.get n).setWidth size), {}))
  | .moveLane wide signed size index n d =>
    let x := lane size (s.getV n) index
    .next (s.toGeneral wide d (if signed then x.signExtend 64 else x.setWidth 64))
  | .moveImmediate bits value d =>
    .next (s.toVector d (if bits == 128 then value ++ value else value.setWidth 128, {}))
  | .orImmediate bits clears value d =>
    let all : Vec := if bits == 128 then value ++ value else value.setWidth 128
    let old := ((s.getV d).setWidth bits).setWidth 128
    .next (s.toVector d (if clears then old &&& ~~~all else old ||| all, {}))
  | .dot signed shape n m d =>
    .next (s.toVector d (dotProduct signed shape (s.getV d) (s.getV n) (s.getV m), {}))
  | .aes op n d => .next (s.toVector d (Aes.apply op (s.getV d) (s.getV n), {}))
  | .structures loads shape registers repeats n t post =>
    let (a, e) := (s.getSp n, shape.size)
    let parts := structureParts shape registers repeats t
    let total := registers * repeats * shape.lanes * e / 8
    let place (p : Part) := a + BitVec.ofNat 64 (p.place * (e / 8))
    let done :=
      if loads then
        let cleared := (List.range (registers * repeats)).foldl (fun s i => s.setV (t + BitVec.ofNat 5 i) 0) s
        parts.foldlM (fun s' p => do
          let value ← s.read (place p) (e / 8)
          some (s'.setV p.register (putLane e (s'.getV p.register) p.index (value.setWidth e)))) cleared
      else parts.foldlM (fun s' p => s'.write (place p) (e / 8) ((lane e (s.getV p.register) p.index).setWidth _)) s
    orFault (done.map (afterStructure · n post total))
  | .structure1 loads shape registers index n t post =>
    let (a, e) := (s.getSp n, shape.size)
    let done := (List.range registers).foldlM (fun s' j => do
      let r : Reg := t + BitVec.ofNat 5 j
      let place := a + BitVec.ofNat 64 (j * (e / 8))
      if loads then
        let value ← s.read place (e / 8)
        some (s'.setV r (match index with
          | some i => putLane e (s'.getV r) i (value.setWidth e)
          | none => ofLanes e shape.lanes fun _ => value.setWidth e))
      else s'.write place (e / 8) ((lane e (s.getV r) (index.getD 0)).setWidth _)) s
    orFault (done.map (afterStructure · n post (registers * e / 8)))

/-- What the address of an access has to be. Plain ones may have any. The ordered, atomic and exclusive ones
have to stay within 16 bytes, which is what processors with FEAT_LSE2 ask, and Apple's are such. A stack pointer that is a base has to
be a multiple of 16. -/
def Instr.aligned (i : Instr) (s : State) : Bool :=
  let base (n : Reg) : Bool := n != 31 || s.sp.toNat % 16 == 0
  let from_ : Addressing → Bool
    | .offset n _ | .pre n _ | .post n _ | .register n .. => base n
    | .literal _ => true
  let within (a : BitVec 64) (bytes : Nat) : Bool := a.toNat % 16 + bytes ≤ 16
  match i with
  | .load bytes _ ordering at_ _ | .store bytes ordering at_ _ =>
    from_ at_ && (ordering == .plain || within (s.address at_).1 bytes)
  | .loadPair _ _ at_ _ _ | .storePair _ at_ _ _ | .loadV _ at_ _ | .storeV _ at_ _
  | .loadPairV _ at_ _ _ | .storePairV _ at_ _ _ => from_ at_
  | .loadExclusive bytes _ n _ | .storeExclusive bytes _ n _ _
  | .atomic bytes _ _ _ n _ _ | .compareSwap bytes _ _ n _ _ => base n && within (s.getSp n) bytes
  | .loadExclusivePair bytes _ n _ _ | .storeExclusivePair bytes _ n _ _ _
  | .compareSwapPair bytes _ _ n _ _ => base n && within (s.getSp n) (2 * bytes)
  | .structures _ _ _ _ n _ _ | .structure1 _ _ _ _ n _ _ => base n
  | _ => true

/-- The instruction at `s.pc`, if those four bytes are there. -/
def step (s : State) : Outcome :=
  match s.read s.pc 4 with
  | none => .fault
  | some word => match decode word with
    | none => .undefined
    | some i => if i.aligned s then i.run s else .fault

/-- The rules of one step, as a relation for proofs. -/
inductive Step : State → State → Prop
  | intro {s s' : State} (h : step s = .next s') : Step s s'

end Arm64
