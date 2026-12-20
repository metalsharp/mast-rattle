-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Exec
import Std.Data.HashMap

/-! Reads from standard input what a processor did (`hardware/run.c` writes it) and checks that the model
does the same. -/

open Arm64

/-- What the test's memory holds before every test. -/
def pattern (i : Nat) : BitVec 8 := BitVec.ofNat 8 (i * 167 + i / 256 * 59 + 13)

def wordSize := 8
def stateSize := 36 * 8 + 32 * 16
def recordSize := 24 + 2 * stateSize + 16 + 192

def u64At (bytes : ByteArray) (at_ : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldr (fun i all => all * 256 + (bytes.get! (at_ + i)).toNat) 0)

def u32At (bytes : ByteArray) (at_ : Nat) : BitVec 32 := (u64At bytes at_).setWidth 32

structure Header where
  (page pool : BitVec 64)
  pageSize : Nat
  compat : Bool

def Header.memory (h : Header) : Memory := fun a =>
  let i := (a - h.page).toNat
  if i < h.pageSize then some (pattern i)
  else
    let i := (a - h.pool).toNat
    if i < 4096 then some (pattern i) else none

def stateAt (h : Header) (bytes : ByteArray) (at_ : Nat) : State :=
  let word (i : Nat) := u64At bytes (at_ + 8 * i)
  let s : State :=
    { x := Vector.ofFn fun i => word i, sp := word 31, pc := word 32
      v := Vector.ofFn fun i => u64At bytes (at_ + 288 + 16 * i + 8) ++ u64At bytes (at_ + 288 + 16 * i)
      fpcr := .ofBits (word 34), fpsr := .ofBits (word 35)
      compat := ⟨h.compat, h.compat⟩, memory := h.memory }
  s.withNzcvBits (word 33)

/-- The registers that the test itself needs. -/
def reserved : List Nat := [16, 17, 18, 28, 29]

def hex {n : Nat} (x : BitVec n) : String := String.ofList (Nat.toDigits 16 x.toNat)

/-- How the model's state differs from the processor's. -/
def differences (model hardware : State) : List String :=
  let general := (List.range 31).filterMap fun i =>
    let (a, b) := (model.x[i]!, hardware.x[i]!)
    if a == b || reserved.contains i then none else some s!"x{i}: {hex a}, not {hex b}"
  let vectors := (List.range 32).filterMap fun i =>
    let (a, b) := (model.v[i]!, hardware.v[i]!)
    if a == b then none else some s!"v{i}: {hex a}, not {hex b}"
  let one (name : String) (a b : BitVec 64) : List String :=
    if a == b then [] else [s!"{name}: {hex a}, not {hex b}"]
  general ++ vectors ++ one "sp" model.sp hardware.sp ++ one "pc" model.pc hardware.pc
    ++ one "nzcv" model.nzcvBits hardware.nzcvBits ++ one "fpcr" model.fpcr.toBits hardware.fpcr.toBits
    ++ one "fpsr" model.fpsr.toBits hardware.fpsr.toBits

def memoryDifferences (h : Header) (model : State) (bytes : ByteArray) (at_ : Nat) : List String :=
  let start := (u64At bytes at_).toNat
  (List.range 192).filterMap fun i =>
    let i' := start + i
    if h.pageSize ≤ i' then none else
    let a := (model.memory (h.page + BitVec.ofNat 64 i')).getD 0
    let b := bytes.get! (at_ + 16 + i)
    if a.toNat == b.toNat then none else some s!"memory+{i'}: {hex a}, not {b.toNat}"

inductive Verdict
  | agrees (undefined : Bool)
  | notModelled (word : BitVec 32)
  | differs (word : BitVec 32) (why : List String)

def outcomeName : Outcome → String
  | .next _ => "a result" | .undefined => "undefined" | .fault => "a fault"
  | .supervisorCall .. => "a call" | .breakpoint _ => "a breakpoint"

/-- One record: up to four instructions, the state before and after them, and how they ended. -/
def check (h : Header) (bytes : ByteArray) : Verdict := Id.run do
  let count := (u32At bytes 0).toNat
  let status := (u32At bytes 4).toNat
  let mut s := stateAt h bytes 24
  let mut word : BitVec 32 := 0
  let mut outcome : Outcome := .next s
  for i in [0:count] do
    word := u32At bytes (8 + 4 * i)
    match decode word with
    | none =>
      return if status == 1 then .agrees true else .notModelled word
    | some instr =>
      outcome := if instr.aligned s then instr.run s else .fault
      match outcome with
      | .next s' => s := s'
      | _ => break
  let compare (model : State) :=
    match differences model (stateAt h bytes (24 + stateSize)) ++ memoryDifferences h model bytes (24 + 2 * stateSize) with
    | [] => .agrees false
    | why => .differs word why
  let number := u64At bytes (24 + 2 * stateSize + 8)
  match outcome, status with
  | .next model, 0 => compare model
  | .fault, 2 => .agrees false
  -- A specification tells a call and a breakpoint, whose state is the one before it.
  | .supervisorCall n model, 4 => if n.toNat == number.toNat then compare model else .differs word [s!"call {n}, not {number}"]
  | .breakpoint n, 5 => if n.toNat == number.toNat then compare s else .differs word [s!"breakpoint {n}, not {number}"]
  | o, n => .differs word [s!"{outcomeName o}, not {["a result", "undefined", "a fault"].getD n "?"}"]

/-- The instruction without its registers and most numbers, to count what was tested. -/
def kind (i : Instr) : String :=
  let words := ((toString (repr i)).replace "\n" " ").splitOn " "
  let words := words.filter fun s => s != "" && !s.contains '#' && s.toNat?.isNone
  " ".intercalate ((words.map fun s =>
    ((s.replace "Arm64." "").replace "Instr." "").replace "(" "" |>.replace ")" "").take 5)

partial def readAll (input : IO.FS.Stream) (size : Nat) (have_ : ByteArray := ByteArray.empty) : IO (Option ByteArray) := do
  if size ≤ have_.size then return some have_
  let more ← input.read (USize.ofNat (size - have_.size))
  if more.isEmpty then return none
  readAll input size (have_ ++ more)

def main (arguments : List String) : IO UInt32 := do
  let input ← IO.getStdin
  let some header ← readAll input 32 | do IO.eprintln "no input"; return 2
  let h : Header := ⟨u64At header 0, u64At header 8, (u64At header 16).toNat, u64At header 24 != 0⟩
  let listed := arguments.contains "--words"
  let mut kinds : Std.HashMap String Nat := {}
  let mut failed : Std.HashMap String Nat := {}
  let mut unknown : Std.HashMap Nat Nat := {}
  let mut (agreed, undefined, differ, skipped) := (0, 0, 0, 0)
  repeat
    let some record ← readAll input recordSize | break
    match check h record with
    | .agrees true => undefined := undefined + 1
    | .agrees false =>
      agreed := agreed + 1
      if listed then IO.println s!"tested {hex (u32At record 8)}"
      for i in [0:(u32At record 0).toNat] do
        if let some instr := decode (u32At record (8 + 4 * i)) then
          kinds := kinds.alter (kind instr) (some <| ·.getD 0 + 1)
    | .notModelled word =>
      skipped := skipped + 1
      let key := (word &&& 0xFFE0FC00#32).toNat
      unknown := unknown.alter key (some <| ·.getD 0 + 1)
    | .differs word why =>
      differ := differ + 1
      let name := match decode word with | some i => kind i | none => "?"
      let seen := failed.getD name 0
      failed := failed.insert name (seen + 1)
      if seen < 2 then
        IO.println s!"DIFFERS {hex word} {repr (decode word)}"
        let s := stateAt h record 24
        IO.println s!"  n {hex (s.getV (Decode.rn word))} {hex (s.getSp (Decode.rn word))}"
        IO.println s!"  m {hex (s.getV (Decode.rm word))} {hex (s.get (Decode.rm word))}"
        IO.println s!"  a {hex (s.getV (Decode.ra word))} d {hex (s.getV (Decode.rd word))} {hex (s.get (Decode.rd word))}"
        IO.println s!"  nzcv {hex s.nzcvBits} fpcr {hex s.fpcr.toBits} fpsr {hex s.fpsr.toBits}"
        for line in why.take 4 do IO.println s!"  {line}"
  if arguments.contains "--kinds" then
    for (name, count) in (kinds.toArray.qsort fun a b => a.1 < b.1) do IO.println s!"{count}\t{name}"
  if arguments.contains "--unknown" then
    for (word, count) in (unknown.toArray.qsort fun a b => a.1 < b.1) do
      IO.println s!"{count}\tnot modelled: {hex (BitVec.ofNat 32 word)}"
  for (name, count) in failed.toArray.qsort fun a b => a.2 > b.2 do IO.println s!"{count}\tdiffer: {name}"
  IO.println s!"{agreed} agree, in {kinds.size} kinds of instructions; {undefined} are undefined for both; {skipped} are not in the model; {differ} differ"
  return if differ == 0 && 0 < agreed then 0 else 1
