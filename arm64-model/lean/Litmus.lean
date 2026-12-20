-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Concurrency

/-! `arm64-litmus source` writes small programs of several threads for `hardware/litmus.c`.
`arm64-litmus check [tso]` reads what they did on a processor, and checks that the model allows all of it. -/

open Arm64 Arm64.Concurrency

def onAddress (i : Nat) := some (Dependency.address, i)
def onData (i : Nat) := some (Dependency.data, i)
def onControl (i : Nat) := some (Dependency.control, i)

def wr (l : Nat) (v : Nat := 1) (o : Arm64.Ordering := .plain) : Op := .store l v o
def rd (l : Nat) (o : Arm64.Ordering := .plain) : Op := .load l o
def dmb : Op := .fence .dmbAll

def programs : List Program :=
  let fences : List (String × List Op) :=
    [("", []), ("+dmb", [dmb]), ("+dmb.ld", [.fence .dmbLoad]), ("+dmb.st", [.fence .dmbStore])]
  let each (name : String) (f : List Op → List (List Op)) : List Program :=
    fences.map fun (suffix, fence) => ⟨name ++ suffix, f fence⟩
  each "SB" (fun f => [[wr 0] ++ f ++ [rd 1], [wr 1] ++ f ++ [rd 0]])
  ++ each "MP" (fun f => [[wr 0] ++ f ++ [wr 1], [rd 1] ++ f ++ [rd 0]])
  ++ each "MP.dmb-write" (fun f => [[wr 0, dmb, wr 1], [rd 1] ++ f ++ [rd 0]])
  ++ each "MP.dmb-read" (fun f => [[wr 0] ++ f ++ [wr 1], [rd 1, dmb, rd 0]])
  ++ each "LB" (fun f => [[rd 0] ++ f ++ [wr 1], [rd 1] ++ f ++ [wr 0]])
  ++ each "S" (fun f => [[wr 0 2] ++ f ++ [wr 1], [rd 1] ++ f ++ [wr 0 1]])
  ++ each "R" (fun f => [[wr 0] ++ f ++ [wr 1 1], [wr 1 2] ++ f ++ [rd 0]])
  ++ each "2+2W" (fun f => [[wr 0 1] ++ f ++ [wr 1 2], [wr 1 1] ++ f ++ [wr 0 2]])
  ++ each "WRC" (fun f => [[wr 0], [rd 0] ++ f ++ [wr 1], [rd 1] ++ f ++ [rd 0]])
  ++ each "IRIW" (fun f => [[wr 0], [wr 1], [rd 0] ++ f ++ [rd 1], [rd 1] ++ f ++ [rd 0]])
  ++ [
    ⟨"CoRR", [[wr 0], [rd 0, rd 0]]⟩,
    ⟨"CoWR", [[wr 0 1, rd 0], [wr 0 2, rd 0]]⟩,
    ⟨"MP+dmb+addr", [[wr 0, dmb, wr 1], [rd 1, .load 0 .plain (onAddress 0)]]⟩,
    ⟨"MP+dmb+ctrl", [[wr 0, dmb, wr 1], [rd 1, .load 0 .plain (onControl 0)]]⟩,
    ⟨"MP+dmb+ctrl-isb", [[wr 0, dmb, wr 1], [rd 1, .fence .isb (onControl 0), rd 0]]⟩,
    ⟨"LB+data+data", [[rd 0, .store 1 1 .plain (onData 0)], [rd 1, .store 0 1 .plain (onData 0)]]⟩,
    ⟨"LB+ctrl+ctrl", [[rd 0, .store 1 1 .plain (onControl 0)], [rd 1, .store 0 1 .plain (onControl 0)]]⟩,
    ⟨"WRC+data+addr", [[wr 0], [rd 0, .store 1 1 .plain (onData 0)], [rd 1, .load 0 .plain (onAddress 0)]]⟩,
    ⟨"IRIW+addr+addr", [[wr 0], [wr 1], [rd 0, .load 1 .plain (onAddress 0)], [rd 1, .load 0 .plain (onAddress 0)]]⟩,
    ⟨"MP+rel+acq", [[wr 0, wr 1 1 .release], [rd 1 .acquire, rd 0]]⟩,
    ⟨"MP+rel+acqpc", [[wr 0, wr 1 1 .release], [rd 1 .acquirePc, rd 0]]⟩,
    ⟨"SB+rel+acq", [[wr 0 1 .release, rd 1 .acquire], [wr 1 1 .release, rd 0 .acquire]]⟩,
    ⟨"SB+rel+acqpc", [[wr 0 1 .release, rd 1 .acquirePc], [wr 1 1 .release, rd 0 .acquirePc]]⟩,
    ⟨"SB+rel+plain", [[wr 0 1 .release, rd 1], [wr 1 1 .release, rd 0]]⟩,
    ⟨"SB+swap", [[.swap 0 1 false false, rd 1], [.swap 1 1 false false, rd 0]]⟩,
    ⟨"SB+swapal", [[.swap 0 1 true true, rd 1], [.swap 1 1 true true, rd 0]]⟩,
    ⟨"SB+swapal-between", [[wr 0, .swap 2 1 true true, rd 1], [wr 1, .swap 2 2 true true, rd 0]]⟩,
    ⟨"MP+swap+swap", [[wr 0, .swap 1 1 false false], [.swap 1 2 false false, rd 0]]⟩,
    ⟨"MP+swapal+swapal", [[wr 0, .swap 1 1 true true], [.swap 1 2 true true, rd 0]]⟩,
    ⟨"SB+forward", [[wr 0, rd 0, rd 1], [wr 1, rd 1, rd 0]]⟩,
    ⟨"atomicity", [[.swap 0 1 false false], [.swap 0 2 false false]]⟩
  ]

/-! ## Source -/

def quoted (line : String) : String := s!"    \"{line}\\n\"\n"

/-- Reads go to x10 and up, and the locations' addresses are in x0 to x3. -/
def Arm64.Concurrency.Op.source (op : Op) (label read : Nat) : List String :=
  let before : Option (Dependency × Nat) → List String × String
    | some (.address, i) => ([s!"eor x9, x{10 + i}, x{10 + i}"], ", x9")
    | some (.control, i) => ([s!"cbz x{10 + i}, {label}f", s!"{label}:"], "")
    | _ => ([], "")
  match op with
  | .load l o needs =>
    let (lines, index) := before needs
    let name := match o with | .acquire => "ldar" | .acquirePc => "ldapr" | _ => "ldr"
    lines ++ [s!"{name} x{10 + read}, [x{l}{index}]"]
  | .store l v o needs =>
    let (lines, index) := before needs
    let value := match needs with
      | some (.data, i) => [s!"eor x8, x{10 + i}, x{10 + i}", s!"add x8, x8, #{v}"]
      | _ => [s!"mov x8, #{v}"]
    lines ++ value ++ [s!"{if o == .release then "stlr" else "str"} x8, [x{l}{index}]"]
  | .swap l v a r =>
    [s!"mov x8, #{v}", s!"swp{if a then "a" else ""}{if r then "l" else ""} x8, x{10 + read}, [x{l}]"]
  | .fence b needs =>
    (before needs).1 ++ [match b with
      | .dmbAll => "dmb ish" | .dmbLoad => "dmb ishld" | .dmbStore => "dmb ishst" | .dsb => "dsb ish" | .isb => "isb"]

def Arm64.Concurrency.Op.reads : Op → Nat
  | .load .. | .swap .. => 1
  | _ => 0

def source : String :=
  let function (p thread : Nat) (ops : List Op) : String :=
    let (lines, reads, _) := ops.foldl (fun (lines, reads, label) op =>
      (lines ++ op.source label reads, reads + op.reads, label + 1)) (([] : List String), 0, 1)
    let stores := (List.range reads).map fun i => s!"str x{10 + i}, [x7, #{8 * i}]"
    s!"__attribute__((naked)) static void run_{p}_{thread}(u64 *a, u64 *b, u64 *c, u64 *d, u64 *e, u64 *f, u64 *g, u64 *out) \{\n  __asm__(\n"
      ++ String.join ((lines ++ stores ++ ["ret"]).map quoted) ++ "  );\n}\n"
  let functions := (programs.zipIdx).map fun (p, i) => String.join ((p.threads.zipIdx).map fun (ops, t) => function i t ops)
  let rows := (programs.zipIdx).map fun (p, i) =>
    let names := ", ".intercalate ((List.range p.threads.length).map fun t => s!"run_{i}_{t}")
    let reads := ", ".intercalate (p.threads.map fun ops => toString (ops.foldl (fun n op => n + op.reads) 0))
    s!"  \{ \"{p.name}\", {p.threads.length}, {p.locations}, \{ {reads} }, \{ {names} } },\n"
  String.join functions ++ "static const struct test tests[] = {\n" ++ String.join rows ++ "};\n"

/-! ## Comparison -/

partial def lines (input : IO.FS.Stream) (all : List String := []) : IO (List String) := do
  let line ← input.getLine
  if line.isEmpty then return all.reverse else lines input (line.trimAscii.toString :: all)

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["source"] => IO.print source; return 0
  | "check" :: rest =>
    let tso := rest.contains "tso"
    let seen ← lines (← IO.getStdin)
    let mut wrong := 0
    let mut (runs, weak) := (0, 0)
    for p in programs do
      let allowed := p.outcomes tso
      let here := seen.filterMap fun line => match line.splitOn "\t" with
        | [name, outcome, count] =>
          if name == p.name then some ((outcome.splitOn " ").filterMap String.toNat?, count.toNat!) else none
        | _ => none
      if here.isEmpty then IO.println s!"MISSING {p.name}"; wrong := wrong + 1
      for (outcome, count) in here do
        runs := runs + count
        unless allowed.contains outcome do
          IO.println s!"FORBIDDEN {p.name}: {outcome}, {count} times"
          wrong := wrong + 1
      let observed := (allowed.filter fun o => here.any (·.1 == o)).length
      if rest.contains "--all" then
        IO.println s!"{p.name}: {observed} of {allowed.length} allowed outcomes seen; not {(allowed.filter fun o => !here.any (·.1 == o))}"
      weak := weak + observed
    IO.println s!"{programs.length} programs, {runs} runs, {weak} different outcomes: {if wrong == 0 then "the model allows all" else s!"{wrong} wrong"}"
    return if wrong == 0 then 0 else 1
  | _ => IO.eprintln "usage: arm64-litmus source | check [tso] [--all]"; return 2
