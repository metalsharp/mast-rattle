-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Decode

/-! Reads instruction words in hexadecimal, one on each line, and prints what the model takes each for.
With two numbers FIRST and COUNT, it instead writes a bit for each word from FIRST, lowest bit first: whether the
model has the word. -/

open Arm64

def parse (s : String) : Nat :=
  s.toList.foldl (fun n c => if c.isDigit then n * 16 + (c.toNat - 48) else if c.isAlpha then n * 16 + (c.toLower.toNat - 87) else n) 0

partial def loop (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let said := match decode (BitVec.ofNat 32 (parse line)) with
    | none => "none"
    | some i => ((toString (repr i)).replace "\n" " ").replace "Arm64." ""
  output.putStrLn (" ".intercalate ((said.splitOn " ").filter (· != "")))
  loop input output

def known (first : Nat) : Nat → UInt8 → UInt8
  | 0, bits => bits
  | i + 1, bits => known first i (bits * 2 + if (decode (BitVec.ofNat 32 (first + i))).isSome then 1 else 0)

def bitmap (first count : Nat) (output : IO.FS.Stream) : IO Unit := do
  let mut block := ByteArray.emptyWithCapacity 65536
  for i in [0:count / 8] do
    block := block.push (known (first + 8 * i) 8 0)
    if block.size == 65536 then
      output.write block
      block := ByteArray.emptyWithCapacity 65536
  output.write block

def main : List String → IO Unit
  | [first, count] => do bitmap first.toNat! count.toNat! (← IO.getStdout)
  | _ => do loop (← IO.getStdin) (← IO.getStdout)
