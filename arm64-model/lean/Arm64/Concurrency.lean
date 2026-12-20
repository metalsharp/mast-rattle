-- Copyright 2026 MetalSharp
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Syntax

/-! How threads see each other's memory: the axioms of the Armv8 memory model, over the reads, writes and
barriers of a whole execution, as the Arm Architecture Reference Manual states them in its chapter on the
AArch64 application-level memory model. `tso` is one more rule, for Apple's x86 mode.

`Arm64.Exec` says what one thread does with what it reads. Here the reads may take their values from any
thread's writes, if the axioms allow it. Each event is of a whole aligned access: `Instr.aligned` makes sure of
that for the ordered ones, and mixed sizes are not in this model. -/

namespace Arm64.Concurrency

inductive Kind | read | write | barrier (kind : Barrier)
  deriving DecidableEq, Repr

structure Event where
  thread : Nat
  kind : Kind
  location : Nat := 0
  /-- What a write writes. -/
  value : Nat := 0
  ordering : Ordering := .plain
  /-- The earlier reads of this thread from which the address, the value, or a branch before this comes. -/
  address : List Nat := []
  data : List Nat := []
  control : List Nat := []
  /-- For the write of an atomic instruction, its read. -/
  rmw : Option Nat := none
  deriving Repr

/-- The events, those of each thread in its program's order; for each read the write it reads from, or none for
memory's first value, which is 0; and for each write its place among all writes. -/
structure Execution where
  events : Array Event
  readsFrom : Array (Option Nat)
  place : Array Nat

abbrev Relation := Nat → Nat → Bool

namespace Execution
variable (e : Execution)

def event (i : Nat) : Event := e.events.getD i ⟨0, .barrier .isb, 0, 0, .plain, [], [], [], none⟩
def size : Nat := e.events.size

def isRead (i : Nat) : Bool := (e.event i).kind == .read
def isWrite (i : Nat) : Bool := (e.event i).kind == .write
def isAccess (i : Nat) : Bool := e.isRead i || e.isWrite i
def isBarrier (b : Barrier) (i : Nat) : Bool := (e.event i).kind == .barrier b
/-- An acquire, and either kind of one. -/
def isA (i : Nat) : Bool := e.isRead i && (e.event i).ordering == .acquire
def isAQ (i : Nat) : Bool := e.isA i || (e.isRead i && (e.event i).ordering == .acquirePc)
def isL (i : Nat) : Bool := e.isWrite i && (e.event i).ordering == .release

def any (f : Nat → Bool) : Bool := (List.range e.size).any f

/-- Program order. -/
def po : Relation := fun i j => i < j && (e.event i).thread == (e.event j).thread
def sameLocation : Relation := fun i j =>
  e.isAccess i && e.isAccess j && (e.event i).location == (e.event j).location
def external (r : Relation) : Relation := fun i j => r i j && (e.event i).thread != (e.event j).thread
def internal (r : Relation) : Relation := fun i j => r i j && (e.event i).thread == (e.event j).thread

def rf : Relation := fun w r => e.isRead r && e.readsFrom.getD r none == some w
def co : Relation := fun i j =>
  e.isWrite i && e.isWrite j && e.sameLocation i j && e.place.getD i 0 < e.place.getD j 0
/-- From a read to the writes that come after the one it read. -/
def fr : Relation := fun r w => e.isRead r && e.isWrite w && e.sameLocation r w &&
  match e.readsFrom.getD r none with
  | none => true
  | some w' => e.co w' w
def rmw : Relation := fun r w => e.isWrite w && (e.event w).rmw == some r

def addr : Relation := fun i j => (e.event j).address.contains i
def data : Relation := fun i j => (e.event j).data.contains i
/-- All that comes after a branch depends on it. -/
def ctrl : Relation := fun i j =>
  e.any fun k => (k == j || e.po k j) && (e.event k).control.contains i

/-- The order that dependencies give. -/
def dob : Relation := fun i j =>
  e.addr i j || e.data i j
  || (e.isWrite j && (e.ctrl i j || e.any fun k => e.addr i k && e.po k j))
  || (e.isRead j && e.any fun b => e.isBarrier .isb b && e.po b j
      && (e.ctrl i b || e.any fun k => e.addr i k && e.po k b))
  || e.any fun k => (e.addr i k || e.data i k) && (e.internal e.rf k j || e.internal e.co k j)
  || (e.ctrl i k && e.internal e.co k j)

/-- That of atomic instructions. -/
def aob : Relation := fun i j =>
  e.rmw i j || (e.isAQ j && e.internal e.rf i j && e.any fun r => e.rmw r i)

def between (b : Barrier) : Relation := fun i j => e.any fun k => e.isBarrier b k && e.po i k && e.po k j

/-- That of barriers, and of acquires and releases. -/
def bob : Relation := fun i j =>
  e.between .dmbAll i j || e.between .dsb i j
  || (e.any fun w => e.isL w && e.any fun r => e.isA r && e.rmw r w && e.po i r && e.po w j)
  || (e.isL i && e.isA j && e.po i j)
  || (e.isRead i && e.between .dmbLoad i j)
  || (e.isAQ i && e.po i j)
  || (e.isWrite i && e.isWrite j && e.between .dmbStore i j)
  || (e.isL j && e.po i j)

/-- Apple's x86 mode: only a write and a later read may still change places, as on x86. And an atomic
instruction that acquires and releases is a whole barrier there, as `lock` is. -/
def tob : Relation := fun i j =>
  e.po i j && e.isAccess i && e.isAccess j
    && (e.isRead i || e.isWrite j || (e.isL i && e.any fun r => e.isA r && e.rmw r i))

def ob (tso : Bool) : Relation := fun i j =>
  e.external e.rf i j || e.external e.fr i j || e.external e.co i j
  || e.dob i j || e.aob i j || e.bob i j || (tso && e.tob i j)

/-- Whether no event comes before itself. -/
def acyclic (r : Relation) : Bool :=
  let n := e.size
  let step (reach : Array Bool) (k : Nat) : Array Bool :=
    Array.ofFn (n := n * n) fun x =>
      reach.getD x.val false || (reach.getD (x.val / n * n + k) false && reach.getD (k * n + x.val % n) false)
  let all := (List.range n).foldl step (Array.ofFn (n := n * n) fun x => r (x.val / n) (x.val % n))
  (List.range n).all fun i => !all.getD (i * n + i) false

/-- The three axioms: one location at a time is sequential, nothing comes between an atomic instruction's
read and write, and what each thread observes agrees with one order. -/
def allowed (tso : Bool) : Bool :=
  e.acyclic (fun i j => (e.po i j && e.sameLocation i j) || e.rf i j || e.fr i j || e.co i j)
  && ((List.range e.size).all fun r => (List.range e.size).all fun w =>
        !(e.rmw r w && e.any fun k => e.external e.fr r k && e.external e.co k w))
  && e.acyclic (e.ob tso)

end Execution

/-- The mode only takes executions away: whatever is right for plain Arm stays right in it. -/
theorem Execution.tso_rules_hold (e : Execution) (i j : Nat) (h : e.ob false i j = true) : e.ob true i j = true := by
  simp only [Execution.ob, Bool.or_eq_true, Bool.false_and, Bool.false_eq_true, or_false] at h ⊢
  exact Or.inl h

/-! ## Small programs, and all they can do -/

inductive Dependency | address | data | control
  deriving DecidableEq, Repr

/-- `needs` is a dependency on the thread's read with this number, from 0. -/
inductive Op
  | load (location : Nat) (ordering : Ordering := .plain) (needs : Option (Dependency × Nat) := none)
  | store (location value : Nat) (ordering : Ordering := .plain) (needs : Option (Dependency × Nat) := none)
  | swap (location value : Nat) (acquire release : Bool)
  | fence (kind : Barrier) (needs : Option (Dependency × Nat) := none)
  deriving Repr

structure Program where
  name : String
  threads : List (List Op)

def Program.events (p : Program) : Array Event :=
  (p.threads.zipIdx).foldl (fun all (ops, t) =>
    (ops.foldl (fun (all, reads) op =>
      let next := all.size
      let on (needs : Option (Dependency × Nat)) (kind : Dependency) : List Nat :=
        match needs with | some (k, i) => if k == kind then [reads.getD i 0] else [] | none => []
      match op with
      | .load l o needs =>
        (all.push { thread := t, kind := .read, location := l, ordering := o, address := on needs .address
                    control := on needs .control }, reads.push next)
      | .store l v o needs =>
        (all.push { thread := t, kind := .write, location := l, value := v, ordering := o
                    address := on needs .address, data := on needs .data, control := on needs .control }, reads)
      | .swap l v a r =>
        ((all.push { thread := t, kind := .read, location := l, ordering := if a then .acquire else .plain }).push
          { thread := t, kind := .write, location := l, value := v, ordering := if r then .release else .plain
            rmw := some next }, reads.push next)
      | .fence b needs => (all.push { thread := t, kind := .barrier b, control := on needs .control }, reads))
      (all, (#[] : Array Nat))).1) #[]

def Program.locations (p : Program) : Nat :=
  p.events.foldl (fun n e => if e.kind == .read || e.kind == .write then max n (e.location + 1) else n) 0

def insertions {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (y :: ·)

def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap (insertions x)

/-- Every way to read and to order the writes. -/
def Program.executions (p : Program) : List Execution :=
  let events := p.events
  let all := List.range events.size
  let at_ (i : Nat) := events.getD i { thread := 0, kind := .read }
  let writes (l : Nat) := all.filter fun i => (at_ i).kind == .write && (at_ i).location == l
  let sources := all.foldl (fun (soFar : List (Array (Option Nat))) i =>
    let here := if (at_ i).kind == .read then none :: (writes (at_ i).location).map some else [none]
    soFar.flatMap fun a => here.map a.push) [#[]]
  let orders := (List.range p.locations).foldl (fun (soFar : List (Array Nat)) l =>
    soFar.flatMap fun places => (permutations (writes l)).map fun order =>
      (order.zipIdx).foldl (fun places (w, i) => places.set! w (i + 1)) places) [Array.replicate events.size 0]
  sources.flatMap fun s => orders.map fun o => ⟨events, s, o⟩

/-- What was read, in the order of the events, and what memory has at the end. -/
def Execution.outcome (e : Execution) (locations : Nat) : List Nat :=
  let all := List.range e.size
  let reads := (all.filter e.isRead).map fun r =>
    match e.readsFrom.getD r none with | some w => (e.event w).value | none => 0
  let last (l : Nat) : Nat := (all.filter fun w => e.isWrite w && (e.event w).location == l).foldl
    (fun (best : Nat × Nat) w => if best.1 < e.place.getD w 0 then (e.place.getD w 0, (e.event w).value) else best)
    (0, 0) |>.2
  reads ++ (List.range locations).map last

def Program.outcomes (p : Program) (tso : Bool) : List (List Nat) :=
  ((p.executions.filter (·.allowed tso)).map (·.outcome p.locations)).eraseDups

end Arm64.Concurrency
