/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Words

/-!
# Finite checks for diagrams with a 5 × 5 square

The core has five columns. A few cells of the first row, given by a notch, may be left out, so
that the number of remaining cells is a multiple of 3. These Boolean functions check that every
listed arm state and leg state can be completed by a listed sweep of the core.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- The sum of the letters mod 3 and a set of masks the word absorbs. -/
structure BigState where
  rest : ℕ
  m : ℕ

/-- Compare two states. -/
def BigState.same (s t : BigState) : Bool := Nat.beq s.m t.m && Nat.beq s.rest t.rest

/-- Put the letter `h` in front of a word. -/
def BigState.next (T : Table) (h : ℕ) (s : BigState) : BigState where
  rest := (s.rest+h) % 3
  m := step T h s.m

/-- The state of the empty word. -/
def BigState.start : BigState := ⟨0,1⟩

/-- The notches used in the first row, each with its number of cells: none, column 2, columns
0 and 1, columns 1 and 2. -/
def notches : List (ℕ × ℕ) := [(0,0), (4,1), (3,2), (6,2)]

/-- A sweep of the core: the notch in the first row and its number of cells, the bite on the
other side, the masks left over in columns 1 to 4, and the last of them. -/
structure Entry where
  notch : ℕ
  count : ℕ
  bite : ℕ
  path : List ℕ
  last : ℕ

/-- Column `j` of the core with `a` rows, without the cells of the notch `U` in its first row
and of the bite `q` in its last row. -/
def coreCol (a U q j : ℕ) : ℕ :=
  full a ^^^ (bif U.testBit j then 1 else 0) ^^^ (bif q.testBit j then 2^(a-1) else 0)

/-- Check that the notch and its size are listed in `notches`, that the bite is below `2^5`, and
that the sweep covers the core without the notch and the bite, except for exactly the cells of
`e.last` in column 4. Those are left for the arm. -/
def Entry.ok (a : ℕ) (e : Entry) : Bool :=
  (notches.any fun f => Nat.beq f.1 e.notch && Nat.beq f.2 e.count) && Nat.blt e.bite 32 &&
    chain (a+1) (coreCol a e.notch e.bite 0) ((List.range 4).map fun j =>
      coreCol a e.notch e.bite (j+1)) e.path e.last

/-- The bites that some entry completes for the arm state `A`, when the notch must have `u`
cells mod 3. -/
def reach (es : List Entry) (A : BigState) (u : ℕ) : ℕ :=
  es.foldr (fun e o => bif Nat.beq (e.count % 3) u && A.m.testBit e.last then 2^e.bite ||| o
    else o) 0

/-- Every arm state and every leg state can be completed. -/
def basePairs (a : ℕ) (es : List Entry) (arms legs : List (List BigState)) : Bool :=
  (List.range (a+1)).all fun t => (arms.getD t []).all fun A => [0,1,2].all fun u =>
    (List.range 5).all fun v => (legs.getD v []).all fun L =>
      !Nat.beq ((5*a + A.rest + L.rest) % 3) u || !Nat.beq (reach es A u &&& L.m) 0

/-- Column `j` of the strip of four rows: the notch `U` is left out of the first row and the
cells of `B` are added below. -/
def stripCol (U B j : ℕ) : ℕ :=
  (15 ^^^ (bif U.testBit j then 1 else 0)) ||| (bif B.testBit j then 16 else 0)

/-- Check that the notch and its size are listed in `notches`, and that the sweep covers the first
five columns of the strip, given by `stripCol e.notch e.bite`, except for exactly the cells of
`e.last` in column 4. Those are left for the columns further right. -/
def Entry.stripOk (e : Entry) : Bool :=
  (notches.any fun f => Nat.beq f.1 e.notch && Nat.beq f.2 e.count) &&
    chain 5 (stripCol e.notch e.bite 0) ((List.range 4).map fun j =>
      stripCol e.notch e.bite (j+1)) e.path e.last

/-- The list `all` contains the arm states and is closed under adding a column of height 4. -/
def stripClosed (T : Table) (arms : List (List BigState)) (all : List BigState) : Bool :=
  ((List.range 6).all fun t => (arms.getD t []).all fun s => all.any s.same) &&
    all.all fun s => all.any (s.next T 4).same

/-- Every state and every set `B` from the list `notches` can be completed. -/
def stripPairs (es : List Entry) (all : List BigState) : Bool :=
  all.all fun s => notches.all fun f => es.any fun e =>
    Nat.beq e.bite f.1 && Nat.beq (e.count % 3) ((20 + f.2 + s.rest) % 3) && s.m.testBit e.last

end LTrominoTilingsOfYoungDiagrams
