/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Words

/-!
# Tables for cores of side 2, 3 and 4

For each side `c` the list of states is closed under adding a letter. The check `pairsChecked`
goes through every pair of an arm state and a leg state. It tests only the pairs for which the
total size of core, arm and leg is divisible by 3: such a pair must be marked bad exactly when the
leg absorbs no bite that the core and the arm allow.

This settles coverings for a diagram with Durfee side `c` whose arm and leg are words and whose
size is divisible by 3: a covering exists exactly when its pair of states is not marked bad
(`small_tileable`). `Classification.lean` identifies the bad pairs with the exceptional classes
for partitions that satisfy conditions (a) and (b).
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- What a word leaves for the core: the sum of its letters mod 3, whether 1 and 2 occur, the
parity of the number of letters 3, the set `m` of masks the word absorbs, and the set `x` of
masks it absorbs when its first letter equals the side of the core and is lowered by one. -/
structure SmallState where
  rest : ℕ
  one : ℕ
  two : ℕ
  odd : ℕ
  m : ℕ
  x : ℕ

/-- Compare two states. -/
def SmallState.same (s t : SmallState) : Bool :=
  Nat.beq s.m t.m && Nat.beq s.x t.x && Nat.beq s.rest t.rest && Nat.beq s.one t.one &&
    Nat.beq s.two t.two && Nat.beq s.odd t.odd

/-- Put the letter `h` in front of a word. -/
def SmallState.next (T : Table) (c h : ℕ) (s : SmallState) : SmallState where
  rest := (s.rest+h) % 3
  one := bif Nat.beq h 1 then 1 else s.one
  two := bif Nat.beq h 2 then 1 else s.two
  odd := bif Nat.beq h 3 then 1 - s.odd else s.odd
  m := step T h s.m
  x := bif Nat.beq h c then step T (c-1) s.m else 0

/-- The state of the empty word. -/
def SmallState.start : SmallState := ⟨0,0,0,0,1,0⟩

/-- The height of column `j` of the `c × c` core once the cells in `q` are taken from its last
row. -/
def coreLetter (c q j : ℕ) : ℕ := bif q.testBit j then c-1 else c

/-- Sweep the core with bite `q`, given the state `A` of the arm. -/
def fits (T : Table) (c q : ℕ) (A : SmallState) : Bool :=
  Nat.testBit (((List.range (c-1)).map fun j => coreLetter c q (j+1)).foldr (step T)
    (bif q.testBit c then A.x else A.m)) (full (coreLetter c q 0))

/-- The set of bites `q` of the leg that the core and the arm allow. -/
def allowed (T : Table) (c : ℕ) (A : SmallState) : ℕ :=
  (List.range (2^(c+1))).foldr (fun q o => bif fits T c q A then 2^q ||| o else o) 0

/-- Go through every pair of an arm state `A` and a leg state `L`. When `c*c + A.rest + L.rest` is
zero modulo 3, that is, when the total size of core, arm and leg is divisible by 3, test that the
pair is bad exactly when the leg absorbs no bite that the core and the arm allow. -/
def pairsChecked (T : Table) (c : ℕ) (tab : List (List SmallState))
    (bad : ℕ → SmallState → ℕ → SmallState → Bool) : Bool :=
  (List.range (c+1)).all fun t => (tab.getD t []).all fun A =>
    (List.range (c+1)).all fun u => (tab.getD u []).all fun L =>
      !Nat.beq ((c*c + A.rest + L.rest) % 3) 0 ||
        (Nat.beq (allowed T c A &&& L.m) 0 == bad t A u L)

/-- Pairs without a covering for `c = 2`, among those with total size divisible by 3: one of the
words is `[1]`. -/
def bad2 (t : ℕ) (_ : SmallState) (u : ℕ) (_ : SmallState) : Bool := Nat.beq t 1 || Nat.beq u 1

/-- The three conditions on one word used in `bad3`. -/
def even3 (s : SmallState) : Bool := Nat.beq s.rest 0 && Nat.beq s.odd 0
@[inherit_doc even3]
def odd31 (s : SmallState) : Bool := Nat.beq s.one 1 && Nat.beq s.two 0 && Nat.beq s.odd 1
@[inherit_doc even3]
def low3 (t : ℕ) (s : SmallState) : Bool := Nat.ble t 2 && Nat.beq s.rest 2

/-- Pairs without a covering for `c = 3`, among those with total size divisible by 3. -/
def bad3 (t : ℕ) (A : SmallState) (u : ℕ) (L : SmallState) : Bool :=
  (Nat.beq u 0 && Nat.beq A.odd 0) || (Nat.beq t 0 && Nat.beq L.odd 0) ||
    (even3 A && even3 L) || (odd31 A && low3 u L) || (low3 t A && odd31 L)

/-- The condition on one word used in `bad4`. -/
def even31 (t : ℕ) (s : SmallState) : Bool :=
  Nat.ble t 3 && Nat.beq s.one 1 && Nat.beq s.two 0 && Nat.beq s.odd 0

/-- Pairs without a covering for `c = 4`, among those with total size divisible by 3. -/
def bad4 (t : ℕ) (A : SmallState) (u : ℕ) (L : SmallState) : Bool := even31 t A && even31 u L

/-- For heights up to 4, all masks inside the column and the sets they lead to. -/
def smallTable : Table :=
  [[(0, 1)],
    [(0, 8), (1, 1)],
    [(0, 6), (1, 72), (2, 8), (3, 1)],
    [(0, 24704), (1, 32788), (2, 32768), (3, 4160), (4, 6), (5, 72), (6, 8), (7, 1)],
    [(0, 2147485280), (1, 335562880), (2, 2176), (3, 1073742096), (4, 100687872), (5, 1207992320),
     (6, 134250496), (7, 16781312), (8, 24704), (9, 32788), (10, 32768), (11, 4160), (12, 6),
     (13, 72), (14, 8), (15, 1)]]

/-- States of words with letters at most 2, listed by first letter. -/
def tab2 : List (List SmallState) :=
  [[⟨0,0,0,0,1,0⟩],
    [⟨1,1,0,0,8,0⟩],
    [⟨2,0,1,0,6,8⟩, ⟨1,0,1,0,72,1⟩, ⟨0,0,1,0,1,0⟩, ⟨0,1,1,0,1,0⟩, ⟨2,1,1,0,6,8⟩, ⟨1,1,1,0,72,1⟩]]

/-- States of words with letters at most 3, listed by first letter. -/
def tab3 : List (List SmallState) :=
  [[⟨0,0,0,0,1,0⟩],
    [⟨1,1,0,0,8,0⟩],
    [⟨2,0,1,0,6,0⟩, ⟨1,0,1,0,72,0⟩, ⟨0,0,1,0,1,0⟩, ⟨0,1,1,0,1,0⟩, ⟨2,1,1,0,6,0⟩, ⟨1,1,1,0,72,0⟩],
    [⟨0,0,0,1,24704,6⟩, ⟨0,0,0,0,1,0⟩, ⟨2,0,1,1,32788,72⟩, ⟨2,0,1,0,32774,8⟩, ⟨1,0,1,1,4168,1⟩,
     ⟨1,0,1,0,4168,1⟩, ⟨0,0,1,1,24704,6⟩, ⟨0,0,1,0,1,0⟩, ⟨1,1,0,1,4160,1⟩, ⟨1,1,0,0,8,0⟩,
     ⟨0,1,1,1,24704,6⟩, ⟨0,1,1,0,1,0⟩, ⟨2,1,1,1,32788,72⟩, ⟨2,1,1,0,32774,8⟩, ⟨1,1,1,1,4168,1⟩,
     ⟨1,1,1,0,4168,1⟩]]

/-- States of words with letters at most 4, listed by first letter. -/
def tab4 : List (List SmallState) :=
  [[⟨0,0,0,0,1,0⟩],
    [⟨1,1,0,0,8,0⟩],
    [⟨2,0,1,0,6,0⟩, ⟨1,0,1,0,72,0⟩, ⟨0,0,1,0,1,0⟩, ⟨0,1,1,0,1,0⟩, ⟨2,1,1,0,6,0⟩, ⟨1,1,1,0,72,0⟩],
    [⟨0,0,0,1,24704,0⟩, ⟨0,0,0,0,1,0⟩, ⟨2,0,1,1,32788,0⟩, ⟨2,0,1,0,32774,0⟩, ⟨1,0,1,1,4168,0⟩,
     ⟨1,0,1,0,4168,0⟩, ⟨0,0,1,1,24704,0⟩, ⟨0,0,1,0,1,0⟩, ⟨1,1,0,1,4160,0⟩, ⟨1,1,0,0,8,0⟩,
     ⟨0,1,1,1,24704,0⟩, ⟨0,1,1,0,1,0⟩, ⟨2,1,1,1,32788,0⟩, ⟨2,1,1,0,32774,0⟩, ⟨1,1,1,1,4168,0⟩,
     ⟨1,1,1,0,4168,0⟩],
    [⟨1,0,0,0,2147485280,24704⟩, ⟨2,0,0,0,1207992340,72⟩, ⟨0,0,0,0,100690049,32774⟩,
     ⟨1,0,0,0,2164266600,24705⟩, ⟨2,0,0,0,1207992598,4168⟩, ⟨0,0,0,0,369125505,32790⟩,
     ⟨1,0,0,1,16781384,1⟩, ⟨2,0,0,1,1207992598,4168⟩, ⟨0,0,0,1,369125505,32790⟩,
     ⟨1,0,0,1,2164266600,24705⟩, ⟨0,0,1,0,335562880,32788⟩, ⟨1,0,1,0,16781384,1⟩,
     ⟨2,0,1,0,1207992598,4168⟩, ⟨0,0,1,0,369125505,32790⟩, ⟨1,0,1,0,2164266600,24705⟩,
     ⟨0,0,1,1,100690049,32774⟩, ⟨1,0,1,1,2164266600,24705⟩, ⟨2,0,1,1,1207992598,4168⟩,
     ⟨0,0,1,1,369125505,32790⟩, ⟨0,0,1,0,335562881,32788⟩, ⟨2,0,1,0,1207992592,4168⟩,
     ⟨0,0,1,0,100688001,6⟩, ⟨1,0,1,0,2147485280,24704⟩, ⟨2,0,1,0,1207992340,72⟩,
     ⟨0,0,1,0,100690049,32774⟩, ⟨1,0,1,1,16781384,1⟩, ⟨2,1,0,0,1073742096,4160⟩,
     ⟨0,1,0,0,100688000,6⟩, ⟨1,1,0,0,16781384,1⟩, ⟨2,1,0,0,1207992598,4168⟩,
     ⟨0,1,0,0,369125505,32790⟩, ⟨1,1,0,0,2164266600,24705⟩, ⟨2,1,0,1,134250502,8⟩,
     ⟨0,1,0,1,335562881,32788⟩, ⟨1,1,0,1,2164266600,24705⟩, ⟨2,1,0,1,1207992598,4168⟩,
     ⟨0,1,0,1,369125505,32790⟩, ⟨1,1,1,0,2147485280,24704⟩, ⟨2,1,1,0,1207992340,72⟩,
     ⟨0,1,1,0,100690049,32774⟩, ⟨1,1,1,0,2164266600,24705⟩, ⟨2,1,1,0,1207992598,4168⟩,
     ⟨0,1,1,0,369125505,32790⟩, ⟨1,1,1,1,16781384,1⟩, ⟨2,1,1,1,1207992598,4168⟩,
     ⟨0,1,1,1,369125505,32790⟩, ⟨1,1,1,1,2164266600,24705⟩, ⟨0,1,1,0,335562880,32788⟩,
     ⟨1,1,1,0,16781384,1⟩, ⟨0,1,1,1,100690049,32774⟩, ⟨0,1,1,0,335562881,32788⟩,
     ⟨2,1,1,0,1207992592,4168⟩, ⟨0,1,1,0,100688001,6⟩]]

theorem smallTable_sound : tableSound 5 smallTable = true := by decide +kernel
theorem smallTable_full : tableFull 5 4 smallTable = true := by decide +kernel

theorem tab2_closed :
    closed 2 (SmallState.next smallTable 2) SmallState.same tab2 = true := by decide +kernel
theorem tab2_pairs : pairsChecked smallTable 2 tab2 bad2 = true := by decide +kernel

theorem tab3_closed :
    closed 3 (SmallState.next smallTable 3) SmallState.same tab3 = true := by decide +kernel
theorem tab3_pairs : pairsChecked smallTable 3 tab3 bad3 = true := by decide +kernel

theorem tab4_closed :
    closed 4 (SmallState.next smallTable 4) SmallState.same tab4 = true := by decide +kernel
theorem tab4_pairs : pairsChecked smallTable 4 tab4 bad4 = true := by decide +kernel

end LTrominoTilingsOfYoungDiagrams
