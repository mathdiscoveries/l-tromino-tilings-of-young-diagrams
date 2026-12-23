/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Find

/-!
# Which Young diagrams can be tiled by L-trominoes

An L-tromino is a 2 × 2 square of unit cells with one cell removed. A partition
`λ = (λ₁ ≥ … ≥ λ_ℓ ≥ 1)` is the list `rows = [λ₁, …, λ_ℓ]`, and its size `n` is `rows.sum`.

* `classification`: the diagram is tileable exactly when 3 divides `n`, condition (b) holds and
  `λ` is not in one of three exceptional classes.
* `five_square`: if `λ₅ ≥ 5`, it is tileable exactly when 3 divides `n` and (b) holds.
* `exceptional_bound`: every exceptional partition has a Durfee square of side at most 4.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- A unit cell, given as (row, column). Rows are counted from the top and columns from the
left, both starting at 1. -/
abbrev Cell := ℕ × ℕ

/-- A finite set of cells. -/
abbrev Region := Finset Cell

/-- The part `λ_{index+1}`: list positions start at 0, so `rowLength rows 0` is `λ₁`.
Rows past the end of the list have length 0. -/
def rowLength (rows : List ℕ) (index : ℕ) : ℕ := rows.getD index 0

/-- `rows = [λ₁, …, λ_ℓ]` is a partition of a positive integer: at least one part, the parts
weakly decreasing, and every part positive. -/
def IsPartition (rows : List ℕ) : Prop :=
  rows ≠ [] ∧ rows.Pairwise (· ≥ ·) ∧ ∀ n ∈ rows, 0 < n

/-- The Young diagram `{(i, j) : 1 ≤ i ≤ ℓ, 1 ≤ j ≤ λ_i}`. -/
def diagram (rows : List ℕ) : Region :=
  (Finset.range rows.length).biUnion fun i =>
    (Finset.range (rowLength rows i)).image fun j => (i+1, j+1)

/-- The four corners of a 2 × 2 box: `n` is the upper row, `s` the lower row, `w` the left
column and `e` the right column. -/
inductive Corner where
  | nw | ne | sw | se
  deriving DecidableEq

/-- An L-tromino: the 2 × 2 box with rows `row+1`, `row+2` and columns `col+1`, `col+2`,
without the cell at the corner `missing`. -/
structure Tile where
  row : ℕ
  col : ℕ
  missing : Corner
  deriving DecidableEq

/-- The three cells of a tile. -/
def Tile.cells (t : Tile) : Region :=
  let r := t.row+1
  let c := t.col+1
  match t.missing with
  | .nw => {(r,c+1), (r+1,c), (r+1,c+1)}
  | .ne => {(r,c), (r+1,c), (r+1,c+1)}
  | .sw => {(r,c), (r,c+1), (r+1,c+1)}
  | .se => {(r,c), (r,c+1), (r+1,c)}

/-- Distinct tiles are disjoint and together the tiles cover exactly the region. -/
def IsTiling (tiles : Finset Tile) (region : Region) : Prop :=
  (∀ t ∈ tiles, ∀ u ∈ tiles, t ≠ u → Disjoint t.cells u.cells) ∧
  tiles.biUnion Tile.cells = region

/-- The region has a tiling by L-trominoes, in any of the four orientations. -/
def Tileable (region : Region) : Prop := ∃ tiles, IsTiling tiles region

/-- Condition (b): `λ₁ ≤ λ₂ + 1`, and at most one part equals 1. For a single row `λ₂ = 0`,
so the first inequality reads `λ₁ ≤ 1`. -/
def BoundaryCondition (rows : List ℕ) : Prop :=
  rowLength rows 0 ≤ rowLength rows 1 + 1 ∧ rows.count 1 ≤ 1

/-- The column height `λ'_j`: the number of parts that are at least `j`. Here `j` starts
at 1, as in the usual notation. -/
def columnHeight (rows : List ℕ) (j : ℕ) : ℕ :=
  (rows.filter (fun width => j ≤ width)).length

/-- A triple `(p, q, r)`, read as `v.1 = p`, `v.2.1 = q`, `v.2.2 = r`. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- `p + q + r ≡ 0 (mod 3)` and `r` is odd. -/
def B0 (v : Triple) : Prop :=
  (v.1 + v.2.1 + v.2.2) % 3 = 0 ∧ v.2.2 % 2 = 1

/-- `p = q + 1`, `q = r` and `q` is even. -/
def B1 (v : Triple) : Prop :=
  v.1 = v.2.1+1 ∧ v.2.1 = v.2.2 ∧ v.2.1 % 2 = 0

/-- `r = 3` and `p + q ≡ 2 (mod 3)`. -/
def B2 (v : Triple) : Prop := v.2.2 = 3 ∧ (v.1 + v.2.1) % 3 = 2

/-- Class (E1): `ℓ = 3` and `λ₃` is odd, or `λ₁ = 3` and an odd number of parts equal 3. -/
def ExceptionalOne (rows : List ℕ) : Prop :=
  (rows.length = 3 ∧ rowLength rows 2 % 2 = 1) ∨
  (rowLength rows 0 = 3 ∧ rows.count 3 % 2 = 1)

/-- Class (E2): `ℓ ≥ 4`, `λ₁ ≥ 4`, `λ₃ ≥ 3 ≥ λ₄` and, with `a = (λ₁, λ₂, λ₃)` and
`l = (λ'₁, λ'₂, λ'₃)`, both triples lie in `B0`, or one lies in `B1` and the other in `B2`. -/
def ExceptionalTwo (rows : List ℕ) : Prop :=
  let a := (rowLength rows 0, rowLength rows 1, rowLength rows 2)
  let l := (columnHeight rows 1, columnHeight rows 2, columnHeight rows 3)
  4 ≤ rows.length ∧ 4 ≤ a.1 ∧ 3 ≤ a.2.2 ∧ rowLength rows 3 ≤ 3 ∧
    ((B0 a ∧ B0 l) ∨ (B1 a ∧ B2 l) ∨ (B2 a ∧ B1 l))

/-- Class (E3): `λ = (2a+3, 2a+2, 2a+2, 4, 3, …, 3, 1)` with `2b` parts equal to 3, where
`a ≥ 1` and `b ≥ 0`. -/
def ExceptionalThree (rows : List ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ rows = [2*a+3, 2*a+2, 2*a+2, 4] ++ List.replicate (2*b) 3 ++ [1]

/-- The partition lies in one of the three exceptional classes. Condition (c) is the negation. -/
def Exceptional (rows : List ℕ) : Prop :=
  ExceptionalOne rows ∨ ExceptionalTwo rows ∨ ExceptionalThree rows

/-- The side of the Durfee square: the largest `k` such that the first `k` rows all have
length at least `k`, that is, such that the `k × k` square fits in the diagram. Such a `k` is
at most the number of rows, which bounds the search. -/
def durfeeSide (rows : List ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∀ i < k, k ≤ rowLength rows i) rows.length

/-- The diagram of `λ` can be tiled by L-trominoes if and only if (a) 3 divides `n`, (b) holds,
and (c) `λ` is not exceptional. -/
theorem classification (rows : List ℕ) (part : IsPartition rows) :
    Tileable (diagram rows) ↔
      3 ∣ rows.sum ∧ BoundaryCondition rows ∧ ¬ Exceptional rows := by
  sorry

/-- If the diagram contains the 5 × 5 square, that is `λ₅ ≥ 5`, it can be tiled by L-trominoes
if and only if (a) and (b) hold. -/
theorem five_square (rows : List ℕ) (part : IsPartition rows) (large : 5 ≤ rowLength rows 4) :
    Tileable (diagram rows) ↔ 3 ∣ rows.sum ∧ BoundaryCondition rows := by
  sorry

/-- Every exceptional partition has a Durfee square of side at most 4. -/
theorem exceptional_bound (rows : List ℕ) (part : IsPartition rows)
    (exceptional : Exceptional rows) : durfeeSide rows ≤ 4 := by
  sorry

end LTrominoTilingsOfYoungDiagrams
