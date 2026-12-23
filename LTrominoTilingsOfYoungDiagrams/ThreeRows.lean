/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Cuts

import Mathlib.Data.List.GetD

public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- After an odd number of full columns of height three, the next column
must contain its third cell. Each successive pair closes the next cut. -/
theorem odd_strip_forces_third_cell {region : Region} {tiles : Finset Tile}
    (tiling : IsTiling tiles region)
    (height : ∀ r c, (r,c) ∈ region → 1 ≤ r ∧ r ≤ 3)
    (left_edge : ∀ r, (r,0) ∉ region) (k : ℕ)
    (full : ∀ j, 1 ≤ j → j ≤ 2*k+1 → ∀ r, 1 ≤ r → r ≤ 3 → (r,j) ∈ region) :
    (3,2*k+2) ∈ region := by
  have column (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 2*k+1) (r : ℕ) :
      (r,j) ∈ region ↔ 1 ≤ r ∧ r ≤ 3 :=
    ⟨height r j, fun h => full j lo hi r h.1 h.2⟩
  have wall (i : ℕ) (bound : i ≤ k) :
      ∀ t ∈ tiles, MeetsColumn t (2*i+1) → ¬ MeetsColumn t (2*i) := by
    induction i with
    | zero =>
      rintro t ht _ ⟨r,h⟩
      have covered := Finset.subset_biUnion_of_mem Tile.cells ht h
      rw [tiling.2] at covered
      exact left_edge r covered
    | succ i ih =>
      have next := exposed_column_closes_far_edge region tiles (2*i+1) (2*i+2)
        (2*i) (2*i+3) tiling (by unfold OppositeNeighbours; omega)
        (column _ (by omega) (by omega)) (fun r => height r _) (ih (by omega))
        (by omega) (by omega)
      intro t ht at_next at_prev
      exact next t ht at_prev at_next
  exact exposed_column region tiles (2*k+1) (2*k+2) (2*k) tiling
    (by unfold OppositeNeighbours; omega) (column _ (by omega) (by omega))
    (fun h => by have := height 4 _ h; omega) (wall k le_rfl) 3 (by decide) (by decide)

theorem mem_diagram_iff (rows : List ℕ) (r j : ℕ) :
    (r,j) ∈ diagram rows ↔ ∃ i, ∃ hi : i < rows.length,
      r = i+1 ∧ 1 ≤ j ∧ j ≤ rows[i] := by
  simp only [diagram, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,d,hd,hr,hj⟩
    rw [rowLength, List.getD_eq_getElem rows 0 hi] at hd
    exact ⟨i,hi,hr.symm,by omega,by omega⟩
  · rintro ⟨i,hi,hr,hpos,hj⟩
    refine ⟨i,hi,j-1,?_,hr.symm,by omega⟩
    rw [rowLength, List.getD_eq_getElem rows 0 hi]
    omega

private theorem three_row_cells (a b c r j : ℕ) :
    (r,j) ∈ diagram [a,b,c] ↔ 1 ≤ j ∧
      ((r = 1 ∧ j ≤ a) ∨ (r = 2 ∧ j ≤ b) ∨ (r = 3 ∧ j ≤ c)) := by
  rw [mem_diagram_iff]
  constructor
  · rintro ⟨i,hi,hr,hpos,hj⟩
    have sm : i < 3 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp_all
  · rintro ⟨hpos, h | h | h⟩
    · exact ⟨0,by simp,h.1,hpos,h.2⟩
    · exact ⟨1,by simp,h.1,hpos,h.2⟩
    · exact ⟨2,by simp,h.1,hpos,h.2⟩

/-- The first clause of E1. The rightmost full column is odd, and the
following column no longer has a third cell. -/
theorem three_rows_odd_untileable (a b c : ℕ) (ab : b ≤ a) (bc : c ≤ b)
    (odd : c % 2 = 1) : ¬ Tileable (diagram [a,b,c]) := by
  rintro ⟨tiles,tiling⟩
  let k := c / 2
  have last : 2*k+1 = c := by dsimp [k]; omega
  have forced := odd_strip_forces_third_cell tiling
    (fun r j h => by have := (three_row_cells a b c r j).mp h; omega)
    (fun r h => by have := (three_row_cells a b c r 0).mp h; omega) k
    (fun j jpos jle r rpos rle => by apply (three_row_cells a b c r j).mpr; omega)
  have bad := (three_row_cells a b c 3 (2*k+2)).mp forced
  omega

end LTrominoTilingsOfYoungDiagrams
