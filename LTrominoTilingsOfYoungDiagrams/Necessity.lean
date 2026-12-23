/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.ThreeRows
public import LTrominoTilingsOfYoungDiagrams.Transpose
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD

public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

private theorem sum_row_lengths (rows : List ℕ) :
    ∑ i ∈ Finset.range rows.length, rowLength rows i = rows.sum := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simpa [rowLength, Nat.add_comm] using congrArg (fun n => n + a) ih

/-- The number of diagram cells equals the sum of the listed row lengths. -/
theorem diagram_card (rows : List ℕ) : (diagram rows).card = rows.sum := by
  unfold diagram
  rw [Finset.card_biUnion]
  · rw [← sum_row_lengths]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (by
      intro x y eq
      exact Nat.succ.inj (congrArg Prod.snd eq)), Finset.card_range]
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,_,eq⟩ := Finset.mem_image.mp hy
    exact ne (Nat.succ.inj (congrArg Prod.fst eq)).symm

theorem IsTiling.area {tiles : Finset Tile} {region : Region}
    (tiling : IsTiling tiles region) : region.card = 3 * tiles.card := by
  rw [← tiling.2, Finset.card_biUnion]
  · rw [Finset.sum_const_nat fun t _ => t.card_cells, Nat.mul_comm]
  · intro t ht u hu ne
    exact tiling.1 t ht u hu ne

/-- A row of width at least two leaves all rows of length one strictly below it. -/
private theorem count_ones_below (rows : List ℕ) (sorted : rows.Pairwise (· ≥ ·))
    (i : ℕ) (valid : i < rows.length) (wide : 2 ≤ rows[i]) :
    rows.count 1 + (i+1) ≤ rows.length := by
  induction rows generalizing i with
  | nil => simp at valid
  | cons a rows ih =>
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp sorted
    cases i with
    | zero =>
      change 2 ≤ a at wide
      have ne : a ≠ 1 := by omega
      simpa [List.count_cons_of_ne ne] using Nat.succ_le_succ (List.count_le_length (a := 1) (l := rows))
    | succ i =>
      have below : i < rows.length := Nat.lt_of_succ_lt_succ valid
      change 2 ≤ rows[i] at wide
      have upper := top _ (List.getElem_mem below)
      have ne : a ≠ 1 := by omega
      have count := ih rest i below wide
      rw [List.count_cons_of_ne ne, List.length_cons]
      omega

/-- Proposition 1.1 (C1). Every tileable partition satisfies the area and
boundary conditions, with zero as the length of an absent second row. -/
theorem necessary_conditions (rows : List ℕ) (part : IsPartition rows)
    (tileable : Tileable (diagram rows)) : 3 ∣ rows.sum ∧ BoundaryCondition rows := by
  obtain ⟨ts,tiling⟩ := tileable
  obtain ⟨nonempty,sorted,positive⟩ := part
  have len : 0 < rows.length := List.length_pos_iff.mpr nonempty
  have first : (1,rowLength rows 0) ∈ diagram rows := by
    apply (mem_diagram_iff rows _ _).mpr
    rw [rowLength,List.getD_eq_getElem rows 0 len]
    exact ⟨0,len,rfl,positive _ (List.getElem_mem len),le_rfl⟩
  obtain ⟨col,point,reach⟩ := tiling.next_row_at_top first
  obtain ⟨i,hi,eq,_,width⟩ := (mem_diagram_iff rows 2 col).mp point
  have row_two : i = 1 := by omega
  subst i
  have top_gap : rowLength rows 0 ≤ rowLength rows 1 + 1 := by
    change rowLength rows 0 ≤ rows.getD 1 0 + 1
    rw [List.getD_eq_getElem rows 0 hi]
    omega
  have last : rows.length-1 < rows.length := by omega
  have foot : (rows.length,1) ∈ diagram rows := by
    apply (mem_diagram_iff rows _ _).mpr
    exact ⟨_,last,by omega,le_rfl,positive _ (List.getElem_mem last)⟩
  have swapped := (mem_transpose_region (diagram rows) (1,rows.length)).mpr foot
  obtain ⟨row,transposed,near⟩ := (transpose_tiling tiling).next_row_at_top swapped
  have in_rows := (mem_transpose_region (diagram rows) (2,row)).mp transposed
  obtain ⟨k,hk,place,_,wide⟩ := (mem_diagram_iff rows row 2).mp in_rows
  have few := count_ones_below rows sorted k hk wide
  refine ⟨⟨ts.card,?_⟩,top_gap,by omega⟩
  rw [← diagram_card, tiling.area]

end LTrominoTilingsOfYoungDiagrams
