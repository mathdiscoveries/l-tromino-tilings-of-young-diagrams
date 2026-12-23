/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams

public section
set_option autoImplicit false
namespace LTrominoTilingsOfYoungDiagrams.Sanity

theorem missing_second_part : rowLength [3] 1 = 0 := rfl

theorem one_row_fails_boundary : ¬ BoundaryCondition [3] := by
  unfold BoundaryCondition
  decide +kernel

theorem hook_meets_boundary : BoundaryCondition [2,1] := by
  unfold BoundaryCondition
  decide +kernel

theorem hook_partition : IsPartition [2,1] := by
  unfold IsPartition
  decide +kernel

theorem five_square_partition : IsPartition [5,5,5,5,5] ∧ 5 ≤ rowLength [5,5,5,5,5] 4 := by
  unfold IsPartition
  decide +kernel

theorem three_square_exceptional : IsPartition [3,3,3] ∧ Exceptional [3,3,3] := by
  exact ⟨by unfold IsPartition; decide +kernel, Or.inl (Or.inl ⟨rfl,rfl⟩)⟩

@[expose] def upperTile : Tile := ⟨0,0,.se⟩
@[expose] def lowerTile : Tile := ⟨1,0,.nw⟩
@[expose] def rectangleTiles : Finset Tile := {upperTile, lowerTile}

theorem rectangle_tiling : IsTiling rectangleTiles (diagram [2,2,2]) := by
  unfold IsTiling
  decide +kernel

private theorem rectangle_column {j : ℕ} (hj : j = 1 ∨ j = 2) (r : ℕ) :
    (r,j) ∈ diagram [2,2,2] ↔ 1 ≤ r ∧ r ≤ 3 := by
  have rect : diagram [2,2,2] = ({1,2,3} : Finset ℕ).product {1,2} := by decide +kernel
  rw [rect]
  constructor
  · intro h
    have hh := (Finset.mem_product.mp h).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  · intro h
    exact Finset.mem_product.mpr
      ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega,
       by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj⟩

theorem closed_cut_witness :
    ∃ region : Region, ∃ tiles : Finset Tile, ∃ j toward away : ℕ,
      IsTiling tiles region ∧ OppositeNeighbours j toward away ∧
      (∀ r, (r,j) ∈ region ↔ 1 ≤ r ∧ r ≤ 3) ∧ (4,toward) ∉ region ∧
      ∀ t ∈ tiles, MeetsColumn t j → ¬ MeetsColumn t away := by
  refine ⟨_, _, 1, 2, 0, rectangle_tiling, by unfold OppositeNeighbours; decide,
    rectangle_column (Or.inl rfl), by decide, ?_⟩
  intro t ht _ hit
  obtain ⟨r, hr⟩ := hit
  simp only [rectangleTiles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp [upperTile, lowerTile, Tile.cells] at hr

/-- Without the no-crossing hypothesis the same rectangle contradicts the cut
at column two, with column three chosen as its neighbour. -/
theorem unguarded_cut_counterexample :
    Tileable (diagram [2,2,2]) ∧ OppositeNeighbours 2 3 1 ∧
    (∀ r : ℕ, (r,2) ∈ diagram [2,2,2] ↔ 1 ≤ r ∧ r ≤ 3) ∧
    (4,3) ∉ diagram [2,2,2] ∧ (1,3) ∉ diagram [2,2,2] ∧
    ∃ t ∈ rectangleTiles, MeetsColumn t 2 ∧ MeetsColumn t 1 := by
  refine ⟨⟨_, rectangle_tiling⟩, by unfold OppositeNeighbours; decide,
    rectangle_column (Or.inr rfl), by decide, by decide, upperTile, by decide, ?_, ?_⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

theorem cut_without_closed_is_false :
    ¬ (∀ (region : Region) (tiles : Finset Tile) (j toward away : ℕ),
      IsTiling tiles region → OppositeNeighbours j toward away →
      (∀ r : ℕ, (r,j) ∈ region ↔ 1 ≤ r ∧ r ≤ 3) → (4,toward) ∉ region →
      ∀ r : ℕ, 1 ≤ r → r ≤ 3 → (r,toward) ∈ region) := by
  intro unrestricted
  obtain ⟨_, neighbours, col, fourth, missing, _⟩ := unguarded_cut_counterexample
  exact missing (unrestricted _ _ _ _ _ rectangle_tiling neighbours col fourth 1 (by decide) (by decide))

theorem increasing_rows_rejected : ¬ IsPartition [1,2] := by unfold IsPartition; decide +kernel

theorem class_examples : B0 (5,4,3) ∧ B1 (5,4,4) ∧ B2 (5,3,3) := by
  unfold B0 B1 B2
  decide +kernel

theorem b0_even_base : ¬ B0 (4,4,4) := by unfold B0; decide +kernel
theorem b1_odd_base : ¬ B1 (4,3,3) := by unfold B1; decide +kernel
theorem b2_wrong_residue : ¬ B2 (4,3,3) := by unfold B2; decide +kernel

theorem exception_examples :
    ExceptionalOne [3,3,3] ∧ ExceptionalTwo [5,4,3,2,1] ∧ ExceptionalThree [5,4,4,4,1] := by
  refine ⟨Or.inl ⟨rfl,rfl⟩, ?_, ⟨1,0,by decide,rfl⟩⟩
  unfold ExceptionalTwo B0 B1 B2
  decide +kernel

theorem first_exception_misses_hook : ¬ ExceptionalOne [2,1] := by unfold ExceptionalOne; decide +kernel
theorem dog_ear_outside_second : ¬ ExceptionalTwo [4,4,4,3] := by
  unfold ExceptionalTwo B0 B1 B2
  decide +kernel

theorem hook_outside_third : ¬ ExceptionalThree [2,1] := by
  rintro ⟨a,b,ha,h⟩
  have lengths := congrArg List.length h
  simp at lengths

theorem hook_outside_exceptions : ¬ Exceptional [2,1] := by
  rintro (one | two | three)
  · exact first_exception_misses_hook one
  · exact (show ¬ ExceptionalTwo [2,1] by unfold ExceptionalTwo; intro h; exact (by decide : ¬ 4 ≤ [2,1].length) h.1) two
  · exact hook_outside_third three

theorem column_two_has_two_cells : columnHeight [3,2,1] 2 = 2 := rfl
theorem column_three_has_fewer_cells : columnHeight [3,2,1] 3 ≠ 2 := by decide
theorem first_row_present : rowLength [3] 0 ≠ 0 := by decide

theorem upper_tile_cell : (2,1) ∈ Tile.cells upperTile := by decide
theorem upper_tile_missing_corner : (2,2) ∉ Tile.cells upperTile := by decide
theorem hook_cells : diagram [2,1] = upperTile.cells := by decide +kernel
theorem hook_excludes_lower_corner : (2,2) ∉ diagram [2,1] := by decide +kernel
theorem empty_tiling_misses_hook : ¬ IsTiling ∅ (diagram [2,1]) := by unfold IsTiling; decide +kernel

theorem one_row_cannot_be_tiled : ¬ Tileable (diagram [3]) := by
  rintro ⟨ts,_,cover⟩
  have pt : (1,1) ∈ ts.biUnion Tile.cells := cover ▸ (by decide : (1,1) ∈ diagram [3])
  obtain ⟨⟨a,b,m⟩, ht, _⟩ := Finset.mem_biUnion.mp pt
  have bound : (Tile.mk a b m).cells ⊆ diagram [3] :=
    cover ▸ Finset.subset_biUnion_of_mem Tile.cells ht
  have bottom : ∃ c, (a+2,c) ∈ (Tile.mk a b m).cells := by
    cases m
    · exact ⟨b+1, by simp [Tile.cells]⟩
    · exact ⟨b+1, by simp [Tile.cells]⟩
    · exact ⟨b+2, by simp [Tile.cells]⟩
    · exact ⟨b+1, by simp [Tile.cells]⟩
  obtain ⟨c, hc⟩ := bottom
  have impossible := bound hc
  simp [diagram, rowLength, Finset.mem_image, Prod.ext_iff] at impossible

theorem durfee_of_three_square : durfeeSide [3,3,3] = 3 := by decide +kernel
theorem durfee_of_five_square : durfeeSide [5,5,5,5,5] = 5 := by decide +kernel
theorem durfee_of_staircase : durfeeSide [5,4,3,2,1] = 3 := by decide +kernel
theorem three_square_lacks_side_four : durfeeSide [3,3,3] ≠ 4 := by decide +kernel

/-- The Durfee bound fails without the hypothesis that the partition is exceptional. -/
theorem durfee_bound_needs_exceptional :
    ∃ rows : List ℕ, IsPartition rows ∧ ¬ durfeeSide rows ≤ 4 :=
  ⟨[5,5,5,5,5], five_square_partition.1, by rw [durfee_of_five_square]; decide⟩

theorem empty_list_not_partition : ¬ IsPartition [] := fun h => h.1 rfl

theorem hook_tileable : Tileable (diagram [2,1]) :=
  ⟨{upperTile}, by unfold IsTiling; decide +kernel⟩

theorem necessary_conditions_nonvacuous :
    ∃ (rows : List ℕ) (_ : IsPartition rows) (_ : Tileable (diagram rows)), True :=
  ⟨[2,1], hook_partition, hook_tileable, trivial⟩

theorem hook_classification_nonvacuous :
    ∃ (rows : List ℕ) (_ : IsPartition rows) (_ : rowLength rows 1 ≤ 1), True :=
  ⟨[2,1], hook_partition, by decide, trivial⟩

theorem classification_nonvacuous :
    ∃ (rows : List ℕ) (_ : IsPartition rows), True := ⟨[2,1], hook_partition, trivial⟩

theorem five_square_nonvacuous :
    ∃ (rows : List ℕ) (_ : IsPartition rows) (_ : 5 ≤ rowLength rows 4), True := ⟨[5,5,5,5,5], five_square_partition.1, five_square_partition.2, trivial⟩

theorem exceptional_bound_nonvacuous :
    ∃ (rows : List ℕ) (_ : IsPartition rows) (_ : Exceptional rows), True := ⟨[3,3,3], three_square_exceptional.1, three_square_exceptional.2, trivial⟩

theorem exposed_column_nonvacuous :
    ∃ (s : Region) (ts : Finset Tile) (j toward away : ℕ)
      (_ : IsTiling ts s) (_ : OppositeNeighbours j toward away)
      (_ : ∀ r : ℕ, (r,j) ∈ s ↔ 1 ≤ r ∧ r ≤ 3) (_ : (4,toward) ∉ s)
      (_ : ∀ t ∈ ts, MeetsColumn t j → ¬ MeetsColumn t away)
      (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 3), True := by
  obtain ⟨s, ts, j, toward, away, h, adj, col, empty, closed⟩ := closed_cut_witness
  exact ⟨s, ts, j, toward, away, h, adj, col, empty, closed, 1, by decide, by decide, trivial⟩

/-! ## Covers and masks -/

theorem hook_covered : Covered (fun i j => j < rowLength [2,1] i) :=
  (tileable_iff _).mp hook_tileable
theorem one_row_not_covered : ¬ Covered (fun i j => j < rowLength [3] i) := fun h =>
  one_row_cannot_be_tiled ((tileable_iff _).mpr h)

/-! ## The main theorems on examples -/

/-- `(6,5,5,5,5,1)` has 27 cells, contains the 5 × 5 square and meets the boundary condition. -/
theorem five_square_example : Tileable (diagram [6,5,5,5,5,1]) :=
  (five_square _ (by unfold IsPartition; decide +kernel) (by decide +kernel)).mpr
    ⟨by decide +kernel, by unfold BoundaryCondition; decide +kernel⟩

/-- `(7,5,5,5,5)` has 27 cells, but its first row is too long. -/
theorem five_square_long_row : ¬ Tileable (diagram [7,5,5,5,5]) := fun h =>
  absurd ((five_square _ (by unfold IsPartition; decide +kernel) (by decide +kernel)).mp h).2
    (by unfold BoundaryCondition; decide +kernel)

/-- `λ₅ ≥ 5` cannot be dropped from the five-square theorem: the 3 × 3 square meets the other
two conditions and is not tileable. -/
theorem five_square_needs_large : ¬ Tileable (diagram [3,3,3]) ∧ 3 ∣ [3,3,3].sum ∧
    BoundaryCondition [3,3,3] :=
  ⟨fun h => ((classification _ three_square_exceptional.1).mp h).2.2 three_square_exceptional.2,
    by decide +kernel, by unfold BoundaryCondition; decide +kernel⟩

end LTrominoTilingsOfYoungDiagrams.Sanity
