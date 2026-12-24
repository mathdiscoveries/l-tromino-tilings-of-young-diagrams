/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Diagram

public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- The tile has a cell in column `j`. -/
@[expose] def MeetsColumn (t : Tile) (j : ℕ) : Prop := ∃ r : ℕ, (r,j) ∈ t.cells

/-- Columns `toward` and `away` are the two neighbours of column `j`. Column 0, which holds no
cell, can serve as the outer neighbour of column 1. -/
@[expose] def OppositeNeighbours (j toward away : ℕ) : Prop :=
  0 < j ∧ 0 < toward ∧
    ((away+1 = j ∧ j+1 = toward) ∨ (toward+1 = j ∧ j+1 = away))

private theorem cell_bounds {t : Tile} {r c : ℕ} (h : (r,c) ∈ t.cells) :
    (r = t.row+1 ∨ r = t.row+2) ∧ (c = t.col+1 ∨ c = t.col+2) := by
  rcases t with ⟨a,b,m⟩
  cases m <;> simp [Tile.cells, Prod.ext_iff] at h ⊢ <;> omega

private theorem has_bottom (t : Tile) : ∃ c, (t.row+2,c) ∈ t.cells := by
  rcases t with ⟨a,b,m⟩
  cases m
  · exact ⟨b+1, by simp [Tile.cells]⟩
  · exact ⟨b+1, by simp [Tile.cells]⟩
  · exact ⟨b+2, by simp [Tile.cells]⟩
  · exact ⟨b+1, by simp [Tile.cells]⟩

theorem Tile.card_cells (t : Tile) : t.cells.card = 3 := by
  rcases t with ⟨a,b,m⟩
  cases m <;> simp [Tile.cells, Prod.ext_iff]

private theorem inside {ts : Finset Tile} {s : Region} (tiling : IsTiling ts s)
    {t : Tile} (ht : t ∈ ts) : t.cells ⊆ s := by
  rw [← tiling.2]
  exact Finset.subset_biUnion_of_mem Tile.cells ht

private theorem covering {ts : Finset Tile} {s : Region} (tiling : IsTiling ts s)
    {x : Cell} (hx : x ∈ s) : ∃ t ∈ ts, x ∈ t.cells := by
  rw [← tiling.2] at hx
  exact Finset.mem_biUnion.mp hx

/-- If a tiled region has a cell in row 1 and column `j`, it has a cell in row 2 and some column `c`
with `j ≤ c+1`. -/
theorem IsTiling.next_row_at_top {tiles : Finset Tile} {region : Region}
    (tiling : IsTiling tiles region) {j : ℕ} (point : (1,j) ∈ region) :
    ∃ c, (2,c) ∈ region ∧ j ≤ c+1 := by
  obtain ⟨t,ht,top⟩ := covering tiling point
  obtain ⟨c,bottom⟩ := has_bottom t
  obtain ⟨top_row,top_col⟩ := cell_bounds top
  have bottom_col := (cell_bounds bottom).2
  have anchor : t.row+2 = 2 := by omega
  exact ⟨c,anchor ▸ inside tiling ht bottom,by omega⟩

private theorem eq_of_shared_cell {tiles : Finset Tile} {region : Region}
    (tiling : IsTiling tiles region) {t u : Tile} (ht : t ∈ tiles) (hu : u ∈ tiles)
    {x : Cell} (xt : x ∈ t.cells) (xu : x ∈ u.cells) : t = u := by
  by_contra different
  exact Finset.disjoint_left.mp (tiling.1 t ht u hu different) xt xu

/-- Exactly two tiles meet the exposed column, and together they fill its two-column window. -/
theorem exposed_column_pair (region : Region) (tiles : Finset Tile) (j toward away : ℕ)
    (tiling : IsTiling tiles region) (adjacent : OppositeNeighbours j toward away)
    (column : ∀ r : ℕ, (r,j) ∈ region ↔ 1 ≤ r ∧ r ≤ 3) (fourth : (4,toward) ∉ region)
    (closed : ∀ t ∈ tiles, MeetsColumn t j → ¬ MeetsColumn t away) :
    ∃ t ∈ tiles, ∃ u ∈ tiles, t ≠ u ∧
      t.cells ∪ u.cells = ({1,2,3} : Finset ℕ).product {j,toward} ∧
      ∀ v ∈ tiles, MeetsColumn v j ↔ v = t ∨ v = u := by
  obtain ⟨_, _, sides⟩ := adjacent
  have different : j ≠ toward := by rcases sides with h | h <;> omega
  let window : Region := ({1,2,3} : Finset ℕ).product {j,toward}
  have in_window {t : Tile} (ht : t ∈ tiles) (touch : MeetsColumn t j) : t.cells ⊆ window := by
    obtain ⟨r, hr⟩ := touch
    have start := cell_bounds hr
    have top := (column r).mp (inside tiling ht hr)
    have cols {a b : ℕ} (h : (a,b) ∈ t.cells) : b = j ∨ b = toward := by
      have ab := (cell_bounds h).2
      have other : b ≠ away := by
        rintro rfl
        exact closed t ht ⟨r,hr⟩ ⟨a,h⟩
      rcases sides with s | s <;> omega
    have bottom : t.row+2 ≤ 3 := by
      by_contra! large
      have eq : t.row+2 = 4 := by omega
      obtain ⟨c,hc⟩ := has_bottom t
      have hc' := inside tiling ht hc
      rcases cols hc with rfl | rfl
      · have impossible := (column _).mp hc'
        omega
      · exact fourth (eq ▸ hc')
    rintro ⟨a,b⟩ h
    have rows := (cell_bounds h).1
    apply Finset.mem_product.mpr
    exact ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega,
           by simpa only [Finset.mem_insert, Finset.mem_singleton] using cols h⟩
  obtain ⟨t, ht, h1⟩ := covering tiling ((column 1).mpr (by decide))
  obtain ⟨u, hu, h3⟩ := covering tiling ((column 3).mpr (by decide))
  have ne : t ≠ u := by
    rintro rfl
    have a := (cell_bounds h1).1
    have b := (cell_bounds h3).1
    omega
  have sub : t.cells ∪ u.cells ⊆ window :=
    Finset.union_subset (in_window ht ⟨1,h1⟩) (in_window hu ⟨3,h3⟩)
  have equal : t.cells ∪ u.cells = window := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_union_of_disjoint (tiling.1 t ht u hu ne), Tile.card_cells, Tile.card_cells]
    simp [window, Finset.card_product, different]
  refine ⟨t, ht, u, hu, ne, equal, ?_⟩
  intro v hv
  constructor
  · rintro ⟨r,hr⟩
    have member := in_window hv ⟨r,hr⟩ hr
    rw [← equal, Finset.mem_union] at member
    rcases member with h | h
    · exact Or.inl (eq_of_shared_cell tiling hv ht hr h)
    · exact Or.inr (eq_of_shared_cell tiling hv hu hr h)
  · rintro (rfl | rfl)
    · exact ⟨1,h1⟩
    · exact ⟨3,h3⟩

/-- The adjacent column contains all three cells in the fixed tiling. -/
theorem exposed_column (region : Region) (tiles : Finset Tile) (j toward away : ℕ)
    (tiling : IsTiling tiles region) (adjacent : OppositeNeighbours j toward away)
    (column : ∀ r : ℕ, (r,j) ∈ region ↔ 1 ≤ r ∧ r ≤ 3) (fourth : (4,toward) ∉ region)
    (closed : ∀ t ∈ tiles, MeetsColumn t j → ¬ MeetsColumn t away) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 3 → (r,toward) ∈ region := by
  obtain ⟨t,ht,u,hu,_,equal,_⟩ :=
    exposed_column_pair region tiles j toward away tiling adjacent column fourth closed
  intro r pos bound
  have point : (r,toward) ∈ ({1,2,3} : Finset ℕ).product {j,toward} :=
    Finset.mem_product.mpr
      ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega, by simp⟩
  rw [← equal] at point
  exact Finset.union_subset (inside tiling ht) (inside tiling hu) point

/-- If the adjacent column ends at height three, the same tiling cannot
cross its far edge. This supplies the premise for the next cut. -/
theorem exposed_column_closes_far_edge (region : Region) (tiles : Finset Tile)
    (j toward away outside : ℕ) (tiling : IsTiling tiles region)
    (adjacent : OppositeNeighbours j toward away)
    (column : ∀ r : ℕ, (r,j) ∈ region ↔ 1 ≤ r ∧ r ≤ 3)
    (cap : ∀ r : ℕ, (r,toward) ∈ region → 1 ≤ r ∧ r ≤ 3)
    (closed : ∀ t ∈ tiles, MeetsColumn t j → ¬ MeetsColumn t away)
    (outside_j : outside ≠ j) (outside_toward : outside ≠ toward) :
    ∀ t ∈ tiles, MeetsColumn t toward → ¬ MeetsColumn t outside := by
  have fourth : (4,toward) ∉ region := fun h => by have := cap 4 h; omega
  obtain ⟨t,ht,u,hu,_,equal,_⟩ :=
    exposed_column_pair region tiles j toward away tiling adjacent column fourth closed
  intro v hv touch crossing
  obtain ⟨r,hr⟩ := touch
  obtain ⟨s,hs⟩ := crossing
  have bound := cap r (inside tiling hv hr)
  have member : (r,toward) ∈ t.cells ∪ u.cells := by
    rw [equal]
    exact Finset.mem_product.mpr
      ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega, by simp⟩
  have far : (s,outside) ∈ t.cells ∪ u.cells := by
    rcases Finset.mem_union.mp member with h | h
    · exact Finset.mem_union_left _ (eq_of_shared_cell tiling hv ht hr h ▸ hs)
    · exact Finset.mem_union_right _ (eq_of_shared_cell tiling hv hu hr h ▸ hs)
  rw [equal] at far
  simpa [outside_j, outside_toward] using (Finset.mem_product.mp far).2

theorem single_three_untileable : ¬ Tileable (diagram [3]) := by
  rintro ⟨ts,tiling⟩
  obtain ⟨t, ht, _⟩ := covering tiling (show (1,1) ∈ diagram [3] by decide)
  obtain ⟨c, h⟩ := has_bottom t
  have wrong := inside tiling ht h
  simp [diagram, rowLength, Finset.mem_image, Prod.ext_iff] at wrong

end LTrominoTilingsOfYoungDiagrams
