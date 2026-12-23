/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Diagram
import Mathlib.Data.Prod.Basic

public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

def Tile.transpose (t : Tile) : Tile :=
  ⟨t.col, t.row, match t.missing with
    | .nw => .nw | .ne => .sw | .sw => .ne | .se => .se⟩

theorem mem_transpose_region (s : Region) (p : Cell) :
    p ∈ s.image Prod.swap ↔ p.swap ∈ s := by
  simp [Finset.mem_image, Prod.swap_eq_iff_eq_swap]

theorem mem_transpose_tile (t : Tile) (p : Cell) :
    p ∈ t.transpose.cells ↔ p.swap ∈ t.cells := by
  rcases t with ⟨a,b,m⟩
  rcases p with ⟨r,c⟩
  cases m <;> simp [Tile.transpose, Tile.cells, Prod.ext_iff] <;> omega

theorem transpose_tiling {tiles : Finset Tile} {region : Region}
    (tiling : IsTiling tiles region) :
    IsTiling (tiles.image Tile.transpose) (region.image Prod.swap) := by
  constructor
  · intro t ht u hu ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.disjoint_left.mpr
    intro p pa pb
    exact Finset.disjoint_left.mp (tiling.1 a ha b hb (fun e => ne (congrArg _ e)))
      ((mem_transpose_tile a p).mp pa) ((mem_transpose_tile b p).mp pb)
  · ext p
    rw [mem_transpose_region, ← tiling.2]
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,hp⟩
      exact ⟨t,ht,(mem_transpose_tile t p).mp hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t.transpose,⟨t,ht,rfl⟩,(mem_transpose_tile t p).mpr hp⟩

end LTrominoTilingsOfYoungDiagrams
