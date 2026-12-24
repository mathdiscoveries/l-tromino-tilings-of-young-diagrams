/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Necessity

public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

private theorem hook_shape (rows : List ℕ) (part : IsPartition rows)
    (hook : rowLength rows 1 ≤ 1) (area : 3 ∣ rows.sum) (edge : BoundaryCondition rows) :
    rows = [2,1] := by
  obtain ⟨nonempty,sorted,pos⟩ := part
  obtain ⟨gap,ones⟩ := edge
  cases rows with
  | nil => contradiction
  | cons a tail =>
    have ha := pos a (by simp)
    cases tail with
    | nil =>
      change a ≤ 0 + 1 at gap
      simp at area
      omega
    | cons b rest =>
      change b ≤ 1 at hook
      change a ≤ b + 1 at gap
      have hb := pos b (by simp)
      have eq : b = 1 := by omega
      subst b
      cases rest with
      | nil =>
        simp at area
        have : a = 2 := by omega
        simp [this]
      | cons c rest =>
        have h := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
        have hc := pos c (by simp)
        have eq : c = 1 := by omega
        subst c
        rw [List.count_cons] at ones
        simp at ones
        omega

private theorem hook_tileable : Tileable (diagram [2,1]) :=
  ⟨{⟨0,0,.se⟩},by unfold IsTiling; decide +kernel⟩

private theorem hook_not_exceptional : ¬ Exceptional [2,1] := by
  rintro (one | two | ⟨a,b,_,shape⟩)
  · exact (show ¬ ExceptionalOne [2,1] by unfold ExceptionalOne; decide +kernel) one
  · exact (by decide : ¬ 4 ≤ [2,1].length) two.1
  · have len := congrArg List.length shape
    simp at len

/-- Proposition 4.1. For a nonempty partition with second row of length at most one, the diagram
is tileable exactly when the partition is `(2,1)`, and conditions (a), (b) and (c) hold together
exactly when it is `(2,1)`. -/
theorem hook_classification (rows : List ℕ) (part : IsPartition rows) (hook : rowLength rows 1 ≤ 1) :
    (Tileable (diagram rows) ↔ rows = [2,1]) ∧
    ((3 ∣ rows.sum ∧ BoundaryCondition rows ∧ ¬ Exceptional rows) ↔ rows = [2,1]) := by
  constructor
  · constructor
    · intro tiled
      obtain ⟨area,edge⟩ := necessary_conditions rows part tiled
      exact hook_shape rows part hook area edge
    · rintro rfl
      exact hook_tileable
  · constructor
    · rintro ⟨area,edge,_⟩
      exact hook_shape rows part hook area edge
    · rintro rfl
      exact ⟨by decide,by unfold BoundaryCondition; decide +kernel,hook_not_exceptional⟩

end LTrominoTilingsOfYoungDiagrams
