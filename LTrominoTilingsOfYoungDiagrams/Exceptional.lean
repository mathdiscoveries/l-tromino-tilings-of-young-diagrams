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

private theorem fifth_le (rows : List ℕ) (ordered : rows.Pairwise (· ≥ ·)) :
    rowLength rows 4 ≤ rowLength rows 0 ∧ rowLength rows 4 ≤ rowLength rows 3 := by
  match rows with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp [rowLength, List.getD]
  | a::b::c::d::e::rest =>
    have top := (List.pairwise_cons.mp ordered).1 e (by simp)
    have tail := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).2).2
    exact ⟨top,(List.pairwise_cons.mp tail).1 e (by simp)⟩

/-- In an exceptional partition the fifth part is less than 5. -/
theorem exceptional_fifth_row (rows : List ℕ) (part : IsPartition rows)
    (exceptional : Exceptional rows) :
    rowLength rows 4 < 5 := by
  obtain ⟨top, fourth⟩ := fifth_le rows part.2.1
  rcases exceptional with one | two | three
  · rcases one with ⟨len,_⟩ | ⟨head,_⟩
    · have beyond : rows.length ≤ 4 := by omega
      simp [rowLength, List.getD, List.getElem?_eq_none beyond]
    · omega
  · have short : rowLength rows 3 ≤ 3 := two.2.2.2.1
    omega
  · obtain ⟨a,b,_,rfl⟩ := three
    cases b <;> simp [rowLength, List.getD, Nat.mul_succ, List.replicate_succ]

/-- The Durfee square has side at least 5 exactly when `λ₅ ≥ 5`. -/
theorem five_le_durfeeSide_iff (rows : List ℕ) (part : IsPartition rows) :
    5 ≤ durfeeSide rows ↔ 5 ≤ rowLength rows 4 := by
  constructor
  · intro side
    have fits : ∀ i < durfeeSide rows, durfeeSide rows ≤ rowLength rows i := by
      unfold durfeeSide
      exact Nat.findGreatest_spec (P := fun k => ∀ i < k, k ≤ rowLength rows i)
        (Nat.zero_le rows.length) (by simp)
    have := fits 4 (by omega)
    omega
  · intro fifth
    unfold durfeeSide
    match rows, part.2.1, fifth with
    | a::b::c::d::e::rest, ordered, fifth =>
      have e5 : 5 ≤ e := fifth
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ordered
      obtain ⟨⟨_,_,_,ae,_⟩,⟨_,_,be,_⟩,⟨_,ce,_⟩,⟨de,_⟩,_⟩ := ordered
      apply Nat.le_findGreatest
      · simp
      · intro i hi
        match i, hi with
        | 0, _ => exact le_trans e5 ae
        | 1, _ => exact le_trans e5 be
        | 2, _ => exact le_trans e5 ce
        | 3, _ => exact le_trans e5 de
        | 4, _ => exact e5
    | [], _, fifth | [_], _, fifth | [_,_], _, fifth | [_,_,_], _, fifth
    | [_,_,_,_], _, fifth => simp [rowLength, List.getD] at fifth

/-- Every exceptional partition has a Durfee square of side at most 4. -/
theorem exceptional_bound (rows : List ℕ) (part : IsPartition rows)
    (exceptional : Exceptional rows) : durfeeSide rows ≤ 4 := by
  have fifth := exceptional_fifth_row rows part exceptional
  have link := five_le_durfeeSide_iff rows part
  omega

end LTrominoTilingsOfYoungDiagrams
