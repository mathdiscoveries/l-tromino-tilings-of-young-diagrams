/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.ThreeRows
public import LTrominoTilingsOfYoungDiagrams.Transpose

public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- In a decreasing diagram of width at most three, all full rows come first. -/
private theorem full_rows_first (rows : List ℕ) (sorted : rows.Pairwise (· ≥ ·))
    (width : ∀ n ∈ rows, n ≤ 3) :
    ∃ tail, rows = List.replicate (rows.count 3) 3 ++ tail ∧ ∀ n ∈ tail, n < 3 := by
  induction rows with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a rest ih =>
    obtain ⟨le,ordered⟩ := List.pairwise_cons.mp sorted
    by_cases eq : a = 3
    · subst a
      obtain ⟨tail,split,small⟩ := ih ordered (fun n hn => width n (List.mem_cons_of_mem _ hn))
      exact ⟨tail,by simpa [List.replicate_succ] using congrArg (List.cons 3) split,small⟩
    · have top := width a (by simp)
      have small : ∀ n ∈ a :: rest, n < 3 := by
        intro n hn
        rcases List.mem_cons.mp hn with rfl | h
        · omega
        · have := le n h; omega
      have absent : 3 ∉ a :: rest := fun h => (Nat.lt_irrefl 3) (small 3 h)
      exact ⟨a::rest,by simp [List.count_eq_zero_of_not_mem absent],small⟩

/-- Transpose the tiling and propagate the same cut along the full rows. -/
private theorem odd_full_rows_untileable (n : ℕ) (tail : List ℕ)
    (short : ∀ v ∈ tail, v < 3) (odd : n % 2 = 1) :
    ¬ Tileable (diagram (List.replicate n 3 ++ tail)) := by
  let rows := List.replicate n 3 ++ tail
  rintro ⟨ts,tiling⟩
  have bounded (i : ℕ) (hi : i < rows.length) : rows[i] ≤ 3 := by
    change (List.replicate n 3 ++ tail)[i] ≤ 3
    by_cases h : i < (List.replicate n 3).length
    · simp [List.getElem_append_left h]
    · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      exact Nat.le_of_lt (short _ (List.getElem_mem _))
  have in_swap (r j : ℕ) :
      (r,j) ∈ (diagram rows).image Prod.swap ↔
      ∃ i, ∃ hi : i < rows.length, j = i+1 ∧ 1 ≤ r ∧ r ≤ rows[i] :=
    (mem_transpose_region _ _).trans (mem_diagram_iff rows j r)
  let k := n / 2
  have last : 2*k+1 = n := by dsimp [k]; omega
  have forced := odd_strip_forces_third_cell (transpose_tiling tiling)
    (fun r j h => by
      obtain ⟨i,hi,_,positive,below⟩ := (in_swap r j).mp h
      exact ⟨positive,below.trans (bounded i hi)⟩)
    (fun r h => by obtain ⟨i,_,e,_⟩ := (in_swap r 0).mp h; omega) k
    (fun j jpos jle r rpos rle => by
      have index : j-1 < (List.replicate n 3).length := by simp; omega
      have valid : j-1 < rows.length := by simp [rows]; omega
      apply (in_swap r j).mpr
      refine ⟨j-1,valid,by omega,rpos,?_⟩
      simpa [rows,List.getElem_append_left index] using rle)
  obtain ⟨i,hi,eq,_,size⟩ := (in_swap 3 (2*k+2)).mp forced
  have index : (List.replicate n 3).length ≤ i := by simp; omega
  change 3 ≤ (List.replicate n 3 ++ tail)[i] at size
  rw [List.getElem_append_right index] at size
  have place : i - (List.replicate n 3).length < tail.length := by
    simp [rows] at hi
    simp
    omega
  have small := short _ (List.getElem_mem place)
  omega

/-- Both clauses of exceptional family E1 forbid a tiling. -/
theorem exceptional_one_untileable (rows : List ℕ) (part : IsPartition rows)
    (exception : ExceptionalOne rows) : ¬ Tileable (diagram rows) := by
  rcases part with ⟨nonempty,sorted,_⟩
  rcases exception with ⟨len,odd⟩ | ⟨first,odd⟩
  · obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp len
    have ab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
    exact three_rows_odd_untileable a b c ab bc odd
  · have width : ∀ n ∈ rows, n ≤ 3 := by
      cases rows with
      | nil => contradiction
      | cons a rest =>
        change a = 3 at first
        intro n hn
        rcases List.mem_cons.mp hn with rfl | h
        · omega
        · have := (List.pairwise_cons.mp sorted).1 n h; omega
    obtain ⟨tail,split,small⟩ := full_rows_first rows sorted width
    simpa only [← split] using odd_full_rows_untileable (rows.count 3) tail small odd

end LTrominoTilingsOfYoungDiagrams
