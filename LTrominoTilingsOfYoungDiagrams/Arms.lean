/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Words
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Core, arm and leg of a Young diagram

Fix an `a × b` core. The arm holds the columns past the core and the leg the rows below it.
Suppose that the first row below the core has length at most `b`. If condition (b) holds, both
are words in the sense of `Word`. If `a ≥ 2`, a covering of the diagram splits along the last row
of the core into a covering of the leg with some cells of that row of the diagram and a covering
of the rest.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

theorem rowLength_cons_succ (x : ℕ) (rows : List ℕ) (i : ℕ) :
    rowLength (x::rows) (i+1) = rowLength rows i := rfl

theorem rowLength_drop (rows : List ℕ) (a i : ℕ) :
    rowLength (rows.drop a) i = rowLength rows (a+i) := by
  simp [rowLength, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem rowLength_mem {rows : List ℕ} {i : ℕ} (h : 0 < rowLength rows i) :
    i < rows.length ∧ rowLength rows i ∈ rows := by
  have l : i < rows.length := by
    by_contra no
    rw [rowLength, List.getD_eq_default _ _ (by omega)] at h
    omega
  refine ⟨l, ?_⟩
  rw [rowLength, List.getD_eq_getElem _ _ l]
  exact List.getElem_mem l

theorem rowLength_anti {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) {i k : ℕ} (le : i ≤ k) :
    rowLength rows k ≤ rowLength rows i := by
  by_cases hk : k < rows.length
  · rcases Nat.lt_or_ge i k with l | l
    · rw [rowLength, rowLength, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp sorted i k (by omega) hk l
    · rw [show i = k by omega]
  · rw [rowLength, List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem lt_columnHeight {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) (i j : ℕ) :
    i < columnHeight rows (j+1) ↔ j < rowLength rows i := by
  induction rows generalizing i with
  | nil => simp [columnHeight, rowLength]
  | cons x rows ih =>
    obtain ⟨top,sorted'⟩ := List.pairwise_cons.mp sorted
    by_cases h : j < x
    · have e : columnHeight (x::rows) (j+1) = columnHeight rows (j+1) + 1 := by
        unfold columnHeight
        rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega), List.length_cons]
      rw [e]
      cases i with
      | zero => simpa [rowLength] using h
      | succ i => rw [rowLength_cons_succ, ← ih sorted' i]; omega
    · have e : columnHeight (x::rows) (j+1) = 0 := by
        rw [columnHeight, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [decide_eq_true_eq]; omega
        · have := top y hy
          simp only [decide_eq_true_eq]
          omega
      have := rowLength_anti sorted (Nat.zero_le i)
      have : rowLength (x::rows) 0 = x := rfl
      omega

/-- The heights of the columns past the first `b`. -/
def arm (rows : List ℕ) (b : ℕ) : List ℕ :=
  (List.range (rowLength rows 0 - b)).map fun k => columnHeight rows (b+k+1)

/-- The cells of the arm are the cells of the diagram in columns past the first `b`. -/
theorem arm_cols {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) (b i j : ℕ) :
    Cols b ((arm rows b).map full) i j ↔ b ≤ j ∧ j < rowLength rows i := by
  rw [arm, List.map_map, cols_map_range]
  simp only [Function.comp, testBit_full, lt_columnHeight sorted]
  have := rowLength_anti sorted (Nat.zero_le i)
  constructor
  · rintro ⟨h,_,k⟩; exact ⟨h, by omega⟩
  · rintro ⟨h,k⟩; exact ⟨h, by omega, by omega⟩

/-- The cells of the leg, read with rows and columns exchanged. -/
theorem leg_cols (rows : List ℕ) (a i j : ℕ) :
    Cols a ((rows.drop a).map full) j i ↔ a ≤ i ∧ j < rowLength rows i := by
  unfold Cols
  have e : ((rows.drop a).map full).getD (i-a) 0 = full (rowLength (rows.drop a) (i-a)) :=
    List.getD_map (f := full) (d := 0) (l := rows.drop a) (n := i-a)
  rw [e, testBit_full, rowLength_drop]
  constructor
  · rintro ⟨h,k⟩; exact ⟨h, by rwa [show a+(i-a) = i by omega] at k⟩
  · rintro ⟨h,k⟩; exact ⟨h, by rwa [show a+(i-a) = i by omega]⟩

private theorem count_last (f : ℕ → ℕ) (N : ℕ) (h : ∀ k < N, f k = 1 → k+1 = N) :
    ((List.range N).map f).count 1 ≤ 1 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [List.range_succ, List.map_append, List.count_append]
    have : ((List.range N).map f).count 1 = 0 := by
      rw [List.count_eq_zero]
      intro m
      obtain ⟨k,hk,e⟩ := List.mem_map.mp m
      have hk := List.mem_range.mp hk
      have := h k (by omega) e
      omega
    rw [this, Nat.zero_add]
    exact le_trans List.count_le_length (by simp)

theorem arm_word {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) {a b : ℕ}
    (low : rowLength rows a ≤ b) (gap : rowLength rows 0 ≤ rowLength rows 1 + 1) :
    Word a (arm rows b) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold arm
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro x y l
    by_contra no
    have h := (lt_columnHeight sorted (columnHeight rows (b+x+1)) (b+y)).mp (by omega)
    have := (lt_columnHeight sorted (columnHeight rows (b+x+1)) (b+x)).mpr (by omega)
    omega
  · intro h m
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
    have hk := List.mem_range.mp hk
    have one := (lt_columnHeight sorted 0 (b+k)).mpr (by omega)
    refine ⟨by omega, ?_⟩
    by_contra no
    have := (lt_columnHeight sorted a (b+k)).mp (by omega)
    omega
  · apply count_last
    intro k hk e
    have := lt_columnHeight sorted 1 (b+k)
    omega

theorem leg_word {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) (pos : ∀ n ∈ rows, 0 < n)
    (ones : rows.count 1 ≤ 1) {a b : ℕ} (low : rowLength rows a ≤ b) :
    Word b (rows.drop a) := by
  have sub := List.drop_sublist a rows
  refine ⟨sorted.sublist sub, ?_, le_trans (sub.count_le 1) ones⟩
  intro h m
  refine ⟨pos h (sub.subset m), ?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have e : (rows.drop a)[i] = rowLength rows (a+i) := by
    rw [← rowLength_drop, rowLength, List.getD_eq_getElem _ _ hi]
  rw [e]
  exact le_trans (rowLength_anti sorted (Nat.le_add_right a i)) low

private theorem countP_range (N M : ℕ) :
    (List.range N).countP (fun k => decide (k < M)) = min N M := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : N < M
    · simp [h]; omega
    · simp [h]; omega

/-- A row of the core is as long as the core plus the number of taller arm columns. -/
theorem arm_countP {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) {b i : ℕ}
    (wide : b ≤ rowLength rows i) :
    b + (arm rows b).countP (fun h => decide (i < h)) = rowLength rows i := by
  have e : (arm rows b).countP (fun h => decide (i < h)) =
      (List.range (rowLength rows 0 - b)).countP (fun k => decide (k < rowLength rows i - b)) := by
    rw [arm, List.countP_map]
    apply List.countP_congr
    intro k _
    simp only [Function.comp, decide_eq_true_eq, lt_columnHeight sorted]
    omega
  have := rowLength_anti sorted (Nat.zero_le i)
  rw [e, countP_range]
  omega

private theorem sum_ite_lt (a h : ℕ) (le : h ≤ a) :
    ∑ i ∈ Finset.range a, (if i < h then 1 else 0) = h := by
  rw [Finset.sum_boole]
  have : (Finset.range a).filter (fun i => i < h) = Finset.range h := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [this]

theorem sum_letters {a : ℕ} (hs : List ℕ) (le : ∀ h ∈ hs, h ≤ a) :
    hs.sum = ∑ i ∈ Finset.range a, hs.countP (fun h => decide (i < h)) := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have := sum_ite_lt a h (le h List.mem_cons_self)
    simp only [List.countP_cons, decide_eq_true_eq]
    rw [Finset.sum_add_distrib, ← ih fun x m => le x (List.mem_cons_of_mem _ m), this,
      List.sum_cons, Nat.add_comm]

private theorem sum_drop (a : ℕ) : ∀ rows : List ℕ,
    rows.sum = ∑ i ∈ Finset.range a, rowLength rows i + (rows.drop a).sum := by
  induction a with
  | zero => simp
  | succ a ih =>
    intro rows
    cases rows with
    | nil => simp [rowLength]
    | cons x rows =>
      rw [Finset.sum_range_succ', List.sum_cons, List.drop_succ_cons, ih rows]
      simp only [rowLength_cons_succ]
      have : rowLength (x::rows) 0 = x := rfl
      omega

/-- The number of cells: core, arm and leg. -/
theorem sum_parts {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·)) {a b : ℕ}
    (wide : ∀ i < a, b ≤ rowLength rows i) (low : rowLength rows a ≤ b)
    (gap : rowLength rows 0 ≤ rowLength rows 1 + 1) :
    rows.sum = a*b + (arm rows b).sum + (rows.drop a).sum := by
  rw [sum_drop a rows, sum_letters (arm rows b) fun h m => ((arm_word sorted low gap).2.1 h m).2]
  congr 1
  rw [show a*b = ∑ i ∈ Finset.range a, b by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    (arm_countP sorted (wide i (Finset.mem_range.mp hi))).symm

/-- Cut a covering along row `a-1`. The leg tiles are those that start in row `a-1` or lower,
and `q` is the set of cells they use in that row. The cells of `U` in the first row are left
out of the region. -/
theorem glue {rows : List ℕ} {a b U : ℕ} (two : 2 ≤ a) (low : rowLength rows a ≤ b) :
    Covered (fun i j => j < rowLength rows i ∧ ¬ (i = 0 ∧ U.testBit j = true)) ↔
    ∃ q : ℕ, (∀ j, q.testBit j = true → j ≤ b ∧ j < rowLength rows (a-1)) ∧
      Covered (Cols (a-1) (q::(rows.drop a).map full)) ∧
      Covered (fun i j => i < a ∧ j < rowLength rows i ∧ ¬ (i = 0 ∧ U.testBit j = true) ∧
        ¬ (i = a-1 ∧ q.testBit j = true)) := by
  have leg : ∀ q i j, Cols (a-1) (q::(rows.drop a).map full) j i ↔
      (i = a-1 ∧ q.testBit j = true) ∨ (a ≤ i ∧ j < rowLength rows i) := by
    intro q i j
    rw [cols_cons, show a-1+1 = a by omega, leg_cols]
  constructor
  · intro h
    obtain ⟨A,B,left,right,apart,whole⟩ := CoveredBy.split h (fun t => a-1 ≤ t.row)
    have rowA : ∀ i j, A i j → a-1 ≤ i := by
      intro i j x
      obtain ⟨t,⟨_,tr⟩,tx,_⟩ := left.pick x
      have := Tile.has_bounds tx
      omega
    have rowB : ∀ i j, B i j → i < a := by
      intro i j x
      obtain ⟨t,⟨_,tr⟩,tx,_⟩ := right.pick x
      have := Tile.has_bounds tx
      omega
    have edge : ∀ j, A (a-1) j → j ≤ b := by
      intro j x
      obtain ⟨t,⟨_,tr⟩,tx,ins,_⟩ := left.pick x
      have tb := Tile.has_bounds tx
      obtain ⟨k,hk⟩ := t.has_next_row
      have kb := Tile.has_bounds hk
      have := ((whole _ _).mpr (Or.inl (ins _ _ hk))).1
      rw [show t.row+1 = a by omega] at this
      omega
    obtain ⟨q,hq⟩ := exists_submask (fun j => A (a-1) j) (full (b+1))
    simp only [testBit_full] at hq
    have hq : ∀ j, q.testBit j = true ↔ A (a-1) j := fun j =>
      (hq j).trans ⟨fun x => x.2, fun x => ⟨by have := edge j x; omega, x⟩⟩
    refine ⟨q, fun j x => ⟨edge j ((hq j).mp x), ((whole _ _).mpr (Or.inl ((hq j).mp x))).1⟩,
      ?_, ?_⟩
    · refine (Covered.transpose (left.mono fun _ _ => trivial)).congr fun j i => ?_
      rw [leg, hq]
      constructor
      · rintro (⟨rfl,x⟩ | ⟨x,y⟩)
        · exact x
        · refine ((whole i j).mp ⟨y, fun z => by omega⟩).resolve_right fun z => ?_
          have := rowB i j z
          omega
      · intro x
        have x : A i j := x
        have := rowA i j x
        by_cases e : i = a-1
        · subst e; exact Or.inl ⟨rfl,x⟩
        · exact Or.inr ⟨by omega, ((whole i j).mpr (Or.inl x)).1⟩
    · refine (right.mono fun _ _ => trivial).congr fun i j => ?_
      rw [hq]
      constructor
      · rintro ⟨x,y,z,w⟩
        refine ((whole i j).mp ⟨y,z⟩).resolve_left fun k => ?_
        have := rowA i j k
        have e : i = a-1 := by omega
        subst e
        exact w ⟨rfl,k⟩
      · intro x
        have w := (whole i j).mpr (Or.inr x)
        refine ⟨rowB i j x, w.1, w.2, ?_⟩
        rintro ⟨rfl,k⟩
        exact apart _ _ k x
  · rintro ⟨q,hq,lower,upper⟩
    refine upper.union (Covered.transpose lower) ?_ ?_
    · intro i j x y
      have y := (leg q i j).mp y
      rcases y with y | y
      · exact x.2.2.2 y
      · have := x.1; omega
    · intro i j
      rw [leg]
      constructor
      · rintro ⟨x,y⟩
        by_cases k : i < a
        · by_cases z : i = a-1 ∧ q.testBit j = true
          · exact Or.inr (Or.inl z)
          · exact Or.inl ⟨k,x,y,z⟩
        · exact Or.inr (Or.inr ⟨by omega,x⟩)
      · rintro (x | ⟨rfl,x⟩ | x)
        · exact ⟨x.2.1,x.2.2.1⟩
        · exact ⟨(hq j x).2, fun z => by omega⟩
        · exact ⟨x.2, fun z => by omega⟩

end LTrominoTilingsOfYoungDiagrams
