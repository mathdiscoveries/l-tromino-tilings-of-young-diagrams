/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Exceptional
public import LTrominoTilingsOfYoungDiagrams.FiveSquare
public import LTrominoTilingsOfYoungDiagrams.Hooks
public import LTrominoTilingsOfYoungDiagrams.SmallSquares

/-!
# The classification

For a Durfee square of side 2, 3 or 4 the finite tables mark certain pairs of arm and leg as
bad. Counting the letters 1, 2, 3 and 4 in both words shows that, under conditions (a) and (b),
the bad pairs are exactly the exceptional partitions.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

private theorem bif_beq (h k x y : ℕ) : (bif Nat.beq h k then x else y) = if h = k then x else y := by
  by_cases e : h = k
  · subst e; simp
  · rw [ite_eq_right e]
    cases b : Nat.beq h k with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true b) e

/-- The entries of the state of a word, in terms of the numbers of letters. -/
theorem smallState_flags (c : ℕ) (hs : List ℕ) :
    (smallState c hs).rest = hs.sum % 3 ∧
    (smallState c hs).one = (if hs.count 1 = 0 then 0 else 1) ∧
    (smallState c hs).two = (if hs.count 2 = 0 then 0 else 1) ∧
    (smallState c hs).odd = hs.count 3 % 2 := by
  induction hs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons h hs ih =>
    obtain ⟨a,b,d,e⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · change ((smallState c hs).rest+h) % 3 = _
      rw [a, List.sum_cons]
      omega
    · change (bif Nat.beq h 1 then 1 else (smallState c hs).one) = _
      rw [bif_beq, b, List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    · change (bif Nat.beq h 2 then 1 else (smallState c hs).two) = _
      rw [bif_beq, d, List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    · change (bif Nat.beq h 3 then 1 - (smallState c hs).odd else (smallState c hs).odd) = _
      rw [bif_beq, e, List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega

private theorem Word.wider {C D : ℕ} (le : C ≤ D) {hs : List ℕ} (w : Word C hs) : Word D hs :=
  ⟨w.1, fun h m => ⟨(w.2.1 h m).1, le_trans (w.2.1 h m).2 le⟩, w.2.2⟩

private theorem letters {hs : List ℕ} (le : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ 4) :
    hs.sum = hs.count 1 + 2 * hs.count 2 + 3 * hs.count 3 + 4 * hs.count 4 ∧
    hs.length = hs.count 1 + hs.count 2 + hs.count 3 + hs.count 4 ∧
    hs.countP (fun h => decide (0 < h)) = hs.count 1 + hs.count 2 + hs.count 3 + hs.count 4 ∧
    hs.countP (fun h => decide (1 < h)) = hs.count 2 + hs.count 3 + hs.count 4 ∧
    hs.countP (fun h => decide (2 < h)) = hs.count 3 + hs.count 4 ∧
    hs.countP (fun h => decide (3 < h)) = hs.count 4 := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have := ih fun a m => le a (List.mem_cons_of_mem _ m)
    obtain ⟨l,u⟩ := le h List.mem_cons_self
    simp only [List.sum_cons, List.length_cons, List.count_cons, List.countP_cons, beq_iff_eq,
      decide_eq_true_eq]
    obtain rfl | rfl | rfl | rfl : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    all_goals simp; omega

private theorem heads {hs : List ℕ} (w : Word 4 hs) :
    (hs.headD 0 = 0 ↔ hs.count 1 = 0 ∧ hs.count 2 = 0 ∧ hs.count 3 = 0 ∧ hs.count 4 = 0) ∧
    (hs.headD 0 = 1 ↔ hs.count 1 = 1 ∧ hs.count 2 = 0 ∧ hs.count 3 = 0 ∧ hs.count 4 = 0) ∧
    (hs.headD 0 ≤ 2 ↔ hs.count 3 = 0 ∧ hs.count 4 = 0) ∧
    (hs.headD 0 ≤ 3 ↔ hs.count 4 = 0) := by
  cases hs with
  | nil => simp
  | cons h tl =>
    obtain ⟨l,u⟩ := w.2.1 h List.mem_cons_self
    have one := w.2.2
    have none : ∀ k, h < k → tl.count k = 0 := fun k lt => List.count_eq_zero.mpr fun m => by
      have := (List.pairwise_cons.mp w.1).1 k m
      omega
    have n2 := none 2
    have n3 := none 3
    have n4 := none 4
    simp only [List.headD_cons, List.count_cons, beq_iff_eq] at one ⊢
    obtain rfl | rfl | rfl | rfl : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    all_goals simp at *
    all_goals omega

private theorem flag (n : ℕ) : ((if n = 0 then 0 else 1) = 1 ↔ n ≠ 0) ∧
    ((if n = 0 then 0 else 1) = 0 ↔ n = 0) := by
  by_cases h : n = 0 <;> simp [h]

private theorem at_least {rows : List ℕ} {i : ℕ} (h : 0 < rowLength rows i) : i+1 ≤ rows.length :=
  (rowLength_mem h).1

private theorem small_two {rows : List ℕ} (part : IsPartition rows) (three : 3 ∣ rows.sum)
    (edge : BoundaryCondition rows) (wide : 2 ≤ rowLength rows 1) (low : rowLength rows 2 ≤ 2) :
    Tileable (diagram rows) ↔ ¬ Exceptional rows := by
  obtain ⟨_,sorted,pos⟩ := part
  obtain ⟨gap,ones⟩ := edge
  have wA := arm_word sorted low gap
  have wL := leg_word sorted pos ones low
  have rowbound : ∀ i < 2, 2 ≤ rowLength rows i := fun i h =>
    le_trans wide (rowLength_anti sorted (by omega))
  have area := sum_parts sorted rowbound low gap
  have fA := smallState_flags 2 (arm rows 2)
  have fL := smallState_flags 2 (rows.drop 2)
  rw [small_tileable le_rfl (by omega) tab2_closed List.mem_cons_self tab2_pairs sorted wide low
    wA wL (by rw [fA.1, fL.1]; omega), ← Bool.not_eq_true]
  refine not_congr ?_
  simp only [bad2, Bool.or_eq_true, Nat.beq_eq]
  have cA := letters (wA.wider (by omega : 2 ≤ 4)).2.1
  have cL := letters (wL.wider (by omega : 2 ≤ 4)).2.1
  rw [(heads (wA.wider (by omega))).2.1, (heads (wL.wider (by omega))).2.1]
  have hL := heads (wL.wider (by omega : 2 ≤ 4))
  have r0 := arm_countP sorted (rowbound 0 (by omega))
  have r1 := arm_countP sorted (rowbound 1 (by omega))
  have top3 : (arm rows 2).count 3 = 0 ∧ (arm rows 2).count 4 = 0 :=
    ⟨List.count_eq_zero.mpr fun m => by have := wA.2.1 _ m; omega,
      List.count_eq_zero.mpr fun m => by have := wA.2.1 _ m; omega⟩
  have low3 : (rows.drop 2).count 3 = 0 ∧ (rows.drop 2).count 4 = 0 :=
    ⟨List.count_eq_zero.mpr fun m => by have := wL.2.1 _ m; omega,
      List.count_eq_zero.mpr fun m => by have := wL.2.1 _ m; omega⟩
  have o1 := wA.2.2
  have o2 := wL.2.2
  have len := at_least (rows := rows) (i := 1) (by omega)
  generalize arm rows 2 = A at *
  generalize cut : rows.drop 2 = L at *
  obtain ⟨x,y,M,rfl⟩ : ∃ x y M, rows = x::y::M := by
    match rows, len with
    | x::y::L, _ => exact ⟨x,y,L,rfl⟩
  obtain rfl : L = M := cut.symm
  change 2 + _ = x at r0
  change 2 + _ = y at r1
  have head : rowLength (x::y::L) 2 = L.headD 0 := by cases L <;> rfl
  unfold Exceptional ExceptionalOne ExceptionalTwo ExceptionalThree
  rw [head, show rowLength (x::y::L) 0 = x from rfl]
  rw [head] at low
  simp only [List.length_cons, List.count_cons, beq_iff_eq]
  constructor
  · rintro (h | h)
    · refine Or.inl (Or.inr ⟨by omega, ?_⟩)
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · refine Or.inl (Or.inl ⟨by omega, ?_⟩)
      rw [hL.2.1.mpr h]
  · rintro ((⟨h,k⟩ | ⟨h,k⟩) | h | ⟨a,b,_,h⟩)
    · right
      exact hL.2.1.mp (by omega)
    · left
      by_cases e : y = 3
      · rw [ite_eq_left e, ite_eq_left h] at k; omega
      · omega
    · have := h.2.2.1
      change 3 ≤ L.headD 0 at this
      omega
    · have : rowLength (x::y::L) 2 = 2*a+2 := congrArg (fun l => rowLength l 2) h
      rw [head] at this
      omega

private theorem two_shape {x y z : ℕ} {L : List ℕ} (wide : 3 ≤ z)
    (low : rowLength (x::y::z::L) 3 ≤ 3) :
    ExceptionalTwo (x::y::z::L) ↔ 4 ≤ L.length+3 ∧ 4 ≤ x ∧
      ((((x+y+z) % 3 = 0 ∧ z % 2 = 1) ∧ ((columnHeight (x::y::z::L) 1 +
        columnHeight (x::y::z::L) 2 + columnHeight (x::y::z::L) 3) % 3 = 0 ∧
        columnHeight (x::y::z::L) 3 % 2 = 1)) ∨
      ((x = y+1 ∧ y = z ∧ y % 2 = 0) ∧ (columnHeight (x::y::z::L) 3 = 3 ∧
        (columnHeight (x::y::z::L) 1 + columnHeight (x::y::z::L) 2) % 3 = 2)) ∨
      ((z = 3 ∧ (x+y) % 3 = 2) ∧ (columnHeight (x::y::z::L) 1 = columnHeight (x::y::z::L) 2 + 1 ∧
        columnHeight (x::y::z::L) 2 = columnHeight (x::y::z::L) 3 ∧
        columnHeight (x::y::z::L) 2 % 2 = 0))) := by
    simp only [ExceptionalTwo, B0, B1, B2, List.length_cons,
      show rowLength (x::y::z::L) 0 = x from rfl, show rowLength (x::y::z::L) 1 = y from rfl,
      show rowLength (x::y::z::L) 2 = z from rfl]
    constructor
    · rintro ⟨a,b,_,_,e⟩; exact ⟨a,b,e⟩
    · rintro ⟨a,b,e⟩; exact ⟨a,b,wide,low,e⟩

private theorem tall_three {x y z : ℕ} {L : List ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    {j : ℕ} (hj : j < 3) : columnHeight (x::y::z::L) (j+1) =
      3 + L.countP (fun h => decide (j < h)) := by
  rw [columnHeight, ← List.countP_eq_length_filter, List.countP_cons_of_pos,
    List.countP_cons_of_pos, List.countP_cons_of_pos]
  · change L.countP (fun h => decide (j < h)) + 1 + 1 + 1 = _
    omega
  all_goals simp only [decide_eq_true_eq]; omega

private theorem one_shape {x y z : ℕ} {A L : List ℕ}
    (r0 : 3 + (A.count 1 + A.count 2 + A.count 3 + A.count 4) = x)
    (r1 : 3 + (A.count 2 + A.count 3 + A.count 4) = y) (r2 : 3 + (A.count 3 + A.count 4) = z)
    (topA : A.count 4 = 0) (len : L.length = L.count 1 + L.count 2 + L.count 3 + L.count 4)
    (topL : L.count 4 = 0) :
    ExceptionalOne (x::y::z::L) ↔
      (L.count 1 = 0 ∧ L.count 2 = 0 ∧ L.count 3 = 0 ∧ A.count 3 % 2 = 0) ∨
      (A.count 1 = 0 ∧ A.count 2 = 0 ∧ A.count 3 = 0 ∧ L.count 3 % 2 = 0) := by
    unfold ExceptionalOne
    change ((L.length+3 = 3 ∧ z % 2 = 1) ∨ (x = 3 ∧ _)) ↔ _
    refine or_congr (by omega) ?_
    simp only [List.count_cons, beq_iff_eq]
    constructor
    · rintro ⟨h,k⟩
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h] at k
      omega
    · rintro h
      refine ⟨by omega, ?_⟩
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      omega

/-- The five conditions of `bad3` against the first two classes, in letter counts. -/
private theorem three_counts {n1 n2 n3 m1 m2 m3 : ℕ} (o1 : n1 ≤ 1) (o2 : m1 ≤ 1) :
    ((((m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ 0 = 0) ∧ n3 % 2 = 0 ∨
          (n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ 0 = 0) ∧ m3 % 2 = 0) ∨
        ((n1 + 2 * n2 + 3 * n3 + 4 * 0) % 3 = 0 ∧ n3 % 2 = 0) ∧
          (m1 + 2 * m2 + 3 * m3 + 4 * 0) % 3 = 0 ∧ m3 % 2 = 0) ∨
      ((n1 ≠ 0 ∧ n2 = 0) ∧ n3 % 2 = 1) ∧
        (m3 = 0 ∧ 0 = 0) ∧ (m1 + 2 * m2 + 3 * m3 + 4 * 0) % 3 = 2) ∨
      ((n3 = 0 ∧ 0 = 0) ∧ (n1 + 2 * n2 + 3 * n3 + 4 * 0) % 3 = 2) ∧
        (m1 ≠ 0 ∧ m2 = 0) ∧ m3 % 2 = 1 ↔
    (m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ n3 % 2 = 0 ∨ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ m3 % 2 = 0) ∨
      4 ≤ m1 + m2 + m3 + 0 + 3 ∧ 4 ≤ 3 + (n1 + n2 + n3 + 0) ∧
        (((3 + (n1 + n2 + n3 + 0) + (3 + (n2 + n3 + 0)) + (3 + (n3 + 0))) % 3 = 0 ∧
              (3 + (n3 + 0)) % 2 = 1) ∧
            (3 + (m1 + m2 + m3 + 0) + (3 + (m2 + m3 + 0)) + (3 + (m3 + 0))) % 3 = 0 ∧
              (3 + (m3 + 0)) % 2 = 1 ∨
          (3 + (n1 + n2 + n3 + 0) = 3 + (n2 + n3 + 0) + 1 ∧
              3 + (n2 + n3 + 0) = 3 + (n3 + 0) ∧ (3 + (n2 + n3 + 0)) % 2 = 0) ∧
            3 + (m3 + 0) = 3 ∧ (3 + (m1 + m2 + m3 + 0) + (3 + (m2 + m3 + 0))) % 3 = 2 ∨
          (3 + (n3 + 0) = 3 ∧ (3 + (n1 + n2 + n3 + 0) + (3 + (n2 + n3 + 0))) % 3 = 2) ∧
            3 + (m1 + m2 + m3 + 0) = 3 + (m2 + m3 + 0) + 1 ∧
              3 + (m2 + m3 + 0) = 3 + (m3 + 0) ∧ (3 + (m2 + m3 + 0)) % 2 = 0) := by
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr (by omega))
    · by_cases p : m1 + m2 + m3 = 0
      · exact Or.inl (Or.inl (by omega))
      by_cases q : n1 + n2 + n3 = 0
      · exact Or.inl (Or.inr (by omega))
      exact Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩
    · obtain rfl | rfl : m1 = 0 ∨ m1 = 1 := by omega
      all_goals exact Or.inr ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
    · obtain rfl | rfl : n1 = 0 ∨ n1 = 1 := by omega
      all_goals exact Or.inr ⟨by omega, by omega, Or.inr (Or.inr (by omega))⟩
  · rintro ((h | h) | ⟨-, -, h | h | h⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (by omega))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))
    · exact Or.inl (Or.inl (Or.inr (by omega)))
    · exact Or.inl (Or.inr (by omega))
    · exact Or.inr (by omega)

private theorem small_three {rows : List ℕ} (part : IsPartition rows) (three : 3 ∣ rows.sum)
    (edge : BoundaryCondition rows) (wide : 3 ≤ rowLength rows 2) (low : rowLength rows 3 ≤ 3) :
    Tileable (diagram rows) ↔ ¬ Exceptional rows := by
  obtain ⟨_,sorted,pos⟩ := part
  obtain ⟨gap,ones⟩ := edge
  have wA := arm_word sorted low gap
  have wL := leg_word sorted pos ones low
  have rowbound : ∀ i < 3, 3 ≤ rowLength rows i := fun i h =>
    le_trans wide (rowLength_anti sorted (by omega))
  have area := sum_parts sorted rowbound low gap
  have fA := smallState_flags 3 (arm rows 3)
  have fL := smallState_flags 3 (rows.drop 3)
  rw [small_tileable (by omega) (by omega) tab3_closed List.mem_cons_self tab3_pairs sorted wide
    low wA wL (by rw [fA.1, fL.1]; omega), ← Bool.not_eq_true]
  refine not_congr ?_
  simp only [bad3, even3, odd31, low3, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  have cA := letters (wA.wider (by omega : 3 ≤ 4)).2.1
  have cL := letters (wL.wider (by omega : 3 ≤ 4)).2.1
  have hA := heads (wA.wider (by omega : 3 ≤ 4))
  have hL := heads (wL.wider (by omega : 3 ≤ 4))
  rw [hA.1, hL.1, hA.2.2.1, hL.2.2.1, fA.1, fA.2.1, fA.2.2.1, fA.2.2.2, fL.1, fL.2.1,
    fL.2.2.1, fL.2.2.2]
  have r0 := arm_countP sorted (rowbound 0 (by omega))
  have r1 := arm_countP sorted (rowbound 1 (by omega))
  have r2 := arm_countP sorted (rowbound 2 (by omega))
  have topA : (arm rows 3).count 4 = 0 :=
    List.count_eq_zero.mpr fun m => by have := wA.2.1 _ m; omega
  have topL : (rows.drop 3).count 4 = 0 :=
    List.count_eq_zero.mpr fun m => by have := wL.2.1 _ m; omega
  have o1 := wA.2.2
  have o2 := wL.2.2
  have len := at_least (rows := rows) (i := 2) (by omega)
  clear fA fL hA hL wA wL
  generalize arm rows 3 = A at *
  generalize cut : rows.drop 3 = L at *
  obtain ⟨x,y,z,M,rfl⟩ : ∃ x y z M, rows = x::y::z::M := by
    match rows, len with
    | x::y::z::L, _ => exact ⟨x,y,z,L,rfl⟩
  obtain rfl : L = M := cut.symm
  change 3 + _ = x at r0
  change 3 + _ = y at r1
  change 3 + _ = z at r2
  have h1 := tall_three (L := L) (show 3 ≤ x by omega) (show 3 ≤ y by omega)
    (show 3 ≤ z by omega) (show 0 < 3 by omega)
  have h2 := tall_three (L := L) (show 3 ≤ x by omega) (show 3 ≤ y by omega)
    (show 3 ≤ z by omega) (show 1 < 3 by omega)
  have h3 := tall_three (L := L) (show 3 ≤ x by omega) (show 3 ≤ y by omega)
    (show 3 ≤ z by omega) (show 2 < 3 by omega)
  have not3 : ¬ ExceptionalThree (x::y::z::L) := by
    rintro ⟨a,b,_,h⟩
    have := congrArg (fun l => rowLength l 3) h
    change _ = 4 at this
    omega
  have e1 := one_shape (cA.2.2.1 ▸ r0) (cA.2.2.2.1 ▸ r1) (cA.2.2.2.2.1 ▸ r2) topA cL.2.1 topL
  have e2 := two_shape (x := x) (y := y) (z := z) (L := L) (by omega) low
  unfold Exceptional
  rw [e1, e2, h1, h2, h3]
  clear e1 e2 h1 h2 h3
  rw [(flag _).1, (flag _).2, (flag _).1, (flag _).2]
  simp only [not3, or_false]
  rw [cA.1, cL.1]
  obtain ⟨_,_,a0,a1,a2,_⟩ := cA
  obtain ⟨_,ll,l0,l1,l2,_⟩ := cL
  rw [a0] at r0
  rw [a1] at r1
  rw [a2] at r2
  rw [l0, l1, l2, ll]
  clear a0 a1 a2 l0 l1 l2 ll area three gap ones wide low rowbound len sorted pos not3 cut
  generalize A.count 1 = n1 at *
  generalize A.count 2 = n2 at *
  generalize A.count 3 = n3 at *
  generalize L.count 1 = m1 at *
  generalize L.count 2 = m2 at *
  generalize L.count 3 = m3 at *
  rw [topA] at *
  rw [topL]
  subst r0 r1 r2
  exact three_counts o1 o2

/-- A decreasing word with the letters 3 and 1 only and a single 1. -/
private theorem threes {hs : List ℕ} (w : Word 4 hs) (one : hs.count 1 = 1)
    (two : hs.count 2 = 0) (four : hs.count 4 = 0) :
    hs = List.replicate (hs.count 3) 3 ++ [1] := by
  induction hs with
  | nil => simp at one
  | cons h tl ih =>
    have hd := heads w
    obtain ⟨l,u⟩ := w.2.1 h List.mem_cons_self
    obtain rfl | rfl | rfl | rfl : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
    · have len := (letters w.2.1).2.1
      have := hd.2.1.mp rfl
      rw [this.1, this.2.1, this.2.2.1, this.2.2.2, List.length_cons] at len
      rw [this.2.2.1, List.eq_nil_of_length_eq_zero (by omega : tl.length = 0)]
      rfl
    · simp at two
    · rw [List.count_cons_of_ne (by omega)] at one two four
      rw [List.count_cons_self, List.replicate_succ, List.cons_append, ← ih w.tail one two four]
    · simp at four

private theorem small_four {rows : List ℕ} (part : IsPartition rows) (three : 3 ∣ rows.sum)
    (edge : BoundaryCondition rows) (wide : 4 ≤ rowLength rows 3) (low : rowLength rows 4 ≤ 4) :
    Tileable (diagram rows) ↔ ¬ Exceptional rows := by
  obtain ⟨_,sorted,pos⟩ := part
  obtain ⟨gap,ones⟩ := edge
  have wA := arm_word sorted low gap
  have wL := leg_word sorted pos ones low
  have rowbound : ∀ i < 4, 4 ≤ rowLength rows i := fun i h =>
    le_trans wide (rowLength_anti sorted (by omega))
  have area := sum_parts sorted rowbound low gap
  have fA := smallState_flags 4 (arm rows 4)
  have fL := smallState_flags 4 (rows.drop 4)
  rw [small_tileable (by omega) le_rfl tab4_closed List.mem_cons_self tab4_pairs sorted wide
    low wA wL (by rw [fA.1, fL.1]; omega), ← Bool.not_eq_true]
  refine not_congr ?_
  simp only [bad4, even31, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  rw [(heads wA).2.2.2, (heads wL).2.2.2, fA.2.1, fA.2.2.1, fA.2.2.2, fL.2.1, fL.2.2.1, fL.2.2.2,
    (flag _).1, (flag _).2, (flag _).1, (flag _).2]
  have cA := letters wA.2.1
  have r0 := arm_countP sorted (rowbound 0 (by omega))
  have r1 := arm_countP sorted (rowbound 1 (by omega))
  have r2 := arm_countP sorted (rowbound 2 (by omega))
  have r3 := arm_countP sorted (rowbound 3 (by omega))
  have o1 := wA.2.2
  have o2 := wL.2.2
  have len := at_least (rows := rows) (i := 3) (by omega)
  have shape := threes wL
  clear fA fL wA
  generalize arm rows 4 = A at *
  generalize cut : rows.drop 4 = L at *
  obtain ⟨x,y,z,v,M,rfl⟩ : ∃ x y z v M, rows = x::y::z::v::M := by
    match rows, len with
    | x::y::z::v::L, _ => exact ⟨x,y,z,v,L,rfl⟩
  obtain rfl : L = M := cut.symm
  change 4 + _ = x at r0
  change 4 + _ = y at r1
  change 4 + _ = z at r2
  change 4 + _ = v at r3
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,⟨⟨⟨e,f⟩,g⟩,h⟩⟩
    refine Or.inr (Or.inr ⟨A.count 3 / 2 + 1, L.count 3 / 2, by omega, ?_⟩)
    have s := shape (by omega) g e
    rw [show 2 * (L.count 3 / 2) = L.count 3 by omega, List.append_assoc, ← s,
      show 2 * (A.count 3 / 2 + 1) + 3 = x by omega, show 2 * (A.count 3 / 2 + 1) + 2 = y by omega]
    rw [show y = z by omega, show v = 4 by omega]
    rfl
  · rintro ((⟨h,_⟩ | ⟨h,_⟩) | h | ⟨a,b,_,h⟩)
    · rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons] at h; omega
    · change x = 3 at h; omega
    · have := h.2.2.2.1
      omega
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨hx,hy,hz,hv,rfl⟩ := h
      simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil]
      simp
      omega

/-- **The classification.** `D(λ)` is tileable by L-trominoes exactly when `3 ∣ |λ|`, the
boundary condition holds and `λ` is not in one of the three exceptional classes. -/
theorem classification (rows : List ℕ) (part : IsPartition rows) :
    Tileable (diagram rows) ↔
      3 ∣ rows.sum ∧ BoundaryCondition rows ∧ ¬ Exceptional rows := by
  by_cases hook : rowLength rows 1 ≤ 1
  · obtain ⟨a,b⟩ := hook_classification rows part hook
    exact a.trans b.symm
  · by_cases ok : 3 ∣ rows.sum ∧ BoundaryCondition rows
    · have goal : Tileable (diagram rows) ↔ ¬ Exceptional rows := by
        by_cases h5 : 5 ≤ rowLength rows 4
        · have := exceptional_fifth_row rows part
          exact ⟨fun _ e => by have := this e; omega,
            fun _ => (five_square rows part h5).mpr ok⟩
        · by_cases h4 : 4 ≤ rowLength rows 3
          · exact small_four part ok.1 ok.2 h4 (by omega)
          · by_cases h3 : 3 ≤ rowLength rows 2
            · exact small_three part ok.1 ok.2 h3 (by omega)
            · exact small_two part ok.1 ok.2 (by omega) (by omega)
      rw [goal]
      exact ⟨fun h => ⟨ok.1,ok.2,h⟩, fun h => h.2.2⟩
    · exact ⟨fun h => absurd (necessary_conditions rows part h) ok, fun h => absurd ⟨h.1,h.2.1⟩ ok⟩

end LTrominoTilingsOfYoungDiagrams
