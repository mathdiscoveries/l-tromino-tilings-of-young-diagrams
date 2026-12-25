/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Arms
public import LTrominoTilingsOfYoungDiagrams.Necessity
public import LTrominoTilingsOfYoungDiagrams.Base5
public import LTrominoTilingsOfYoungDiagrams.Base6
public import LTrominoTilingsOfYoungDiagrams.Base7
public import LTrominoTilingsOfYoungDiagrams.Base8
public import LTrominoTilingsOfYoungDiagrams.Strip

/-!
# Diagrams that contain a 5 × 5 square

Assume condition (b). If at least nine rows have length 5 or more, the first four rows and the
end of the fifth are swept off by the finite tables in `Strip.lean`, and the rest is smaller.
Otherwise the core has between five and eight rows and the finite tables in `Base5.lean` to
`Base8.lean` apply. The kernel checks all these tables. The induction keeps a notch of at most two
cells in the first row, so that it also covers sizes that are not multiples of 3.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- The diagram without the cells of the notch `U` in its first row is covered. -/
def Notched (rows : List ℕ) (U : ℕ) : Prop :=
  Covered (fun i j => j < rowLength rows i ∧ ¬ (i = 0 ∧ U.testBit j = true))

private theorem big_same (s t : BigState) (h : s.same t = true) : s = t := by
  simp only [BigState.same, Bool.and_eq_true] at h
  cases s
  cases t
  simp only [BigState.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h.2, Nat.eq_of_beq_eq_true h.1⟩

private theorem big_m (T : Table) (hs : List ℕ) :
    (hs.foldr (BigState.next T) BigState.start).m = bites T hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change step T h (hs.foldr (BigState.next T) BigState.start).m = step T h (bites T hs)
    rw [ih]

private theorem big_rest (T : Table) (hs : List ℕ) :
    (hs.foldr (BigState.next T) BigState.start).rest = hs.sum % 3 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change ((hs.foldr (BigState.next T) BigState.start).rest+h) % 3 = _
    rw [ih, List.sum_cons]
    omega

private theorem small_bits {q n j : ℕ} (lt : q < 2^n) (b : q.testBit j = true) : j < n := by
  by_contra no
  have : q < 2^j := lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_lt_two_pow this] at b
  exact absurd b (by simp)

private theorem notch_lt {f : ℕ × ℕ} (m : f ∈ notches) : f.1 < 2^3 := by
  simp only [notches, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> decide

private theorem notch_mem {U k : ℕ}
    (h : (notches.any fun f => Nat.beq f.1 U && Nat.beq f.2 k) = true) : (U,k) ∈ notches := by
  obtain ⟨f,m,e⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at e
  rw [← Nat.eq_of_beq_eq_true e.1, ← Nat.eq_of_beq_eq_true e.2]
  exact m

private theorem testBit_single (b : Bool) (k i : ℕ) :
    (bif b then 2^k else 0).testBit i = true ↔ i = k ∧ b = true := by
  cases b
  · simp
  · simp [Nat.testBit_two_pow, eq_comm]

private theorem coreCol_bit {a U q i j : ℕ} (big : 5 ≤ a) :
    (coreCol a U q j).testBit i = true ↔
      i < a ∧ ¬ (i = 0 ∧ U.testBit j = true) ∧ ¬ (i = a-1 ∧ q.testBit j = true) := by
  have x := testBit_full a i
  have y := testBit_single (U.testBit j) 0 i
  have z := testBit_single (q.testBit j) (a-1) i
  rw [pow_zero] at y
  rw [coreCol, Nat.testBit_xor, Nat.testBit_xor]
  by_cases h : i < a
  · rw [x.mpr h]
    by_cases k : i = 0 ∧ U.testBit j = true
    · have : ¬ (i = a-1 ∧ q.testBit j = true) := by omega
      rw [y.mpr k, Bool.eq_false_iff.mpr (fun w => this (z.mp w))]
      simp [k]
    · rw [Bool.eq_false_iff.mpr (fun w => k (y.mp w))]
      by_cases l : i = a-1 ∧ q.testBit j = true
      · rw [z.mpr l]; simp only [l]; simp
      · rw [Bool.eq_false_iff.mpr (fun w => l (z.mp w))]; simp only [h, k, l]; simp
  · have k : ¬ (i = 0 ∧ U.testBit j = true) := by omega
    have l : ¬ (i = a-1 ∧ q.testBit j = true) := by omega
    rw [Bool.eq_false_iff.mpr (fun w => h (x.mp w)), Bool.eq_false_iff.mpr (fun w => k (y.mp w)),
      Bool.eq_false_iff.mpr (fun w => l (z.mp w))]
    simp [h]

private theorem stripCol_bit {U B i j : ℕ} : (stripCol U B j).testBit i = true ↔
    (i < 4 ∧ ¬ (i = 0 ∧ U.testBit j = true)) ∨ (i = 4 ∧ B.testBit j = true) := by
  have x := testBit_full 4 i
  have y := testBit_single (U.testBit j) 0 i
  have z := testBit_single (B.testBit j) 4 i
  rw [pow_zero] at y
  rw [show full 4 = 15 from rfl] at x
  rw [show (2:ℕ)^4 = 16 from rfl] at z
  rw [stripCol, Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_true, z]
  refine or_congr ?_ Iff.rfl
  by_cases h : i < 4
  · rw [x.mpr h]
    by_cases k : i = 0 ∧ U.testBit j = true
    · rw [y.mpr k]; simp [k]
    · rw [Bool.eq_false_iff.mpr (fun w => k (y.mp w))]; simp only [h, k]; simp
  · have k : ¬ (i = 0 ∧ U.testBit j = true) := by omega
    rw [Bool.eq_false_iff.mpr (fun w => h (x.mp w)), Bool.eq_false_iff.mpr (fun w => k (y.mp w))]
    simp [h]

private theorem five_cols (f : ℕ → ℕ) (ms : List ℕ) :
    f 0 :: ((List.range 4).map (fun j => f (j+1)) ++ ms) = (List.range 5).map f ++ ms := rfl

private theorem reach_bit (es : List Entry) (A : BigState) (u q : ℕ)
    (h : (reach es A u).testBit q = true) :
    ∃ e ∈ es, e.count % 3 = u ∧ A.m.testBit e.last = true ∧ e.bite = q := by
  induction es with
  | nil => simp [reach] at h
  | cons e es ih =>
    change (bif Nat.beq (e.count % 3) u && A.m.testBit e.last then 2^e.bite ||| reach es A u
      else reach es A u).testBit q = true at h
    cases k : Nat.beq (e.count % 3) u && A.m.testBit e.last with
    | false =>
      rw [k, Bool.cond_false] at h
      obtain ⟨x,m,r⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ m, r⟩
    | true =>
      rw [k, Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      rcases h with h | h
      · rw [Bool.and_eq_true] at k
        exact ⟨e, List.mem_cons_self, Nat.eq_of_beq_eq_true k.1, k.2, h⟩
      · obtain ⟨x,m,r⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem _ m, r⟩

/-- Given the tables for a core with `a ≥ 5` rows, every diagram that satisfies the boundary
condition and has exactly `a` rows of length 5 or more is covered, except for one of the `notches`
(possibly the empty one) in its first row. -/
theorem base_cover {a : ℕ} {T TL : Table} {arms legs : List (List BigState)} {es : List Entry}
    (big : 5 ≤ a) (soundT : tableSound (a+1) T = true)
    (shutT : closed a (BigState.next T) BigState.same arms = true)
    (firstT : BigState.start ∈ arms.getD 0 []) (soundL : tableSound 5 TL = true)
    (shutL : closed 4 (BigState.next TL) BigState.same legs = true)
    (firstL : BigState.start ∈ legs.getD 0 []) (ok : (es.all fun e => e.ok a) = true)
    (pairs : basePairs a es arms legs = true) {rows : List ℕ}
    (sorted : rows.Pairwise (· ≥ ·)) (pos : ∀ n ∈ rows, 0 < n) (ones : rows.count 1 ≤ 1)
    (gap : rowLength rows 0 ≤ rowLength rows 1 + 1) (wide : 5 ≤ rowLength rows (a-1))
    (low : rowLength rows a ≤ 4) :
    ∃ f ∈ notches, f.2 % 3 = rows.sum % 3 ∧ Notched rows f.1 := by
  have rowbound : ∀ i < a, 5 ≤ rowLength rows i := fun i h =>
    le_trans wide (rowLength_anti sorted (by omega))
  have rowlow : ∀ i j, 5 ≤ j → j < rowLength rows i → i < a := by
    intro i j h k
    by_contra no
    have := rowLength_anti sorted (show a ≤ i by omega)
    omega
  have wordA := arm_word sorted (show rowLength rows a ≤ 5 by omega) gap
  have wordL := leg_word sorted pos ones low
  have area := sum_parts sorted rowbound (show rowLength rows a ≤ 5 by omega) gap
  obtain ⟨memA,topA⟩ := word_state big_same shutT _ firstT _ wordA
  obtain ⟨memL,topL⟩ := word_state big_same shutL _ firstL _ wordL
  have mA := big_m T (arm rows 5)
  have rA := big_rest T (arm rows 5)
  have mL := big_m TL (rows.drop a)
  have rL := big_rest TL (rows.drop a)
  generalize (arm rows 5).foldr (BigState.next T) BigState.start = A at *
  generalize (rows.drop a).foldr (BigState.next TL) BigState.start = L at *
  simp only [basePairs, List.all_eq_true, List.mem_range] at pairs
  have key := pairs _ (by omega) A memA ((5*a + A.rest + L.rest) % 3)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (by omega) L memL
  rw [Bool.or_eq_true] at key
  have key := key.resolve_left (by simp)
  have ne : reach es A ((5*a + A.rest + L.rest) % 3) &&& L.m ≠ 0 := by
    intro z
    rw [z] at key
    exact absurd key (by decide)
  obtain ⟨q,bit⟩ := Nat.exists_testBit_of_ne_zero ne
  rw [Nat.testBit_and, Bool.and_eq_true] at bit
  obtain ⟨e,me,count,last,rfl⟩ := reach_bit _ _ _ _ bit.1
  have good := List.all_eq_true.mp ok e me
  simp only [Entry.ok, Bool.and_eq_true] at good
  obtain ⟨⟨notch,lt⟩,run⟩ := good
  have lt : e.bite < 2^5 := Nat.blt_eq.mp lt
  have notch := notch_mem notch
  refine ⟨_, notch, ?_, ?_⟩
  · change e.count % 3 = _
    rw [count, area, rA, rL]
    omega
  · change Covered _
    rw [glue (by omega) (show rowLength rows a ≤ 5 by omega)]
    refine ⟨e.bite, ?_, ?_, ?_⟩
    · intro j b
      have := small_bits lt b
      omega
    · exact bites_sound soundL _ _ (by rw [← mL]; exact bit.2) _
    · have c := chain_sound (bites_sound soundT (arm rows 5) e.last (by rw [← mA]; exact last))
        _ _ _ run 0
      rw [five_cols (coreCol a e.notch e.bite)] at c
      refine c.congr fun i j => ?_
      rw [cols_append, cols_map_range, coreCol_bit big, List.length_map, List.length_range,
        Nat.zero_add, arm_cols sorted]
      have ub : e.notch.testBit j = true → j < 3 := small_bits (notch_lt notch)
      have qb : e.bite.testBit j = true → j < 5 := small_bits lt
      constructor
      · rintro ⟨x,y,z,w⟩
        by_cases k : j < 5
        · exact Or.inl ⟨by omega, k, x, z, w⟩
        · exact Or.inr ⟨by omega, y⟩
      · rintro (⟨_,k,x,z,w⟩ | ⟨k,y⟩)
        · have := rowbound i x
          exact ⟨x, by omega, z, w⟩
        · exact ⟨rowlow i j k y, y, fun h => by have := ub h.2; omega,
            fun h => by have := qb h.2; omega⟩

private theorem strip_state (hs : List ℕ) (w : Word 5 hs) (N : ℕ) :
    (List.replicate N 4 ++ hs).foldr (BigState.next stripTable) BigState.start ∈
      stripStates := by
  have shut := stripStates_closed
  simp only [stripClosed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at shut
  have found : ∀ s, stripStates.any (BigState.same s) = true → s ∈ stripStates := by
    intro s h
    obtain ⟨t,m,e⟩ := List.any_eq_true.mp h
    rw [big_same s t e]
    exact m
  induction N with
  | zero =>
    obtain ⟨m,l⟩ := word_state big_same stripArms_closed _ List.mem_cons_self _ w
    exact found _ (shut.1 _ (by omega) _ m)
  | succ N ih => exact found _ (shut.2 _ ih)

/-- Four rows and the end of the fifth row are swept off. -/
theorem strip_cover {rows : List ℕ} (sorted : rows.Pairwise (· ≥ ·))
    (gap : rowLength rows 0 ≤ rowLength rows 1 + 1) (wide : 5 ≤ rowLength rows 5)
    {g : ℕ × ℕ} (mem : g ∈ notches)
    (count : g.2 % 3 = (rowLength rows 5 :: rows.drop 5).sum % 3)
    (rest : Notched (rowLength rows 5 :: rows.drop 5) g.1) :
    ∃ f ∈ notches, f.2 % 3 = rows.sum % 3 ∧ Notched rows f.1 := by
  have rowbound : ∀ i < 5, rowLength rows 5 ≤ rowLength rows i := fun i h =>
    rowLength_anti sorted (by omega)
  have rowlow : ∀ i j, rowLength rows 5 ≤ j → j < rowLength rows i → i < 5 := by
    intro i j h k
    by_contra no
    have := rowLength_anti sorted (show 5 ≤ i by omega)
    omega
  have wordA := arm_word sorted (le_refl (rowLength rows 5)) gap
  have area := sum_parts sorted rowbound (le_refl (rowLength rows 5)) gap
  have inS := strip_state _ wordA (rowLength rows 5 - 5)
  have mS := big_m stripTable (List.replicate (rowLength rows 5 - 5) 4 ++ arm rows (rowLength rows 5))
  have rS := big_rest stripTable
    (List.replicate (rowLength rows 5 - 5) 4 ++ arm rows (rowLength rows 5))
  generalize (List.replicate (rowLength rows 5 - 5) 4 ++ arm rows (rowLength rows 5)).foldr
    (BigState.next stripTable) BigState.start = s at *
  have pairs := strip_pairs
  simp only [stripPairs, List.all_eq_true] at pairs
  obtain ⟨e,me,h⟩ := List.any_eq_true.mp (pairs s inS g mem)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨bite,tally⟩,last⟩ := h
  have bite := Nat.eq_of_beq_eq_true bite
  have tally := Nat.eq_of_beq_eq_true tally
  have good := List.all_eq_true.mp stripEntries_ok e me
  simp only [Entry.stripOk, Bool.and_eq_true] at good
  obtain ⟨notch,run⟩ := good
  have notch := notch_mem notch
  rw [bite] at run
  refine ⟨_, notch, ?_, ?_⟩
  · change e.count % 3 = _
    rw [List.sum_cons] at count
    rw [List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul] at rS
    rw [tally, area, rS]
    omega
  · have c := chain_sound (bites_sound stripTable_sound _ e.last (by rw [← mS]; exact last))
      _ _ _ run 0
    rw [five_cols (stripCol e.notch g.1)] at c
    have ub : ∀ j, e.notch.testBit j = true → j < 3 := fun j => small_bits (notch_lt notch)
    have gb : ∀ j, g.1.testBit j = true → j < 3 := fun j => small_bits (notch_lt mem)
    have flat : ∀ i j, Cols 5 ((List.replicate (rowLength rows 5 - 5) 4).map full) i j ↔
        5 ≤ j ∧ j < rowLength rows 5 ∧ i < 4 := by
      intro i j
      have e : (List.replicate (rowLength rows 5 - 5) 4).map full =
          (List.range (rowLength rows 5 - 5)).map fun _ => full 4 := by simp
      rw [e, cols_map_range, testBit_full]
      omega
    have top : Covered (fun i j => (i < 4 ∧ j < rowLength rows i ∧
        ¬ (i = 0 ∧ e.notch.testBit j = true)) ∨
        (i = 4 ∧ (g.1.testBit j = true ∨ (rowLength rows 5 ≤ j ∧ j < rowLength rows 4)))) := by
      refine c.congr fun i j => ?_
      rw [cols_append, cols_map_range, stripCol_bit, List.length_map, List.length_range,
        Nat.zero_add, List.map_append, cols_append, flat, List.length_map, List.length_replicate,
        show 5 + (rowLength rows 5 - 5) = rowLength rows 5 by omega, arm_cols sorted]
      have := ub j
      have := gb j
      constructor
      · rintro (⟨x,y,z⟩ | ⟨rfl,z | z⟩)
        · by_cases k : j < 5
          · exact Or.inl ⟨by omega, k, Or.inl ⟨x,z⟩⟩
          · by_cases l : j < rowLength rows 5
            · exact Or.inr (Or.inl ⟨by omega, l, x⟩)
            · exact Or.inr (Or.inr ⟨by omega, y⟩)
        · exact Or.inl ⟨by omega, by have := gb j z; omega, Or.inr ⟨rfl,z⟩⟩
        · exact Or.inr (Or.inr z)
      · rintro (⟨_,k,⟨x,z⟩ | z⟩ | ⟨k,l,x⟩ | ⟨k,y⟩)
        · have := rowbound i (by omega)
          exact Or.inl ⟨x, by omega, z⟩
        · exact Or.inr ⟨z.1, Or.inl z.2⟩
        · have := rowbound i (by omega)
          exact Or.inl ⟨x, by omega, fun h => by have := ub j h.2; omega⟩
        · have := rowlow i j k y
          by_cases h : i = 4
          · subst h; exact Or.inr ⟨rfl, Or.inr ⟨k,y⟩⟩
          · exact Or.inl ⟨by omega, y, fun h => by have := ub j h.2; omega⟩
    have below : ∀ i, 4 ≤ i → rowLength (rowLength rows 5 :: rows.drop 5) (i-4) =
        if i = 4 then rowLength rows 5 else rowLength rows i := by
      intro i h
      by_cases k : i = 4
      · subst k; rfl
      · rw [ite_eq_right k, show i-4 = (i-5)+1 by omega, rowLength_cons_succ, rowLength_drop,
          show 5+(i-5) = i by omega]
    refine top.union (Covered.lower rest 4) ?_ ?_
    · rintro i j (x | ⟨rfl,x⟩) ⟨y,z,w⟩
      · omega
      · rw [below 4 le_rfl, ite_eq_left rfl] at z
        rcases x with x | x
        · exact w ⟨rfl,x⟩
        · omega
    · intro i j
      by_cases h : i < 4
      · constructor
        · rintro ⟨x,y⟩; exact Or.inl (Or.inl ⟨h,x,y⟩)
        · rintro ((x | x) | x)
          · exact x.2
          · omega
          · omega
      · rw [below i (by omega)]
        by_cases k : i = 4
        · subst k
          rw [ite_eq_left rfl]
          have := rowbound 4 (by omega)
          constructor
          · rintro ⟨x,_⟩
            by_cases b : g.1.testBit j = true
            · exact Or.inl (Or.inr ⟨rfl, Or.inl b⟩)
            · by_cases l : j < rowLength rows 5
              · exact Or.inr ⟨le_rfl, l, fun z => b z.2⟩
              · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨by omega,x⟩⟩)
          · rintro ((x | ⟨_,x | x⟩) | x)
            · omega
            · have := gb j x
              exact ⟨by omega, by omega⟩
            · exact ⟨x.2, by omega⟩
            · exact ⟨by omega, by omega⟩
        · rw [ite_eq_right k]
          constructor
          · rintro ⟨x,_⟩; exact Or.inr ⟨by omega, x, by omega⟩
          · rintro ((x | x) | x)
            · omega
            · omega
            · exact ⟨x.2.1, by omega⟩

/-- With a notch of at most two cells, every diagram with a 5 × 5 square that satisfies the
boundary condition is covered. -/
theorem notched_five (rows : List ℕ) (sorted : rows.Pairwise (· ≥ ·)) (pos : ∀ n ∈ rows, 0 < n)
    (ones : rows.count 1 ≤ 1) (gap : rowLength rows 0 ≤ rowLength rows 1 + 1)
    (square : 5 ≤ rowLength rows 4) :
    ∃ f ∈ notches, f.2 % 3 = rows.sum % 3 ∧ Notched rows f.1 := by
  induction hn : rows.length using Nat.strong_induction_on generalizing rows with
  | _ n ih =>
    by_cases h8 : 5 ≤ rowLength rows 8
    · have len := (rowLength_mem (rows := rows) (i := 8) (by omega)).1
      have five : 5 ≤ rowLength rows 5 := le_trans h8 (rowLength_anti sorted (by omega))
      have at' : ∀ i, rowLength (rowLength rows 5 :: rows.drop 5) (i+1) = rowLength rows (5+i) :=
        fun i => by rw [rowLength_cons_succ, rowLength_drop]
      have sub := List.drop_sublist 5 rows
      obtain ⟨g,m,c,r⟩ := ih (rowLength rows 5 :: rows.drop 5).length
        (by rw [List.length_cons, List.length_drop]; omega) (rowLength rows 5 :: rows.drop 5)
        (by
          refine List.pairwise_cons.mpr ⟨fun x hx => ?_, sorted.sublist sub⟩
          obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
          have e : (rows.drop 5)[i] = rowLength rows (5+i) := by
            rw [← rowLength_drop, rowLength, List.getD_eq_getElem _ _ hi]
          rw [e]
          exact rowLength_anti sorted (by omega))
        (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact pos x (sub.subset hx))
        (by
          rw [List.count_cons_of_ne (by omega)]
          exact le_trans (sub.count_le 1) ones)
        (by rw [at' 0]; exact Nat.le_succ _) (by rw [at' 3]; exact h8) rfl
      exact strip_cover sorted gap five m c r
    · by_cases h7 : 5 ≤ rowLength rows 7
      · exact base_cover (by omega) armTable8_sound armStates8_closed List.mem_cons_self legTable8_sound
          legStates8_closed List.mem_cons_self entries8_ok pairs8 sorted pos ones gap h7 (by omega)
      · by_cases h6 : 5 ≤ rowLength rows 6
        · exact base_cover (by omega) armTable7_sound armStates7_closed List.mem_cons_self
            legTable7_sound legStates7_closed List.mem_cons_self entries7_ok pairs7 sorted pos ones gap
            h6 (by omega)
        · by_cases h5 : 5 ≤ rowLength rows 5
          · exact base_cover (by omega) armTable6_sound armStates6_closed List.mem_cons_self
              legTable6_sound legStates6_closed List.mem_cons_self entries6_ok pairs6 sorted pos ones gap
              h5 (by omega)
          · exact base_cover (by omega) armTable5_sound armStates5_closed List.mem_cons_self
              legTable5_sound legStates5_closed List.mem_cons_self entries5_ok pairs5 sorted pos ones gap
              square (by omega)

/-- If `λ₅ ≥ 5`, then `D(λ)` is tileable exactly when conditions (a) and (b) hold. -/
theorem five_square (rows : List ℕ) (part : IsPartition rows) (large : 5 ≤ rowLength rows 4) :
    Tileable (diagram rows) ↔ 3 ∣ rows.sum ∧ BoundaryCondition rows := by
  refine ⟨necessary_conditions rows part, ?_⟩
  rintro ⟨three,gap,ones⟩
  obtain ⟨f,m,c,r⟩ := notched_five rows part.2.1 part.2.2 ones gap large
  have zero : f.1 = 0 := by
    simp only [notches, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · rfl
    all_goals exact absurd c (by omega)
  rw [tileable_iff]
  refine r.congr fun i j => ?_
  rw [zero, Nat.zero_testBit]
  simp

end LTrominoTilingsOfYoungDiagrams
