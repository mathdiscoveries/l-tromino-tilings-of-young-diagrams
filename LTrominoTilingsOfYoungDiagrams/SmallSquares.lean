/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Arms
public import LTrominoTilingsOfYoungDiagrams.SmallTables

/-!
# Diagrams whose Durfee square has side 2, 3 or 4

Suppose that the arm and the leg are words, as they are under condition (b). A covering exists
exactly when some bite of the leg is allowed by the core and the arm. When 3 divides the number of
cells, the finite tables turn this into the condition that the pair of states is not bad.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

theorem SmallState.same_eq (s t : SmallState) (h : s.same t = true) : s = t := by
  simp only [SmallState.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  cases s
  cases t
  simp only [SmallState.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true c, Nat.eq_of_beq_eq_true d, Nat.eq_of_beq_eq_true e,
    Nat.eq_of_beq_eq_true f, Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b⟩

/-- The state of a word. -/
def smallState (c : ℕ) (hs : List ℕ) : SmallState :=
  hs.foldr (SmallState.next smallTable c) SmallState.start

theorem smallState_m (c : ℕ) (hs : List ℕ) : (smallState c hs).m = bites smallTable hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change step smallTable h (smallState c hs).m = step smallTable h (bites smallTable hs)
    rw [ih]

theorem smallState_x (c h : ℕ) (hs : List ℕ) :
    (smallState c (h::hs)).x = if h = c then bites smallTable ((c-1)::hs) else 0 := by
  change (bif Nat.beq h c then step smallTable (c-1) (smallState c hs).m else 0) = _
  rw [smallState_m]
  by_cases e : h = c
  · subst e; simp [bites]
  · rw [ite_eq_right e]
    cases k : Nat.beq h c with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true k) e

private theorem step_zero (T : Table) (h : ℕ) : step T h 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, ← Bool.not_eq_true, testBit_step]
  simp

private theorem foldr_step_zero (T : Table) (hs : List ℕ) : hs.foldr (step T) 0 = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [List.foldr_cons, ih, step_zero]

theorem testBit_coreLetter (c q i j : ℕ) (pos : 1 ≤ c) :
    (full (coreLetter c q j)).testBit i = true ↔ i < c ∧ ¬ (i = c-1 ∧ q.testBit j = true) := by
  rw [testBit_full, coreLetter]
  cases q.testBit j
  · simp
  · simp; omega

/-- The columns of the core with the bite `q` taken out. -/
def coreWord (c q : ℕ) : List ℕ := (List.range c).map (coreLetter c q)

theorem coreWord_cols (c q i j : ℕ) (pos : 1 ≤ c) : Cols 0 ((coreWord c q).map full) i j ↔
    j < c ∧ i < c ∧ ¬ (i = c-1 ∧ q.testBit j = true) := by
  rw [coreWord, List.map_map, cols_map_range]
  simp only [Function.comp, Nat.sub_zero, testBit_coreLetter _ _ _ _ pos]
  constructor
  · rintro ⟨_,h,k⟩; exact ⟨by omega, k⟩
  · rintro ⟨h,k⟩; exact ⟨Nat.zero_le _, by omega, k⟩

private theorem coreWord_cons (c q : ℕ) (pos : 1 ≤ c) : coreWord c q =
    coreLetter c q 0 :: (List.range (c-1)).map fun j => coreLetter c q (j+1) := by
  obtain ⟨d,rfl⟩ : ∃ d, c = d+1 := ⟨c-1, by omega⟩
  rw [coreWord, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- The sweep through the core accepts exactly the coverings of core and arm. -/
theorem fits_iff {c q : ℕ} (pos : 1 ≤ c) (small : c ≤ 4) (hs : List ℕ)
    (le : ∀ h ∈ hs, h ≤ 4) (A : SmallState)
    (absorb : (bif q.testBit c then A.x else A.m) = bites smallTable hs) :
    fits smallTable c q A = true ↔ Covered (Cols 0 ((coreWord c q ++ hs).map full)) := by
  have letter : ∀ j, coreLetter c q j ≤ c := by
    intro j; unfold coreLetter; cases q.testBit j <;> simp
  rw [coreWord_cons c q pos, List.cons_append, List.map_cons,
    ← bites_exact smallTable_sound smallTable_full (by omega) _ ?_ _ 0
      (full_lt _ 5 (by have := letter 0; omega)), fits, absorb, bites, bites, List.foldr_append]
  intro h m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    have := letter (j+1)
    omega
  · exact le h m

/-- A diagram with an exact `c × c` core is tileable exactly when a bite of the leg fits. -/
theorem small_covered {rows : List ℕ} {c : ℕ} (two : 2 ≤ c) (small : c ≤ 4)
    (sorted : rows.Pairwise (· ≥ ·)) (wide : c ≤ rowLength rows (c-1))
    (low : rowLength rows c ≤ c) (arm_ok : Word c (arm rows c)) (leg_ok : Word c (rows.drop c)) :
    Covered (fun i j => j < rowLength rows i) ↔ ∃ q < 2^(c+1),
      (smallState c (rows.drop c)).m.testBit q = true ∧
      fits smallTable c q (smallState c (arm rows c)) = true := by
  have start : Covered (fun i j => j < rowLength rows i) ↔
      Covered (fun i j => j < rowLength rows i ∧ ¬ (i = 0 ∧ (0:ℕ).testBit j = true)) := by
    constructor <;> intro h <;> exact h.congr fun i j => by simp
  have p5 : 2^(c+1) ≤ 2^5 := Nat.pow_le_pow_right (by omega) (by omega)
  have legs : ∀ q < 2^(c+1), (smallState c (rows.drop c)).m.testBit q = true ↔
      Covered (Cols (c-1) (q::(rows.drop c).map full)) := by
    intro q hq
    rw [smallState_m]
    exact bites_exact smallTable_sound smallTable_full (by omega) _
      (fun h m => by have := leg_ok.2.1 h m; omega) q (c-1) (by omega)
  have arm4 : ∀ h ∈ arm rows c, h ≤ 4 := fun h m => by have := arm_ok.2.1 h m; omega
  have rowbound : ∀ i j, j < c → i < c → j < rowLength rows i := by
    intro i j a b
    have := rowLength_anti sorted (show i ≤ c-1 by omega)
    omega
  have rowlow : ∀ i j, c ≤ j → j < rowLength rows i → i < c := by
    intro i j a b
    by_contra no
    have := rowLength_anti sorted (show c ≤ i by omega)
    omega
  have length : ∀ q, (coreWord c q).length = c := by simp [coreWord]
  rw [start, glue two low]
  have upper : ∀ q < 2^(c+1), (∀ j, q.testBit j = true → j ≤ c) →
      ((∀ j, q.testBit j = true → j < rowLength rows (c-1)) ∧
        Covered (fun i j => i < c ∧ j < rowLength rows i ∧
          ¬ (i = 0 ∧ (0:ℕ).testBit j = true) ∧ ¬ (i = c-1 ∧ q.testBit j = true)) ↔
        fits smallTable c q (smallState c (arm rows c)) = true) := by
    intro q hq bits
    cases corner : q.testBit c with
    | false =>
      have bits' : ∀ j, q.testBit j = true → j < c := by
        intro j h
        have := bits j h
        by_contra no
        rw [show j = c by omega, corner] at h
        exact absurd h (by simp)
      rw [fits_iff (by omega) small (arm rows c) arm4 _ (by rw [corner]; exact smallState_m c _)]
      have same : ∀ i j, (i < c ∧ j < rowLength rows i ∧
          ¬ (i = 0 ∧ (0:ℕ).testBit j = true) ∧ ¬ (i = c-1 ∧ q.testBit j = true)) ↔
          Cols 0 ((coreWord c q ++ arm rows c).map full) i j := by
        intro i j
        rw [List.map_append, cols_append, coreWord_cols c q i j (by omega), List.length_map,
          length, Nat.zero_add, arm_cols sorted]
        simp only [Nat.zero_testBit]
        constructor
        · rintro ⟨a,b,_,d⟩
          by_cases k : j < c
          · exact Or.inl ⟨k,a,d⟩
          · exact Or.inr ⟨by omega,b⟩
        · rintro (⟨a,b,d⟩ | ⟨a,b⟩)
          · exact ⟨b, rowbound i j a b, by simp, d⟩
          · exact ⟨rowlow i j a b, b, by simp, fun h => by have := bits' j h.2; omega⟩
      exact ⟨fun h => h.2.congr fun i j => (same i j).symm, fun h =>
        ⟨fun j b => by have := bits' j b; omega, h.congr same⟩⟩
    | true =>
      have none : ∀ A : SmallState, A.x = 0 → fits smallTable c q A = false := by
        intro A zero
        rw [fits, corner, Bool.cond_true, zero, foldr_step_zero, Nat.zero_testBit]
      cases shape : arm rows c with
      | nil =>
        rw [none (smallState c []) rfl]
        refine ⟨fun h => ?_, fun h => absurd h (by simp)⟩
        have := h.1 c corner
        have := (arm_cols sorted c (c-1) c).mpr ⟨le_rfl,this⟩
        rw [shape] at this
        exact absurd this (cols_nil _ _ _)
      | cons h tl =>
        have cell : ∀ i, i < h ↔ c < rowLength rows i := by
          intro i
          have := arm_cols sorted c i c
          rw [shape, List.map_cons, cols_cons, testBit_full] at this
          constructor
          · intro k; exact (this.mp (Or.inl ⟨rfl,k⟩)).2
          · intro k
            rcases this.mpr ⟨le_rfl,k⟩ with k | k
            · exact k.2
            · exact absurd k.1 (by omega)
        by_cases e : h = c
        · subst e
          have tl4 : ∀ a ∈ tl, a ≤ 4 := fun a m => arm4 a (by rw [shape]; simp [m])
          rw [fits_iff (by omega) small ((h-1)::tl)
            (by intro a m; rcases List.mem_cons.mp m with rfl | m
                · omega
                · exact tl4 a m) _
            (by rw [corner, Bool.cond_true, smallState_x, ite_eq_left rfl])]
          have same : ∀ i j, (i < h ∧ j < rowLength rows i ∧
              ¬ (i = 0 ∧ (0:ℕ).testBit j = true) ∧ ¬ (i = h-1 ∧ q.testBit j = true)) ↔
              Cols 0 ((coreWord h q ++ (h-1)::tl).map full) i j := by
            intro i j
            have far := arm_cols sorted h i j
            rw [shape, List.map_cons, cols_cons, testBit_full] at far
            rw [List.map_append, cols_append, coreWord_cols h q i j (by omega), List.length_map,
              length, Nat.zero_add, List.map_cons, cols_cons, testBit_full]
            simp only [Nat.zero_testBit]
            constructor
            · rintro ⟨a,b,_,d⟩
              by_cases k : j < h
              · exact Or.inl ⟨k,a,d⟩
              · rcases far.mpr ⟨by omega,b⟩ with ⟨rfl,_⟩ | r
                · exact Or.inr (Or.inl ⟨rfl, by
                    by_contra no; exact d ⟨by omega,corner⟩⟩)
                · exact Or.inr (Or.inr r)
            · rintro (⟨a,b,d⟩ | ⟨rfl,b⟩ | r)
              · exact ⟨b, rowbound i j a b, by simp, d⟩
              · exact ⟨by omega, (far.mp (Or.inl ⟨rfl, by omega⟩)).2, by simp, by omega⟩
              · have k := far.mp (Or.inr r)
                have big := r.1
                exact ⟨rowlow i j k.1 k.2, k.2, by simp,
                  fun w => by have := bits j w.2; omega⟩
          exact ⟨fun w => w.2.congr fun i j => (same i j).symm, fun w =>
            ⟨fun j b => by
              have := bits j b
              have := (cell (h-1)).mp (by omega)
              omega, w.congr same⟩⟩
        · rw [none _ (by rw [smallState_x, ite_eq_right e])]
          refine ⟨fun w => ?_, fun w => absurd w (by simp)⟩
          have := (cell (c-1)).mpr (w.1 c corner)
          have := arm_ok.2.1 h (by rw [shape]; exact List.mem_cons_self)
          omega
  constructor
  · rintro ⟨q,bits,lower,up⟩
    have hq : q < 2^(c+1) := by
      by_contra no
      obtain ⟨i,hi,b⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_lt no)
      have := (bits i b).1
      omega
    exact ⟨q, hq, (legs q hq).mpr lower,
      (upper q hq fun j b => (bits j b).1).mp ⟨fun j b => (bits j b).2, up⟩⟩
  · rintro ⟨q,hq,lower,up⟩
    have bits : ∀ j, q.testBit j = true → j ≤ c := by
      intro j b
      by_contra no
      have : q < 2^j := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow this] at b
      exact absurd b (by simp)
    obtain ⟨x,y⟩ := (upper q hq bits).mpr up
    exact ⟨q, fun j b => ⟨bits j b, x j b⟩, (legs q hq).mp lower, y⟩

private theorem testBit_allowed (T : Table) (c : ℕ) (A : SmallState) (q : ℕ) :
    (allowed T c A).testBit q = true ↔ q < 2^(c+1) ∧ fits T c q A = true := by
  have gen : ∀ l : List ℕ, (l.foldr (fun q o => bif fits T c q A then 2^q ||| o else o)
      0).testBit q = true ↔ q ∈ l ∧ fits T c q A = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons]
      cases k : fits T c a A with
      | false =>
        rw [Bool.cond_false, ih]
        constructor
        · rintro ⟨m,f⟩; exact ⟨List.mem_cons_of_mem _ m, f⟩
        · rintro ⟨m,f⟩
          rcases List.mem_cons.mp m with rfl | m
          · rw [k] at f; exact absurd f (by simp)
          · exact ⟨m,f⟩
      | true =>
        rw [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
          decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨m,f⟩)
          · exact ⟨List.mem_cons_self, k⟩
          · exact ⟨List.mem_cons_of_mem _ m, f⟩
        · rintro ⟨m,f⟩
          rcases List.mem_cons.mp m with rfl | m
          · exact Or.inl rfl
          · exact Or.inr ⟨m,f⟩
  rw [allowed, gen, List.mem_range]

/-- The answer for one core size, read off the checked table of pairs. -/
theorem small_tileable {rows : List ℕ} {c : ℕ} {tab : List (List SmallState)}
    {bad : ℕ → SmallState → ℕ → SmallState → Bool} (two : 2 ≤ c) (small : c ≤ 4)
    (shut : closed c (SmallState.next smallTable c) SmallState.same tab = true)
    (first : SmallState.start ∈ tab.getD 0 [])
    (pairs : pairsChecked smallTable c tab bad = true)
    (sorted : rows.Pairwise (· ≥ ·)) (wide : c ≤ rowLength rows (c-1))
    (low : rowLength rows c ≤ c) (arm_ok : Word c (arm rows c)) (leg_ok : Word c (rows.drop c))
    (area : (c*c + (smallState c (arm rows c)).rest + (smallState c (rows.drop c)).rest) % 3 = 0) :
    Tileable (diagram rows) ↔ bad ((arm rows c).headD 0) (smallState c (arm rows c))
      ((rows.drop c).headD 0) (smallState c (rows.drop c)) = false := by
  obtain ⟨memA,topA⟩ := word_state SmallState.same_eq shut _ first _ arm_ok
  obtain ⟨memL,topL⟩ := word_state SmallState.same_eq shut _ first _ leg_ok
  simp only [pairsChecked, List.all_eq_true, List.mem_range, Bool.or_eq_true] at pairs
  have key := pairs _ (by omega) _ memA _ (by omega) _ memL
  change (!Nat.beq ((c*c + (smallState c (arm rows c)).rest +
    (smallState c (rows.drop c)).rest) % 3) 0) = true ∨
    (Nat.beq (allowed smallTable c (smallState c (arm rows c)) &&&
      (smallState c (rows.drop c)).m) 0 == _) = true at key
  rw [area] at key
  have key := eq_of_beq (key.resolve_left (by simp))
  rw [tileable_iff, small_covered two small sorted wide low arm_ok leg_ok]
  change _ ↔ bad _ (smallState c (arm rows c)) _ (smallState c (rows.drop c)) = false
  have key : Nat.beq (allowed smallTable c (smallState c (arm rows c)) &&&
      (smallState c (rows.drop c)).m) 0 = bad ((arm rows c).headD 0) (smallState c (arm rows c))
      ((rows.drop c).headD 0) (smallState c (rows.drop c)) := key
  rw [← key]
  constructor
  · rintro ⟨q,hq,a,b⟩
    cases k : Nat.beq (allowed smallTable c (smallState c (arm rows c)) &&&
        (smallState c (rows.drop c)).m) 0 with
    | false => rfl
    | true =>
      have zero := congrArg (fun n => n.testBit q) (Nat.eq_of_beq_eq_true k)
      simp only [Nat.testBit_and, a, (testBit_allowed _ _ _ _).mpr ⟨hq,b⟩, Nat.zero_testBit] at zero
      exact absurd zero (by simp)
  · intro h
    have ne : allowed smallTable c (smallState c (arm rows c)) &&&
        (smallState c (rows.drop c)).m ≠ 0 := by
      intro z
      rw [z] at h
      exact absurd h (by decide)
    obtain ⟨q,b⟩ := Nat.exists_testBit_of_ne_zero ne
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_allowed] at b
    exact ⟨q, b.1.1, b.2, b.1.2⟩

end LTrominoTilingsOfYoungDiagrams
