/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Cover
public import LTrominoTilingsOfYoungDiagrams.Transpose
public import Mathlib.Data.List.GetD

/-!
# Sweeping a region column by column

A region is a list of column masks. The tiles that start in the first column cover it together
with part of the second column, so the first column can be removed.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- The cells of the masks `ms`, placed in columns `c`, `c+1`, and so on. -/
def Cols (c : ℕ) (ms : List ℕ) (i j : ℕ) : Prop :=
  c ≤ j ∧ (ms.getD (j-c) 0).testBit i = true

theorem cols_cons (c m : ℕ) (ms : List ℕ) (i j : ℕ) :
    Cols c (m::ms) i j ↔ (j = c ∧ m.testBit i = true) ∨ Cols (c+1) ms i j := by
  unfold Cols
  rcases Nat.lt_trichotomy j c with l | rfl | l
  · exact ⟨fun h => absurd h.1 (by omega), fun h => by omega⟩
  · simp
  · obtain ⟨k,rfl⟩ : ∃ k, j = c+1+k := ⟨j-(c+1), by omega⟩
    rw [show c+1+k-c = k+1 by omega, show c+1+k-(c+1) = k by omega, List.getD_cons_succ]
    constructor
    · rintro ⟨_,h⟩; exact Or.inr ⟨by omega,h⟩
    · rintro (h | ⟨_,h⟩)
      · omega
      · exact ⟨by omega,h⟩

theorem cols_nil (c i j : ℕ) : ¬ Cols c [] i j := by simp [Cols]

/-- Masks given by a function on the column number. -/
theorem cols_map_range (c N : ℕ) (f : ℕ → ℕ) (i j : ℕ) :
    Cols c ((List.range N).map f) i j ↔ c ≤ j ∧ j < c+N ∧ (f (j-c)).testBit i = true := by
  unfold Cols
  by_cases h : j-c < N
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp only [List.getElem_map, List.getElem_range]
    constructor
    · rintro ⟨a,b⟩; exact ⟨a, by omega, b⟩
    · rintro ⟨a,_,b⟩; exact ⟨a,b⟩
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    constructor
    · rintro ⟨_,b⟩; simp at b
    · rintro ⟨_,_,_⟩; omega

theorem cols_append (c : ℕ) (l ms : List ℕ) (i j : ℕ) :
    Cols c (l ++ ms) i j ↔ Cols c l i j ∨ Cols (c+l.length) ms i j := by
  induction l generalizing c with
  | nil => simp [cols_nil]
  | cons a l ih =>
    rw [List.cons_append, cols_cons, cols_cons, ih, or_assoc, List.length_cons,
      show c+1+l.length = c+(l.length+1) by omega]

/-- Every predicate on the bits of `b` is the bit set of a mask inside `b`. -/
theorem exists_submask (Q : ℕ → Prop) (b : ℕ) :
    ∃ p : ℕ, ∀ i, p.testBit i = true ↔ b.testBit i = true ∧ Q i := by
  classical
  induction b using Nat.strong_induction_on generalizing Q with
  | _ b ih =>
    by_cases zero : b = 0
    · exact ⟨0, by simp [zero]⟩
    · obtain ⟨p,hp⟩ := ih (b/2) (by omega) (fun i => Q (i+1))
      refine ⟨2*p + (if b % 2 = 1 ∧ Q 0 then 1 else 0), fun i => ?_⟩
      cases i with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero]
        by_cases h : b % 2 = 1 ∧ Q 0
        · simp [h]
        · rw [ite_eq_right h]
          simpa using h
      | succ i =>
        rw [Nat.testBit_succ, Nat.testBit_succ, ← hp]
        have : (2*p + (if b % 2 = 1 ∧ Q 0 then 1 else 0))/2 = p := by split <;> omega
        rw [this]

theorem submask_iff (p b : ℕ) :
    p &&& b = p ↔ ∀ i, p.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i a
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at a
    exact a.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases e : p.testBit i with
    | false => rfl
    | true => simpa using h i e

/-- The bits of `b` outside the submask `p`. -/
theorem testBit_diff (p b : ℕ) (sub : p &&& b = p) (i : ℕ) :
    (b ^^^ p).testBit i = true ↔ b.testBit i = true ∧ ¬ p.testBit i = true := by
  have h := (submask_iff p b).mp sub i
  rw [Nat.testBit_xor]
  cases a : p.testBit i <;> cases e : b.testBit i <;> simp_all

/-- One step of the sweep: cover the first column, using the part `b \ p` of the second. -/
theorem sweep_sound {n a b p c : ℕ} {ms : List ℕ} (sub : p &&& b = p)
    (ok : cover n a (b ^^^ p) = true) (rest : Covered (Cols (c+1) (p::ms))) :
    Covered (Cols c (a::b::ms)) := by
  refine (cover_sound n a (b ^^^ p) 0 c ok).union rest ?_ ?_
  · intro i j x y
    rw [cols_cons] at y
    simp only [Pair, Nat.sub_zero, testBit_diff p b sub] at x
    have := fun h : Cols (c+1+1) ms i j => h.1
    rcases x.2 with x | x <;> rcases y with y | y
    · omega
    · have := this y; omega
    · exact x.2.2 y.2
    · have := this y; omega
  · intro i j
    rw [cols_cons, cols_cons, cols_cons]
    simp only [Pair, Nat.sub_zero, testBit_diff p b sub]
    have le := (submask_iff p b).mp sub i
    constructor
    · rintro (h | h | h)
      · exact Or.inl ⟨Nat.zero_le _, Or.inl h⟩
      · by_cases e : p.testBit i = true
        · exact Or.inr (Or.inl ⟨h.1,e⟩)
        · exact Or.inl ⟨Nat.zero_le _, Or.inr ⟨h.1,h.2,e⟩⟩
      · exact Or.inr (Or.inr h)
    · rintro (⟨_, h | h⟩ | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
      · exact Or.inr (Or.inl ⟨h.1,le h.2⟩)
      · exact Or.inr (Or.inr h)

/-- If both masks are below `2^n`, every covering arises from such a step. -/
theorem sweep_complete {n a b c : ℕ} {ms : List ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (h : Covered (Cols c (a::b::ms))) :
    ∃ p, p &&& b = p ∧ cover n a (b ^^^ p) = true ∧ Covered (Cols (c+1) (p::ms)) := by
  obtain ⟨A,B,left,right,apart,whole⟩ := CoveredBy.split h (fun t => t.col = c)
  have inA : ∀ i j, A i j → Cols c (a::b::ms) i j := fun i j x => (whole i j).mpr (Or.inl x)
  have inB : ∀ i j, B i j → Cols c (a::b::ms) i j := fun i j x => (whole i j).mpr (Or.inr x)
  have colA : ∀ i j, A i j → j = c ∨ j = c+1 := by
    intro i j x
    obtain ⟨t,⟨_,tc⟩,tx,_⟩ := left.pick x
    have := Tile.has_bounds tx
    omega
  have colB : ∀ i j, B i j → c+1 ≤ j := by
    intro i j x
    obtain ⟨t,⟨_,tc⟩,tx,ins,_⟩ := right.pick x
    obtain ⟨k,hk⟩ := t.has_col
    have := (inB _ _ (ins _ _ hk)).1
    have := Tile.has_bounds tx
    omega
  obtain ⟨p,hp⟩ := exists_submask (fun i => B i (c+1)) b
  have sub : p &&& b = p := (submask_iff p b).mpr fun i x => ((hp i).mp x).1
  have second : ∀ i, Cols c (a::b::ms) i (c+1) ↔ b.testBit i = true := by
    intro i
    rw [cols_cons, cols_cons]
    constructor
    · rintro (h | h | h)
      · omega
      · exact h.2
      · exact absurd h.1 (by omega)
    · intro h; exact Or.inr (Or.inl ⟨rfl,h⟩)
  have first : ∀ i, Cols c (a::b::ms) i c ↔ a.testBit i = true := by
    intro i
    rw [cols_cons]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact absurd h.1 (by omega)
    · intro h; exact Or.inl ⟨rfl,h⟩
  have sm : b ^^^ p < 2^n := Nat.xor_lt_two_pow hb
    (lt_of_le_of_lt (by rw [← sub]; exact Nat.and_le_right) hb)
  refine ⟨p, sub, cover_complete n a (b ^^^ p) 0 c ha sm ?_, ?_⟩
  · refine (left.mono fun t k => ⟨k.2, Nat.zero_le _⟩).congr fun i j => ?_
    simp only [Pair, Nat.sub_zero, testBit_diff p b sub, hp]
    constructor
    · rintro ⟨_, ⟨rfl,x⟩ | ⟨rfl,x,y⟩⟩
      · refine ((whole _ _).mp ((first i).mpr x)).resolve_right fun z => ?_
        have := colB _ _ z
        omega
      · exact ((whole _ _).mp ((second i).mpr x)).resolve_right fun z => y ⟨x,z⟩
    · intro x
      rcases colA i j x with rfl | rfl
      · exact ⟨Nat.zero_le _, Or.inl ⟨rfl, (first i).mp (inA _ _ x)⟩⟩
      · exact ⟨Nat.zero_le _, Or.inr ⟨rfl, (second i).mp (inA _ _ x), fun z => apart _ _ x z.2⟩⟩
  · refine (right.mono fun _ _ => trivial).congr fun i j => ?_
    rw [cols_cons, hp]
    constructor
    · rintro (⟨rfl,_,y⟩ | y)
      · exact y
      · have big := y.1
        have : Cols c (a::b::ms) i j := by
          rw [cols_cons, cols_cons]; exact Or.inr (Or.inr y)
        refine ((whole _ _).mp this).resolve_left fun z => ?_
        have := colA _ _ z
        omega
    · intro y
      have low := colB i j y
      have all := inB i j y
      by_cases e : j = c+1
      · subst e
        exact Or.inl ⟨rfl, (second i).mp all, y⟩
      · rw [cols_cons, cols_cons] at all
        rcases all with h | h | h
        · omega
        · omega
        · exact Or.inr h

/-- The one-column list `[a]` is covered only when `a` is empty. -/
theorem single_column {a c : ℕ} (h : Covered (Cols c [a])) : a = 0 := by
  by_contra ne
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero ne
  have cell : Cols c [a] i c := by rw [cols_cons]; exact Or.inl ⟨rfl,hi⟩
  obtain ⟨t,_,_,ins,_⟩ := CoveredBy.pick h cell
  obtain ⟨x,hx⟩ := t.has_col
  obtain ⟨y,hy⟩ := t.has_next_col
  have hx := ins _ _ hx
  have hy := ins _ _ hy
  simp only [cols_cons, cols_nil, or_false] at hx hy
  omega

/-- A full column of height `h`. -/
def full (h : ℕ) : ℕ := 2^h - 1

theorem testBit_full (h i : ℕ) : (full h).testBit i = true ↔ i < h := by
  simp [full, Nat.testBit_two_pow_sub_one]

theorem full_lt (h n : ℕ) (le : h ≤ n) : full h < 2^n := by
  have : 2^h ≤ 2^n := Nat.pow_le_pow_right (by omega) le
  have : 0 < 2^h := Nat.two_pow_pos h
  unfold full
  omega

theorem has_transpose (t : Tile) (i j : ℕ) : t.transpose.has i j ↔ t.has j i :=
  mem_transpose_tile t (i+1,j+1)

theorem Covered.transpose {S : ℕ → ℕ → Prop} (h : Covered S) : Covered (fun i j => S j i) := by
  classical
  obtain ⟨ts,_,d,s⟩ := h
  refine ⟨ts.image Tile.transpose, fun _ _ => trivial, ?_, ?_⟩
  · intro t ht u hu i j a b
    obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp hu
    rw [has_transpose] at a b
    rw [d t' ht' u' hu' j i a b]
  · intro i j
    change S j i ↔ _
    rw [s]
    constructor
    · rintro ⟨t,ht,a⟩
      exact ⟨_, Finset.mem_image_of_mem _ ht, (has_transpose t i j).mpr a⟩
    · rintro ⟨t,ht,a⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u, hu, (has_transpose u i j).mp a⟩

/-- Move every tile down by `k` rows. -/
theorem Covered.lower {S : ℕ → ℕ → Prop} (h : Covered S) (k : ℕ) :
    Covered (fun i j => k ≤ i ∧ S (i-k) j) := by
  classical
  obtain ⟨ts,_,d,s⟩ := h
  have move : ∀ (t : Tile) i j, (Tile.mk (t.row+k) t.col t.missing).has i j ↔
      k ≤ i ∧ t.has (i-k) j := by
    rintro ⟨r,c,m⟩ i j
    cases m <;> simp only [has_nw, has_ne, has_sw, has_se] <;> omega
  refine ⟨ts.image (fun t => Tile.mk (t.row+k) t.col t.missing), fun _ _ => trivial, ?_, ?_⟩
  · intro t ht u hu i j a b
    obtain ⟨t',ht',rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp hu
    rw [move] at a b
    rw [d t' ht' u' hu' _ j a.2 b.2]
  · intro i j
    change (k ≤ i ∧ S (i-k) j) ↔ _
    rw [s]
    constructor
    · rintro ⟨le,t,ht,a⟩
      exact ⟨_, Finset.mem_image_of_mem _ ht, (move t i j).mpr ⟨le,a⟩⟩
    · rintro ⟨t,ht,a⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      have := (move u i j).mp a
      exact ⟨this.1, u, hu, this.2⟩

/-- The diagram is tileable exactly when its cells, counted from 0, can be covered. -/
theorem tileable_iff (rows : List ℕ) :
    Tileable (diagram rows) ↔ Covered (fun i j => j < rowLength rows i) := by
  have cell : ∀ i j, (i+1,j+1) ∈ diagram rows ↔ j < rowLength rows i := by
    intro i j
    simp only [diagram, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨a,_,b,hb,ha,e⟩
      have : a = i := by omega
      have : b = j := by omega
      subst a b
      exact hb
    · intro h
      refine ⟨i, ?_, j, h, rfl, rfl⟩
      by_contra no
      rw [rowLength, List.getD_eq_default _ _ (by omega)] at h
      omega
  have pos : ∀ (t : Tile) (x : Cell), x ∈ t.cells → ∃ i j, x = (i+1,j+1) := by
    rintro ⟨r,c,m⟩ ⟨a,b⟩ h
    refine ⟨a-1, b-1, ?_⟩
    cases m <;> simp [Tile.cells] at h <;> ext <;> simp <;> omega
  have dpos : ∀ x ∈ diagram rows, ∃ i j, x = (i+1,j+1) := by
    intro x h
    simp only [diagram, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨i,_,j,_,rfl⟩ := h
    exact ⟨i,j,rfl⟩
  constructor
  · rintro ⟨ts,d,s⟩
    refine ⟨ts, fun _ _ => trivial, ?_, ?_⟩
    · intro t ht u hu i j a b
      by_contra ne
      exact Finset.disjoint_left.mp (d t ht u hu ne) a b
    · intro i j
      change j < rowLength rows i ↔ _
      rw [← cell, ← s, Finset.mem_biUnion]
      rfl
  · rintro ⟨ts,_,d,s⟩
    refine ⟨ts, ?_, ?_⟩
    · intro t ht u hu ne
      apply Finset.disjoint_left.mpr
      intro x a b
      obtain ⟨i,j,rfl⟩ := pos t x a
      exact ne (d t ht u hu i j a b)
    · ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨t,ht,a⟩
        obtain ⟨i,j,rfl⟩ := pos t x a
        exact (cell i j).mpr ((s i j).mpr ⟨t,ht,a⟩)
      · intro a
        obtain ⟨i,j,rfl⟩ := dpos x a
        exact (s i j).mp ((cell i j).mp a)

end LTrominoTilingsOfYoungDiagrams
