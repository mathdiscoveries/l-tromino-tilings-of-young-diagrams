/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Diagram
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Covering two neighbouring columns

Cells are counted from 0 here. A finite set of cells in one column is a bit mask. The Boolean
test `cover n a b` decides whether the masks `a` and `b` below `2^n`, placed in two neighbouring
columns, are covered exactly by L-trominoes that all use both columns.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- The tile contains the cell in row `i` and column `j`, both counted from 0. -/
def Tile.has (t : Tile) (i j : ℕ) : Prop := (i+1,j+1) ∈ t.cells

/-- Pairwise disjoint tiles, all with property `K`, cover exactly the cells in `S`. -/
def CoveredBy (K : Tile → Prop) (S : ℕ → ℕ → Prop) : Prop :=
  ∃ ts : Finset Tile, (∀ t ∈ ts, K t) ∧
    (∀ t ∈ ts, ∀ u ∈ ts, ∀ i j, t.has i j → u.has i j → t = u) ∧
    ∀ i j, S i j ↔ ∃ t ∈ ts, t.has i j

/-- Some disjoint tiles cover exactly the cells in `S`. -/
def Covered (S : ℕ → ℕ → Prop) : Prop := CoveredBy (fun _ => True) S

theorem has_nw (r c i j : ℕ) : (Tile.mk r c .nw).has i j ↔
    (i = r ∧ j = c+1) ∨ (i = r+1 ∧ j = c) ∨ (i = r+1 ∧ j = c+1) := by
  simp [Tile.has, Tile.cells]

theorem has_ne (r c i j : ℕ) : (Tile.mk r c .ne).has i j ↔
    (i = r ∧ j = c) ∨ (i = r+1 ∧ j = c) ∨ (i = r+1 ∧ j = c+1) := by
  simp [Tile.has, Tile.cells]

theorem has_sw (r c i j : ℕ) : (Tile.mk r c .sw).has i j ↔
    (i = r ∧ j = c) ∨ (i = r ∧ j = c+1) ∨ (i = r+1 ∧ j = c+1) := by
  simp [Tile.has, Tile.cells]

theorem has_se (r c i j : ℕ) : (Tile.mk r c .se).has i j ↔
    (i = r ∧ j = c) ∨ (i = r ∧ j = c+1) ∨ (i = r+1 ∧ j = c) := by
  simp [Tile.has, Tile.cells]

theorem Tile.has_bounds {t : Tile} {i j : ℕ} (h : t.has i j) :
    (i = t.row ∨ i = t.row+1) ∧ (j = t.col ∨ j = t.col+1) := by
  rcases t with ⟨r,c,m⟩
  cases m <;> simp only [has_nw, has_ne, has_sw, has_se] at h ⊢ <;> omega

theorem Tile.has_row (t : Tile) : ∃ j, t.has t.row j := by
  rcases t with ⟨r,c,m⟩
  cases m
  · exact ⟨c+1, by simp [has_nw]⟩
  · exact ⟨c, by simp [has_ne]⟩
  · exact ⟨c, by simp [has_sw]⟩
  · exact ⟨c, by simp [has_se]⟩

theorem Tile.has_next_row (t : Tile) : ∃ j, t.has (t.row+1) j := by
  rcases t with ⟨r,c,m⟩
  cases m
  · exact ⟨c, by simp [has_nw]⟩
  · exact ⟨c, by simp [has_ne]⟩
  · exact ⟨c+1, by simp [has_sw]⟩
  · exact ⟨c, by simp [has_se]⟩

theorem Tile.has_col (t : Tile) : ∃ i, t.has i t.col := by
  rcases t with ⟨r,c,m⟩
  cases m
  · exact ⟨r+1, by simp [has_nw]⟩
  · exact ⟨r, by simp [has_ne]⟩
  · exact ⟨r, by simp [has_sw]⟩
  · exact ⟨r, by simp [has_se]⟩

theorem Tile.has_next_col (t : Tile) : ∃ i, t.has i (t.col+1) := by
  rcases t with ⟨r,c,m⟩
  cases m
  · exact ⟨r, by simp [has_nw]⟩
  · exact ⟨r+1, by simp [has_ne]⟩
  · exact ⟨r, by simp [has_sw]⟩
  · exact ⟨r, by simp [has_se]⟩

/-- Two tiles in the same 2 × 2 box share a cell. -/
theorem same_box_meet (t u : Tile) (row : t.row = u.row) (col : t.col = u.col) :
    ∃ i j, t.has i j ∧ u.has i j := by
  rcases t with ⟨r,c,m⟩
  rcases u with ⟨r',c',m'⟩
  simp only at row col
  subst row col
  cases m <;> cases m' <;> simp only [has_nw, has_ne, has_sw, has_se]
  all_goals first
    | exact ⟨r, c, by omega, by omega⟩
    | exact ⟨r, c+1, by omega, by omega⟩
    | exact ⟨r+1, c, by omega, by omega⟩

theorem CoveredBy.mono {K L : Tile → Prop} {S : ℕ → ℕ → Prop} (h : CoveredBy K S)
    (kl : ∀ t, K t → L t) : CoveredBy L S := by
  obtain ⟨ts,k,d,s⟩ := h
  exact ⟨ts, fun t ht => kl t (k t ht), d, s⟩

theorem CoveredBy.congr {K : Tile → Prop} {S R : ℕ → ℕ → Prop} (h : CoveredBy K S)
    (e : ∀ i j, R i j ↔ S i j) : CoveredBy K R := by
  obtain ⟨ts,k,d,s⟩ := h
  exact ⟨ts, k, d, fun i j => (e i j).trans (s i j)⟩

theorem coveredBy_empty (K : Tile → Prop) {S : ℕ → ℕ → Prop} (h : ∀ i j, ¬ S i j) :
    CoveredBy K S :=
  ⟨∅, by simp, by simp, fun i j => by simp [h i j]⟩

theorem coveredBy_single {K : Tile → Prop} (t : Tile) (k : K t) : CoveredBy K t.has := by
  refine ⟨{t}, by simpa using k, ?_, fun i j => by simp⟩
  intro a ha b hb _ _ _ _
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

/-- Coverings of disjoint sets of cells combine. -/
theorem CoveredBy.union {K : Tile → Prop} {S R U : ℕ → ℕ → Prop} (hs : CoveredBy K S)
    (hr : CoveredBy K R) (apart : ∀ i j, S i j → ¬ R i j) (e : ∀ i j, U i j ↔ S i j ∨ R i j) :
    CoveredBy K U := by
  classical
  obtain ⟨ts,k,d,s⟩ := hs
  obtain ⟨us,k',d',s'⟩ := hr
  refine ⟨ts ∪ us, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact k t h
    · exact k' t h
  · intro t ht u hu i j a b
    rcases Finset.mem_union.mp ht with h | h <;> rcases Finset.mem_union.mp hu with h' | h'
    · exact d t h u h' i j a b
    · exact absurd ((s' i j).mpr ⟨u,h',b⟩) (apart i j ((s i j).mpr ⟨t,h,a⟩))
    · exact absurd ((s' i j).mpr ⟨t,h,a⟩) (apart i j ((s i j).mpr ⟨u,h',b⟩))
    · exact d' t h u h' i j a b
  · intro i j
    rw [e, s, s']
    constructor
    · rintro (⟨t,h,a⟩ | ⟨t,h,a⟩)
      · exact ⟨t, Finset.mem_union_left _ h, a⟩
      · exact ⟨t, Finset.mem_union_right _ h, a⟩
    · rintro ⟨t,h,a⟩
      rcases Finset.mem_union.mp h with h | h
      · exact Or.inl ⟨t,h,a⟩
      · exact Or.inr ⟨t,h,a⟩

/-- Sort the tiles by a property `Q`. -/
theorem CoveredBy.split {K : Tile → Prop} {S : ℕ → ℕ → Prop} (h : CoveredBy K S)
    (Q : Tile → Prop) : ∃ A B : ℕ → ℕ → Prop,
      CoveredBy (fun t => K t ∧ Q t) A ∧ CoveredBy (fun t => K t ∧ ¬ Q t) B ∧
      (∀ i j, A i j → ¬ B i j) ∧ ∀ i j, S i j ↔ A i j ∨ B i j := by
  classical
  obtain ⟨ts,k,d,s⟩ := h
  refine ⟨fun i j => ∃ t ∈ ts.filter Q, t.has i j,
    fun i j => ∃ t ∈ ts.filter (fun t => ¬ Q t), t.has i j,
    ⟨ts.filter Q, ?_, ?_, fun _ _ => Iff.rfl⟩,
    ⟨ts.filter (fun t => ¬ Q t), ?_, ?_, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
  · intro t ht
    have := Finset.mem_filter.mp ht
    exact ⟨k t this.1, this.2⟩
  · intro t ht u hu
    exact d t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1
  · intro t ht
    have := Finset.mem_filter.mp ht
    exact ⟨k t this.1, this.2⟩
  · intro t ht u hu
    exact d t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1
  · rintro i j ⟨t,ht,a⟩ ⟨u,hu,b⟩
    have ht := Finset.mem_filter.mp ht
    have hu := Finset.mem_filter.mp hu
    exact hu.2 (d t ht.1 u hu.1 i j a b ▸ ht.2)
  · intro i j
    rw [s]
    constructor
    · rintro ⟨t,ht,a⟩
      by_cases q : Q t
      · exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨ht,q⟩, a⟩
      · exact Or.inr ⟨t, Finset.mem_filter.mpr ⟨ht,q⟩, a⟩
    · rintro (⟨t,ht,a⟩ | ⟨t,ht,a⟩) <;> exact ⟨t, (Finset.mem_filter.mp ht).1, a⟩

/-- A covered cell lies in a tile inside the region, and the other tiles cover the rest. -/
theorem CoveredBy.pick {K : Tile → Prop} {S : ℕ → ℕ → Prop} (h : CoveredBy K S)
    {i j : ℕ} (cell : S i j) : ∃ t, K t ∧ t.has i j ∧ (∀ a b, t.has a b → S a b) ∧
      CoveredBy K (fun a b => S a b ∧ ¬ t.has a b) := by
  classical
  obtain ⟨ts,k,d,s⟩ := h
  obtain ⟨t,ht,a⟩ := (s i j).mp cell
  refine ⟨t, k t ht, a, fun a b h => (s a b).mpr ⟨t,ht,h⟩, ts.erase t, ?_, ?_, ?_⟩
  · intro u hu
    exact k u (Finset.mem_of_mem_erase hu)
  · intro u hu v hv
    exact d u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  · intro x y
    change (S x y ∧ ¬ t.has x y) ↔ _
    rw [s]
    constructor
    · rintro ⟨⟨u,hu,b⟩,no⟩
      refine ⟨u, Finset.mem_erase.mpr ⟨?_,hu⟩, b⟩
      rintro rfl
      exact no b
    · rintro ⟨u,hu,b⟩
      have hu := Finset.mem_erase.mp hu
      exact ⟨⟨u,hu.2,b⟩, fun c => hu.1 (d u hu.2 t ht x y b c)⟩

/-- Properties that follow from the cells of a tile lying in the region. -/
theorem CoveredBy.restrict {K L : Tile → Prop} {S : ℕ → ℕ → Prop} (h : CoveredBy K S)
    (kl : ∀ t, K t → (∀ i j, t.has i j → S i j) → L t) : CoveredBy L S := by
  obtain ⟨ts,k,d,s⟩ := h
  exact ⟨ts, fun t ht => kl t (k t ht) (fun i j a => (s i j).mpr ⟨t,ht,a⟩), d, s⟩

/-- The cells of masks `a` and `b` in columns `c` and `c+1`, with bit 0 in row `r`. -/
def Pair (r c a b i j : ℕ) : Prop :=
  r ≤ i ∧ ((j = c ∧ a.testBit (i-r) = true) ∨ (j = c+1 ∧ b.testBit (i-r) = true))

/-- Decide whether masks `a` and `b` below `2^n` in two neighbouring columns have an exact
cover by L-trominoes that use both columns. The two low bits stand for the top row. If both are 0,
the row is skipped. If one is 1, only one tile can cover the row, and if both are 1, two tiles
are tried. -/
def cover : ℕ → ℕ → ℕ → Bool
  | 0, a, b => Nat.beq a 0 && Nat.beq b 0
  | n+1, a, b =>
    bif Nat.beq (a % 2) 0 then
      bif Nat.beq (b % 2) 0 then cover n (a/2) (b/2)
      else Nat.beq (a/2 % 2) 1 && Nat.beq (b/2 % 2) 1 && cover n (a/2-1) (b/2-1)
    else
      bif Nat.beq (b % 2) 0 then
        Nat.beq (a/2 % 2) 1 && Nat.beq (b/2 % 2) 1 && cover n (a/2-1) (b/2-1)
      else (Nat.beq (a/2 % 2) 1 && cover n (a/2-1) (b/2)) ||
        (Nat.beq (b/2 % 2) 1 && cover n (a/2) (b/2-1))

theorem cover_step (n a b : ℕ) : cover (n+1) a b = true ↔
    (a % 2 = 0 ∧ b % 2 = 0 ∧ cover n (a/2) (b/2) = true) ∨
    (a % 2 = 0 ∧ b % 2 = 1 ∧ a/2 % 2 = 1 ∧ b/2 % 2 = 1 ∧ cover n (a/2-1) (b/2-1) = true) ∨
    (a % 2 = 1 ∧ b % 2 = 0 ∧ a/2 % 2 = 1 ∧ b/2 % 2 = 1 ∧ cover n (a/2-1) (b/2-1) = true) ∨
    (a % 2 = 1 ∧ b % 2 = 1 ∧ a/2 % 2 = 1 ∧ cover n (a/2-1) (b/2) = true) ∨
    (a % 2 = 1 ∧ b % 2 = 1 ∧ b/2 % 2 = 1 ∧ cover n (a/2) (b/2-1) = true) := by
  have f : Nat.beq 1 0 = false := rfl
  rcases Nat.mod_two_eq_zero_or_one a with a0 | a0 <;>
    rcases Nat.mod_two_eq_zero_or_one b with b0 | b0 <;>
    simp [cover, a0, b0, f, and_assoc]

private theorem pair_low (r c a b i j : ℕ) (low : i ≤ r) :
    Pair r c a b i j ↔ i = r ∧ ((j = c ∧ a % 2 = 1) ∨ (j = c+1 ∧ b % 2 = 1)) := by
  by_cases e : i = r
  · subst e
    simp [Pair]
  · exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 e⟩

private theorem pair_down (r c a b i j : ℕ) (h : r < i) :
    Pair r c a b i j ↔ Pair (r+1) c (a/2) (b/2) i j := by
  obtain ⟨k,rfl⟩ : ∃ k, i = r+1+k := ⟨i-(r+1), by omega⟩
  have e : r+1+k-r = k+1 := by omega
  have f : r+1+k-(r+1) = k := by omega
  simp only [Pair, e, f, Nat.testBit_succ]
  constructor <;> rintro ⟨_,h⟩ <;> exact ⟨by omega, h⟩

/-- Taking away one tile whose box starts at row `r` leaves the masks `a'`, `b'` one row
lower. It is enough to check the two rows of the box. -/
private theorem peel (r c a b a' b' : ℕ) (m : Corner) (ha : a'/2 = a/2/2) (hb : b'/2 = b/2/2)
    (first : ∀ j, ((j = c ∧ a % 2 = 1) ∨ (j = c+1 ∧ b % 2 = 1)) ↔ (Tile.mk r c m).has r j)
    (second : ∀ j, ((j = c ∧ a/2 % 2 = 1) ∨ (j = c+1 ∧ b/2 % 2 = 1)) ↔
      (Tile.mk r c m).has (r+1) j ∨ ((j = c ∧ a' % 2 = 1) ∨ (j = c+1 ∧ b' % 2 = 1)))
    (apart : ∀ j, (Tile.mk r c m).has (r+1) j →
      ¬ ((j = c ∧ a' % 2 = 1) ∨ (j = c+1 ∧ b' % 2 = 1))) :
    (∀ i j, (Tile.mk r c m).has i j → ¬ Pair (r+1) c a' b' i j) ∧
    ∀ i j, Pair r c a b i j ↔ (Tile.mk r c m).has i j ∨ Pair (r+1) c a' b' i j := by
  have box : ∀ i j, (Tile.mk r c m).has i j → i = r ∨ i = r+1 := fun i j h => (Tile.has_bounds h).1
  constructor
  · intro i j t p
    rcases box i j t with rfl | rfl
    · exact absurd p.1 (by omega)
    · rw [pair_low _ _ _ _ _ _ le_rfl] at p
      exact apart j t p.2
  · intro i j
    rcases Nat.lt_trichotomy i r with l | e | l
    · constructor
      · intro h; exact absurd h.1 (by omega)
      · rintro (h | h)
        · have := box i j h; omega
        · exact absurd h.1 (by omega)
    · subst e
      rw [pair_low _ _ _ _ _ _ le_rfl, first j]
      constructor
      · intro h; exact Or.inl h.2
      · rintro (h | h)
        · exact ⟨rfl,h⟩
        · exact absurd h.1 (by omega)
    · by_cases e : i = r+1
      · subst e
        rw [pair_down _ _ _ _ _ _ l, pair_low _ _ _ _ _ _ le_rfl, pair_low _ _ _ _ _ _ le_rfl,
          second j]
        simp
      · rw [pair_down _ _ _ _ _ _ l, pair_down (r+1) _ _ _ _ _ (by omega),
          pair_down (r+1) c a' b' _ _ (by omega), ha, hb]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · have := box i j h; omega
          · exact h

private theorem peel_nw (r c a b : ℕ) (a0 : a % 2 = 0) (b0 : b % 2 = 1) (a1 : a/2 % 2 = 1)
    (b1 : b/2 % 2 = 1) :
    (∀ i j, (Tile.mk r c .nw).has i j → ¬ Pair (r+1) c (a/2-1) (b/2-1) i j) ∧
    ∀ i j, Pair r c a b i j ↔ (Tile.mk r c .nw).has i j ∨ Pair (r+1) c (a/2-1) (b/2-1) i j := by
  apply peel <;> (try intro j) <;> (try rw [has_nw]) <;> omega

private theorem peel_ne (r c a b : ℕ) (a0 : a % 2 = 1) (b0 : b % 2 = 0) (a1 : a/2 % 2 = 1)
    (b1 : b/2 % 2 = 1) :
    (∀ i j, (Tile.mk r c .ne).has i j → ¬ Pair (r+1) c (a/2-1) (b/2-1) i j) ∧
    ∀ i j, Pair r c a b i j ↔ (Tile.mk r c .ne).has i j ∨ Pair (r+1) c (a/2-1) (b/2-1) i j := by
  apply peel <;> (try intro j) <;> (try rw [has_ne]) <;> omega

private theorem peel_se (r c a b : ℕ) (a0 : a % 2 = 1) (b0 : b % 2 = 1) (a1 : a/2 % 2 = 1) :
    (∀ i j, (Tile.mk r c .se).has i j → ¬ Pair (r+1) c (a/2-1) (b/2) i j) ∧
    ∀ i j, Pair r c a b i j ↔ (Tile.mk r c .se).has i j ∨ Pair (r+1) c (a/2-1) (b/2) i j := by
  apply peel <;> (try intro j) <;> (try rw [has_se]) <;> omega

private theorem peel_sw (r c a b : ℕ) (a0 : a % 2 = 1) (b0 : b % 2 = 1) (b1 : b/2 % 2 = 1) :
    (∀ i j, (Tile.mk r c .sw).has i j → ¬ Pair (r+1) c (a/2) (b/2-1) i j) ∧
    ∀ i j, Pair r c a b i j ↔ (Tile.mk r c .sw).has i j ∨ Pair (r+1) c (a/2) (b/2-1) i j := by
  apply peel <;> (try intro j) <;> (try rw [has_sw]) <;> omega

private theorem pair_skip (r c a b : ℕ) (a0 : a % 2 = 0) (b0 : b % 2 = 0) (i j : ℕ) :
    Pair r c a b i j ↔ Pair (r+1) c (a/2) (b/2) i j := by
  by_cases l : i ≤ r
  · rw [pair_low _ _ _ _ _ _ l]
    exact ⟨fun h => by omega, fun h => absurd h.1 (by omega)⟩
  · exact pair_down _ _ _ _ _ _ (by omega)

/-- `cover` only accepts masks that have an exact cover. -/
theorem cover_sound (n : ℕ) : ∀ a b r c : ℕ, cover n a b = true → Covered (Pair r c a b) := by
  induction n with
  | zero =>
    intro a b r c h
    simp only [cover, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
    exact coveredBy_empty _ (by simp [Pair])
  | succ n ih =>
    intro a b r c h
    have join : ∀ (m : Corner) (a' b' : ℕ), cover n a' b' = true →
        (∀ i j, (Tile.mk r c m).has i j → ¬ Pair (r+1) c a' b' i j) ∧
        (∀ i j, Pair r c a b i j ↔ (Tile.mk r c m).has i j ∨ Pair (r+1) c a' b' i j) →
        Covered (Pair r c a b) := fun m a' b' ok e =>
      (coveredBy_single _ trivial).union (ih a' b' (r+1) c ok) e.1 e.2
    rcases (cover_step n a b).mp h with ⟨a0,b0,h⟩ | ⟨a0,b0,a1,b1,h⟩ | ⟨a0,b0,a1,b1,h⟩ |
      ⟨a0,b0,a1,h⟩ | ⟨a0,b0,b1,h⟩
    · exact (ih _ _ (r+1) c h).congr (pair_skip r c a b a0 b0)
    · exact join .nw _ _ h (peel_nw r c a b a0 b0 a1 b1)
    · exact join .ne _ _ h (peel_ne r c a b a0 b0 a1 b1)
    · exact join .se _ _ h (peel_se r c a b a0 b0 a1)
    · exact join .sw _ _ h (peel_sw r c a b a0 b0 b1)

/-- `cover n` accepts all masks below `2^n` that have an exact cover. -/
theorem cover_complete (n : ℕ) : ∀ a b r c : ℕ, a < 2^n → b < 2^n →
    CoveredBy (fun t => t.col = c ∧ r ≤ t.row) (Pair r c a b) → cover n a b = true := by
  induction n with
  | zero =>
    intro a b r c ha hb _
    have ha : a = 0 := by simpa using ha
    have hb : b = 0 := by simpa using hb
    subst ha hb
    rfl
  | succ n ih =>
    intro a b r c ha hb h
    have ha' : a/2 < 2^n := by rw [pow_succ] at ha; omega
    have hb' : b/2 < 2^n := by rw [pow_succ] at hb; omega
    rw [cover_step]
    by_cases empty : a % 2 = 0 ∧ b % 2 = 0
    · obtain ⟨a0,b0⟩ := empty
      refine Or.inl ⟨a0, b0, ih _ _ (r+1) c ha' hb' ?_⟩
      have up : CoveredBy (fun t => t.col = c ∧ r+1 ≤ t.row) (Pair r c a b) := by
        refine h.restrict fun t k inside => ⟨k.1, ?_⟩
        obtain ⟨j,hj⟩ := t.has_row
        exact ((pair_skip r c a b a0 b0 _ _).mp (inside _ _ hj)).1
      exact up.congr fun i j => (pair_skip r c a b a0 b0 i j).symm
    · have cell : ∃ j, Pair r c a b r j := by
        rcases Nat.mod_two_eq_zero_or_one a with a0 | a0
        · exact ⟨c+1, (pair_low _ _ _ _ _ _ le_rfl).mpr (by omega)⟩
        · exact ⟨c, (pair_low _ _ _ _ _ _ le_rfl).mpr (by omega)⟩
      obtain ⟨j,cell⟩ := cell
      obtain ⟨t,⟨tc,tr⟩,tj,inside,rest⟩ := h.pick cell
      have row : t.row = r := by have := Tile.has_bounds tj; omega
      have up : CoveredBy (fun t => t.col = c ∧ r+1 ≤ t.row)
          (fun x y => Pair r c a b x y ∧ ¬ t.has x y) := by
        refine rest.restrict fun u k out => ⟨k.1, ?_⟩
        by_contra no
        obtain ⟨x,y,p,q⟩ := same_box_meet u t (by omega) (by omega)
        exact (out x y p).2 q
      have clear : ∀ y, Pair r c a b r y → t.has r y := by
        intro y p
        by_contra no
        obtain ⟨u,⟨_,ur⟩,uy,_,_⟩ := up.pick (i := r) (j := y) ⟨p,no⟩
        have := Tile.has_bounds uy
        omega
      obtain ⟨r',c',m⟩ := t
      simp only at row tc
      subst row tc
      have finish : ∀ a' b' : ℕ, a' < 2^n → b' < 2^n →
          (∀ i j, (Tile.mk r' c' m).has i j → ¬ Pair (r'+1) c' a' b' i j) ∧
          (∀ i j, Pair r' c' a b i j ↔ (Tile.mk r' c' m).has i j ∨ Pair (r'+1) c' a' b' i j) →
          cover n a' b' = true := by
        intro a' b' la lb e
        refine ih a' b' (r'+1) c' la lb (up.congr fun i j => ?_)
        have := e.1 i j
        have := e.2 i j
        tauto
      have cl0 := clear c'
      have cl1 := clear (c'+1)
      have in0 := inside r' c'
      have in1 := inside r' (c'+1)
      have in2 := inside (r'+1) c'
      have in3 := inside (r'+1) (c'+1)
      rw [pair_low _ _ _ _ _ _ le_rfl] at cl0 cl1 in0 in1
      rw [pair_down _ _ _ _ _ _ (by omega), pair_low _ _ _ _ _ _ le_rfl] at in2 in3
      cases m
      · rw [has_nw] at cl0 cl1 in0 in1 in2 in3
        have a0 : a % 2 = 0 := by omega
        have b0 : b % 2 = 1 := by omega
        have a1 : a/2 % 2 = 1 := by omega
        have b1 : b/2 % 2 = 1 := by omega
        exact Or.inr (Or.inl ⟨a0, b0, a1, b1,
          finish _ _ (by omega) (by omega) (peel_nw r' c' a b a0 b0 a1 b1)⟩)
      · rw [has_ne] at cl0 cl1 in0 in1 in2 in3
        have a0 : a % 2 = 1 := by omega
        have b0 : b % 2 = 0 := by omega
        have a1 : a/2 % 2 = 1 := by omega
        have b1 : b/2 % 2 = 1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨a0, b0, a1, b1,
          finish _ _ (by omega) (by omega) (peel_ne r' c' a b a0 b0 a1 b1)⟩))
      · rw [has_sw] at cl0 cl1 in0 in1 in2 in3
        have a0 : a % 2 = 1 := by omega
        have b0 : b % 2 = 1 := by omega
        have b1 : b/2 % 2 = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a0, b0, b1,
          finish _ _ ha' (by omega) (peel_sw r' c' a b a0 b0 b1)⟩)))
      · rw [has_se] at cl0 cl1 in0 in1 in2 in3
        have a0 : a % 2 = 1 := by omega
        have b0 : b % 2 = 1 := by omega
        have a1 : a/2 % 2 = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, b0, a1,
          finish _ _ (by omega) hb' (peel_se r' c' a b a0 b0 a1)⟩)))

end LTrominoTilingsOfYoungDiagrams
