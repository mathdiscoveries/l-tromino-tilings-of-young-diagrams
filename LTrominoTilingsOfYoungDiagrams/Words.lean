/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Columns
public import Mathlib.Data.List.Count

/-!
# Finite tables for words of column heights

If condition (b) holds, the columns past the core of a diagram have weakly decreasing heights, at
most one of them equal to 1. Such a list is a word. A sound finite table gives only masks that a
word can absorb. If it is also full at every height from 0 through `C ≤ n` and no letter exceeds
`C`, it gives all of them below `2^n`. A finite list of states that contains the state of the empty
word and is closed under adding a letter describes every word.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- Weakly decreasing letters between 1 and `C`, with at most one letter 1. -/
def Word (C : ℕ) (hs : List ℕ) : Prop :=
  hs.Pairwise (· ≥ ·) ∧ (∀ h ∈ hs, 1 ≤ h ∧ h ≤ C) ∧ hs.count 1 ≤ 1

theorem Word.tail {C h : ℕ} {hs : List ℕ} (w : Word C (h::hs)) : Word C hs :=
  ⟨(List.pairwise_cons.mp w.1).2, fun a m => w.2.1 a (List.mem_cons_of_mem _ m),
    le_trans List.count_le_count_cons w.2.2⟩

theorem Word.head {C h : ℕ} {hs : List ℕ} (w : Word C (h::hs)) :
    1 ≤ h ∧ h ≤ C ∧ hs.headD 0 ≤ h ∧ ¬ (h = 1 ∧ hs.headD 0 = 1) := by
  refine ⟨(w.2.1 h List.mem_cons_self).1, (w.2.1 h List.mem_cons_self).2, ?_, ?_⟩
  · cases hs with
    | nil => exact Nat.zero_le _
    | cons a l => exact (List.pairwise_cons.mp w.1).1 a List.mem_cons_self
  · rintro ⟨rfl,e⟩
    cases hs with
    | nil => simp at e
    | cons a l =>
      have e : a = 1 := e
      subst e
      have := w.2.2
      simp at this

/-- `tab.getD t []` lists states of words with first letter `t`. The table is closed when every
allowed new letter leads from a listed state to a listed state. -/
def closed {σ : Type} (C : ℕ) (next : ℕ → σ → σ) (same : σ → σ → Bool)
    (tab : List (List σ)) : Bool :=
  (List.range (C+1)).all fun t => (tab.getD t []).all fun s =>
    (List.range (C+1)).all fun h =>
      (Nat.beq h 0 || Nat.blt h t || (Nat.beq h 1 && Nat.beq t 1)) ||
        (tab.getD h []).any (same (next h s))

theorem word_state {σ : Type} {C : ℕ} {next : ℕ → σ → σ} {same : σ → σ → Bool}
    {tab : List (List σ)} (eq : ∀ s t, same s t = true → s = t)
    (ok : closed C next same tab = true) (start : σ) (first : start ∈ tab.getD 0 [])
    (hs : List ℕ) (w : Word C hs) :
    hs.foldr next start ∈ tab.getD (hs.headD 0) [] ∧ hs.headD 0 ≤ C := by
  induction hs with
  | nil => exact ⟨first, Nat.zero_le _⟩
  | cons h hs ih =>
    obtain ⟨mem,top⟩ := ih w.tail
    obtain ⟨pos,le,mono,one⟩ := w.head
    simp only [closed, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
      Nat.blt_eq] at ok
    rcases ok _ (by omega) _ mem h (by omega) with ((a | a) | a) | a
    · have := Nat.eq_of_beq_eq_true a; omega
    · omega
    · exact absurd ⟨Nat.eq_of_beq_eq_true a.1, Nat.eq_of_beq_eq_true a.2⟩ one
    · obtain ⟨t,ht,e⟩ := List.any_eq_true.mp a
      rw [List.foldr_cons, eq _ _ e]
      exact ⟨ht, le⟩

/-- A table lists, for each height `h`, pairs of a mask `p` inside the full column and a set of
masks, written as a number whose bits are the members. -/
abbrev Table := List (List (ℕ × ℕ))

/-- The set of masks that, according to the table `T`, a column of height `h` absorbs when the
later columns absorb the masks in `m`. -/
def step (T : Table) (h m : ℕ) : ℕ :=
  (T.getD h []).foldr (fun e o => bif m.testBit e.1 then e.2 ||| o else o) 0

theorem testBit_step (T : Table) (h m a : ℕ) : (step T h m).testBit a = true ↔
    ∃ e ∈ T.getD h [], m.testBit e.1 = true ∧ e.2.testBit a = true := by
  unfold step
  induction T.getD h [] with
  | nil => simp
  | cons e l ih =>
    rw [List.foldr_cons]
    cases k : m.testBit e.1 with
    | false => rw [Bool.cond_false, ih]; simp [k]
    | true => rw [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, ih]; simp [k]

/-- The set of masks in one column that, according to the table `T`, the word `hs` of following
columns absorbs. If `tableSound n T` and `tableFull n C T` hold and all letters are at most
`C ≤ n`, its members below `2^n` are exactly the masks below `2^n` that the word absorbs
(`bites_exact`). -/
def bites (T : Table) (hs : List ℕ) : ℕ := hs.foldr (step T) 1

/-- Every listed mask is absorbed. -/
def tableSound (n : ℕ) (T : Table) : Bool :=
  (List.range T.length).all fun h => (T.getD h []).all fun e =>
    Nat.beq (e.1 &&& full h) e.1 && Nat.blt e.2 (2^(2^n)) &&
      (List.range (2^n)).all fun a => !e.2.testBit a || cover n a (full h ^^^ e.1)

/-- Every absorbed mask is listed, for heights up to `C`. -/
def tableFull (n C : ℕ) (T : Table) : Bool :=
  (List.range (C+1)).all fun h => (List.range (2^h)).all fun p =>
    (T.getD h []).any fun e => Nat.beq e.1 p &&
      (List.range (2^n)).all fun a => !cover n a (full h ^^^ p) || e.2.testBit a

theorem tableSound_entry {n : ℕ} {T : Table} (ok : tableSound n T = true) {h a : ℕ}
    {e : ℕ × ℕ} (mem : e ∈ T.getD h []) (bit : e.2.testBit a = true) :
    e.1 &&& full h = e.1 ∧ cover n a (full h ^^^ e.1) = true := by
  have hl : h < T.length := by
    by_contra no
    rw [List.getD_eq_default _ _ (by omega)] at mem
    simp at mem
  simp only [tableSound, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨sub,lt⟩,all⟩ := ok h hl e mem
  have ha : a < 2^n := by
    by_contra no
    have : e.2 < 2^a := lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow this] at bit
    exact absurd bit (by simp)
  have := all a ha
  rw [bit] at this
  exact ⟨Nat.eq_of_beq_eq_true sub, by simpa using this⟩

private theorem testBit_unit (a : ℕ) : (1 : ℕ).testBit a = true ↔ a = 0 := by
  cases a with
  | zero => simp
  | succ a => simp [Nat.testBit_succ]

theorem covered_empty_column (c : ℕ) : Covered (Cols c [0]) :=
  coveredBy_empty _ fun i j => by simp [cols_cons, cols_nil]

theorem bites_sound {n : ℕ} {T : Table} (ok : tableSound n T = true) (hs : List ℕ) :
    ∀ a, (bites T hs).testBit a = true → ∀ c, Covered (Cols c (a::hs.map full)) := by
  induction hs with
  | nil =>
    intro a h c
    rw [(testBit_unit a).mp h]
    exact covered_empty_column c
  | cons b hs ih =>
    intro a h c
    obtain ⟨e,mem,p,q⟩ := (testBit_step T b (bites T hs) a).mp h
    obtain ⟨sub,cov⟩ := tableSound_entry ok mem q
    exact sweep_sound sub cov (ih e.1 p (c+1))

theorem bites_exact {n C : ℕ} {T : Table} (ok : tableSound n T = true)
    (all : tableFull n C T = true) (small : C ≤ n) (hs : List ℕ) (le : ∀ h ∈ hs, h ≤ C) :
    ∀ a c, a < 2^n → ((bites T hs).testBit a = true ↔ Covered (Cols c (a::hs.map full))) := by
  induction hs with
  | nil =>
    intro a c _
    refine ⟨fun h => bites_sound ok [] a h c, fun h => ?_⟩
    rw [single_column h]
    exact (testBit_unit 0).mpr rfl
  | cons b hs ih =>
    intro a c ha
    refine ⟨fun h => bites_sound ok _ a h c, fun h => ?_⟩
    have hb : b ≤ C := le b List.mem_cons_self
    obtain ⟨p,sub,cov,rest⟩ := sweep_complete ha (full_lt b n (by omega)) h
    have hp : p < 2^b := by
      rw [← sub]
      exact lt_of_le_of_lt Nat.and_le_right (full_lt b b le_rfl)
    have pn : p < 2^n := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega))
    have tail := (ih (fun h m => le h (List.mem_cons_of_mem _ m)) p (c+1) pn).mpr rest
    simp only [tableFull, List.all_eq_true, List.mem_range, List.any_eq_true,
      Bool.and_eq_true] at all
    obtain ⟨e,mem,ep,bits⟩ := all b (by omega) p hp
    have ep := Nat.eq_of_beq_eq_true ep
    have bit := bits a ha
    rw [cov] at bit
    exact (testBit_step T b (bites T hs) a).mpr ⟨e, mem, ep ▸ tail, by simpa using bit⟩

/-- Check a sweep through the columns `a :: bs`, where `xs` lists the masks left over in each of
the columns `bs`. The mask left in the last column is `p`. -/
def chain (n : ℕ) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | a, [], [], p => Nat.beq a p
  | a, b::bs, x::xs, p => Nat.beq (x &&& b) x && cover n a (b ^^^ x) && chain n x bs xs p
  | _, _, _, _ => false

theorem chain_sound {n p : ℕ} {ms : List ℕ} (rest : ∀ c, Covered (Cols c (p::ms)))
    (bs : List ℕ) : ∀ a xs, chain n a bs xs p = true → ∀ c, Covered (Cols c (a::(bs ++ ms))) := by
  induction bs with
  | nil =>
    intro a xs h c
    cases xs with
    | nil =>
      rw [Nat.eq_of_beq_eq_true h]
      exact rest c
    | cons x xs => simp [chain] at h
  | cons b bs ih =>
    intro a xs h c
    cases xs with
    | nil => simp [chain] at h
    | cons x xs =>
      simp only [chain, Bool.and_eq_true] at h
      exact sweep_sound (Nat.eq_of_beq_eq_true h.1.1) h.1.2 (ih x xs h.2 (c+1))

end LTrominoTilingsOfYoungDiagrams
