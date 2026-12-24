/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Sanity

/-!
# Tests of the helper definitions

`Sanity.lean` tests the definitions used in the three main statements. This file tests
definitions that only the proofs use, most of them with one test that holds and one that fails.
-/

public section
set_option autoImplicit false
namespace LTrominoTilingsOfYoungDiagrams.HelperTests

open LTrominoTilingsOfYoungDiagrams.Sanity

theorem upper_tile_meets_left : MeetsColumn upperTile 1 := ⟨1,by decide⟩
theorem upper_tile_avoids_third : ¬ MeetsColumn upperTile 3 := by
  rintro ⟨r,hr⟩
  simp [Tile.cells,upperTile] at hr

theorem coincident_neighbours_rejected : ¬ OppositeNeighbours 2 3 3 := by
  unfold OppositeNeighbours
  decide +kernel

/-! ## Covers and masks -/

theorem tile_has_corner : upperTile.has 0 0 := by unfold Tile.has; decide
theorem tile_misses_corner : ¬ upperTile.has 1 1 := by unfold Tile.has; decide

theorem covered_by_itself : CoveredBy (fun t => t = upperTile) upperTile.has :=
  coveredBy_single upperTile rfl
theorem covered_by_no_tile : ¬ CoveredBy (fun _ => False) upperTile.has := fun h =>
  (h.pick tile_has_corner).elim fun _ k => k.1

theorem pair_first_column : Pair 0 0 3 1 1 0 := by unfold Pair; decide
theorem pair_second_column : ¬ Pair 0 0 3 1 1 1 := by unfold Pair; decide
theorem cover_one_tile : cover 2 3 1 = true := by decide +kernel
theorem cover_two_cells : cover 2 1 1 = false := by decide +kernel

theorem cols_first : Cols 0 [3,1] 1 0 := by unfold Cols; decide
theorem cols_second : ¬ Cols 0 [3,1] 1 1 := by unfold Cols; decide
theorem full_three : full 3 = 7 := by decide
theorem full_three_not_eight : full 3 ≠ 8 := by decide

theorem word_example : Word 3 [3,2,1] := by unfold Word; decide +kernel
theorem word_two_ones : ¬ Word 3 [2,1,1] := by unfold Word; decide +kernel

/-! ## Tables -/

theorem closed_start_only :
    closed 0 (BigState.next stripTable) BigState.same [[BigState.start]] = true := by
  decide +kernel
theorem not_closed_without_successor :
    closed 1 (BigState.next stripTable) BigState.same [[BigState.start]] = false := by
  decide +kernel

/-- A column of height 1 followed by nothing completes the mask 3. -/
theorem step_one : (step smallTable 1 1).testBit 3 = true := by decide +kernel
theorem step_one_misses : (step smallTable 1 1).testBit 1 = false := by decide +kernel
theorem bites_one : (bites smallTable [1]).testBit 3 = true := by decide +kernel
theorem bites_none : (bites smallTable []).testBit 3 = false := by decide +kernel

theorem table_sound_small : tableSound 2 [[(0,1)],[(0,8)]] = true := by decide +kernel
theorem table_unsound : tableSound 2 [[(0,1)],[(0,2)]] = false := by decide +kernel
theorem table_full_small : tableFull 2 1 [[(0,1)],[(0,8),(1,1)]] = true := by decide +kernel
theorem table_not_full : tableFull 2 1 [[(0,1)],[(1,1)]] = false := by decide +kernel

theorem chain_one : chain 2 3 [1] [0] 0 = true := by decide +kernel
theorem chain_wrong_end : chain 2 3 [1] [0] 1 = false := by decide +kernel

theorem arm_example : arm [5,4,1] 2 = [2,2,1] := by decide +kernel
theorem arm_past_the_end : arm [5,4,1] 5 ≠ [1] := by decide +kernel

/-! ## Cores of side 2, 3 and 4 -/

theorem small_same : SmallState.start.same SmallState.start = true := by decide +kernel
theorem small_differs : SmallState.start.same (SmallState.next smallTable 3 1 .start) = false := by
  decide +kernel
theorem small_next_letter : (SmallState.next smallTable 3 1 .start).one = 1 := by decide +kernel
theorem small_next_other : (SmallState.next smallTable 3 2 .start).one ≠ 1 := by decide +kernel
theorem small_start_empty : SmallState.start.m.testBit 0 = true := by decide +kernel
theorem small_start_nothing_else : SmallState.start.m.testBit 1 = false := by decide +kernel
theorem small_state_sum : (smallState 3 [3,2]).rest = 2 := by decide +kernel
theorem small_state_parity : (smallState 3 [3,3]).odd ≠ 1 := by decide +kernel

theorem core_letter_bitten : coreLetter 3 1 0 = 2 := by decide +kernel
theorem core_letter_whole : coreLetter 3 1 1 ≠ 2 := by decide +kernel
theorem core_word_corner : coreWord 2 2 = [2,1] := by decide +kernel
theorem core_word_whole : coreWord 2 0 ≠ [2,1] := by decide +kernel

/-- The 2 × 2 square without its last corner is one tile. The whole square is not coverable. -/
theorem fits_corner : fits smallTable 2 2 .start = true := by decide +kernel
theorem fits_whole : fits smallTable 2 0 .start = false := by decide +kernel
theorem allowed_corner : (allowed smallTable 2 .start).testBit 2 = true := by decide +kernel
theorem allowed_whole : (allowed smallTable 2 .start).testBit 0 = false := by decide +kernel

/-- The table for `c = 2` fails when no pair is called bad. -/
theorem pairs_need_bad :
    pairsChecked smallTable 2 tab2 (fun _ _ _ _ => false) = false := by decide +kernel

theorem bad2_single_one : bad2 1 .start 0 .start = true := by decide +kernel
theorem bad2_empty : bad2 0 .start 0 .start = false := by decide +kernel
theorem even3_empty : even3 .start = true := by decide +kernel
theorem even3_one_three : even3 (smallState 3 [3]) = false := by decide +kernel
theorem odd31_holds : odd31 (smallState 3 [3,1]) = true := by decide +kernel
theorem odd31_empty : odd31 .start = false := by decide +kernel
theorem low3_two : low3 2 (smallState 3 [2]) = true := by decide +kernel
theorem low3_empty : low3 0 .start = false := by decide +kernel
theorem bad3_square : bad3 0 .start 0 .start = true := by decide +kernel
theorem bad3_good : bad3 3 (smallState 3 [3]) 0 .start = false := by decide +kernel
theorem even31_one : even31 1 (smallState 4 [1]) = true := by decide +kernel
theorem even31_empty : even31 0 .start = false := by decide +kernel
theorem bad4_dog_ear : bad4 1 (smallState 4 [1]) 1 (smallState 4 [1]) = true := by decide +kernel
theorem bad4_square : bad4 0 .start 0 .start = false := by decide +kernel

/-- The listed tables contain the empty word, and no longer pass when a part is dropped. -/
theorem small_tables_start :
    (smallState 2 []) ∈ tab2.getD 0 [] ∧ (smallState 3 []) ∈ tab3.getD 0 [] ∧
      (smallState 4 []) ∈ tab4.getD 0 [] :=
  ⟨List.mem_cons_self, List.mem_cons_self, List.mem_cons_self⟩
theorem small_table_truncated : tableFull 5 4 (smallTable.take 4) = false := by decide +kernel
theorem tab2_truncated :
    closed 2 (SmallState.next smallTable 2) SmallState.same (tab2.take 2) = false := by
  decide +kernel
theorem tab3_truncated :
    closed 3 (SmallState.next smallTable 3) SmallState.same (tab3.take 3) = false := by
  decide +kernel
theorem tab4_truncated :
    closed 4 (SmallState.next smallTable 4) SmallState.same (tab4.take 4) = false := by
  decide +kernel

/-! ## Diagrams with a 5 × 5 square -/

theorem big_same_start : BigState.start.same BigState.start = true := by decide +kernel
theorem big_differs : BigState.start.same (BigState.next stripTable 1 .start) = false := by
  decide +kernel
theorem big_next_sum : (BigState.next stripTable 4 .start).rest = 1 := by decide +kernel
theorem big_next_not_zero : (BigState.next stripTable 4 .start).rest ≠ 0 := by decide +kernel
theorem big_start_empty : BigState.start.m.testBit 0 = true := by decide +kernel
theorem big_start_nothing_else : BigState.start.m.testBit 1 = false := by decide +kernel

theorem notch_corner : (4,1) ∈ notches := by decide +kernel
theorem notch_first_cell : (1,1) ∉ notches := by decide +kernel

theorem core_col_notched : coreCol 5 4 0 2 = 30 := by decide +kernel
theorem core_col_whole : coreCol 5 4 0 1 ≠ 30 := by decide +kernel
theorem strip_col_notched : stripCol 4 0 2 = 14 := by decide +kernel
theorem strip_col_added : stripCol 0 4 2 ≠ 15 := by decide +kernel

theorem entry_ok : (Entry.mk 0 0 3 [9,4,25,12] 12).ok 5 = true := by decide +kernel
theorem entry_wrong_end : (Entry.mk 0 0 3 [9,4,25,12] 13).ok 5 = false := by decide +kernel
theorem strip_entry_ok : (Entry.mk 0 0 4 [9,4,3,14] 14).stripOk = true := by decide +kernel
theorem strip_entry_wrong_end : (Entry.mk 0 0 4 [9,4,3,14] 15).stripOk = false := by
  decide +kernel

theorem reach_nonempty : (reach entries5 .start 1).testBit 0 = true := by decide +kernel
theorem reach_no_entries : reach [] .start 1 = 0 := by decide +kernel
theorem base_pairs_need_entries : basePairs 5 [] armStates5 legStates5 = false := by
  decide +kernel
theorem strip_pairs_need_entries : stripPairs [] stripStates = false := by decide +kernel
theorem strip_states_need_arms : stripClosed stripTable stripArms [BigState.start] = false := by
  decide +kernel

/-- Each table for the core starts from the empty word, and each fails when it is cut short. -/
theorem base_tables_start :
    BigState.start ∈ armStates5.getD 0 [] ∧ BigState.start ∈ legStates5.getD 0 [] ∧
    BigState.start ∈ armStates6.getD 0 [] ∧ BigState.start ∈ legStates6.getD 0 [] ∧
    BigState.start ∈ armStates7.getD 0 [] ∧ BigState.start ∈ legStates7.getD 0 [] ∧
    BigState.start ∈ armStates8.getD 0 [] ∧ BigState.start ∈ legStates8.getD 0 [] ∧
    BigState.start ∈ stripArms.getD 0 [] :=
  ⟨List.mem_cons_self, List.mem_cons_self, List.mem_cons_self, List.mem_cons_self,
    List.mem_cons_self, List.mem_cons_self, List.mem_cons_self, List.mem_cons_self,
    List.mem_cons_self⟩
theorem arm_states_truncated :
    closed 5 (BigState.next armTable5) BigState.same (armStates5.take 5) = false ∧
    closed 6 (BigState.next armTable6) BigState.same (armStates6.take 6) = false ∧
    closed 7 (BigState.next armTable7) BigState.same (armStates7.take 7) = false ∧
    closed 8 (BigState.next armTable8) BigState.same (armStates8.take 8) = false ∧
    closed 5 (BigState.next stripTable) BigState.same (stripArms.take 5) = false := by
  decide +kernel
theorem leg_states_truncated :
    closed 4 (BigState.next legTable5) BigState.same (legStates5.take 4) = false ∧
    closed 4 (BigState.next legTable6) BigState.same (legStates6.take 4) = false ∧
    closed 4 (BigState.next legTable7) BigState.same (legStates7.take 4) = false ∧
    closed 4 (BigState.next legTable8) BigState.same (legStates8.take 4) = false := by
  decide +kernel
theorem entries_fail_other_side :
    (entries5.all fun e => e.ok 6) = false ∧ (entries6.all fun e => e.ok 5) = false ∧
    (entries7.all fun e => e.ok 5) = false ∧ (entries8.all fun e => e.ok 5) = false ∧
    (stripEntries.all fun e => e.ok 5) = false := by decide +kernel
theorem tables_not_full :
    tableFull 6 5 armTable5 = false ∧ tableFull 7 6 armTable6 = false ∧
    tableFull 5 4 legTable5 = false ∧ tableFull 5 4 legTable6 = false ∧
    tableFull 5 4 legTable7 = false ∧ tableFull 5 4 legTable8 = false ∧
    tableFull 5 4 stripTable = false := by decide +kernel

/-- The hook without a notch is covered, and with its corner taken out it is not. -/
theorem notched_hook : Notched [2,1] 0 := by
  unfold Notched
  exact hook_covered.congr fun i j => by simp
theorem notched_hook_corner : ¬ Notched [2,1] 1 := by
  unfold Notched
  intro h
  obtain ⟨t,_,a,sub,_⟩ := h.pick (i := 1) (j := 0) (by decide)
  obtain ⟨i,j,m⟩ := t
  have up : ∀ x y, (Tile.mk i j m).has x y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
    intro x y hxy
    obtain ⟨low,out⟩ := sub x y hxy
    match x, low, out with
    | 0, low, out =>
      have low : y < 2 := low
      have : y ≠ 0 := fun e => out ⟨rfl, by subst e; decide⟩
      omega
    | 1, low, _ => have low : y < 1 := low; omega
    | x+2, low, _ => have low : y < 0 := low; omega
  have cells : ∀ x y, (x+1,y+1) ∈ (Tile.mk i j m).cells → x + y = 1 := by
    intro x y hxy
    have := up x y hxy
    omega
  cases m
  · have p := cells (i+1) j (by simp [Tile.cells]); have q := cells (i+1) (j+1) (by simp [Tile.cells])
    omega
  · have p := cells i j (by simp [Tile.cells]); have q := cells (i+1) j (by simp [Tile.cells])
    omega
  · have p := cells i j (by simp [Tile.cells]); have q := cells i (j+1) (by simp [Tile.cells])
    omega
  · have p := cells i j (by simp [Tile.cells]); have q := cells (i+1) j (by simp [Tile.cells])
    omega

end LTrominoTilingsOfYoungDiagrams.HelperTests
