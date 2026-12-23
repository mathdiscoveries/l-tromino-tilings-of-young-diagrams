/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LTrominoTilingsOfYoungDiagrams.Checks

/-!
# Tables for a strip of four rows

A strip of four rows is removed from a diagram with at least nine rows of length 5 or more.
-/

@[expose] public section
set_option autoImplicit false

namespace LTrominoTilingsOfYoungDiagrams

/-- Masks absorbed by one column of the strip. -/
def stripTable : Table :=
  [[(0, 1)],
    [(0, 8), (1, 1)],
    [(0, 2), (1, 72), (3, 1)],
    [(0, 16512), (1, 32784), (3, 64), (4, 2), (6, 8), (7, 1)],
    [(0, 1088), (1, 18560), (3, 1073742096), (4, 16384), (6, 134250496), (8, 16512), (10, 32768),
     (11, 64), (14, 8), (15, 1)],
    [(0, 1073774592), (1, 263168), (3, 4210688), (4, 263168), (6, 526336), (7, 256),
     (11, 1073741824), (14, 134217728), (18, 2176), (19, 1073742096), (22, 134250496), (27, 64),
     (30, 8)]]

/-- States of the arm past the strip, listed by first letter. -/
def stripArms : List (List BigState) :=
  [[⟨0, 1⟩],
    [⟨1, 8⟩],
    [⟨2, 2⟩, ⟨1, 72⟩, ⟨0, 1⟩],
    [⟨0, 16512⟩, ⟨0, 1⟩, ⟨2, 32784⟩, ⟨2, 2⟩, ⟨1, 72⟩, ⟨1, 64⟩, ⟨1, 8⟩],
    [⟨1, 1088⟩, ⟨2, 134250496⟩, ⟨0, 1⟩, ⟨1, 8⟩, ⟨2, 1073742096⟩, ⟨0, 16512⟩, ⟨0, 18560⟩, ⟨1, 72⟩,
     ⟨2, 1207992592⟩, ⟨0, 16513⟩, ⟨1, 1096⟩, ⟨0, 16385⟩],
    [⟨2, 1073774592⟩, ⟨1, 8⟩, ⟨0, 4210688⟩, ⟨2, 134250496⟩, ⟨1, 64⟩, ⟨0, 526336⟩, ⟨2, 1073742096⟩,
     ⟨1, 263176⟩, ⟨0, 4212864⟩, ⟨2, 1207992576⟩, ⟨1, 72⟩, ⟨0, 4737024⟩, ⟨2, 1207992592⟩,
     ⟨1, 263240⟩, ⟨0, 4737152⟩, ⟨2, 134217984⟩, ⟨1, 263168⟩, ⟨0, 2176⟩, ⟨2, 1073742080⟩,
     ⟨2, 1207959808⟩, ⟨2, 1207992320⟩]]

/-- States of an arm with any number of columns of height 4 in front. -/
def stripStates : List BigState :=
  [⟨0, 1⟩, ⟨0, 2176⟩, ⟨0, 16385⟩, ⟨0, 16512⟩, ⟨0, 16513⟩, ⟨0, 18560⟩, ⟨0, 526336⟩, ⟨0, 4210688⟩,
   ⟨0, 4212864⟩, ⟨0, 4737024⟩, ⟨0, 4737152⟩, ⟨1, 8⟩, ⟨1, 64⟩, ⟨1, 72⟩, ⟨1, 1088⟩, ⟨1, 1096⟩,
   ⟨1, 263168⟩, ⟨1, 263176⟩, ⟨1, 263240⟩, ⟨2, 2⟩, ⟨2, 32768⟩, ⟨2, 32784⟩, ⟨2, 134217984⟩,
   ⟨2, 134250496⟩, ⟨2, 1073742080⟩, ⟨2, 1073742096⟩, ⟨2, 1073774592⟩, ⟨2, 1073774864⟩,
   ⟨2, 1207959808⟩, ⟨2, 1207992320⟩, ⟨2, 1207992576⟩, ⟨2, 1207992592⟩]

/-- Sweeps of the first five columns. -/
def stripEntries : List Entry :=
  [⟨0, 0, 4, [9, 4, 3, 14], 14⟩, ⟨0, 0, 3, [2, 9, 0, 15], 15⟩, ⟨0, 0, 6, [0, 31, 0, 15], 15⟩,
   ⟨4, 1, 0, [6, 10, 0, 15], 15⟩, ⟨4, 1, 3, [2, 8, 3, 14], 14⟩, ⟨4, 1, 6, [0, 30, 3, 14], 14⟩,
   ⟨3, 2, 4, [0, 31, 0, 15], 15⟩, ⟨6, 2, 0, [4, 8, 3, 14], 14⟩, ⟨0, 0, 0, [5, 0, 15, 6], 6⟩,
   ⟨4, 1, 4, [6, 26, 4, 3], 3⟩, ⟨3, 2, 3, [10, 0, 15, 6], 6⟩, ⟨3, 2, 6, [2, 25, 4, 3], 3⟩,
   ⟨0, 0, 3, [1, 12, 7, 8], 8⟩, ⟨0, 0, 6, [22, 3, 13, 8], 8⟩, ⟨4, 1, 0, [6, 12, 7, 8], 8⟩,
   ⟨6, 2, 4, [4, 24, 7, 8], 8⟩, ⟨0, 0, 0, [5, 0, 15, 10], 10⟩, ⟨0, 0, 4, [6, 27, 6, 11], 11⟩,
   ⟨4, 1, 4, [10, 0, 15, 6], 6⟩, ⟨4, 1, 3, [8, 2, 12, 11], 11⟩, ⟨4, 1, 6, [22, 2, 12, 11], 11⟩,
   ⟨3, 2, 0, [0, 15, 6, 11], 11⟩, ⟨3, 2, 3, [10, 0, 15, 10], 10⟩, ⟨6, 2, 6, [20, 0, 15, 6], 6⟩,
   ⟨0, 0, 0, [6, 13, 4, 3], 3⟩, ⟨0, 0, 4, [6, 27, 5, 0], 0⟩, ⟨0, 0, 3, [1, 12, 7, 1], 1⟩,
   ⟨0, 0, 6, [22, 3, 14, 1], 1⟩, ⟨4, 1, 0, [6, 12, 7, 1], 1⟩, ⟨4, 1, 4, [10, 0, 15, 10], 10⟩,
   ⟨4, 1, 3, [8, 2, 9, 0], 0⟩, ⟨4, 1, 6, [0, 30, 5, 0], 0⟩, ⟨3, 2, 0, [0, 15, 5, 0], 0⟩,
   ⟨3, 2, 3, [12, 7, 8, 3], 3⟩, ⟨6, 2, 4, [4, 24, 7, 1], 1⟩, ⟨6, 2, 6, [20, 0, 15, 10], 10⟩]

theorem stripTable_sound : tableSound 5 stripTable = true := by decide +kernel
theorem stripArms_closed :
    closed 5 (BigState.next stripTable) BigState.same stripArms = true := by decide +kernel
theorem stripStates_closed : stripClosed stripTable stripArms stripStates = true := by
  decide +kernel
theorem stripEntries_ok : (stripEntries.all fun e => e.stripOk) = true := by decide +kernel
theorem strip_pairs : stripPairs stripEntries stripStates = true := by decide +kernel

end LTrominoTilingsOfYoungDiagrams
