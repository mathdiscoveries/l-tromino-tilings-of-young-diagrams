# How the Lean proof works

The Lean proof follows `proof.md` for the necessity of (a) and (b), for hooks and for the Durfee
bound. For Durfee side 2, 3 and 4, and for the case λ_5 ≥ 5, it uses finite tables that the Lean
kernel checks with `decide +kernel`. The statements proved are the same.

Mask positions and the numbers of rows and columns in this file start at 0, as in the sweep proofs.
The cells of `diagram` and `Tile.cells` start at (1, 1), as in `Challenge.lean`, and the parts are
numbered λ_1, λ_2, and so on.

## 1. Sweeping by columns (`Cover.lean`, `Columns.lean`)

A set of cells in one column is a bit mask. `cover n a b` decides whether the masks a and b below
2^n, placed in two neighbouring columns, are covered exactly by L-trominoes that each use both
columns. It is proved correct in both directions (`cover_sound`, `cover_complete`).

Every L-tromino uses exactly two neighbouring columns. So a region whose first column has mask a and
second column mask b, both below 2^n, is tileable exactly when, for some p ⊆ b, the pair (a, b \ p)
is covered and the region that starts with column p is tileable (`sweep_sound`, `sweep_complete`).

## 2. Core, arm and leg (`Words.lean`, `Arms.lean`)

Fix an a × b core with a ≥ 2, such that the first row below it has length at most b. The arm is the
list of heights of the columns past the core. The leg is the list of lengths of the rows below it.
If condition (b) holds, each list is weakly decreasing with at most one entry 1. Such a list is
called a word. Its entries, the letters, are at most a in the arm and at most b in the leg.

`bites` computes, by a finite table, which masks a word can absorb: the column next to the word is
filled in that mask by tiles that also fill the word. If the table is sound, every listed mask
really can be absorbed. If the table is also full at every height from 0 through C, where every
letter is at most C and C ≤ n, no other mask below 2^n can be absorbed (`bites_exact`). Here n is
the number of rows that both checks allow for a mask. A finite list of states that contains the
start state and is closed under adding a letter contains the state of every word (`word_state`).
This turns a statement about all arms and legs into a finite check.

`glue` splits a tiling along the last row of the core into a tiling of the leg with a bite q, and a
tiling of the core and arm without q. This holds in both directions.

## 3. Durfee side 2, 3 and 4 (`SmallTables.lean`, `SmallSquares.lean`, `Classification.lean`)

The core is the Durfee square, of side c. All letters are at most c ≤ 4, and `smallTable` is both
sound and full up to 4. A state keeps the absorbed masks, the size mod 3 and a few flags that count
letters. The kernel checks that the lists `tab2`, `tab3`, `tab4` are closed. It also goes through
every pair of an arm state and a leg state (`pairsChecked`). If the total size of core, arm and leg
is divisible by 3, it tests that the pair is marked by `bad2`, `bad3` or `bad4` exactly when the leg
absorbs no bite that the core and the arm allow.

So `small_tileable` gives both directions at once for the diagrams of Durfee side c whose arm and
leg are words and whose size is divisible by 3: the marked ones have no tiling, and all others have
one. `Classification.lean` then shows by counting letters that, under (a) and (b), the marked pairs
are exactly E1 at side 2, E1 and E2 at side 3, and E3 at side 4. This replaces Sections 2.2, 2.3 and
7 of `proof.md`. `ExceptionalOne.lean` also keeps the direct proof that E1 has no tiling.

## 4. The case λ_5 ≥ 5 (`Checks.lean`, `Base5.lean` to `Base8.lean`, `Strip.lean`, `FiveSquare.lean`)

`notched_five` proves more than is needed, so that the induction works. If (b) holds and λ_5 ≥ 5,
then the diagram without one of the notches ∅, {2}, {0, 1}, {1, 2} in its first row is tileable, and
the notch has size n mod 3. When 3 divides n the notch is empty, which is the converse direction
of C2.

The proof is a strong induction on the number of rows.

* **At least nine rows have length 5 or more.** The new diagram has a first row of length λ_6
  followed by the rows from the sixth on. It has four rows fewer, and it still satisfies (b) and
  λ_5 ≥ 5. The induction hypothesis tiles all of it except one of the notches. What is left is the
  first four rows, the part of the fifth row in the columns j with λ_6 ≤ j < λ_5, and the notch of
  the smaller diagram. The table in `Strip.lean` tiles this strip except for a notch in the first
  row of λ (`strip_cover`).
* **Between five and eight rows have length 5 or more.** The core is that many rows and five
  columns. Sound tables for the arm and the leg, and a list of explicit sweeps of the core, settle
  every pair of states (`base_cover` with `Base5.lean` to `Base8.lean`).

Only soundness of these tables is needed, because this part only builds tilings. The necessity of
(a) and (b) is `necessary_conditions`.

## 5. Putting C1 together

If λ_2 ≤ 1, use `hook_classification`. Otherwise the Durfee side is at least 2. If it is 2, 3 or 4,
use Section 3. If λ_5 ≥ 5, use `five_square` and the fact that no exceptional partition has λ_5 ≥ 5
(`exceptional_fifth_row`).

## 6. What the kernel checks

The tables were found by a program outside Lean. The proof does not trust that program: the Lean
kernel evaluates closed Boolean checks on the tables, and the proofs show directly that the state of
the empty word is in each list of states to which `word_state` is applied. The package uses no
`native_decide`.
