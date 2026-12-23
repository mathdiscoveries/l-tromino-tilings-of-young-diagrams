# L-tromino tilings of Young diagrams: proof of ZL01 and ZL02 without state tables at Durfee side ≤ 4

Names used throughout: **ZL01** is the classification of the tileable Young diagrams, **ZL02**
is the case λ_5 ≥ 5, in which no exception occurs. Both are stated in `target.md`.

**Scope.** At Durfee side ≤ 4 both directions are proved by hand: necessity in Sections 1–2
and sufficiency in Section 7. At Durfee side ≥ 5 (ZL02), sufficiency rests on the two finite
tables of Section 6, each defined there from scratch.

**Contents.** 0 Conventions and symmetry. 1 Necessity of (a) and (b). 2 The exceptional
families are untileable (by hand). 3 The Durfee bound. 4 Hooks. 5 Two-line transfer and line
sweeps. 6 ZL02: the five-square induction. 7 Durfee side 2, 3, 4 by explicit construction.
8 Proof of ZL01 and ZL02. 9 Published special cases. 10 Computation record. Appendix A:
R_2, R_3, R_4.

---

## 0. Conventions and symmetry

**Cells.** A cell is a pair (i, j) of positive integers, row i counted from the top and
column j from the left. For a partition λ = (λ_1 ≥ … ≥ λ_ℓ ≥ 1) of n ≥ 1 the diagram is
D(λ) = {(i, j) : 1 ≤ i ≤ ℓ, 1 ≤ j ≤ λ_i}; λ_i = 0 for i > ℓ (so in condition (b),
λ_2 = 0 when λ has one row). Column j of D(λ) is
{(1, j), …, (λ'_j, j)}, where λ'_j = #{i : λ_i ≥ j}; λ' is the conjugate partition. For an
integer k ≥ 0, [k] = {1, …, k} ([0] = ∅).

**Tiles.** A box is a set {i, i+1} × {j, j+1}. A tile (L-tromino) is a box minus one of its
four cells. A tiling of a finite cell set S is a set of pairwise disjoint tiles whose union is
S. "S is tileable" means S has a tiling; T(λ) means D(λ) is tileable. Every tile meets
exactly two adjacent rows and exactly two adjacent columns. A cell set S and a cell x ∈ S:
a tile of a tiling of S that contains x lies in one of the (at most four) boxes containing x;
if every box containing x has at most two cells in the set of cells still available, x
cannot be covered ("x is stranded").

**Durfee side.** c(λ) = max{d : λ_d ≥ d} ≥ 1, the side of the largest square [d] × [d]
contained in D(λ). Then λ_c ≥ c and λ_{c+1} ≤ c, so (c+1, c+1) ∉ D(λ).

**Transposition.** The map (i, j) ↦ (j, i) sends D(λ) onto D(λ') and every tile onto a tile
(a box minus a cell goes to a box minus a cell). Hence T(λ) ⇔ T(λ').

**Lemma 0.1 (the criterion is transposition invariant).** Each of (a), (b), E1, E2, E3 holds
for λ if and only if it holds for λ'.

*Proof.* (a): λ and λ' have the same size n. (b): the columns of height 1 are the columns j
with λ_2 < j ≤ λ_1, so λ_1 − λ_2 = #{j : λ'_j = 1}; and #{i : λ_i = 1} = λ'_1 − λ'_2. Thus
"λ_1 ≤ λ_2 + 1" for λ is "at most one part equals 1" for λ', and conversely. E1: if ℓ = 3,
then λ'_1 = 3 and the parts of λ' equal to 3 are the columns of height 3, which number λ_3;
so "ℓ = 3 and λ_3 odd" for λ is exactly "λ'_1 = 3 and an odd number of parts of λ' equal 3",
and conversely. E2: ℓ(λ) = λ'_1 and λ_1 = ℓ(λ'); λ_3 ≥ 3 ⇔ (3, 3) ∈ D(λ) ⇔ λ'_3 ≥ 3;
λ_4 ≤ 3 ⇔ (4, 4) ∉ D(λ) ⇔ λ'_4 ≤ 3. So the frame ℓ ≥ 4, λ_1 ≥ 4, λ_3 ≥ 3 ≥ λ_4 is invariant,
and transposition exchanges A = (λ_1, λ_2, λ_3) and L = (λ'_1, λ'_2, λ'_3); the condition
"A, L ∈ B0, or one in B1 and the other in B2" is symmetric in A and L. E3: for
λ = (2a+3, 2a+2, 2a+2, 4, 3^(2b), 1) one has ℓ = 2b+5, λ'_1 = 2b+5, λ'_2 = λ'_3 = 2b+4
(every part but the final 1 is at least 3), λ'_4 = 4, λ'_j = 3 for 5 ≤ j ≤ 2a+2 (2a−2
columns) and λ'_(2a+3) = 1. So λ' = (2a'+3, 2a'+2, 2a'+2, 4, 3^(2b'), 1) with a' = b+1 ≥ 1
and b' = a−1 ≥ 0, which is E3; the map (a, b) ↦ (b+1, a−1) is an involution. ∎

---

## 1. Necessity of (a) and (b)

**Proposition 1.1.** If D(λ) is tileable, then 3 | n, λ_1 ≤ λ_2 + 1, and at most one part of
λ equals 1.

*Proof.* Every tile has three cells, so 3 | n. Suppose λ_1 ≥ λ_2 + 2 (this includes ℓ = 1
with λ_1 ≥ 2, where λ_2 = 0). The boxes containing x = (1, λ_1) are {1,2} × {λ_1−1, λ_1} and
{1,2} × {λ_1, λ_1+1}. In the first, (2, λ_1−1) and (2, λ_1) are not in D(λ) because
λ_2 ≤ λ_1 − 2; in the second, (1, λ_1+1), (2, λ_1) and (2, λ_1+1) are not in D(λ). Each box
meets D(λ) in at most two cells, so no tile covers x. If two or more parts equal 1, then
λ'_1 − λ'_2 ≥ 2 (proof of Lemma 0.1), so D(λ') is untileable by the first part, and so is
D(λ) by transposition. ∎

---

## 2. The exceptional families are untileable, by hand

This section uses no table and no computer search, and it never
assumes (b): it shows that every λ satisfying E1, E2 or E3 is untileable, whether or not (a)
and (b) hold. Throughout, a tiling 𝒯 of a cell set S is fixed; "column j of S" means the set
of rows i with (i, j) ∈ S.

**Lemma 2.1 (the 3 × 3 square).** [3] × [3] is not tileable.

*Proof.* Its four corners (1,1), (1,3), (3,1), (3,3) lie pairwise in no common box, so a
tiling needs at least four tiles, i.e. at least 12 cells, but the square has 9. ∎

**Lemma 2.2 (Cut 1: an exposed column of three cells).** Let j and j* be adjacent columns
and j° = 2j − j* the other neighbour of j. Suppose column j of S is exactly {1, 2, 3},
(4, j*) ∉ S, and no tile of 𝒯 meets both column j and column j°. Then exactly two tiles of 𝒯
meet column j; they lie in {1,2,3} × {j, j*} and their union is {1,2,3} × {j, j*}. In
particular, if column j* of S does not contain {1, 2, 3}, then no tiling 𝒯 of S satisfies
these hypotheses. If column
j* of S is exactly {1, 2, 3}, then afterwards no tile of 𝒯 other than these two meets
column j*.

*Proof.* A tile meeting column j lies in columns {j, j*} or {j, j°}; the latter is
excluded. A box {3,4} × {j, j*} has at most two cells in S, since (4, j) and (4, j*) are not
in S; so every tile meeting column j lies in {1,2,3} × {j, j*}. Let t be the number of these
tiles and a_1, …, a_t ∈ {1, 2} their numbers of cells in column j; then Σ a = 3, so t ≥ 2,
and they use Σ (3 − a) = 3t − 3 cells of column j* within rows 1..3, so 3t − 3 ≤ 3 and
t ≤ 2. Thus t = 2 and the two tiles use all three cells (1, j*), (2, j*), (3, j*). ∎

**Lemma 2.3 (Cut 2: a tail of height at most two).** Let t be a column such that for every
j ≥ t, column j of S is {1, …, h_j} with h_j ≤ 2, and h_t ≥ 1. Let s = Σ_{j ≥ t} h_j (the
tail area). Then:
1. At most one tile of 𝒯 meets both column t−1 and column t (the crossing tile). Every other
   tile meeting a column ≥ t lies in rows 1–2 and in columns ≥ t.
2. Let k be the number of cells of the crossing tile in column t−1 (k = 0 if there is none).
   Then k ∈ {0, 1, 2} and s + k ≡ 0 (mod 3).
3. If k = 1, the crossing tile is {(1,t), (2,t), (i,t−1)} with i ∈ {1, 2}; in particular
   h_t = 2. If k = 2, it has one cell in column t and two cells of column t−1 in rows 1..3.

Consequently: if s ≡ 0 (mod 3), no tile meets both columns t−1 and t (a closed cut); if
s ≡ 2 (mod 3), then k = 1, so if h_t = 1 (the innermost tail column has a single cell) S is
not tileable. (The case h_t = 1 with s ≡ 2 occurs, for instance, in the bottom wing of
λ = (5,4,4,1,1), which is E2 although it fails (b); the lemma disposes of it at once.)

*Proof.* A box {i, i+1} × {j', j'+1} with j' ≥ t has no cell in rows ≥ 3, so a tile in it
lies in rows 1–2 and columns ≥ t. Any other tile meeting a column ≥ t meets columns t−1 and
t. Suppose two such crossing tiles exist. Column t has at most two cells, so each has
exactly one cell in column t and two in column t−1; the one containing (1, t) is
{(1,t), (1,t−1), (2,t−1)}, and the one containing (2, t) is {(2,t), (1,t−1), (2,t−1)} or
{(2,t), (2,t−1), (3,t−1)}; both contain (2, t−1), a contradiction. The tail cells are
covered by tiles inside the tail (three cells each) and by the 3 − k tail cells of the
crossing tile, so s ≡ 3 − k ≡ −k (mod 3) when the crossing tile exists, and s ≡ 0 when it does
not. If k = 1, the crossing tile has two cells in column t, i.e. (1, t) and (2, t), so it
lies in the box {1,2} × {t−1, t}. If k = 2, its cell in column t is in row 1 or 2, so its
box has rows {1,2} or {2,3}. The consequences follow from k ∈ {0,1,2}. ∎

**Lemma 2.4 (Cut 3: a tip followed by two columns of height three).** Suppose column t of S
is exactly {1}, no tile of 𝒯 meets both columns t and t+1, and columns t−1 and t−2 of S are
both exactly {1, 2, 3}. Then 𝒯 contains {(1,t), (1,t−1), (2,t−1)} and
{(3,t−1), (2,t−2), (3,t−2)}, and no other tile of 𝒯 meets column t or column t−1. So
removing these six cells leaves a set S' whose column t−2 is exactly {1} (a new tip, two
columns further in), with no tile of the remaining tiling meeting both columns t−2 and t−1.

*Proof.* The tile on (1, t) lies in {1,2} × {t−1, t} (a tile in {1,2} × {t, t+1} containing
(1, t) would also meet column t+1, as every tile meets both columns of its box, Section 0).
As (2, t) ∉ S, it is {(1,t), (1,t−1), (2,t−1)}. Now consider (3, t−1). The boxes {2,3} × {t−1, t},
{3,4} × {t−1, t} and {3,4} × {t−2, t−1} have at most two available cells (the cells
(2,t−1), (2,t), (3,t), (4,t−2), (4,t−1), (4,t) are used or absent), so the tile on (3, t−1)
is {(3,t−1), (2,t−2), (3,t−2)}. These two tiles cover column t−1 entirely and column t, so
no other tile meets those columns. ∎

All three cuts transpose to rows. In every application below, the hypotheses about row 4 are
checked where the cut is used.

### 2.1 E1

Let ℓ = 3 and λ_3 odd. Columns 1, …, λ_3 of D(λ) are exactly {1, 2, 3}; every later column has
at most two cells; (4, j) ∉ D(λ) for all j. Apply Lemma 2.2 at column j = 1 with j* = 2
(there is no column 0, so nothing meets columns 0 and 1): columns 1 and 2 are covered by two
tiles inside them. Then no tile meets columns 2 and 3, and Lemma 2.2 applies at column 3 with
j* = 4, and so on. Because λ_3 is odd, the last application is at column j = λ_3 with
j* = λ_3 + 1, whose column has at most two cells (or does not exist). There Lemma 2.2 says
that no tiling of D(λ) satisfies its hypotheses, while every tiling does by the steps above;
so D(λ) is not tileable. The other clause of E1 (λ_1 = 3 and an odd number of parts equal 3) is the
transpose of this one (Lemma 0.1), and T(λ) ⇔ T(λ'). ∎

### 2.2 E2

Let ℓ ≥ 4, λ_1 ≥ 4, λ_3 ≥ 3 ≥ λ_4, A = (p, q, r) = (λ_1, λ_2, λ_3), L = (λ'_1, λ'_2, λ'_3).
Let K = [3] × [3] ⊆ D(λ). The **right wing** is the set of cells with column ≥ 4; since
λ_4 ≤ 3 they all lie in rows 1–3. Column j of the right wing has height 3 for 4 ≤ j ≤ r, 2 for
r < j ≤ q and 1 for q < j ≤ p. Its **tail** (the columns of height ≤ 2, i.e. j > r) has area
p + q − 2r. The **bottom wing** (rows ≥ 4, which lie in columns 1–3) is described in the same
way by L, with tail area λ'_1 + λ'_2 − 2λ'_3.

A tile meeting both wings contains a cell (i, j) with j ≥ 4, i ≤ 3 and a cell (i', j') with
i' ≥ 4, j' ≤ 3, so its box is {3,4} × {3,4}; since (4,4) ∉ D(λ), the only candidate is
Γ = {(3,3), (3,4), (4,3)}, and it lies in D(λ) only when λ_3 ≥ 4 and λ_4 = 3.

By Lemma 0.1, transposition maps E2 to E2 and exchanges A and L. The definition's three
alternatives are (A, L) ∈ B0 × B0, B1 × B2, B2 × B1, so it suffices to treat B0 × B0 and
B1 × B2.

**Case B0 × B0.** Consider the right wing. Its tail area p + q − 2r = (p + q + r) − 3r is
divisible by 3. If the tail is nonempty, Lemma 2.3 (with t = r + 1) gives a closed cut: no
tile meets columns r and r+1; if the tail is empty there is no column r+1. If r = 3, this cut
is between columns 3 and 4, and (3, 4) ∉ D(λ). If r ≥ 5 (r is odd), the columns 4, …, r all
equal {1,2,3} and their number r − 3 is even. Apply Lemma 2.2 at column r with j* = r − 1
((4, r−1) ∉ D(λ) because r − 1 ≥ 4 > λ_4), then at column r − 2 with j* = r − 3, and so on;
since r − 3 is even, the last pair is (column 5, column 4), and column 4, including (3, 4), is
covered by tiles inside columns 4–5. In both cases no tile of the tiling meets both column 3
and column 4, and Γ is not used. The same argument applied to the bottom wing (transposed,
with L ∈ B0) shows that no tile meets both row 3 and row 4. Hence the tiles meeting K lie
inside K and tile it, contradicting Lemma 2.1.

**Case B1 × B2** (A ∈ B1, L ∈ B2). From A ∈ B1: p = q + 1 and q = r is even, so r ≥ 4; the
right wing is columns 4, …, r, each equal to {1,2,3} (an odd number r − 3 ≥ 1 of them), and
column r + 1 = p equal to {1}. From L ∈ B2: λ'_3 = 3, so (4, 3) ∉ D(λ) and every row ≥ 4 has
at most two cells; Γ ⊄ D(λ), so no tile meets both wings; and the bottom wing, which is all
tail, has area λ'_1 + λ'_2 − 6 ≡ 2 (mod 3).

*Step 1 (bottom wing).* By Lemma 2.3 transposed (rows ≥ 4 are the tail, row 3 is the inner
line), k = 1: if λ_4 = 1, D(λ) is not tileable; otherwise λ_4 = 2 and the crossing tile is
{(4,1), (4,2), (3,x)} with x ∈ {1, 2}. Row 4 is then entirely covered by this tile, so no
other tile meets row 4: Cut 2 has detached row 4.

*Step 2 (right wing).* The tip (1, r+1) has no column to its right. If r ≥ 6, apply
Lemma 2.4 with t = r + 1, then t = r − 1, …, down to t = 7; each application has
t − 2 ≥ 5 > 3 ≥ λ_4, so its columns t−1 and t−2 are exactly {1,2,3}. After (r − 4)/2
applications (none if r = 4), the cell (1, 5) is a tip: (2, 5) and (3, 5) are covered by Cut 3
tiles (or absent when r = 4), and no remaining tile meets columns 5 and 6.

*Step 3 (forced tiles).* The tile on (1, 5) lies in {1,2} × {4,5}, so it is
{(1,5), (1,4), (2,4)}. The tile on (3, 4): the boxes {2,3} × {4,5}, {3,4} × {3,4} and
{3,4} × {4,5} have at most two available cells ((2,4) is used; (2,5), (3,5) are used or
absent; (4,3), (4,4), (4,5) are absent), so it is {(2,3), (3,3), (3,4)}. The tile on (1, 3):
the box {1,2} × {3,4} has only (1,3) available, so it is {(1,2), (1,3), (2,2)}. Now let y be
the element of {1, 2} other than x. The cell (3, y) is not covered: row 4 is detached, so its
tile lies in rows 2–3; for y = 1 the box {2,3} × {1,2} has only (2,1), (3,1) available, and
for y = 2 the boxes {2,3} × {1,2} and {2,3} × {2,3} have only (2,1), (3,2), respectively only
(3,2), available ((2,2), (2,3), (3,3), (3,x) are used). So D(λ) is not tileable.

The case B2 × B1 is the transpose. ∎

### 2.3 E3

Let λ = (2a+3, 2a+2, 2a+2, 4, 3^(2b), 1) with a ≥ 1, b ≥ 0. The columns beyond column 4 are:
columns 5, …, 2a+2, each equal to {1,2,3} (2a − 2 of them), and column 2a+3 equal to {1}.
Apply Lemma 2.4 a − 1 times, with t = 2a+3, 2a+1, …, 7 (each time t − 2 ≥ 5 and λ_4 = 4, so
(4, t−1), (4, t−2) ∉ D(λ)); this leaves the tip (1, 5) with (2, 5), (3, 5) covered (absent
when a = 1). Below row 4 the shape is the transpose of this: rows 5, …, 2b+4 have length 3
and row 2b+5 has length 1. Apply Lemma 2.4 transposed b times, with tip rows
t = 2b+5, 2b+3, …, 7 (each time (t−1, 4), (t−2, 4) ∉ D(λ) because rows ≥ 5 have length at
most 3); this leaves the tip (5, 1) with (5, 2), (5, 3) covered (absent when b = 0). The
cells still uncovered are exactly those of D((5, 4, 4, 4, 1)). The tip (1, 5)
forces {(1,5), (1,4), (2,4)} and the tip (5, 1) forces {(5,1), (4,1), (4,2)}. The remaining
twelve cells are [3] × [3] together with (3,4), (4,3), (4,4). The tile on (4,4) lies in the
box {3,4} × {3,4} (every other box containing (4,4) has at most two available cells). If it is
{(3,3), (3,4), (4,4)}, the cell (4,3) is stranded; if it is {(3,3), (4,3), (4,4)}, the cell
(3,4) is stranded (all their other neighbours are used or absent); if it is
{(3,4), (4,3), (4,4)}, what remains is [3] × [3], untileable by Lemma 2.1. ∎

**Proposition 2.5.** If λ satisfies E1, E2 or E3, then D(λ) is not tileable. ∎

---

## 3. The Durfee bound

**Proposition 3.1.** Every exceptional λ has Durfee side at most 4. Hence for λ_5 ≥ 5 none of
E1, E2, E3 holds, and the criterion of ZL01 restricted to λ_5 ≥ 5 reads: T(λ) ⇔ (a) and (b),
which is ZL02.

*Proof.* Durfee side c ≥ 4 needs λ_4 ≥ 4 (so ℓ ≥ 4 and λ_1 ≥ 4). E1 has ℓ = 3 or λ_1 = 3, so
c ≤ 3. E2 has λ_4 ≤ 3, so c ≤ 3. E3 has λ_5 ≤ 3, so c ≤ 4 (it has c = 4, since λ_4 = 4).
If λ_5 ≥ 5 then c ≥ 5. ∎

---

## 4. Hooks: Durfee side 1

**Proposition 4.1.** If c(λ) = 1, then T(λ) ⇔ λ = (2, 1) ⇔ (a), (b) and (c) hold.

*Proof.* Durfee side 1 means λ_2 ≤ 1, so λ = (λ_1, 1^(ℓ−1)). Suppose (a) and (b). If ℓ = 1,
(b) gives λ_1 ≤ 1, so λ = (1) and (a) fails; so ℓ ≥ 2 and λ_2 = 1, whence λ_1 ≤ 2. If
λ_1 = 1, all ℓ ≥ 2 parts equal 1, against (b); so λ_1 = 2, and the parts equal to 1 are rows
2, …, ℓ, so ℓ = 2 and λ = (2, 1). Conversely (2, 1) is a single tile, satisfies (a) and (b),
and is not exceptional (ℓ = 2, λ_1 = 2, λ_3 = 0). Since T(λ) implies (a) and (b)
(Proposition 1.1), T(λ) ⇔ λ = (2,1) ⇔ (a), (b), (c). ∎

---

## 5. Two-line transfer and line sweeps

This section defines the finite machinery that Section 6 uses, and proves it exact. (Section 7
uses no sweep.)

**Lines and masks.** A sweep reads a sequence of parallel lines (all columns, or all rows),
consecutive in the plane: line t and line t+1 are adjacent. Positions along a line are
numbered 1, …, w from the top of a column, or from the left of a row; w is the width of the
sweep. A mask is a subset of [w]. A tile between lines t and t+1 is a tile inside
lines {t, t+1} × positions [w]; every tile in a box meets both of the box's lines, so every
tile inside two adjacent lines is a tile between them.

**Definition 5.1 (R_w).** For masks u, v ⊆ [w], v ∈ R_w(u) iff there is a set of pairwise
disjoint tiles between a current line and the next line whose union is exactly (u on the
current line) ∪ (v on the next line). There are 4(w − 1) tiles between two lines of width w
(four in each of the w − 1 boxes). R_w(∅) = {∅}.

*Computation.* For u ≠ ∅, let x = min u. Every family covering u on the current line has a
tile containing (current, x), and that tile's current-line cells are a subset of u. Hence
R_w(u) = ∪ { v' ∪ n(τ) : τ a tile with x ∈ cur(τ) ⊆ u, v' ∈ R_w(u ∖ cur(τ)), v' ∩ n(τ) = ∅ },
where cur(τ) and n(τ) are the positions of τ on the current and next line. This recursion is
exact (each family is produced, and only families are produced). R_2, R_3 and R_4 are listed
in Appendix A for checking. For h ≤ w and u ⊆ [h], R_w(u) ∩ 2^[h] = R_h(u): a tile with
current cells in [h] and next cells in [h] lies in positions [h].

**Lemma 5.2 (sweep exactness).** Let lines 1, …, k+1 be read in order, and let C_t ⊆ [w]
(t ≤ k) be the positions of a cell set S on line t; S has no cells on line k+1 or elsewhere.
Put P_1 = {∅} and, for t = 1, …, k,

  P_{t+1} = ∪ { R_w(C_t ∖ p) : p ∈ P_t, p ⊆ C_t }.

Then for every t ≤ k+1, P_t is the set of masks v ⊆ [w] such that some set of pairwise
disjoint tiles, each between lines s and s+1 for some s < t, has union
(C_1 on line 1) ∪ … ∪ (C_{t−1} on line t−1) ∪ (v on line t).

*Proof.* Induction on t. For t = 1 only the empty family qualifies, so P_1 = {∅}. Step,
soundness: let p ∈ P_t with p ⊆ C_t and v ∈ R_w(C_t ∖ p). Take a family 𝒜 for p (induction)
and a family ℬ of tiles between lines t and t+1 with union (C_t ∖ p on line t) ∪ (v on line
t+1). On line t, 𝒜 covers p and ℬ covers C_t ∖ p; 𝒜 has no cell on line t+1 and ℬ none on lines
< t; so 𝒜 ∪ ℬ is disjoint and has the required union. Completeness: given a family 𝒱 for v at
line t+1, let ℬ be its tiles between lines t and t+1 and 𝒜 the rest (between s and s+1, s < t).
𝒜 covers C_s on each line s < t, and some p on line t; ℬ covers the rest of line t's cells,
which are C_t, so p ⊆ C_t and ℬ covers exactly C_t ∖ p on line t and v on line t+1. By
induction p ∈ P_t, and v ∈ R_w(C_t ∖ p). ∎

*Filtering.* The masks of P_{t+1} that are not contained in C_{t+1} are never used again (the
union ranges over p ⊆ C_t). So one may drop them as soon as they are produced ("filter at
production") or keep them until line t+1 is read ("filter at reading"); the masks that are
used are the same, but the stored state sets differ. Section 6 filters at reading, and its
counts are for that convention.

**Words and closures.** In the sweeps of Section 6 the lines being read have cells
{1, …, h} (top-justified columns, or left-justified rows), and h, the height, is weakly
increasing from the outermost line inward (the middle columns of the strip, read after the
right part, are handled by a separate closure in Section 6.4). A wing is therefore described by its word
h_1 h_2 … h_k: the heights read from the outside in, nondecreasing. Under (b), at most one
letter equals 1 (proved where used).

**Lemma 5.3 (closure).** Let X be a finite set, x_0 ∈ X, and for each letter h ∈ [H] let g_h
be a map X → X. Define W_0 = {x_0}, W_1 = W_0 ∪ g_1(W_0), and for h = 2, …, H let W_h be the
least set containing W_{h−1} and closed under g_h (computed by applying g_h until nothing
new appears; this stops because X is finite). Then W_H is the set of values
g_{h_k} ∘ … ∘ g_{h_1}(x_0) over all nondecreasing words h_1 ≤ … ≤ h_k over [H] with at most
one letter 1 (including the empty word, k = 0).

*Proof.* By induction on h, W_h is the set of values over such words with letters ≤ h: a word
with letters ≤ h is a word with letters ≤ h−1 followed by some number m ≥ 0 of letters h, and
the closure under g_h contains exactly the images g_h^m(y), m ≥ 0, of the elements y of
W_{h−1}. For h = 1 the number of 1s is 0 or 1. ∎

---

## 6. ZL02: the five-square induction

Every table of this section is defined from scratch.

**Theorem 6.1.** Let λ satisfy λ_5 ≥ 5 and (b). Then there is a set U of cells among the
first five cells (1,1), …, (1,5) of row 1 with |U| = n mod 3 (the remainder in {0,1,2}) such
that D(λ) ∖ U is tileable.

Transposing (Lemma 0.1: λ' also satisfies λ'_5 ≥ 5 and (b)) gives the same statement with U
among the first five cells (1,1), …, (5,1) of column 1. When 3 | n, U = ∅, which is ZL02.
U must be allowed to depend on λ. For λ = (5,5,5,5,5,1), D(λ) minus {(1,1),(1,2)},
{(1,1),(1,4)} or {(1,2),(1,4)} is not tileable, while D(λ) minus {(1,1),(1,3)} is. No
two-cell U serves every λ with λ_5 ≥ 5, (b) and n ≡ 2 (mod 3). Write ij for {(1,i),(1,j)}. The shapes
(6,5,5,5,5) and (5,5,5,5,5,1) (both n = 26) and (5,5,5,5,5,3,1) (n = 29) satisfy λ_5 ≥ 5
and (b), and D(λ) ∖ U is not tileable for U = 13, 15, 23, 24, 25, 35, 45 on the first, for
U = 12, 14, 24 on the second and for U = 23, 24, 34 on the third; each of the ten pairs fails
on at least one of them. (This remark is not used by the proof.)

Let m = λ'_5 be the number of rows of length at least 5; m ≥ 5. The proof is by strong
induction on m: Section 6.3 proves the cases 5 ≤ m ≤ 9 from a finite table, and Section 6.4
reduces m ≥ 10 to m − 5.

### 6.1 The ZL02 wing state

In this section a wing is read at a fixed width W with state (r, P): r ∈ {0,1,2} is the number
of cells read so far modulo 3, and P is a set of masks of [W] on the **next** line (the line
not yet read), produced without filtering. The start state is (0, {∅}). Reading a line of
height h (cells at positions [h]) maps

  (r, P) ↦ ( (r + h) mod 3 , ∪ { R_W([h] ∖ p) : p ∈ P, p ⊆ [h] } ).

**Lemma 6.2.** After reading the lines of a word h_1 … h_k (outermost first), the state is
(n_w mod 3, P), where n_w = h_1 + … + h_k is the area of the wing and P is the set of masks
v ⊆ [W] such that some set of pairwise disjoint tiles, each between two consecutive lines among
the k lines of the wing and the next line, has as its union exactly the cells of the wing
together with the cells v of the next line (so no tile meets a cell of the k lines outside
the wing).

*Proof.* Lemma 5.2 with C_t = [h_t] for t ≤ k, applied at t = k+1 (filter at reading). ∎

For a width W and a largest letter H, let 𝒲(W, H) be the set of states of all nondecreasing
words over [H] with at most one letter 1, including the empty word. By Lemma 5.3 it is
computed as follows: start from {(0, {∅})}; add the image of every state under the
height-1 map (zero or one application); then for h = 2, …, H close under the height-h map.
The state set is finite (at most 3 · 2^(2^W) states), so each closure ends.

A state is a complete summary of its wing for the gluing below: any two wings with the same
state have the same area modulo 3 and the same set of realizable masks on the next line
(Lemma 6.2), and for each such mask there is a family of tiles covering the wing exactly and
the mask on the next line.

### 6.2 What the tables certify

Each finite check below has the form "for every state (or pair of states), some choice of
masks, some top patch and some tiling of a small region exists". The answer for a state transfers
to every partition whose wing has that state, because the gluing (Lemmas 6.4 and 6.6) uses
only the area residue and one realizable mask, and Lemma 6.2 provides a family of wing tiles for
every mask in P. The tables are complete for their range because every wing word that occurs
(proved in each case) is a nondecreasing word over the stated letters with at most one 1, and
𝒲(W, H) contains the state of every such word.

### 6.3 Base: 5 ≤ m ≤ 9

Let R = [m] × [5] (the first five columns of the m long rows). The **arm** is the set of cells
of D(λ) in columns ≥ 6, the **leg** the set of cells in rows > m.

* The arm lies in rows 1..m (rows > m have length ≤ 4). Its columns, read from column λ_1
  inward to column 6, have heights λ'_j ∈ [m], nondecreasing inward. The columns of height 1
  are the columns j with λ_2 < j ≤ λ_1 (all ≥ 6 since λ_2 ≥ λ_5 ≥ 5), so by (b) at most one
  letter is 1. The arm word is a nondecreasing word over [m] with at most one 1.
* The leg lies in columns 1..4. Its rows, read from row ℓ upward to row m+1, have lengths
  λ_i ∈ [4], nondecreasing upward; the rows of length 1 are the parts equal to 1, so by (b) at
  most one letter is 1.
* No tile meets both the arm and the leg: such a tile would contain a cell in a column ≥ 6
  and a cell in a column ≤ 4.
* Every tile meeting the arm lies in rows 1..m and columns ≥ 5: a box meeting row m+1 and a
  column ≥ 6 has no cell of D(λ) in row m+1. Every tile meeting the leg lies in rows ≥ m and
  columns ≤ 5.

So D(λ) = R ⊔ arm ⊔ leg, and every tile of a tiling is an arm tile (meeting the arm; it lies
in the arm ∪ column 5 of R), a leg tile (meeting the leg; it lies in the leg ∪ row m of R),
or a tile inside R.

**Tables.** Read the arm as a column sweep of width W = m (positions = rows 1..m): the arm
table is 𝒲(m, m), and the "next line" of the arm is column 5, so the P of an arm state is a set
of masks of rows of column 5. Read the leg as a row sweep of width W = 5 (positions = columns
1..5): the leg table is 𝒲(5, 4), and the next line of the leg is row m, so the P of a leg
state is a set of masks of columns of row m. The width is 5, not 4, because a leg tile can
enter (m, 5): the tile {(m,4), (m,5), (m+1,4)} when λ_{m+1} = 4. Inside the leg, a mask with
position 5 can never be used again (every leg row has length ≤ 4, and the next row is read
with p ⊆ [h]); it survives only into row m.

**Counts.** |𝒲(5, 4)| = 23 leg states; |𝒲(m, m)| = 57, 108, 241, 410, 746 arm states for
m = 5, 6, 7, 8, 9. The base obligations are all pairs (arm state, leg state):
57·23 + 108·23 + 241·23 + 410·23 + 746·23 = 1,311 + 2,484 + 5,543 + 9,430 + 17,158 = 35,926.

**Base obligation.** For an arm state (r, P) and a leg state (s, Q): there exist p ∈ P,
q ∈ Q and U ⊆ {(1,1), …, (1,5)} with |U| = (5m + r + s) mod 3 such that, writing p also for
the cells {(i, 5) : i ∈ p} and q also for {(m, j) : j ∈ q}, the sets p, q, U are pairwise
disjoint and R ∖ (p ∪ q ∪ U) is tileable.

**Lemma 6.3 (computed).** All 35,926 base obligations hold. (A finite computation; see
Section 10.)

**Lemma 6.4.** If 5 ≤ m ≤ 9, Theorem 6.1 holds for λ.

*Proof.* Let (r, P) be the state of λ's arm word in 𝒲(m, m) and (s, Q) the state of its leg
word in 𝒲(5, 4). Take p, q, U and a tiling ℛ of R ∖ (p ∪ q ∪ U) from the obligation. By
Lemma 6.2 there is a family 𝒜 of disjoint tiles covering the arm and exactly the cells p of
column 5, and a family ℒ covering the leg and exactly the cells q of row m. The three families
are disjoint: 𝒜 lies in arm ∪ p, ℒ in leg ∪ q, ℛ in R ∖ (p ∪ q ∪ U), and p ∩ q = ∅. Their
union is D(λ) ∖ U. Finally n = 5m + |arm| + |leg| ≡ 5m + r + s, so |U| = n mod 3. ∎

### 6.4 Induction step: m ≥ 10

Let w = λ_7 (so w ≥ λ_m ≥ 5). Let λ° = (w, λ_7, λ_8, …, λ_ℓ) and let D° be its diagram placed
with its first row on row 6 of D(λ): D° = {(6, j) : j ≤ w} ∪ {(i, j) ∈ D(λ) : i ≥ 7}. Then:

* λ° is a partition with λ°_1 = λ°_2 = w, so λ° satisfies the first half of (b); its parts
  equal to 1 are those of λ (rows 1..6 of λ have length ≥ 5), so it satisfies (b);
* λ°_5 = λ_10 ≥ 5, and the rows of λ° of length ≥ 5 are its first row and rows 7..m of λ, so
  m(λ°) = m − 5 ∈ [5, m − 1].

By induction, Theorem 6.1 holds for λ°: there is B ⊆ {(6,1), …, (6,5)} with
|B| = |D°| mod 3 such that D° ∖ B is tileable. Since we do not control B, the table below is
checked for **every** B ⊆ {(6,1), …, (6,5)} with |B| ≤ 2 (1 + 5 + 10 = 16 sets), and B is
also written as a subset of [5] (its columns).

**The strip.** S_B = (D(λ) ∖ D°) ∪ B. Here D(λ) ∖ D° consists of rows 1..5 of D(λ) and the
cells (6, j) with w < j ≤ λ_6. By columns:

* for j > w, column j of S_B is {1, …, λ'_j} with λ'_j ≤ 6 (rows ≥ 7 have length ≤ w);
* for 6 ≤ j ≤ w, column j of S_B is {1, …, 5} ((6, j) ∈ D°, and B lies in columns ≤ 5);
* for 1 ≤ j ≤ 5, column j of S_B is {1, …, 5} together with 6 if j ∈ B.

So S_B is: a **right part** (columns > w) whose word, read from column λ_1 inward, is a
nondecreasing word over [6] with at most one letter 1 (its height-1 columns are the columns j
with λ_2 < j ≤ λ_1, and (b) applies); then w − 5 ≥ 0 **middle** columns of height 5; then
the **core** Q_B = [5] × [5] ∪ {(6, j) : j ∈ B}.

**Tables.** Read the right part and the middle columns as one column sweep of width 6
(positions = rows 1..6), with the 6.1 state. The right-part table is 𝒲(6, 6); the strip table
𝒮 is the least set containing 𝒲(6, 6) and closed under the height-5 map (the middle columns
come after the right part, so the word as a whole is not nondecreasing; this is why the
height-5 closure is taken separately and last). The state reached after the middle columns is
(r, P), where r is the number of cells of S_B in columns ≥ 6 modulo 3 and P is the set of
masks of rows 1..6 on column 5 (Lemma 6.2, with the lines of the right part and the middle
columns, in that order).

**Counts.** |𝒲(6, 6)| = 108; |𝒮| = 111; strip obligations 111 × 16 = 1,776.

**Strip obligation.** For a state (r, P) ∈ 𝒮 and B ⊆ [5] with |B| ≤ 2: there exist p ∈ P and
U ⊆ {(1,1), …, (1,5)} with |U| = (25 + |B| + r) mod 3 such that the cells {(i, 5) : i ∈ p}
lie in Q_B (that is, 6 ∈ p only if 5 ∈ B), p ∩ U = ∅, and Q_B ∖ (p ∪ U) is tileable.

**Lemma 6.5 (computed).** All 1,776 strip obligations hold. (A finite computation; see
Section 10.)

**Lemma 6.6.** If m ≥ 10 and Theorem 6.1 holds for λ°, it holds for λ.

*Proof.* Take B and a tiling 𝒟 of D° ∖ B from the induction hypothesis, and the state (r, P)
of the strip's columns ≥ 6; it lies in 𝒮 because the right-part word is a word of 𝒲(6, 6)
and the middle columns apply the height-5 map w − 5 times. Take p, U and a tiling 𝒬 of
Q_B ∖ (p ∪ U) from the obligation for ((r, P), B), and by Lemma 6.2 a family 𝒜 of disjoint
tiles covering exactly the cells of S_B in columns ≥ 6 and the cells p of column 5. Then
𝒜 ⊆ (S_B ∩ {columns ≥ 6}) ∪ p, 𝒬 ⊆ Q_B ∖ (p ∪ U), and both lie in S_B ∖ U; 𝒟 lies in D° ∖ B;
and S_B ∩ D° = B. So 𝒜 ∪ 𝒬 ∪ 𝒟 is a disjoint family with union (D° ∖ B) ∪ (S_B ∖ U) =
D(λ) ∖ U (U lies in row 1, outside D°). For the residue: |D(λ)| = |D°| + |S_B| − |B| and
|S_B| = 25 + |B| + (cells in columns ≥ 6), so n ≡ |D°| + 25 + r ≡ |B| + 25 + r (mod 3), using
|B| ≡ |D°|; hence |U| = (25 + |B| + r) mod 3 = n mod 3. ∎

*Proof of Theorem 6.1.* Strong induction on m ≥ 5: Lemma 6.4 for m ≤ 9, Lemma 6.6 for
m ≥ 10. ∎

### 6.5 The gluing seam, and the case w = λ_7 = 5

The strip and the lower diagram meet only along row 6: S_B ∩ D° = B, every cell of row 5 lies in
the strip, and every cell of row 7 lies in D°. The lower tiling 𝒟 leaves exactly B uncovered,
and the strip tiling must cover B and must not touch D° ∖ B. Three things make this seam exact.

1. *Masks that would enter D° are discarded.* For 6 ≤ j ≤ w the cell (6, j) belongs to D° and
   not to B, and the strip's column j has height 5. The width-6 sweep can produce masks
   containing row 6 for column j (from tiles between column j+1 and column j in rows 5–6,
   which need column j+1 to reach row 5); reading column j (height 5) keeps only masks p ⊆ [5], so these masks are dropped.
   This is correct: a tile covering (6, j) would cover a cell of D° ∖ B.
2. *Masks that enter B are allowed exactly when B contains the cell.* The only cell of row 6
   that a strip tile from a column ≥ 6 can reach in the core is (6, 5). The strip obligation
   allows p ∋ 6 only if 5 ∈ B, that is, only if (6, 5) was left uncovered by 𝒟. Whenever
   (5, 6) is a strip cell, the tile {(5,5), (5,6), (6,5)} reaches (6, 5): when w ≥ 6, and
   when w = 5 and column 6 has height 5 or 6 (with λ_6 = 5 its height is λ'_6 ≤ 5). When
   moreover λ_6 ≥ 6 and w = 5, so that (6, 6) is a strip cell, the two other tiles of the
   box {5,6} × {5,6} that contain (6, 5), those omitting (5, 5) or (5, 6), can as well; when
   (6, 6) is not a strip cell, {(5,5), (5,6), (6,5)} is the only one. If (5, 6) is not a strip cell, column 6 has height at most 4
   and no tile from a column ≥ 6 reaches row 6. All of this is covered by the width-6
   transfer and the condition "6 ∈ p only if 5 ∈ B".
3. *Every B is checked.* The induction hypothesis supplies some B of size |D°| mod 3 that we
   do not choose; the obligations are checked for all 16 sets B of size at most 2, so whichever
   B the lower tiling leaves is covered.

When w = 5, the lower diagram D° = (5, 5, λ_8, …) has a first row of exactly five cells, so
B may be any subset of that whole row, and the right part begins at column 6, directly against
the core. This is the case where the seam is tightest: by item 2, a tile from column 6 can be
needed to cover (6, 5). That the crossing is sometimes forced is shown by the example in 6.7.

*Remark (not used by the proof).* Call a strip obligation ((r, P), B) **seam-forced** if it
holds but has no witness whose mask p avoids row 6, over every p ∈ P and every admissible top
patch U. Exactly 85 of the 1,776 obligations are seam-forced: by B, {5}: 21, {1,5}: 21,
{2,5}: 21, {3,5}: 22, {4,5}: 0, across 22 of the 111 states. This number is a
diagnostic and no step of the proof depends on it.

### 6.6 Why the widths are what they are

The arm of the base is read at width m because arm tiles can reach every row 1..m of column 5;
the leg at width 5 because of the cell (m, 5) (Section 6.3). The strip is read at width 6
because of row 6 (Section 6.5). Wider sweeps would add only masks that are discarded at the next
read; narrower ones would omit tiles that the gluing can use (for the strip, they would leave
the seam-forced obligations of the 6.5 remark without a witness).

### 6.7 A seam that can be checked by hand

Take λ = (8,8,6,6,6,6,5,5,5,5) (n = 60, m = 10, w = λ_7 = 5). Then D° is the 5 × 5 square in
rows 6..10. Below, each letter is one tile; letters m, n, o, p, q, r, s, t tile D° minus
(6,5), so B = {(6,5)}, and letters a, …, l tile the strip S_B (rows 1..5, the cell (6,6) and
B). Tile k = {(5,6), (6,5), (6,6)} crosses the seam into (6, 5).

```text
ddhggfee
cdhhgffe
cciill..
aabijl..
abbjjk..
oosskk..
orrst...
qqrtt...
pqnmm...
ppnnm...
```

For this lower patch the crossing is forced. The strip's cells in row 6 are (6,5) and (6,6);
(6,4) and all of row 7 belong to D° ∖ B. If the tile on (6,5) does not meet column 6, it lies
in the box {5,6} × {4,5}, and since (6,4) is unavailable it is {(5,4), (5,5), (6,5)}. Then
(6,6) is stranded: (5,7) and (6,7) are not in D(λ) (λ_5 = λ_6 = 6), row 7 has length 5, and
(5,5) and (6,5) are used, so every box containing (6,6) has at most two available cells. So
every tiling of S_B covers (6,5) by a tile that also meets column 6. 

---

## 7. Durfee side 2, 3, 4 by explicit construction

In this section a partition is **eligible** if it satisfies (a) and (b), and "exceptional"
means E1, E2 or E3.

**Theorem 7.1.** Let λ be a partition with Durfee side c ∈ {2, 3, 4} that satisfies
(a) 3 | n and (b) λ_1 ≤ λ_2 + 1 with at most one part equal to 1, and is not exceptional
(condition (c)). Then D(λ) has a tiling. The tiling is explicit and uses only the following
pieces and their transposes:

* 2×3 and 3×2 blocks (a 4×3 block is two 2×3 blocks),
* the six tail pieces of Lemma 7.3 and the eleven pieces of Lemma 7.4 that carry a bite
  through the columns of height 3, each of at most three trominoes,
* 4 end gadgets, 4 stubs, 13 short-arm gadgets (Durfee side 4 only), and
* 15 pictures of the Durfee square with a few cells removed (2 at side 2, 3 at side 3, 10 at
  side 4).

*Proof.* c = 2: Theorem 7.5; c = 3: Theorem 7.6; c = 4: Theorem 7.11. ∎

Theorems 7.5, 7.6 and 7.11 also identify the shapes the construction does not reach: exactly
the eligible shapes in E1 (c = 2, 3), E2 (c = 3) and E3 (c = 4) (both inclusions by hand: the
theorems and Proposition 7.12). These side assignments are exact for all eligible shapes, not
only those of side 2, 3, 4: an E1 shape has ℓ = 3 or λ_1 = 3, so c ≤ 3, and c = 1 is
impossible under (b) (with ℓ = 3 it gives λ_2 = λ_3 = 1, two parts equal to 1; with λ_1 = 3
it gives λ_2 ≤ 1, so λ_1 > λ_2 + 1); E2 asks λ_3 ≥ 3 ≥ λ_4, so c = 3; and E3 has λ_4 = 4
and λ_5 ≤ 3, so c = 4 (compare Proposition 3.1). Together with Section 2 (E1, E2, E3 are
untileable) and Proposition 1.1 (necessity of (a), (b)), the classification at Durfee side
2, 3, 4 is proved by hand in both directions. Durfee side 1 is Section 4 and Durfee side ≥ 5
is Section 6.

### Conventions

Cells and tiles are as in Section 0; here a tile is called a *tromino*. In
every picture one letter is one tromino, upper and lower case of the same
letter together: lower case marks the cells that a piece takes
from a neighbouring column (its bite). A dot is a cell that does not belong
to the picture, and `#` is a cell covered by another piece. The blocks:

<!-- pic:blocks -->
```
2x3 block   3x2 block   4x3 block
 A A B       A A         A A B
 A B B       A B         A B B
             B B         C C D
                         C D D
```

Fix c ∈ {2, 3, 4} and a partition λ with Durfee side c. Q is the c×c square in
the corner. The **arm** is the set of cells in columns > c (they lie in rows
≤ c), the **leg** the set of cells in rows > c (columns ≤ c); the arm and the
leg are the two **wings**. x_h is the number of arm columns of height h and
y_h the number of leg rows of width h (1 ≤ h ≤ c). From left to right the arm
has x_c columns of height c, then x_{c−1} of height c−1, and so on. Since
c ≥ 2, λ_1 − λ_2 = x_1 and the number of parts equal to 1 is y_1, so (b) says
x_1 ≤ 1 and y_1 ≤ 1, and

    n = c² + Σ h·x_h + Σ h·y_h.

Transposition (Section 0) exchanges arm and leg. Every lemma is stated for
arms and used for legs through transposition; a leg "bites columns v of row c".

**Bites.** A bite is a set of row indices, written as a string: 23 means rows 2
and 3. "The arm bites u" means: there is a set of pairwise disjoint trominoes
whose union is the arm together with the cells (r, c), r ∈ u, of the last
column of Q. Bites of the arm are called u and bites of the leg v (a and b
stay reserved for the parameters of E3). At c = 2 and c = 3 a bite may also
contain the index c + 1; it stands for the cell (c+1, c), which is a cell of
the leg, and such a bite is written with a star (134*, 1234*, 34*, 23*). The
**corner tile** is X = {(c, c), (c, c+1), (c+1, c)}. Wherever a starred bite
is used below, the cells (c, c+1) and (c+1, c) exist and the set of trominoes
that realises the bite contains X; both facts are shown at the place of use
(Theorem 7.5 case 3 and the proof of Theorem 7.6).

**Lemma 7.2 (assembly).** Let 𝒜 be a set of trominoes showing that the arm bites
u, and ℬ (transposed) one showing that the leg bites v. Assume either that
neither bite is starred and no cell of Q is bitten twice, or that both bites
are starred and 𝒜 and ℬ both contain X. If the cells of Q not covered by
𝒜 ∪ ℬ can be tiled, then λ is tiled by 𝒜 ∪ ℬ together with that tiling. In
the starred case no cell outside X is covered by both 𝒜 and ℬ; this needs
no check (proof below).

*Proof.* Unstarred: trominoes of 𝒜 lie in arm ∪ Q, those of ℬ in leg ∪ Q, and
they do not overlap inside Q. Starred: X covers (c, c+1), (c, c), (c+1, c).
The other trominoes of 𝒜 are disjoint from X, so they lie in the arm minus
(c, c+1) and in the cells (r, c), r < c, of column c of Q; likewise the other
trominoes of ℬ lie in the leg minus (c+1, c) and in the cells (c, s), s < c,
of row c of Q. These two sets are disjoint (the arm and the leg are, and
column c and row c of Q meet only in (c, c) ∈ X). So 𝒜 ∪ ℬ, with X counted
once, is a set of pairwise disjoint trominoes covering the arm, the leg and
the bitten cells. ∎

### Tails

A **tail** behind column j0 consists of x_2 ≥ 0 columns of height 2 (columns
j0+1 … j0+x_2), followed, if x_1 = 1, by the single cell (1, j0+x_2+1), the
*tip*; here x_1 ∈ {0, 1}. Put α = (2·x_2 + x_1) mod 3, the tail's area mod 3,
and call the tail

* **Z** if α = 0, **S** if α = 2,
* **T** (lone tip) if α = 1 and x_2 = 0 (then x_1 = 1),
* **F** (fat) if α = 1 and x_2 ≥ 2.

(α = 1 with x_2 = 1 would need x_1 = 2, so the four kinds are exhaustive.)

**Lemma 7.3 (tails).** The tail, together with the following cells of column
j0 (assumed to be present), is tiled by trominoes:

| kind | cells of column j0 | bite |
|---|---|---|
| Z | none | ∅ |
| S | (1, j0); alternatively (2, j0) | 1; 2 |
| T | (1, j0), (2, j0) | 12 |
| F | (1, j0), (2, j0); alternatively (2, j0), (3, j0) | 12; 23 |

For kind F with bite 23, the tiling constructed below has exactly one
tromino meeting column j0, namely {(2, j0), (3, j0), (2, j0+1)}, and its
other trominoes cover exactly the tail minus the cell (2, j0+1).

*Proof.* Kind T: the tail is the single cell (1, j0+1), and the picture "lone
tip" is one tromino. Otherwise x_1 = 0 or x_2 ≥ 1. If x_1 = 1, the *tip tile*
{(1, e+1), (1, e), (2, e)}, e = j0 + x_2, removes the tip and the last column
of height 2 (first picture, which shows columns e, e+1). Now m = x_2 − x_1
columns of height 2 remain, and 2·x_2 + x_1 ≡ 2m (mod 3). Cut 2×3 blocks off
the right end until d ∈ {0, 1, 2} columns remain, at j0+1 … j0+d; then
α ≡ 2d, so d = 0, 1, 2 exactly for α = 0, 2, 1 (kinds Z, S, F). For d = 0
nothing is left; for d = 1 and d = 2 use the pictures. In the pictures with a
bite the first column is j0 and its bitten cells are in lower case:

<!-- pic:lemma2 -->
```
tip tile   d=1, bite 1   d=1, bite 2   d=2, bite 12   d=2, bite 23   lone tip, bite 12
 A A        a A           . A           a A B          . B B          a A
 A .        . A           a A           a B B          a A B          a .
                                                       a . .
```

Kind F with bite 23: here d = 2. In the picture "d=2, bite 23", A is the
tromino {(2, j0), (3, j0), (2, j0+1)} and B = {(1, j0+1), (1, j0+2),
(2, j0+2)} covers the rest of columns j0+1, j0+2 apart from (2, j0+1); the
2×3 blocks and the tip tile lie in columns ≥ j0+3. So A is the only tromino
meeting column j0, and the others cover exactly the tail minus (2, j0+1). ∎

At most one tromino of the tail's tiling meets column j0, and all tiles lie in
rows ≤ 3.

Bite 2 of kind S (the picture "d=1, bite 2"), which is also bite 2 of class S0 in
Lemma 7.4, is used nowhere below: every later use of a tail of kind S or of a sub-arm of
class S0 (Lemma 7.4 for the classes S2 and S1, Theorem 7.5 case 1, the side-3 table of
Theorem 7.6, and Lemmas 7.7–7.9 at side 4) takes bite 1. It is kept so that the table lists
both bites of kind S.

### Columns of height 3

A **sub-arm** behind column j1 is x_3 ≥ 0 columns of height 3 (columns
j1+1 … j1+x_3) followed by a tail behind column j1 + x_3. Its **class**:

| class | tail | x_3 | bites on column j1 |
|---|---|---|---|
| Z0 | Z | even | ∅ |
| Z1 | Z | odd | 123; 134; 234 |
| S0 | S | 0 | 1; 2 |
| S2 | S | even ≥ 2 | 1; 1234 |
| S1 | S | odd | 2; 3; 1234 |
| Dte | T | even | 12 |
| Dto | T | odd | 23; 34 |
| Df0 | F | 0 | 12; 23 |
| Df+ | F | ≥ 1 | 12; 23 |

Every sub-arm with x_1 ≤ 1 has exactly one class. Z0, Z1 are the Z classes
(tail Z), S0, S2, S1 the S classes (tail S) and Dte, Dto, Df0, Df+ the D
classes (tail T or F). Df0 and Df+ behave identically everywhere below (same
bites, same end gadget, same rows of Lemma 7.9), so they could be merged into
one class, giving 8 classes and 21 side-4 types; they are kept apart so that
the counts below (23 types, 152 pairs) match those of the machine cross-check
recorded in Section 10.

**Lemma 7.4 (sub-arms).** Assume column j1 has cells in rows 1, 2, 3, and also
in row 4 for the bites containing 4. For each bite β listed for its class, the
sub-arm together with the cells (r, j1), r ∈ β, is tiled by trominoes. When
4 ∈ β the tiling contains the tromino {(3, j1+1), (3, j1), (4, j1)} and no
other tromino meets row 4; when 4 ∉ β no tromino meets row 4.

*Proof.* Pictures show columns left to right. `#` is a cell that is already
covered; lower case marks the cells taken from the first column drawn (column
j1, or column j − 2 in the shear step, or column j − 1 in the chain step).

*Tail Z.* The tail is tiled by itself (Lemma 7.3). Pair the columns of height 3
from the right into 3×2 blocks. If x_3 is even nothing is left (Z0). If x_3 is
odd, column j1+1 is left and is finished in one of three ways (Z1; columns
j1, j1+1):

<!-- pic:z1 -->
```
bite 123   bite 134   bite 234
 a A        a A        . A
 a B        . A        a A
 b B        b B        b B
            b .        b .
```

*Tail S.* By Lemma 7.3 the tail takes the top cell (1, j0) of column
j0 = j1 + x_3 (bite 1). For x_3 = 0 that is already the bite 1 of class S0,
and Lemma 7.3 gives its other bite 2, the cell (2, j0), directly as well.
**Shear step:** if the
top cell of column j is covered, j − 2 ≥ j1, and columns j − 1, j have height
3, two trominoes cover the rest of column j, all of column j − 1 and the top
cell of column j − 2:

<!-- pic:shear -->
```
columns j-2, j-1, j
 a A #
 . A B
 . B B
```

After k shear steps the top cell of column j0 − 2k is covered and everything
to its right is tiled. If x_3 is even and ≥ 2, x_3/2 steps give the bite 1
(S2), and stopping one step early (top of column j1+2 covered) and using the
three trominoes on the left below gives the bite 1234 (S2). (For x_3 = 0 no
step is made and the tail supplies the bite 1 or 2 itself: class S0 above.)
If x_3
is odd, (x_3 − 1)/2 steps cover the top of column j1+1, and one of the three
endings on the right gives 2, 3 or 1234 (S1). The first column drawn is j1;
the S2 picture shows columns j1 … j1+2, the S1 pictures j1, j1+1:

<!-- pic:s_end -->
```
S2, bite 1234   S1, bite 2   S1, bite 3   S1, bite 1234
 a A #           . #          . #          a #
 a C C           a A          . A          a A
 b B C           . A          a A          b B
 b . .                                     b .
```

*Tails T and F.* **Chain step:** in a column j of height 3, if rows 1, 2 are
covered, the tromino {(3, j), (2, j−1), (3, j−1)} covers rows 2, 3 of column
j − 1; if rows 2, 3 are covered, {(1, j), (1, j−1), (2, j−1)} covers rows
1, 2 of column j − 1 (columns j − 1, j; in the third picture j − 1 = j1):

<!-- pic:chain -->
```
12 -> 23   23 -> 12   last step, 12 -> 34
 . #        a A        . #
 a #        a #        . #
 a A        . #        a A
                       a .
```

So a two-cell bite alternates between 12 and 23 from each column to the next.
A lone tip starts with 12 on column j0 (Lemma 7.3), hence ends with 12 on column
j1 if x_3 is even (Dte) and with 23 if x_3 is odd (Dto); in the odd case the
last step may instead use {(3, j1+1), (3, j1), (4, j1)}, which gives 34. A fat
tail can start with 12 or with 23, hence ends with either of 12, 23 for every
x_3 (Df0, Df+); the cell (3, j0) needed by the start 23 exists because column
j0 has height ≥ 3.

In all cases, when 4 ∈ β the only tromino that meets row 4 is
{(3, j1+1), (3, j1), (4, j1)}, as the statement says; when 4 ∉ β no tromino
meets row 4, since the sub-arm and the bitten cells all lie in rows ≤ 3. ∎

### Durfee side 2

Here the arm is a tail behind column 2 and the leg a transposed tail; α and α′
are their areas mod 3. Since n = 4 + |arm| + |leg|, (a) says α + α′ ≡ 2, so
(α, α′) ∈ {(2, 0), (0, 2), (1, 1)}.

**Theorem 7.5.** Let λ have Durfee side 2 and satisfy (a), (b).

1. (S, Z): the arm bites 1 (Lemma 7.3), the leg is tiled by itself, and the rest
   of Q is picture R1.
2. (Z, S): the transpose of case 1.
3. (F, F): the arm bites 23* by Lemma 7.3 (kind F, bite 23, j0 = 2): the only
   tromino meeting column 2 is {(2, 2), (3, 2), (2, 3)} = X, and the others
   cover the arm minus (2, 3). The leg does the same (transposed) and
   produces the same tromino X, the others covering the leg minus (3, 2).
   The rest of Q is picture R2. (Lemma 7.2, starred case.)
4. (T, F), (F, T), (T, T): λ is exceptional. If the arm is a lone tip then
   λ_1 = 3 and exactly one part equals 3; if the leg is a lone tip then ℓ = 3
   and λ_3 = 1. Both are E1.

Hence every eligible non-exceptional λ with Durfee side 2 is tiled. R1 is Q
minus (1, 2) and R2 is Q minus (2, 2):

<!-- pic:side2 -->
```
R1     R2
 A .    A A
 A A    A .
```

In case 3 the fat leg has y_2 ≥ 2, so the corner cell (3, 2) exists, and the
fat arm has x_2 ≥ 2, so (2, 3) exists. ∎

**Example.** λ = (4, 4, 2, 2): both wings are fat (x_2 = y_2 = 2), case 3.
C is the corner tile X; B finishes the arm and D the leg (Lemma 7.3, d = 2 with
bite 23, for the leg transposed); A is picture R2.

<!-- pic:ex2 -->
```
(4, 4, 2, 2)
 A A B B
 A C C B
 D C
 D D
```

### Durfee side 3

The arm is a sub-arm behind column 3 (x_3 columns of height 3, then the tail)
and has a class (subsection "Columns of height 3"); the leg likewise by
transposition. With α, α′ the tail areas mod 3 of the arm and of the leg,
n = 9 + 3·x_3 + 3·y_3 + |tails|, so (a) says α + α′ ≡ 0: both tails are Z, or
one is S and the other is T or F. Starred bites use the corner cell (4, 3)
through {(3, 4), (3, 3), (4, 3)} = X (Lemma 7.4 with j1 = 3).

**Theorem 7.6.** Let λ have Durfee side 3 and satisfy (a), (b). The table gives
a bite for the arm (rows of column 3), a bite for the leg (columns of row 3)
and the picture of the rest of Q; the cases with the arm in a D class and the
leg in an S class are the transposes of the last four rows.

| arm | leg | arm bite | leg bite | rest of Q |
|---|---|---|---|---|
| Z0 | Z0 | exceptional | | |
| Z0 | Z1 | ∅ | 123 | P1 |
| Z1 | Z0 | 123 | ∅ | P1 transposed |
| Z1 | Z1 | 134* | 134* | P2 |
| S0, S2 | Dte, Df0, Df+ | 1 | 12 | P3 |
| S1 | Dte, Df0, Df+ | 3 | 12 | P1 |
| S2, S1 | Dto | 1234* | 34* | P1 transposed |
| S0 | Dto | exceptional | | |

P1 is Q minus row 3, P2 is Q minus (1,3), (3,1), (3,3), and P3 is Q minus
(1,3), (3,1), (3,2):

<!-- pic:side3 -->
```
P1       P2       P3
 A A B    A A .    A A .
 A B B    A B B    A B B
 . . .    . B .    . . B
```

Hence every eligible non-exceptional λ with Durfee side 3 is tiled.

*Proof.* All bites exist by Lemma 7.4. In the starred rows both wings have
x_3 ≥ 1 and y_3 ≥ 1 (Z1, S2, S1, Dto all have a column of height 3), so
(3, 4) and (4, 3) exist, and by Lemma 7.4 each wing's tiling contains X; Lemma 7.2
applies. The bitten cells are: row (Z1, Z1): (1,3), (3,3) and (3,1), (3,3),
shared only inside X; row (S2/S1, Dto): the arm takes (1,3), (2,3), (3,3), the
leg (3,3), again shared only inside X (as Lemma 7.2 shows, this holds
automatically in the starred case). In the unstarred rows the bitten cells
are disjoint. The rest of Q is the stated picture in each row.

Exceptional rows. (Z0, Z0): α = α′ = 0 and x_3, y_3 even. Then
λ_1 + λ_2 + λ_3 = 9 + 3·x_3 + 2·x_2 + x_1 ≡ 0 and λ_3 = 3 + x_3 is odd, so
(λ_1, λ_2, λ_3) ∈ B0, and likewise (λ'_1, λ'_2, λ'_3) ∈ B0. If both wings are
non-empty this is E2 (the frame ℓ ≥ 4, λ_1 ≥ 4, λ_3 ≥ 3 ≥ λ_4 holds at Durfee
side 3). If the leg is empty, ℓ = 3 and λ_3 is odd: E1. If the arm is empty,
λ_1 = 3 and the number of parts equal to 3 is 3 + y_3, odd: E1.
(S0, Dto): x_3 = 0 and α = 2 give λ_3 = 3 and λ_1 + λ_2 = 6 + 2·x_2 + x_1 ≡ 2,
so (λ_1, λ_2, λ_3) ∈ B2; the leg is a lone tip behind an odd number y_3 of rows
of width 3, so λ'_1 = λ'_2 + 1, λ'_2 = λ'_3 = 3 + y_3 even: B1. Both wings are
non-empty, so this is E2; its transpose (Dto, S0) is E2 as well. ∎

**Example.** λ = (5, 5, 4, 3, 1). The arm has x_3 = 1 and one column of
height 2 (tail S, class S1); the leg has y_3 = 1 and a lone tip (class Dto):
row (S2/S1, Dto) of the table. Arm: C is the tail with bite 1 on column 4
(Lemma 7.3); B and E are the S1 ending with bite 1234* (Lemma 7.4). Leg: F is the
lone tip with bite 12 on row 4 (Lemma 7.3, transposed), and its last chain step
is E again. E is the corner tile X; A, D are P1 transposed.

<!-- pic:ex3 -->
```
(5, 5, 4, 3, 1)
 A A B C C
 A D B B C
 D D E E
 F F E
 F
```

### Durfee side 4

Now the arm is x_4 columns of height 4 (columns 5 … K, K = 4 + x_4) followed
by a sub-arm behind column K. Column K (a column of height 4, or column 4 of Q
when x_4 = 0) has cells in rows 1 to 4, so Lemma 7.4 applies with j1 = K and all
its bites are available; no bite is starred at side 4.

#### Normal form of long arms

For each sub-arm class fix a bite β on column K, a length t and an **end
gadget** that tiles the last t columns of height 4 minus the cells bitten
(`#` marks them):

| class | β | t | end gadget |
|---|---|---|---|
| Z0 | ∅ | 0 | none |
| S2, S1 | 1234 | 1 | none (column K is covered by the sub-arm's trominoes) |
| Dto, Df0, Df+ | 23 | 2 | E-D |
| Z1 | 134 | 3 | E-Z1 |
| S0 | 1 | 4 | E-S0 |
| Dte | 12 | 5 | E-Dte |

The last column drawn is K in each picture (E-D shows columns K−1, K; E-Z1
K−2 … K; E-S0 K−3 … K; E-Dte K−4 … K):

<!-- pic:end4 -->
```
E-D    E-Z1     E-S0       E-Dte
 A A    A A #    T T R #    E E C C #
 A #    A C C    T M R R    E D D C #
 B #    B C #    L M M B    F D B A A
 B B    B B #    L L B B    F F B B A
```

**Lemma 7.7 (normal form).** If x_4 ≥ t, write x_4 − t = 3k + ρ with
ρ ∈ {0, 1, 2}. Then the arm minus its first ρ columns (columns 5 … 4+ρ) is
tiled by trominoes: the sub-arm with the bite β on column K (Lemma 7.4), the end
gadget (if the class has one) on columns K−t+1 … K, and k blocks 4×3 on
columns 5+ρ … K−t.

*Proof.* The columns K−t+1 … K are columns of height 4 of the arm, because
x_4 ≥ t. For Z0 there is nothing to place (t = 0, β = ∅). For S2 and S1,
t = 1 and the bite 1234 is the whole column K, so the sub-arm's trominoes
cover it. In the other cases the end gadget covers exactly the cells of its t
columns that the sub-arm did not bite: in each picture the cells marked `#`
are the rows β of column K and every other cell carries a letter. The
x_4 − t − ρ = 3k columns in between are cut into 4×3 blocks. All pieces are
disjoint and their union is the set of arm cells in columns ≥ 5 + ρ. ∎

Such an arm is called a **stub arm** with ρ columns; what is left of it is a
flush 4×ρ rectangle next to Q.

**Lemma 7.8 (stubs).** A stub of one column, together with the cells of column
4 in rows 1,3, or 1,4, or 2,3, is tiled (pictures B13, B14, B23); a stub of
two columns together with (2, 4) is tiled (picture B2). The first column drawn
is column 4 of Q, lower case marks the bitten cells:

<!-- pic:stubs -->
```
B13    B14    B23    B2
 a A    a A    . A    . A A
 . A    . A    a A    c C A
 b B    . B    b B    . C B
 . B    b B    . B    . B B
```

#### Short arms

The arms with x_4 < t are the **short arms**: 20 types (class, x_4).

**Lemma 7.9 (short arms).** Each short arm bites the following rows of column
4. For x_4 = 0 the bite is one of the sub-arm's own bites on column 4
(Lemma 7.4 with j1 = 4; the table lists only the ones used later). For
x_4 ≥ 1 the sub-arm takes the bite β on column K and the named gadget tiles
the columns of height 4 minus β together with the bitten cells of column 4.

| class | x_4 | β on column K | gadget | bite on column 4 |
|---|---|---|---|---|
| S2 | 0 | | | 1 |
| S1 | 0 | | | 2 |
| Dto | 0 | | | 23; 34 |
| Dto | 1 | 34 | H8 | 1 |
| Df0, Df+ | 0 | | | 12; 23 |
| Df0, Df+ | 1 | 12 | H9 | 4 |
| Z1 | 0 | | | 123 |
| Z1 | 1 | 134 | H1; H2 | 12; 23 |
| Z1 | 2 | 234 | H3 | 4 |
| S0 | 0 | | | 1 |
| S0 | 1 | 1 | H4 | 123 |
| S0 | 2 | 1 | H5; H6 | 12; 23 |
| S0 | 3 | 1 | H7 | 4 |
| Dte | 0 | | | 12 |
| Dte | 1 | 12 | H9 | 4 |
| Dte | 2 | 12 | H10 | 123 |
| Dte | 3 | 12 | H11; H12 | 12; 23 |
| Dte | 4 | 12 | H13 | 1 |

The first column drawn is column 4 of Q (lower case: bitten cells; dot: cell
left to Q), the last column is K (`#`: cells taken by the sub-arm):

<!-- pic:short_a -->
```
H1     H2     H3       H4     H5       H6       H7
 a #    . #    . B B    a #    a A #    . B #    . C C #
 a A    a A    . B #    a A    a B B    a B B    . C B B
 . #    a #    . A #    b B    . B C    a A C    . D B A
 . #    . #    a A #    . B    . C C    . C C    d D A A
```

<!-- pic:short_b -->
```
H8     H9     H10      H11        H12        H13
 a A    . #    a A #    d B B #    . B B #    e E B B #
 . A    . #    a B #    d D B #    d D B #    . E B C #
 . #    . A    b B C    . C C A    d C C A    . D C C A
 . #    a A    . C C    . C A A    . C A A    . D D A A
```

*Proof.* Lemma 7.4 provides each β for its class (Z1: 134, 234; S0: 1; Dto: 34;
Df0, Df+, Dte: 12). Each picture is a set of trominoes covering exactly the
columns 5 … K minus the cells marked `#` plus the lower-case cells. ∎

#### Types and their bites

Every arm with x_1 ≤ 1 has exactly one **type**: its sub-arm has exactly one
class; if x_4 ≥ t it is a stub arm with ρ ≡ x_4 − t columns (types stub-0,
stub-1, stub-2), otherwise it is one of the 20 short types. Collecting Lemmas
7.7, 7.8, 7.9, each type bites the following sets (sizes are forced mod 3 by the
arm's area):

| bite size | type | bites |
|---|---|---|
| 0 mod 3 | stub-0 | ∅ |
| | Z1 x_4=0; S0 x_4=1; Dte x_4=2 | 123 |
| 1 | stub-2; S1 x_4=0 | 2 |
| | S2 x_4=0; S0 x_4=0; Dto x_4=1; Dte x_4=4 | 1 |
| | Df0, Df+, Dte x_4=1; Z1 x_4=2; S0 x_4=3 | 4 |
| 2 | stub-1 | 13; 14; 23 |
| | Dto x_4=0 | 23; 34 |
| | Df0, Df+ x_4=0; Z1 x_4=1; S0 x_4=2; Dte x_4=3 | 12; 23 |
| | Dte x_4=0 | 12 |

Observe: every one-cell bite is 1, 2 or 4; every type of bite size 2 has 12 or
23; the only such types without 12 are stub-1 and (Dto, 0); the only one
without 23 is (Dte, 0).

#### The square

**Lemma 7.10 (square pictures).** With u the rows bitten in column 4 and v the
columns bitten in row 4, the rest of Q is tiled in these ten cases (and in
their transposes, which exchange u and v):

| picture | Q1 | Q2 | Q3 | Q4 | Q5 | Q6 | Q7 | Q8 | Q9 | Q10 |
|---|---|---|---|---|---|---|---|---|---|---|
| u (rows of column 4) | 1 | 2 | 4 | 1 | 2 | 4 | 12 | 23 | 23 | 13 |
| v (columns of row 4) | ∅ | ∅ | ∅ | 123 | 123 | 123 | 23 | 34 | 14 | 14 |

<!-- pic:square_a -->
```
Q1         Q2         Q3         Q4         Q5
 T T R .    T T R R    T T R R    A A B .    A A B B
 T M R R    T M R .    T M M R    C A B B    A C B .
 L M M B    L M M B    L M B B    C C D D    C C D D
 L L B B    L L B B    L L B .    . . . D    . . . D
```

<!-- pic:square_b -->
```
Q6         Q7         Q8         Q9         Q10
 A A C C    A A B .    A A B B    A A B B    A A B .
 A B C D    A B B .    A C B .    A C B .    A C B B
 B B D D    C C D D    D C C .    C C D .    C C D .
 . . . .    C . . D    D D . .    . D D .    . D D .
```

#### The theorem

**Theorem 7.11.** Let λ have Durfee side 4 and satisfy (a), (b). Let the arm and
the leg have their types (subsection "Types and their bites"), and let |u|, |v|
denote the sizes of the bites of the arm and of the leg. Then |u| + |v| ≡ 1 (mod 3), and the
following holds, where "a wing has 12" means that 12 is one of the bites
listed for its type in the table of types:

1. Sizes (1, 0 mod 3): the arm bites its one cell s ∈ {1, 2, 4}, the leg
   bites ∅ or 123, and the rest of Q is Q1, Q2, Q3 (leg ∅) or Q4, Q5, Q6
   (leg 123), for s = 1, 2, 4.
2. Sizes (0 mod 3, 1): the transpose of case 1.
3. Sizes (2, 2):
   1. if the arm has 12 and the leg has 23: bites 12, 23, picture Q7;
   2. otherwise, if the arm has 23 and the leg has 12: the transpose of 3.1;
   3. otherwise, if both types are stub-1 or (Dto, 0):
      (Dto,0)/(Dto,0) bites 23, 34, picture Q8;
      (Dto,0)/stub-1 bites 23, 14, picture Q9;
      stub-1/(Dto,0) bites 14, 23, the transpose of Q9;
      stub-1/stub-1 bites 13, 14, picture Q10;
   4. otherwise both types are (Dte, 0) and λ is E3.

Hence every eligible non-exceptional λ with Durfee side 4 is tiled.

*Proof.* Each wing's trominoes cover the wing and its bite, so
|wing| + |bite| ≡ 0 (mod 3); with n = 16 + |arm| + |leg| ≡ 0 this gives
|u| + |v| ≡ 16 ≡ 1. By the table of types the sizes mod 3 are (1, 0), (0, 1) or
(2, 2). Cases 1 and 2 use the fact that every one-cell bite in the table is
1, 2 or 4. In case 3, suppose 3.1 and 3.2 do not apply. If the arm has no 12,
it is stub-1 or (Dto, 0) and has 23, so (3.2 failing) the leg has no 12 and is
stub-1 or (Dto, 0): case 3.3. If the arm has 12, then (3.1 failing) the leg
has no 23, so the leg is (Dte, 0), which has 12; then (3.2 failing) the arm
has no 23, so the arm is (Dte, 0): case 3.4. In every case the bitten cells of
Q are disjoint (the cell (4, 4) is bitten by at most one wing: check 3.3 and
cases 1, 2), so Lemma 7.2 applies with the stated picture.

Case 3.4: both wings have x_4 = 0, a lone tip and an even number of columns of
height 3, i.e. λ = (5 + x_3, 4 + x_3, 4 + x_3, 4, 3^(y_3), 1) with x_3, y_3
even. With x_3 = 2a − 2 and y_3 = 2b this is (2a+3, 2a+2, 2a+2, 4, 3^(2b), 1),
a ≥ 1, b ≥ 0: exactly E3. ∎

#### The construction at side 4 in one paragraph

Classify the tail (Z, S, T, F) and the sub-arm (nine classes). If x_4 ≥ t:
tile the tail, transport through the columns of height 3 to the bite β on
column K, place the end gadget and 4×3 blocks, and keep a stub of ρ columns.
If x_4 < t: use the row of Lemma 7.9. Do the same for the leg. Choose the two
bites by Theorem 7.11, add the stub or short gadget for those bites, and finish Q
with the picture named there.

#### A worked example

λ = (12, 11, 11, 10, 4, 3), n = 51. Arm: x_4 = 6, x_3 = 1 and a lone tip, so
class Dto with t = 2 and x_4 − t = 4 = 3·1 + 1: a stub arm with ρ = 1, type
stub-1. Leg: y_4 = 1, y_3 = 1 and an empty tail, so class Z1 with y_4 < 3:
the short type (Z1, 1). Both bite sizes are 2. The arm has no 12, so 3.1 does
not apply; the arm has 23 and the leg has 12, so case 3.2 applies: the arm
bites 23, the leg bites 12, and the rest of Q is Q7 transposed.

<!-- pic:ex4 -->
```
(12, 11, 11, 10, 4, 3)
 A A B B C D D E F F G G
 A H B C C D E E F I G
 H H J K K L L M N I I
 O O J J K L M M N N
 P O Q Q
 P P Q
```

Arm, from the right: G is the lone tip with bite 12 on column 11 (Lemma 7.3);
I is the chain step that turns it into β = 23 on column K = 10 (Lemma 7.4);
F, N are the end gadget E-D on columns 9, 10; D, E, L, M are the 4×3 block on
columns 6 to 8; C, K are the stub B23 on column 5, which takes (2, 4) and
(3, 4). Leg, from the bottom: P, Q are the Z1 piece with bite 134 on row 5 and
O is the gadget H1, which takes (4, 1) and (4, 2) (all transposed). A, B, H, J
are Q7 transposed.

### Why the case split is complete

* Tails: four kinds, exhaustive (subsection "Tails").
* Sub-arms: nine classes, exhaustive and disjoint (subsection "Columns of height 3").
* Side 2: (α, α′) ∈ {(2,0), (0,2), (1,1)} and the kinds T, F: Theorem 7.5 lists
  all six ordered pairs.
* Side 3: both tails Z (four class pairs) or S against T/F (3 × 4 class pairs
  and their transposes): Theorem 7.6 lists all 28 ordered pairs.
* Side 4: 23 types (3 stubs and 20 short types); 152 ordered pairs have
  |u| + |v| ≡ 1 (mod 3): 44 + 44 with sizes (1, 0), (0, 1) and 64 with sizes
  (2, 2); Theorem 7.11 treats all of them.

The pairs not tiled are exactly (T,T), (T,F), (F,T) at side 2, (Z0,Z0),
(S0,Dto), (Dto,S0) at side 3 and ((Dte,0),(Dte,0)) at side 4, and each is
shown above to consist of exceptional shapes.

**Proposition 7.12 (converse).** Let λ be eligible with Durfee side 2, 3 or 4.
If λ is exceptional, its (arm, leg) pair is one of these seven pairs. So for
eligible λ of Durfee side 2, 3, 4: λ is exceptional if and only if the
construction does not reach it.

*Proof.* Side 2. E2 needs λ_3 ≥ 3 and E3 has λ_4 = 4, so λ is E1. If ℓ = 3 and
λ_3 is odd, the leg is the single row 3 of width λ_3 ≤ 2, so λ_3 = 1: the leg is
a lone tip. If λ_1 = 3 and an odd number of parts equal 3, then, since λ_3 ≤ 2,
exactly one part equals 3, λ_2 = 2 and the arm is the single cell (1, 3): a
lone tip. A lone tip has area 1, so by (a) (α + α′ ≡ 2) the other wing has
area 1 mod 3 and is T or F: the pair is (T,T), (T,F) or (F,T).

Side 3. E3 has Durfee side 4, so λ is E1 or E2. Write p = λ_1, q = λ_2,
r = λ_3; then r = 3 + x_3, q = r + x_2, p = q + x_1 and p + q + r ≡ α (mod 3).
Hence (p, q, r) ∈ B0 iff α = 0 and x_3 is even, i.e. the arm has class Z0;
(p, q, r) ∈ B1 iff x_1 = 1, x_2 = 0 and x_3 is odd, i.e. class Dto;
(p, q, r) ∈ B2 iff x_3 = 0 and α = 2, i.e. class S0 (in general
p + q = 6 + 2·x_3 + 2·x_2 + x_1; once r = 3 forces x_3 = 0 this is
6 + 2·x_2 + x_1 ≡ α).
The same holds for (λ'_1, λ'_2, λ'_3) and the leg. So E2 gives (Z0,Z0), (Dto,S0)
or (S0,Dto). E1 with ℓ = 3 and λ_3 odd: the leg is empty (class Z0), so α = 0
by (a), and λ_3 = 3 + x_3 odd makes x_3 even: (Z0,Z0). E1 with λ_1 = 3: the arm
is empty, the parts equal to 3 are rows 1, 2, 3 and the y_3 leg rows of width
3, so y_3 is even, and α′ = 0 by (a): (Z0,Z0) again.

Side 4. Here ℓ ≥ 4 and λ_1 ≥ 4 exclude E1, and λ_4 ≥ 4 excludes E2, so λ is
E3: λ = (2a+3, 2a+2, 2a+2, 4, 3^(2b), 1). Its arm has no column of height 4,
2a − 2 columns of height 3, none of height 2 and a tip; its leg has no row of
width 4, 2b rows of width 3, none of width 2 and a tip. Both are type
(Dte, 0). ∎

---

## 8. Proof of ZL01 and ZL02

**ZL01.** Let λ be a partition of n ≥ 1 with Durfee side c.

(⇒) If D(λ) is tileable, then (a) and (b) hold (Proposition 1.1) and λ is not exceptional
(Proposition 2.5).

(⇐) Suppose (a), (b), (c). If c = 1, λ = (2, 1) is tileable (Proposition 4.1). If
c ∈ {2, 3, 4}, T(λ) by Theorem 7.1, the explicit construction. If c ≥ 5, then λ_5 ≥ 5 and
T(λ) by Theorem 6.1 with n ≡ 0, i.e. U = ∅. ∎

**Table-free at Durfee side ≤ 4.** The proofs of Proposition 1.1, Section 2, Proposition 4.1 and Theorem 7.1 with Proposition 7.12, and the results of
Sections 0 and 3 that they cite, use no state table, no computer search and no computed
number. Every computation this file reports about a partition with Durfee side ≤ 4 is listed
in Section 10 as a cross-check that the proof does not use. At c ≥ 5, sufficiency is
Theorem 6.1, which rests on Lemmas 6.3 and 6.5 (computed).

**ZL02.** If λ_5 ≥ 5: T(λ) implies (a) and (b) by Proposition 1.1; (a) and (b) imply T(λ) by
Theorem 6.1. (Equivalently: ZL01 together with Proposition 3.1.) ∎

---

## 9. Published special cases

For the historical comparisons see the companion paper, Section 1. The rectangle theorem of Chu and Johnsonbaugh is known here only through the statements reproduced by Ash and Golomb and by Aanjaneya. None of the comparisons enters the proof.

## 10. Computation record

The proof uses two finite computations, Lemma 6.3 (35,926 base obligations) and Lemma 6.5
(1,776 strip obligations, over a closed set of 111 states). Both concern partitions with Durfee
side ≥ 5. The state counts are 23 for the leg, 57, 108, 241, 410, 746 for the arm at widths
5, 6, 7, 8, 9, and 108 growing to 111 under the strip's closure.

No computation about a partition of Durfee side ≤ 4 is used by the proof. The construction of
Section 7 was also run by program on every partition of Durfee side 2, 3, 4 with n ≤ 66 that
satisfies (a) and (b) and is not exceptional, and each output was a tiling. That run is a
cross-check only.

---

## Appendix A. R_2, R_3, R_4 (for checking an implementation of Definition 5.1)

Positions are numbered from the top of the column (or the left of the row). Each line lists
u ↦ R_w(u); "(none)" means R_w(u) = ∅.

```text
R_2:  {} -> {}      {1} -> {1,2}      {2} -> {1,2}      {1,2} -> {1} {2}

R_3:  {} -> {}                {1} -> {1,2}             {2} -> {1,2} {2,3}
      {1,2} -> {1} {2}        {3} -> {2,3}             {1,3} -> (none)
      {2,3} -> {2} {3}        {1,2,3} -> {1,2,3}

R_4:  {} -> {}                        {1} -> {1,2}
      {2} -> {1,2} {2,3}              {1,2} -> {1} {2}
      {3} -> {2,3} {3,4}              {1,3} -> {1,2,3,4}
      {2,3} -> {2} {3} {1,2,3,4}      {1,2,3} -> {1,2,3} {1,3,4} {2,3,4}
      {4} -> {3,4}                    {1,4} -> {1,2,3,4}
      {2,4} -> {1,2,3,4}              {1,2,4} -> {1,3,4} {2,3,4}
      {3,4} -> {3} {4}                {1,3,4} -> {1,2,3} {1,2,4}
      {2,3,4} -> {1,2,3} {1,2,4} {2,3,4}
      {1,2,3,4} -> {1,3} {2,3} {1,4} {2,4}
```
