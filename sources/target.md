# Which Young diagrams L-trominoes tile: three exceptional classes, all with Durfee square at most 4

## Definitions

An L-tromino is a 2 × 2 square of unit cells with one cell removed, in any of the 4 orientations.
A tiling of a region is a set of pairwise disjoint L-trominoes whose union is the region.

Let λ = (λ_1 ≥ λ_2 ≥ … ≥ λ_ℓ ≥ 1) be a partition of n ≥ 1, drawn as a Young diagram: row i holds
λ_i cells, left-justified, and λ_i = 0 for i > ℓ. Let λ'_j be the number of parts that are ≥ j.
The Durfee square of λ is the largest k × k square that fits in the top left corner of the
diagram. Its side is the largest k with λ_k ≥ k.

A triple (p, q, r) of positive integers lies in

* B0 when p + q + r ≡ 0 (mod 3) and r is odd,
* B1 when p = q + 1, q = r and q is even,
* B2 when r = 3 and p + q ≡ 2 (mod 3).

λ is **exceptional** when it lies in one of three classes:

* **(E1)** ℓ = 3 and λ_3 is odd, or λ_1 = 3 and an odd number of parts equal 3.
* **(E2)** ℓ ≥ 4, λ_1 ≥ 4, λ_3 ≥ 3 ≥ λ_4 and, with A = (λ_1, λ_2, λ_3) and
  L = (λ'_1, λ'_2, λ'_3), either A and L both lie in B0, or one of them lies in B1 and the other
  in B2.
* **(E3)** λ = (2a+3, 2a+2, 2a+2, 4, 3^{2b}, 1) for some integers a ≥ 1, b ≥ 0, where 3^{2b}
  denotes 2b parts equal to 3.

## Claims

**ZL01 (classification).** The diagram of λ can be tiled by L-trominoes if and only if

* (a) 3 divides n;
* (b) λ_1 ≤ λ_2 + 1 (with λ_2 = 0 when ℓ = 1) and at most one part of λ equals 1; and
* (c) λ is not exceptional.

**ZL02 (the five-square case).** If the diagram of λ contains the 5 × 5 square, that is λ_5 ≥ 5,
then it can be tiled by L-trominoes if and only if (a) and (b) hold.

**Durfee bound.** Every exceptional λ has a Durfee square of side at most 4.

ZL02 follows from ZL01 and the Durfee bound, because λ_5 ≥ 5 says that the Durfee side is at
least 5.

## Remarks on the statement

* The classes are stated without (a) or (b). Every λ in E1, E2 or E3 is untileable, whether or not
  (a) and (b) hold. So condition (c) may be read with or without them.
* The transpose of a tileable diagram is tileable. Conditions (a), (b) and (c) are each unchanged
  when λ is replaced by its conjugate λ'.
* The empty partition is excluded, since n ≥ 1.
