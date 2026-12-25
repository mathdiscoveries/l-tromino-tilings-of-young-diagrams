# Which Young diagrams L-trominoes tile: three exceptional classes, all with Durfee square at most 4

A Lean 4 formalization. All three statements are proved, without extra hypotheses.

An L-tromino is a 2 × 2 square of unit cells with one cell removed. Let λ = (λ₁ ≥ … ≥ λ_ℓ ≥ 1) be
a partition of n, drawn as a Young diagram. The result says that the diagram can be tiled by
L-trominoes if and only if

* (a) 3 divides n;
* (b) λ₁ ≤ λ₂ + 1, and at most one part equals 1 (for a single row, λ₂ = 0);
* (c) λ is not in one of the three exceptional classes E1, E2, E3 defined in `Challenge.lean`.

Every exceptional partition has a Durfee square of side at most 4. So a diagram that contains the
5 × 5 square can be tiled exactly when (a) and (b) hold.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## What is proved

| Theorem in `Challenge.lean` | Content | Proof in `LTrominoTilingsOfYoungDiagrams/` |
|---|---|---|
| `classification` | the full classification | `Classification.lean` |
| `five_square` | the case λ₅ ≥ 5 | `FiveSquare.lean` |
| `exceptional_bound` | exceptional partitions have Durfee side at most 4 | `Exceptional.lean` |

The Palomar configuration in `comparator.json` lists these three theorems and no definitions.
The 32 definition checks reported in the local audit compare the specification with the library.
The 130 axiom reports from the proved library cover the three listed theorems and 127 supporting results.

## How the proof goes

* A tiling forces (a) and (b): `necessary_conditions`.
* The case λ₂ ≤ 1 is `hook_classification`.
* For Durfee side 2, 3 and 4, assume (b). The columns to the right of the square (the arm) and the
  rows below it (the leg) are read as words, and a finite list of states describes every word. The
  Lean kernel goes through every pair of an arm state and a leg state. The covering test applies to
  the pairs whose total size, with the square, is divisible by 3: it decides whether a diagram whose
  arm and leg have these states can be tiled. Under (a) and (b), the pairs without a tiling are
  exactly the exceptional classes.
* For λ₅ ≥ 5, an induction on the number of rows removes four rows at a time. Both this step
  (`Strip.lean`) and the base cases (`Base5.lean` to `Base8.lean`) use finite tables, also checked
  by the kernel.

No external result is assumed.

## Files

* `Challenge.lean`: the definitions and the three statements, importing only Mathlib.
* `Solution.lean`: imports the library, to be compared with `Challenge.lean`.
* `LTrominoTilingsOfYoungDiagrams/`: the library. `Diagram.lean` has the definitions.
* `LTrominoTilingsOfYoungDiagrams/Sanity.lean`: small tests of the definitions in the three statements, and
  a witness for the hypotheses of each theorem.
* `LTrominoTilingsOfYoungDiagrams/HelperTests.lean`: small tests of definitions that only the proofs use.
* `LTrominoTilingsOfYoungDiagrams/Verify.lean`: prints the axioms of the proved theorems.

## Build

Lean and Mathlib are both at `v4.35.0`.

```
lake exe cache get
lake build
lake build LTrominoTilingsOfYoungDiagrams.Sanity LTrominoTilingsOfYoungDiagrams.HelperTests LTrominoTilingsOfYoungDiagrams.Verify
```

The proved theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The only
uses of `sorry` are the statements in `Challenge.lean`.

## Author and license

Tyler B. Hughes. Apache License 2.0, see `LICENSE`. Archive page: <https://mathdiscoveries.org/results/l-tromino-tilings-of-young-diagrams>

## Prior Work and Antecedents

- **J. Marshall Ash and Solomon W. Golomb** (2004), *"Tiling Deficient Rectangles with Trominoes"* (Mathematics Magazine 77:1 (2004), 46–55) — Rectangles and rectangles without one corner cell. These are special cases of the classification.
- **Meyrath** (2025), *"Tiling Deficient Staircase Regions with L-trominoes"* (`https://doi.org/10.1080/0025570X.2025.2565116`) — Staircases, a special case of the classification.
- **Drissi** (2023), *"Pavage d'un escalier par des L-triominos"* (`https://bibnum.publimath.fr/ALO/ALO23045.pdf`) — Staircases, a special case of the classification.
- **Akagi, Gaona, Mendoza, Saikia, and Villagra**, *"Hard and Easy Instances of L-Tromino Tilings"* (`https://arxiv.org/abs/1710.04640`) — L-tromino tilings of Aztec rectangles, a different family of regions. Theorem 23 (arXiv version 4) shows that splitting each cell of a connected region of k cells into four gives a tileable region if and only if three divides k; the regions so obtained include the Young diagrams whose row lengths and row multiplicities are all even.
- *"Tiling Ferrers Diagrams (arxiv:2312.06698)"* (`arXiv:2312.06698`) — Background prior-work reference surfaced in litsearch.
- *"Polynomials from tilings of rectangles (arxiv:2605.03473)"* (`arXiv:2605.03473`) — Background prior-work reference surfaced in litsearch.
- *"Tromino tilings of Domino-Deficient Rectangles (arxiv:cs/0606059)"* (`arXiv:cs/0606059`) — Background prior-work reference surfaced in litsearch.
- *"Tromino Tilings with Pegs via Flow Networks (doi:10.1016/j.procs.2021.11.056)"* (`doi:10.1016/j.procs.2021.11.056`) — Background prior-work reference surfaced in litsearch.
- **Chu and Johnsonbaugh** (1986), *"Tiling Deficient Boards with Trominoes"* (`doi:10.1080/0025570x.1986.11977218`) — Squares without one cell. If that is a corner cell, the region is, up to rotation, a special case of the classification. We did not read the paper.
- **Bollobás** (2022), *"Tromino and Tetronimo Tilings"* (`doi:10.1017/9781108973885.036`) — Squares whose side is a power of two, without one cell. If that is a corner cell, the region is, up to rotation, a special case of the classification. We read only the publisher's preview of p. 123.
- *"Tiling Squares with Big Holes with L-trominoes"* (`doi:10.4169/college.math.j.48.4.259`) — Squares with a square hole. We did not read the full text.
- **Junius and Nitica** (2017), *"Tiling rectangles with gaps by ribbon right trominoes"* (`doi:10.4236/ojdm.2017.72010`) — Rectangles with some cells taken out, tiled by L-trominoes in two of the four orientations. We read the full text: Theorem 1.2 and Lemma 2.1 tile the 3k by 2l and 6k by 2l+1 rectangles, and Theorem 3.1 a 6p+1 by 6q+1 rectangle less a corner cell (pp. 88–94).
- *"Faultfree Tromino Tilings of Rectangles"* (`arXiv:math/0610925`) — Faultfree tilings of rectangles only. We read the abstract only.
- *"Planar Graph Orientation Frameworks, Applied to KPlumber and Polyomino Tiling"* (`arXiv:2603.03488`) — Hardness proofs for tiling with trominoes. We read the abstract only.
- *"Billiard Orbits in Young Diagrams: Medial Links, Bicycle Spaces, and Domino Tilings"* (`arXiv:2609.16533`) — Billiard paths in Young diagrams. Its title names domino tilings, not L-trominoes. We read the abstract only.

The published Akagi et al. paper (doi:10.1016/j.tcs.2020.02.025) asks Open Problem 2. The decision procedure in [Hughes (2026)](https://doi.org/10.5281/zenodo.24692813) covers finite defect-free orthogonally convex regions. Here the ordinary Young diagrams have an explicit criterion. The rectangle theorem of Chu and Johnsonbaugh is known here only through Ash and Golomb (doi:10.1080/0025570X.2004.11953226) and Aanjaneya, Theorem 1. Aanjaneya's Theorem 3 covers removal of a corner domino for sides at least four and product two modulo three.

The [slef/TilingPolyomino library](https://github.com/slef/TilingPolyomino/tree/0fa262008c44ee84f935b9a3d7101107d9e934f5) gives sufficient fatness and alignment conditions. We read its statements only and did not build it.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
