# Formalization status

**Proved: 3 of the 3 theorems in `Challenge.lean`. Remaining barriers: 0. External hypotheses: 0.**

| Theorem | State | Module |
|---|---|---|
| `classification` | proved, without extra hypotheses | `Classification` |
| `five_square` | proved, without extra hypotheses | `FiveSquare` |
| `exceptional_bound` | proved, without extra hypotheses | `Exceptional` |

`LTrominoTilingsOfYoungDiagrams/Verify.lean` prints the axioms of these theorems and of every other public
theorem in the library outside the two test files, `Sanity.lean` and `HelperTests.lean`. They use only
`propext`, `Classical.choice` and `Quot.sound`. The finite tables are checked by `decide +kernel`, and
the package uses no `native_decide`.
