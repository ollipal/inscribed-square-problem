# Lean files

The formal proofs that the papers name, in Lean 4 with Mathlib. The versions are fixed in `lean-toolchain` and
`lake-manifest.json`.

    lake exe cache get          # Mathlib, already compiled
    lake build                  # checks every file here
    lake env lean Axioms.lean   # prints the axioms behind each theorem of the tables below

There is no `sorry` and no `native_decide`. Every theorem below uses at most the three standard axioms `propext`,
`Classical.choice`, `Quot.sound`. The tables compare each formal statement with the printed one.

## small

*Inscribed squares can be small.* Namespaces `Gap.CloverQ`, `Gap`, `Gap.Grid`.

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Proposition 5 (iii): bounding box of side at most 56 for `m ≥ 1566` | `handproof_iii` | `Gap/CloverQ.lean` | the same; corners given by centre and half-diagonal |
| the same with 32 for every real `m ≥ 35` (Appendix C) | `bbox_le` | `Gap/CloverQ.lean` | the same |
| 32 is attained for every real `m ≥ 26` (Appendix C) | `bbox_le_sharp` | `Gap/CloverQ.lean` | the same |
| Proposition 5 (ii) | `big_disc_misses` | `Gap/CloverQ.lean` | only that the disc meets no side |
| Lemma 7 (separation of the sides) | `sep3` | `Gap/CloverQ.lean` | the two points differ by at least 3 in one coordinate, so their distance is at least 3 |
| Lemma 9, case (c) with four inner sides | `lemma1c_hub` | `Gap/CloverQ.lean` | the same |
| Lemma 13 | `lemma4` | `Gap/CloverQ.lean` | the same, for every real `m` |
| Lemma 14, the equations | `lemma5a_II`, `lemma5a_III`, `lemma5a_IV`, `lemma5b_rows`, `lemma5b_cols` | `Gap/CloverQ.lean` | the equations that are excluded; the passage to the limit is not formalised |
| Lemma 15, all 41 cases | `room3_plus`, `room3_minus`, `room3_zero`, `room2_plus`, `room2_minus`, `room2_zero`, `room1_plus`, `room1_minus`, `room1_zero` | `Gap/CloverQ.lean` | the cases of the table; the passage to the limit is not formalised |
| Lemma 17, the bound `1 + √2` | `norm_far_corner_le` | `Gap/Annulus.lean` | the same, for one of the two corners; the other one is `norm_far_corner_le'` |
| Lemma 17, equality | `norm_far_corner_eq_iff` | `Gap/AnnulusEq.lean` | the same |
| Proposition 25, a grid curve in a 19 × 20 box | `J214_gridCurve`, `J214_box` | `Gap/GridJ214.lean` | the same |
| Proposition 25, 214 cells, the largest square of cells is 8 × 8 | `J214_cells`, `J214_block_8`, `J214_no_block` | `Gap/GridJ214.lean` | "inside" means an odd number of crossings of a ray |
| Proposition 25, the largest inscribed square with lattice corners has side `√29` | `J214_square_29`, `J214_squares_le` | `Gap/GridJ214.lean` | the same |

Not formalised: that `Q(m)` is a Jordan curve and that the disc lies in its interior; the passage to the limit in
Section 2; Theorem 3 (a), which rests on the program `ringnice` (see [`../REPRODUCE.md`](../REPRODUCE.md)).

## turns

*The turning of a curve along a moving square.* In the files the corners have the numbers 0 to 3 in place of 1 to 4.

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| the inscribed angle, identity (4) for two corners | `pair_key` | `Gap/ParW340.lean` | the same; the index difference is taken modulo 4 |
| Lemma 5 | `third`, `two_three` | `Gap/ParW340.lean` | `ε + 2s` in place of `ε + s`, for `s ≤ 1/2` |
| Lemma 6 | `Moving.two_three` | `Gap/ParW341.lean` | the same; the square must not rest for the whole time |
| Theorem A | `corollary_A_four` | `Gap/ParW341.lean` | the same; the existence of the angles is included |
| Remark 8 | `Moving.corollary_B`, `Moving.corollary_B_count`, `count_sharp`, `one_curve` | `Gap/ParW341.lean` | the turning numbers are a hypothesis |
| Theorem B | `theorem_B'` | `Gap/ParW344.lean` | `c = 1/160000`, `C = 80` |
| Lemma 12, for simple closed curves | `Simple.lines_close` | `Gap/ParW343.lean` | with a bound `η` for the change of the tangent in place of the radius of curvature |
| Lemma 14 | `form_near`, `NearSquares.form` | `Gap/ParW342.lean` | constant 64 in place of 24 |
| Theorem C | `FreeArc.price`, `FreeArc.theorem_C` | `Gap/ParW345.lean` | `C = 471859200`; that the integral is finite is not proved |
| Theorem 15, Step 1 of its proof | `Simple.lemma_R2_area` | `Gap/ParW343.lean` | the same, for simple closed curves |
| Theorem 15 | `theorem_13` | `Gap/ParW343.lean` | `c = 2⁻²⁰`, `C = 16` |

Not formalised: Proposition 7, the examples, the best exponent in Theorem B, and Hopf's theorem that a simple closed curve has
turning number ±1. `Gap/TurnsBasic.lean` holds the auxiliary results that these files share.
