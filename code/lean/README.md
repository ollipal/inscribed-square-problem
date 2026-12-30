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
| Proposition 27, a grid curve in a 19 × 20 box | `J214_gridCurve`, `J214_box` | `Gap/GridJ214.lean` | the same |
| Proposition 27, 214 cells, the largest square of cells is 8 × 8 | `J214_cells`, `J214_block_8`, `J214_no_block` | `Gap/GridJ214.lean` | "inside" means an odd number of crossings of a ray |
| Proposition 27, the largest inscribed square with lattice corners has side `√29` | `J214_square_29`, `J214_squares_le` | `Gap/GridJ214.lean` | the same |

Not formalised: that `Q(m)` is a Jordan curve and that the disc lies in its interior; the passage to the limit in
Section 2; Theorem 3 (a), which rests on the program `ringnice` (see [`../REPRODUCE.md`](../REPRODUCE.md)).

## Homothets and translates of a Hölder curve without stable squares

The Brouwer degree does not occur in the files. A stable square is replaced by an *essential* one: the four values form a cell, that is, on an injective image of the 4-cube and after an invertible linear map they satisfy the sign conditions of Lemma 2.3.

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Theorem A | `theoremD`, `theoremD_square` | `Gap/ParW506.lean` | essential in place of stable; the Hölder exponent may depend on the place; the squares are small, but that their corners lie in a narrow sector is not stated |
| Theorem B | `theoremT`, `theoremT_square` | `Gap/ParW478.lean` | essential in place of stable; that the sides can be arbitrarily short is not stated |
| Theorem C | `corollary53` | `Gap/ParW508.lean` | `min m = 0` is replaced by a bound for one value of `m`; paths are needed only for a dense enough set of `τ` |
| Theorem 3.1 on the line | `theoremW4` | `Gap/ParW471.lean` | essential in place of stable |
| Theorem 3.1 on an interval | `theoremW4_interval` | `Gap/ParW472.lean` | essential in place of stable |

The formal proofs differ from those in the paper (Section "Formalisation" there). Not formalised: Theorem D, Remark on absolutely continuous functions, Corollary 5.3.
The files `ParW120` to `ParW125`, `ParW468`, `ParW470`, `ParW473` to `ParW477`, `ParW500` to `ParW505` and `ParW507` hold the steps.

## Foliations of the plane without stable squares

The Brouwer degree does not occur in the files. A stable square is replaced by a *robust* one: on a compact set of squares of positive size every map near the map of the four side functions has a zero. A stable square is robust. The proofs of the paper are not formalised; the two theorems below are close to statements of the paper and have their own proofs.

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| close to Theorem B (b) | `parallel` | `Gap/ParW602.lean` | the members are graphs with filled jumps and values in `[−∞, ∞]`, the family contains suprema and infima of its subsets, and the chord slopes are bounded on one side only; robust in place of stable; the members are parallel lines, all of one slope or all vertical, or one of the two improper members `≡ ±∞` |
| close to Proposition 7.1 | `theorem3` | `Gap/ParW639.lean` | four foliations near the four corners, which need not come from one; the hypothesis is that there is no crossed rectangle of one kind, which is weaker than the hypothesis of the proposition; the conclusion is that near one corner of one square the chord slopes of the leaves are bounded on one side |

Not formalised: Theorems A, B (a), C, D and E, Theorems 5.1 and 6.2, and everything in Sections 4 to 6.
The files `ParW467`, `ParW520` to `ParW523`, `ParW550` to `ParW569`, `ParW590` to `ParW618` and `ParW630` to `ParW638` hold the steps. `ParW95` to `ParW127` and most of `ParW131` belong to other questions on squares with corners on translates of one graph; they are here because `ParW631` and `ParW632` use `locMinVals_countable` and `convexOn_of_local_midpoint` of `ParW131`.

## How winding forces an inscribed square

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Theorem A | `theoremA_paper`, `theoremA_K` | `Gap/ParW640.lean` | `8τ + 5` turns are enough, so `K = 8`; the argument along the path is given together with the path |
| Remark 3 | `theoremA_ends` | `Gap/ParW640.lean` | the parts need not be separated |
| the example after Proposition 5 | `no_square_spiral` | `Gap/ParW640.lean` | for every real `N ≥ 0` |
| Proposition 5 | `fermat_no_square` | `Gap/FermatW8.lean` | the set contains both arms and the centre |
| Lemma 8 | `ring_step_four` | `Gap/ParW303.lean` | compact connected sets in place of the paths; four curves and four centres |
| Theorem C | `two_rings_sharp` | `Gap/ParW303.lean` | explicit condition on the widths of the two annuli and explicit bound for the turns |
| Theorem D, a variant | `four_heavy_arcs` | `Gap/ParW306.lean` | the arcs run in four different directions outside their annuli; the vertices lie on the arcs in a prescribed cyclic order |

Not formalised: Theorem B, Corollary 7, Propositions 6 and 10, and Theorem D as it is stated in the paper.
`Gap/Round40.lean` to `Gap/Round42.lean` hold the theorem of Poincaré and Miranda. It rests on Brouwer's fixed point theorem, proved in `BrouwerExt/`; one plane case uses `JordanExt/`. Both are the work of others.

## Limit shapes of spirals without inscribed squares

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Theorem A, the list of limits | `corollary1` | `Gap/ParW642.lean` | that the normalised functions converge, uniformly on compact sets, is a hypothesis; the formal theorem allows any filter in place of sequences |
| Theorem B | `theorem2` | `Gap/ParW641.lean` | the same hypotheses |
| Theorem C | `theorem3`, `theorem3_inside`, `theorem3_neg` | `Gap/ParW643.lean` | the same hypotheses; outside, inside, and for `−f` |
| Lemma 4 | `lemma3` | `Gap/ParW643.lean` | the convergence is needed only at the places that the proof uses |
| Proposition 7, in another form | `profile_coil` | `Gap/ParW642.lean` | for limits of functions that need not be monotone |

The formal proofs of Theorem C and of the list of limits differ from those in the paper. Not formalised: Propositions 6, 8 and 9, so also not that a convergent subsequence exists in Theorem A and that both cases occur.
From `Gap/ParW133.lean` only the definition `IsSq` of a square is used.

## The midpoint gap and the size of inscribed squares

Only the preliminaries of the paper are formalised, not the main theorem. In the files a closed curve is a continuous function of period 1.

| Paper | Theorem | File | Comparison |
|---|---|---|---|
| Definition 2.1, `g_σ` | `gapMid` | `Gap/Mid.lean` | the same; the infimum is over pairs of parameters `s < t < s + 1` |
| Lemma 2.4 (1) | `gapMid_pos_le_of_le_inradius`, `exists_isMidPair_eq_gapMid_of_le_inradius`, `gapMid_mono` | `Gap/Mid.lean` | the bounds, the attained infimum, monotone in `σ` |
| Lemma 2.4 (3), the gap of a circle | `gapMid_circle` | `Gap/MidMore.lean` | `g_σ = 2σ` for `σ` up to the radius |
| Lemma 2.6 (2) | `gapMid_lowerSemicontinuous`, `gapMid_le_of_tendsto` | `Gap/MidSemicont.lean` | the convergence of the radii is a hypothesis |
| Theorem B | `reductionMid_inradius`, `reductionMid_min_inradius` | `Gap/MidSemicont.lean` | conditional: that the curve is a uniform limit of polygons, and that interior points stay interior under small changes, are hypotheses |

Not formalised: everything from Section 3 on, among it Theorem A.

## Inscribed squares of curves with sharp hull corners

Some elementary steps are formalised, not the arguments with the degree, and so not the three theorems.

| Paper | Theorem | File | Comparison |
|---|---|---|---|
| Lemma 13, the step at a corner | `face`, `cone_nf` | `Gap/Round85.lean` | for two sets in a sector of angle less than 90° |
| Lemma 20 | `sep` | `Gap/Round85.lean` | the same, for every ratio of the sides |
| Section 4, a small rectangle stands on the graph | `standing_of_typed` | `Gap/Round85.lean` | for a function with Lipschitz constant less than 1 |
| Lemma 23, end of the proof | `chain_lens_b` | `Gap/Round85.lean` | the contradiction in the two cases; what the proof has constructed before is the hypothesis `ChainData` |

## nosquare

*Arcs and spirals without inscribed squares.*

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Theorem C (b) | `Gap.FermatW8.fermat_no_square` | `Gap/FermatW8.lean` | the same, with `c = −1/D`, `d = C/D`; the set contains both arms and the centre |
| Lemma 13, steps (iii) to (v) | `bd_core` | `Gap/BeadsCore.lean` | the results of steps (i) and (ii) are hypotheses |
| Lemma 15, end of Step 2 | `hairpin_core` | `Gap/BeadsCore.lean` | the bounds for `s₀`, `s₁`, `ε`, the ratio of `ℓ` and the powers are hypotheses |

Not formalised: the computations, the geometry of the arc, Theorems A and B, and the other parts of Theorem C.
`Gap/BeadsNum.lean` holds the numerical estimates for the function `h`, and `Gap/CoilW8.lean` an identity for opposite corners of a square.

## folds

*Folded arcs in thin strips contain small squares.* In the files a *run* is a branch and a *cap* is a turn.

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Theorem A, Corollary 19 with `κ = 6` | `rough_three` | `Gap/ParW372.lean` | the outer branches go on by `H` beyond the turns (paper: `H/2`); all squares of side `< H` on the set are excluded |
| Corollary 20 with `κ = 6` | `rough_linked` | `Gap/ParW372.lean` | all squares of side `< H` on the set are excluded |
| Proposition 12 and its counterpart | `Four.fall`, `Four.rise` | `Gap/ParW371.lean` | "degree 0" is replaced by "these zeros can be removed by a change of the map near them"; the interval without common squares is longer by `2H` or `3H` |
| **Lipschitz constant 1/8, `κ = 1`:** the sign | `sign`, `one_sign` | `Gap/ParW369.lean` | defined by squares with corners on or below, on or above the graphs |
| Theorem 3 (1), reflections | `pos_rot`, `neg_rot`, `pos_flip`, `pos_flop` | `Gap/ParW369.lean` | the same |
| Theorem 3 (2) | `area_pos`, `area_neg` | `Gap/ParW369.lean` | the same |
| Theorem 3 (3a), (3b) | `cap_one`, `cap_two` | `Gap/ParW369.lean` | the same; windows of length at least `4H`, `5H` |
| Theorem 3 (3c) | `cap_three`, `cap_three_cap` | `Gap/ParW369.lean` | the same; window of length at least `8H` |
| Corollaries 19 and 21 | `stackW_light` | `Gap/ParW370.lean` | distance `3H/2` from the ends |
| Corollary 20 | `two_folds_light` | `Gap/ParW370.lean` | distance `3H/2` from the ends |
| the corollaries from the rules, every `κ` | `Rules.three_runs`, `Rules.two_folds`, `Rules.stack` | `Gap/ParW370.lean` | the rules of Theorem 3 are hypotheses |
| Corollaries 19 and 20 with `81/128` | `theorem_two`, `theorem_L` | `Gap/ParW366.lean` | shorter intervals; see "Differences" in Section 8 of the paper |
| Proposition 22, and that the constant is at least 1 | `propD`, `constant_ge_one` | `Gap/ParW368.lean` | the same |

Not formalised: for branches that are only continuous, that every quadruple has a sign, the three turn rules, and Corollary 21.
`Gap/FoldsBasic.lean` and `Gap/ParW367.lean` hold auxiliary results. Brouwer's fixed point theorem, on which they rest, is proved in `BrouwerExt/`,
which is the work of others; see [`BrouwerExt/VENDORED.md`](BrouwerExt/VENDORED.md).

## Folded spirals without inscribed squares

"Over a line" means: graphs over an interval of a straight line in place of graphs over the angle. The paper calls this the flat case.

| Statement in the paper | Theorem | File | Compared with the paper |
|---|---|---|---|
| Lemma 3 over a line | `lemma4`, `lemma4_full` | `Gap/ParW644.lean` | slopes up to 1/8 |
| Lemma 4 (b) | `law_deriv`, `law_integral` | `Gap/ParW646.lean` | that the squares exist and move absolutely continuously is a hypothesis |
| formulas (9) and (7) | `S_law`, `S_mono` | `Gap/ParW652.lean` | existence and continuity of the squares, and the signs, are hypotheses |
| inequality (10) over a line | `ten` | `Gap/ParW653.lean` | slopes up to 1/25; `ten_sharp` has 9/10 for slopes up to 1/80 |
| inequality (10), Theorem 6 (b) | `ten`, `theorem6b` | `Gap/ParW655.lean` | hypotheses: the squares and paths, (8), Lemma 4 (c), Theorem 6 (a), the signs |
| Theorem 6 over a line, sharp tip | `theorem6` | `Gap/ParW654.lean` | the same constants |
| Proposition 8 (b) | `prop8b` | `Gap/ParW654.lean` | as printed |
| Proposition 8 (a), and Theorem B (b) over a line | `outside`, `inside` | `Gap/ParW647.lean` | slopes up to 1/8, no squares of any size, margins 3ℓ, 3/4 of the square of a side |
| Theorem 6 over a line, other constants | `P3_flat` | `Gap/ParW651.lean` | slopes up to 1/8, with 1/4 in place of 4/5 and 2 in place of 9/8 |

Not formalised for the annulus: that the squares exist and move continuously, their sizes, the signs in Step 1, (8), Theorem 6 (a), and the step from a double spiral to three graphs.
Not formalised at all: end arcs, Theorem B in the annulus, Corollary 7.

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

## Libraries by others

* `BrouwerExt`: Brouwer's fixed point theorem, by Lyu and Li ([arXiv:2607.05987](https://arxiv.org/abs/2607.05987), [source](https://github.com/math-xmum/Brouwer)); [MIT licence](BrouwerExt/LICENSE).
* `JordanExt`: the Jordan curve theorem and Brouwer's theorem in the plane, by the GitHub user rkirov ([source](https://github.com/rkirov/jordan_pick)); [Apache licence 2.0](JordanExt/LICENSE).
