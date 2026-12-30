import Gap

/-!
# The theorems named in the papers, and the axioms they use

Run `lake build` and then `lake env lean Axioms.lean`. Every line must end with
`[propext, Classical.choice, Quot.sound]` or a part of this list.
-/

-- "Inscribed squares can be small"
section
open Gap.CloverQ
#print axioms handproof_iii
#print axioms bbox_le
#print axioms bbox_le_sharp
#print axioms lemma1c_hub
#print axioms lemma4
#print axioms lemma5a_II
#print axioms lemma5a_III
#print axioms lemma5a_IV
#print axioms lemma5b_rows
#print axioms lemma5b_cols
#print axioms room3_plus
#print axioms room3_minus
#print axioms room3_zero
#print axioms room2_plus
#print axioms room2_minus
#print axioms room2_zero
#print axioms room1_plus
#print axioms room1_minus
#print axioms room1_zero
#print axioms sep3
#print axioms big_disc_misses
end
#print axioms Gap.norm_far_corner_le
#print axioms Gap.norm_far_corner_eq_iff
section
open Gap.Grid
#print axioms J214_gridCurve
#print axioms J214_box
#print axioms J214_cells
#print axioms J214_block_8
#print axioms J214_no_block
#print axioms J214_square_29
#print axioms J214_squares_le
end

-- "Homothets and translates of a Hölder curve without stable squares"
#print axioms Gap.ParW506.theoremD
#print axioms Gap.ParW506.theoremD_square
#print axioms Gap.ParW478.theoremT
#print axioms Gap.ParW478.theoremT_square
#print axioms Gap.ParW508.corollary53
#print axioms Gap.ParW471.theoremW4
#print axioms Gap.ParW472.theoremW4_interval

-- "Foliations of the plane without stable squares"
#print axioms Gap.ParW602.parallel
#print axioms Gap.ParW639.theorem3

-- "How winding forces an inscribed square"
#print axioms Gap.ParW640.theoremA_paper
#print axioms Gap.ParW640.theoremA_K
#print axioms Gap.ParW640.theoremA_ends
#print axioms Gap.ParW640.no_square_spiral
#print axioms Gap.FermatW8.fermat_no_square
#print axioms Gap.ParW303.ring_step_four
#print axioms Gap.ParW303.two_rings_sharp
#print axioms Gap.ParW306.four_heavy_arcs

-- "Limit shapes of spirals without inscribed squares"
#print axioms Gap.ParW641.theorem2
#print axioms Gap.ParW642.corollary1
#print axioms Gap.ParW642.profile_coil
#print axioms Gap.ParW643.lemma3
#print axioms Gap.ParW643.theorem3
#print axioms Gap.ParW643.theorem3_inside
#print axioms Gap.ParW643.theorem3_neg

-- "The midpoint gap and the size of inscribed squares"
#print axioms Gap.gapMid_pos_le_of_le_inradius
#print axioms Gap.exists_isMidPair_eq_gapMid_of_le_inradius
#print axioms Gap.gapMid_mono
#print axioms Gap.gapMid_circle
#print axioms Gap.gapMid_lowerSemicontinuous
#print axioms Gap.gapMid_le_of_tendsto
#print axioms Gap.reductionMid_inradius
#print axioms Gap.reductionMid_min_inradius

-- "Inscribed squares of curves with sharp hull corners"
#print axioms Gap.Round85.face
#print axioms Gap.Round85.cone_nf
#print axioms Gap.Round85.sep
#print axioms Gap.Round85.standing_of_typed
#print axioms Gap.Round85.chain_lens_b

-- "Arcs and spirals without inscribed squares"
#print axioms Gap.FermatW8.fermat_no_square
#print axioms Gap.bd_core
#print axioms Gap.hairpin_core

-- "Folded arcs in thin strips contain small squares"
#print axioms Gap.ParW366.theorem_two
#print axioms Gap.ParW366.theorem_L
#print axioms Gap.ParW368.propD
#print axioms Gap.ParW368.constant_ge_one
#print axioms Gap.ParW369.sign
#print axioms Gap.ParW369.one_sign
#print axioms Gap.ParW369.pos_rot
#print axioms Gap.ParW369.neg_rot
#print axioms Gap.ParW369.pos_flip
#print axioms Gap.ParW369.pos_flop
#print axioms Gap.ParW369.area_pos
#print axioms Gap.ParW369.area_neg
#print axioms Gap.ParW369.cap_one
#print axioms Gap.ParW369.cap_two
#print axioms Gap.ParW369.cap_three
#print axioms Gap.ParW369.cap_three_cap
#print axioms Gap.ParW370.stackW_light
#print axioms Gap.ParW370.two_folds_light
#print axioms Gap.ParW370.Rules.three_runs
#print axioms Gap.ParW370.Rules.two_folds
#print axioms Gap.ParW370.Rules.stack
#print axioms Gap.ParW371.Four.fall
#print axioms Gap.ParW371.Four.rise
#print axioms Gap.ParW372.rough_three
#print axioms Gap.ParW372.rough_linked

-- "Folded spirals without inscribed squares"
#print axioms Gap.ParW644.lemma4
#print axioms Gap.ParW644.lemma4_full
#print axioms Gap.ParW646.law_deriv
#print axioms Gap.ParW646.law_integral
#print axioms Gap.ParW647.outside
#print axioms Gap.ParW647.inside
#print axioms Gap.ParW651.P3_flat
#print axioms Gap.ParW652.S_law
#print axioms Gap.ParW652.S_mono
#print axioms Gap.ParW653.ten
#print axioms Gap.ParW653.ten_sharp
#print axioms Gap.ParW654.theorem6
#print axioms Gap.ParW654.prop8b
#print axioms Gap.ParW655.ten
#print axioms Gap.ParW655.theorem6b

-- "The turning of a curve along a moving square"
#print axioms Gap.ParW340.pair_key
#print axioms Gap.ParW340.third
#print axioms Gap.ParW340.two_three
#print axioms Gap.ParW341.Moving.two_three
#print axioms Gap.ParW341.corollary_A_four
#print axioms Gap.ParW341.Moving.corollary_B
#print axioms Gap.ParW341.Moving.corollary_B_count
#print axioms Gap.ParW341.count_sharp
#print axioms Gap.ParW341.one_curve
#print axioms Gap.ParW342.form_near
#print axioms Gap.ParW342.NearSquares.form
#print axioms Gap.ParW343.Simple.lines_close
#print axioms Gap.ParW343.Simple.lemma_R2_area
#print axioms Gap.ParW343.theorem_13
#print axioms Gap.ParW344.theorem_B'
#print axioms Gap.ParW345.FreeArc.price
#print axioms Gap.ParW345.FreeArc.theorem_C
