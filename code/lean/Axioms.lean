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
