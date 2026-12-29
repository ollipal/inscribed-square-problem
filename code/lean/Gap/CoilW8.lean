import Mathlib

/-!
# CoilW8: distances from a point to the corners of a rectangle

`british_flag`, `british_flag_I`: for the corners `q ± v`, `q ± iv` of a square and every point `o` the sums of the squared distances from `o` to opposite corners are equal.
-/

namespace Gap.CoilW8

/-! ## The British flag theorem -/

open Complex

/-- **British flag**: opposite corners `q ± v` of a square: `|q + v − o|² + |q − v − o|² = 2(|q − o|² + |v|²)`. -/
theorem british_flag (q v o : ℂ) :
    normSq (q + v - o) + normSq (q - v - o) = 2 * (normSq (q - o) + normSq v) := by
  simp only [normSq_apply, add_re, sub_re, add_im, sub_im]
  ring

/-- The other diagonal `q ± iv`. -/
theorem british_flag_I (q v o : ℂ) :
    normSq (q + I * v - o) + normSq (q - I * v - o) = 2 * (normSq (q - o) + normSq v) := by
  rw [british_flag, normSq_mul, normSq_I, one_mul]

end Gap.CoilW8
