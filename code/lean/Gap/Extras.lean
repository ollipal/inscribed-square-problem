import Mathlib

/-!
# The circle

The circle of radius `R` as a closed curve, and the lengths of its chords.
-/

open Set
open scoped Pointwise

namespace Gap

/-! ### Similarities -/

/-! ### The three-point bound -/

/-! ### The circle -/

/-- The circle of radius `R`, traversed once on `[0, 1]`. -/
noncomputable def circ (R : ℝ) (t : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

lemma continuous_circ (R : ℝ) : Continuous (circ R) := by
  unfold circ; fun_prop

lemma periodic_circ (R : ℝ) : Function.Periodic (circ R) 1 := by
  intro t
  unfold circ
  congr 1
  have : Complex.I * ((2 * Real.pi * (t + 1) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The chord of the circle between the parameters `s` and `u`. -/
lemma norm_circ_sub {R : ℝ} (hR : 0 ≤ R) (u s : ℝ) :
    ‖circ R u - circ R s‖ = 2 * R * |Real.sin (Real.pi * (u - s))| := by
  unfold circ
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (u - s) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) -
      (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) =
      (R : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (u - s) : ℝ) : ℂ)) - 1) := by
    rw [h1]; ring
  have h3 : ‖Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [h2, norm_mul, norm_mul, h3, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, Real.norm_eq_abs, abs_mul]
  have : 2 * Real.pi * (u - s) / 2 = Real.pi * (u - s) := by ring
  rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

end Gap
