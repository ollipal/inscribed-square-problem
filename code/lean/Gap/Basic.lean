import Mathlib

/-!
# Functions of period 1
-/

open Set Metric

namespace Gap

/-- A map with period 1 has the same value at `x` and at `x - k` for an integer `k`. -/
lemma periodic_sub_int {φ : ℝ → ℂ} (hp : Function.Periodic φ 1) (x : ℝ) (k : ℤ) :
    φ (x - k) = φ x := by
  simpa using hp.sub_int_mul_eq (x := x) k

end Gap
