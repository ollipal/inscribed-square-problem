import Mathlib

/-!
# ParW299: the area swept from the origin

Used in `ParW306`.

`sweptI γ a b`: the integral of `½·Im(conj γ · γ')` over `[a, b]`, the signed area swept by the segment from `0` to `γ`.
-/

namespace Gap.ParW299

open Complex Set Filter Topology

open scoped Real

/-! ## (R2): `δ(area)` does not depend on the centre -/

/-- Area swept about `o` by `γ` between the parameters `s`, `t`: `½∫ (γ − o) × dγ`. -/
noncomputable def sweptI (γ : ℝ → ℂ) (o : ℂ) (s t : ℝ) : ℝ :=
  ∫ x in s..t, 1 / 2 * (((γ x).re - o.re) * deriv (fun t => (γ t).im) x - ((γ x).im - o.im) * deriv (fun t => (γ t).re) x)

/-! ### Rules for `d` -/

end Gap.ParW299

