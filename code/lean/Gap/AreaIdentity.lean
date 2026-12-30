import Mathlib

/-!
# The cross product of two plane vectors

The form `(x dy - y dx)/2` at the point `p` along `v` is `cross p v / 2`. Used in `Gap/ParW646.lean`.
-/

namespace Gap

open Finset

/-- The cross product `p × v = p_x v_y - p_y v_x`; the form `λ = (x dy - y dx)/2` at `p` along
`v` is `cross p v / 2`. -/
def cross (p v : ℂ) : ℝ := p.re * v.im - p.im * v.re

end Gap
