import Mathlib

/-!
# ParW389: the definition of a square

`IsSq`: four points are the corners of a square of positive size, in cyclic order, in one of the two orientations.
-/

namespace Gap.ParW389.Geom

/-- The four corners of a square of positive size, in cyclic order: `m + iᵏ v`, `v ≠ 0`, or the same clockwise. -/
def IsSq (y : Fin 4 → ℂ) : Prop := ∃ m v σ : ℂ, v ≠ 0 ∧ (σ = Complex.I ∨ σ = -Complex.I) ∧ ∀ i : Fin 4, y i = m + σ ^ (i : ℕ) * v

end Gap.ParW389.Geom
