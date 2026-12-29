import Mathlib

/-!
# Closed curves, pairs of points and inscribed squares: definitions

A closed curve is a map `ℝ → ℂ` that is continuous, has period 1 and, for a Jordan curve, is injective on `[0, 1)`. This model and the shape of the definition of a pair with two long arcs follow
F. Devigili, *The bottleneck conjecture for inscribed squares* (2026), https://github.com/fededevi/bottleneck-square-peg (CC BY 4.0), files `InscribedSquare/Definitions/JordanCurve.lean` (`IsJordanParam`) and
`InscribedSquare/Definitions/NeckWidth.lean` (`IsNeckPair`, `neckWidth`). The threshold is different: there it is `α * diam (range φ)`, here it is any real number `r`.

`IsGapPair` measures distances from an end of the pair; the pairs of the paper, which measure them from the midpoint, are `IsMidPair` in `Mid.lean`.
-/

namespace Gap

/-- `φ` parametrises a Jordan curve: continuous, of period 1, injective on `[0, 1)`.
(Same definition as `InscribedSquare.IsJordanParam` of Devigili.) -/
def IsJordanParam (φ : ℝ → ℂ) : Prop :=
  Continuous φ ∧ Function.Periodic φ 1 ∧ Set.InjOn φ (Set.Ico 0 1)

/-- The parameters `s < t < s + 1` are a *gap pair* of `φ` for the threshold `r`: each of the two
parameter arcs `[s, t]` and `[t, s + 1]` contains a parameter `u` with `r ≤ ‖φ u - φ s‖`.
Distances are measured from `φ s`. -/
def IsGapPair (r : ℝ) (φ : ℝ → ℂ) (s t : ℝ) : Prop :=
  s < t ∧ t < s + 1 ∧ (∃ u ∈ Set.Icc s t, r ≤ ‖φ u - φ s‖) ∧
    ∃ u ∈ Set.Icc t (s + 1), r ≤ ‖φ u - φ s‖

/-- The four points `z + w`, `z + i w`, `z - w`, `z - i w` (the corners of the square with centre
`z` and half-diagonal `w`, of side `√2 ‖w‖`) lie on the curve. -/
def IsInscribedSquare (φ : ℝ → ℂ) (z w : ℂ) : Prop :=
  z + w ∈ Set.range φ ∧ z + Complex.I * w ∈ Set.range φ ∧
    z - w ∈ Set.range φ ∧ z - Complex.I * w ∈ Set.range φ

end Gap
