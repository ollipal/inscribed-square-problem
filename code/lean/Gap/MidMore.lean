import Mathlib
import Gap.Extras
import Gap.Mid

/-!
# The midpoint gap of a circle

Paper: "The midpoint gap and the size of inscribed squares", Section 2.

`gapMid_circle`: for the circle of radius `R` and `0 < r ≤ R`, `g_r = 2r` (compare Lemma 2.4(3)). The proof is the theorem of Thales.
-/

open Set Metric
open scoped ComplexConjugate Pointwise

namespace Gap

/-! ### The circle -/

/-- The median formula (Apollonius): `|x - m|² = (|x - a|² + |x - b|²)/2 - |a - b|²/4`. -/
lemma norm_sub_mid_sq (x a b : ℂ) :
    ‖x - (a + b) / 2‖ ^ 2 = (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) / 2 - ‖a - b‖ ^ 2 / 4 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

lemma trig_thales {α β : ℝ} (ha : 0 ≤ Real.sin α) (hb : 0 ≤ Real.sin β)
    (hc : 0 ≤ Real.cos (α + β)) :
    Real.sin α ^ 2 + Real.sin β ^ 2 ≤ Real.sin (α + β) ^ 2 := by
  have key : Real.sin (α + β) ^ 2 - Real.sin α ^ 2 - Real.sin β ^ 2 =
      2 * Real.sin α * Real.sin β * Real.cos (α + β) := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination Real.sin α ^ 2 * Real.sin_sq_add_cos_sq β +
      Real.sin β ^ 2 * Real.sin_sq_add_cos_sq α
  have : 0 ≤ 2 * Real.sin α * Real.sin β * Real.cos (α + β) := by positivity
  linarith

/-- **Thales**: a point of an arc of the circle of length at most half the circle lies in the
closed disc with the chord as diameter. -/
lemma thales_circ {R : ℝ} (hR : 0 ≤ R) {a u b : ℝ} (hau : a ≤ u) (hub : u ≤ b)
    (hab : b - a ≤ 1 / 2) :
    ‖circ R u - (circ R a + circ R b) / 2‖ ≤ ‖circ R a - circ R b‖ / 2 := by
  have hpi := Real.pi_pos
  set α := Real.pi * (u - a) with hα
  set β := Real.pi * (b - u) with hβ
  have hαβ : Real.pi * (b - a) = α + β := by rw [hα, hβ]; ring
  have h1 : ‖circ R u - circ R a‖ ^ 2 = (2 * R) ^ 2 * Real.sin α ^ 2 := by
    rw [norm_circ_sub hR, mul_pow, sq_abs]
  have h2 : ‖circ R u - circ R b‖ ^ 2 = (2 * R) ^ 2 * Real.sin β ^ 2 := by
    rw [norm_circ_sub hR, mul_pow, sq_abs,
      show Real.pi * (u - b) = -β by rw [hβ]; ring, Real.sin_neg, neg_sq]
  have h3 : ‖circ R a - circ R b‖ ^ 2 = (2 * R) ^ 2 * Real.sin (α + β) ^ 2 := by
    rw [norm_sub_rev, norm_circ_sub hR, mul_pow, sq_abs, hαβ]
  have hsa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [hα]; nlinarith)
  have hsb : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [hβ]; nlinarith)
  have hcab : 0 ≤ Real.cos (α + β) := Real.cos_nonneg_of_mem_Icc
    ⟨by rw [← hαβ]; nlinarith, by rw [← hαβ]; nlinarith⟩
  have ht := trig_thales hsa hsb hcab
  have hsq : ‖circ R u - (circ R a + circ R b) / 2‖ ^ 2 ≤ (‖circ R a - circ R b‖ / 2) ^ 2 := by
    rw [norm_sub_mid_sq, h1, h2, div_pow, h3]
    have : 0 ≤ (2 * R) ^ 2 := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The midpoint gap of the circle**: for the circle of radius `R` and `0 < r ≤ R`,
`gapMid r = 2 r`.  (With `ρ = R`, which is not formalised here, this is `gapMid ρ = 2ρ`.) -/
theorem gapMid_circle {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : gapMid r (circ R) = 2 * r := by
  have hR : 0 ≤ R := by linarith
  have hfar : ∃ s u, 2 * r ≤ ‖circ R u - circ R s‖ := by
    refine ⟨0, 1 / 2, ?_⟩
    rw [norm_circ_sub hR]
    have : Real.pi * (1 / 2 - 0) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two, abs_one]
    linarith
  refine le_antisymm (gapMid_le (continuous_circ R) (periodic_circ R) hr hfar) ?_
  obtain ⟨s₀, t₀, h₀, -⟩ := exists_isMidPair_of_far (continuous_circ R) (periodic_circ R) hr hfar
  refine le_gapMid ⟨s₀, t₀, h₀⟩ fun s t h => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨hst, hts, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  rcases le_or_gt (t - s) (1 / 2) with hcase | hcase
  · have := thales_circ hR hu.1 hu.2 hcase
    linarith
  · have := thales_circ hR (a := t) (b := s + 1) hv.1 hv.2 (by linarith)
    rw [periodic_circ R s, add_comm (circ R t), norm_sub_rev (circ R t)] at this
    linarith

end Gap
