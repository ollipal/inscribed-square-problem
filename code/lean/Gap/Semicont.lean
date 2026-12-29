import Mathlib
import Gap.Basic
import Gap.Defs

/-!
# Two auxiliary statements on closed curves

`exists_isGapPair_of_far`: a closed curve with two points at distance `≥ r > 0` has a pair at distance exactly `r` for which both arcs leave the open disc of radius `r` about the first point. `ne_of_isJordanParam`: different parameters of a Jordan curve give different points.
-/

open Set Metric

namespace Gap

/-- **Pairs at distance `r`** (upper
bound).  If a continuous closed curve has two points at distance at least `r > 0`, it has a gap
pair for `r` at distance exactly `r`. -/
theorem exists_isGapPair_of_far {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {r : ℝ} (hr : 0 < r) (hfar : ∃ s u, r ≤ ‖φ u - φ s‖) :
    ∃ s t, IsGapPair r φ s t ∧ ‖φ s - φ t‖ = r := by
  obtain ⟨s, u, hu⟩ := hfar
  -- move `u` into `[s, s + 1)`
  set u' := u - ⌊u - s⌋ with hu'
  have h0 : (⌊u - s⌋ : ℝ) ≤ u - s := Int.floor_le _
  have h1 : u - s < ⌊u - s⌋ + 1 := Int.lt_floor_add_one _
  have hφu : φ u' = φ u := periodic_sub_int hp u _
  have hsu : s ≤ u' := by linarith
  have hus : u' < s + 1 := by linarith
  -- intermediate value theorem for the distance from `φ s`
  have hcont : ContinuousOn (fun x => ‖φ x - φ s‖) (Icc s u') := by fun_prop
  have hmem : r ∈ Icc (‖φ s - φ s‖) (‖φ u' - φ s‖) := by
    rw [sub_self, norm_zero, hφu]
    exact ⟨hr.le, hu⟩
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Icc hsu hcont hmem
  have ht' : ‖φ t - φ s‖ = r := ht
  have hst : s < t := by
    rcases ht1.eq_or_lt with h | h
    · rw [← h, sub_self, norm_zero] at ht'
      linarith
    · exact h
  refine ⟨s, t, ⟨hst, by linarith, ⟨t, ⟨hst.le, le_rfl⟩, ht'.ge⟩,
    ⟨t, ⟨le_rfl, by linarith⟩, ht'.ge⟩⟩, ?_⟩
  rw [norm_sub_rev]
  exact ht'

/-- A Jordan curve does not have `φ s = φ t` for `s < t < s + 1`. -/
lemma ne_of_isJordanParam {φ : ℝ → ℂ} (hφ : IsJordanParam φ) {s t : ℝ} (hst : s < t)
    (hts : t < s + 1) : φ s ≠ φ t := by
  obtain ⟨-, hp, hinj⟩ := hφ
  intro h
  have hfr : ∀ x, φ (Int.fract x) = φ x := fun x => by
    rw [← Int.self_sub_floor, periodic_sub_int hp]
  rw [← hfr s, ← hfr t] at h
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h)
  have h3 : (z : ℝ) < 0 := by linarith
  have h4 : (-1 : ℝ) < z := by linarith
  have h5 : z < 0 := by exact_mod_cast h3
  have h6 : -1 < z := by exact_mod_cast h4
  omega

end Gap
