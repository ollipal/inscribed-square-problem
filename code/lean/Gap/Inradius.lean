import Mathlib
import Gap.Basic

/-!
# The inradius

Paper: "The midpoint gap and the size of inscribed squares", Section 2.

For a closed curve `φ` (continuous, period 1) a point `c` off the curve is *inside* if its component in the complement of the curve is bounded. The *inradius* is the supremum of the distances from the inside points to the curve, and `0` if there are none.
For a Jordan curve this is the inradius `ρ` of the paper.

* `exists_two_mul_inradius_le`: the curve has two points at distance `≥ 2ρ` (compare Lemma 2.2).
* `inradius_lowerSemicontinuous`: the inradius is lower semicontinuous under uniform convergence, given `InsideStable φ`: an inside point of `φ` stays inside for every curve that is uniformly closer to `φ` than the point is to the curve.
  This is true for Jordan curves (compare Lemma 2.6(1)), but it is a hypothesis here.
-/

open Set Metric

namespace Gap

/-- `c` is an inside point of the closed curve `φ`: it is off the curve and its connected
component in the complement of the curve is bounded. -/
def IsInside (φ : ℝ → ℂ) (c : ℂ) : Prop :=
  c ∉ range φ ∧ Bornology.IsBounded (connectedComponentIn (range φ)ᶜ c)

/-- The inradius: the supremum of the distances from the inside points to the curve. -/
noncomputable def inradius (φ : ℝ → ℂ) : ℝ :=
  sSup {d | ∃ c, IsInside φ c ∧ d = infDist c (range φ)}

/-- Every ray from an inside point meets the curve. -/
lemma exists_mem_ray {φ : ℝ → ℂ} {c : ℂ} (h : IsInside φ c) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ c + t * v ∈ range φ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, hb⟩ := h
  set R : Set ℂ := (fun t : ℝ => c + t * v) '' Ici 0 with hR
  have hpre : IsPreconnected R :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ => c + t * v).continuousOn
  have hcR : c ∈ R := ⟨0, self_mem_Ici, by simp⟩
  have hsub : R ⊆ (range φ)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcon t ht
  have hRb : Bornology.IsBounded R := hb.subset (hpre.subset_connectedComponentIn hcR hsub)
  obtain ⟨M, hM⟩ := hRb.exists_norm_le
  have hM0 : ‖c‖ ≤ M := hM c hcR
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hmem : c + ((M + ‖c‖ + 1 : ℝ) : ℂ) * v ∈ R := ⟨M + ‖c‖ + 1, by simp only [mem_Ici]; linarith, rfl⟩
  have h1 := hM _ hmem
  have h2 : ‖((M + ‖c‖ + 1 : ℝ) : ℂ) * v‖ = M + ‖c‖ + 1 := by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h3 : ‖((M + ‖c‖ + 1 : ℝ) : ℂ) * v‖ - ‖c‖ ≤ ‖c + ((M + ‖c‖ + 1 : ℝ) : ℂ) * v‖ := by
    have := norm_sub_norm_le (((M + ‖c‖ + 1 : ℝ) : ℂ) * v) (-c)
    simpa [norm_neg, add_comm] using this
  linarith

/-- An inside point at distance `d` from the curve gives two points of the curve at distance at
least `2 d` from each other (on the horizontal line through the point, one on each side). -/
lemma exists_far_of_isInside {φ : ℝ → ℂ} {c : ℂ} (h : IsInside φ c) :
    ∃ s u, 2 * infDist c (range φ) ≤ ‖φ u - φ s‖ := by
  obtain ⟨t₁, ht₁, u, hu⟩ := exists_mem_ray h 1 (by simp)
  obtain ⟨t₂, ht₂, s, hs⟩ := exists_mem_ray h (-1) (by simp)
  have hd₁ : infDist c (range φ) ≤ t₁ := by
    have := infDist_le_dist_of_mem (x := c) (mem_range_self (f := φ) u)
    rw [hu, dist_eq_norm] at this
    simpa [Complex.norm_real, abs_of_nonneg ht₁] using this
  have hd₂ : infDist c (range φ) ≤ t₂ := by
    have := infDist_le_dist_of_mem (x := c) (mem_range_self (f := φ) s)
    rw [hs, dist_eq_norm] at this
    simpa [Complex.norm_real, abs_of_nonneg ht₂] using this
  refine ⟨s, u, ?_⟩
  have : φ u - φ s = ((t₁ + t₂ : ℝ) : ℂ) := by
    rw [hu, hs]; push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- A continuous curve of period 1 has a pair of points at the largest distance. -/
lemma exists_max_dist {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    ∃ s₀ u₀, ∀ s u, ‖φ u - φ s‖ ≤ ‖φ u₀ - φ s₀‖ := by
  have hfr : ∀ x, φ (Int.fract x) = φ x := fun x => by
    rw [← Int.self_sub_floor, periodic_sub_int hp]
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun x : ℝ × ℝ => ‖φ x.2 - φ x.1‖) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    fun_prop
  obtain ⟨⟨s₀, u₀⟩, -, hmax⟩ := hK.exists_isMaxOn ⟨(0, 0), by simp⟩ hcont
  refine ⟨s₀, u₀, fun s u => ?_⟩
  have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hu : Int.fract u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have := hmax (show (Int.fract s, Int.fract u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨hs, hu⟩)
  simpa [hfr] using this

lemma inradius_nonneg (φ : ℝ → ℂ) : 0 ≤ inradius φ :=
  Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact infDist_nonneg)

/-- **`diam J ≥ 2ρ`:** there are two points of the curve at
distance at least twice the inradius. -/
theorem exists_two_mul_inradius_le {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    ∃ s u, 2 * inradius φ ≤ ‖φ u - φ s‖ := by
  obtain ⟨s₀, u₀, hmax⟩ := exists_max_dist hc hp
  refine ⟨s₀, u₀, ?_⟩
  have : inradius φ ≤ ‖φ u₀ - φ s₀‖ / 2 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨c, hin, rfl⟩
    obtain ⟨s, u, h⟩ := exists_far_of_isInside hin
    have := hmax s u
    linarith
  linarith

/-- The distances from the inside points to the curve are bounded. -/
lemma bddAbove_inside {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    BddAbove {d | ∃ c, IsInside φ c ∧ d = infDist c (range φ)} := by
  obtain ⟨s₀, u₀, hmax⟩ := exists_max_dist hc hp
  refine ⟨‖φ u₀ - φ s₀‖ / 2, ?_⟩
  rintro _ ⟨c, hin, rfl⟩
  obtain ⟨s, u, h⟩ := exists_far_of_isInside hin
  have := hmax s u
  linarith

/-- The distance from an inside point to the curve is at most the inradius. -/
lemma infDist_le_inradius {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {c : ℂ}
    (h : IsInside φ c) : infDist c (range φ) ≤ inradius φ :=
  le_csSup (bddAbove_inside hc hp) ⟨c, h, rfl⟩

/-- **The one topological statement used.**  An inside point `c` of `φ` is an inside point of
every continuous closed curve `γ` that is uniformly closer to `φ` than `c` is to the curve of
`φ`.  True for Jordan curves (winding number and the Jordan curve theorem); false for general
closed curves. -/
def InsideStable (φ : ℝ → ℂ) : Prop :=
  ∀ c, IsInside φ c → ∀ γ : ℝ → ℂ, Continuous γ → Function.Periodic γ 1 →
    ∀ η, η < infDist c (range φ) → (∀ t, ‖γ t - φ t‖ ≤ η) → IsInside γ c

/-- **Lower semicontinuity of the inradius**, given `InsideStable φ`: the inradius of
a continuous closed curve uniformly close to `φ` is at least `ρ(φ) - δ`. -/
theorem inradius_lowerSemicontinuous {φ : ℝ → ℂ} (hst : InsideStable φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ γ : ℝ → ℂ, Continuous γ → Function.Periodic γ 1 → (∀ t, ‖γ t - φ t‖ ≤ η) →
      inradius φ - δ ≤ inradius γ := by
  refine ⟨δ / 2, by positivity, fun γ hγc hγp hγ => ?_⟩
  by_cases hsmall : inradius φ < δ
  · have := inradius_nonneg γ
    linarith
  rw [not_lt] at hsmall
  have hne : {d | ∃ c, IsInside φ c ∧ d = infDist c (range φ)}.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have : inradius φ = 0 := by unfold inradius; rw [hem, Real.sSup_empty]
    linarith
  obtain ⟨_, ⟨c, hin, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
    (show inradius φ - δ / 2 < inradius φ by unfold inradius at *; linarith)
  have hin' : IsInside γ c := hst c hin γ hγc hγp (δ / 2) (by linarith) hγ
  have hdist : infDist c (range φ) - δ / 2 ≤ infDist c (range γ) := by
    rw [le_infDist (range_nonempty γ)]
    rintro _ ⟨t, rfl⟩
    have h1 : infDist c (range φ) ≤ dist c (φ t) := infDist_le_dist_of_mem (mem_range_self t)
    have h2 : dist c (φ t) ≤ dist c (γ t) + dist (γ t) (φ t) := dist_triangle _ _ _
    have h3 : dist (γ t) (φ t) ≤ δ / 2 := by rw [dist_eq_norm]; exact hγ t
    linarith
  have := infDist_le_inradius hγc hγp hin'
  linarith

end Gap
