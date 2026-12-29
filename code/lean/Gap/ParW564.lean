import Mathlib


/-!
# ParW564: measure on the line: a maximal inequality, and three points at once

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

**Proved.**
* **`bad_small`**: `g` monotone on `[a, b]`. The places with a difference quotient `> θ` within `[a, b]` have outer measure `≤ 5 (g b - g a) / θ` (Vitali; the increments are disjoint intervals).
* **`three`**: `f` with Lipschitz constant `≤ 1/16`, `N` with `5 |N| < h`. For every `p` there is `t ∈ [l, l + h]` such that `t`, `a`, `b ∉ N`, where `2 p = (1 - i)(t, f t) + i (a, f a) + (b, f b)`. For each `t` there is one pair `(a, b)` (contraction), and `t ↦ a`, `t ↦ b` expand by `≥ 1/2`.

Only measure on the line is used; no statement about area is needed.
**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace Gap.ParW564

/-- Places at which a monotone function has a difference quotient `> θ` within `[a, b]`. -/
def Bad (g : ℝ → ℝ) (a b θ : ℝ) : Set ℝ := {u ∈ Icc a b | ∃ v ∈ Icc a b, θ * |v - u| < |g v - g u|}

/-- **The maximal inequality** for a monotone function, by Vitali's covering lemma. -/
theorem bad_small {g : ℝ → ℝ} {a b θ : ℝ} (hg : MonotoneOn g (Icc a b)) (ab : a ≤ b) (θ0 : 0 < θ) : volume (Bad g a b θ) ≤ ENNReal.ofReal (5 * ((g b - g a) / θ)) := by
  have ma : a ∈ Icc a b := ⟨le_rfl, ab⟩
  have mb : b ∈ Icc a b := ⟨ab, le_rfl⟩
  -- an interval for each bad place
  have ch : ∀ u, ∃ p : ℝ × ℝ, u ∈ Bad g a b θ → a ≤ p.1 ∧ p.2 ≤ b ∧ p.1 < p.2 ∧ u ∈ Icc p.1 p.2 ∧ θ * (p.2 - p.1) < g p.2 - g p.1 := fun u => by
    by_cases h : u ∈ Bad g a b θ
    · obtain ⟨hu, v, hv, k⟩ := h
      rcases lt_trichotomy u v with j | j | j
      · refine ⟨(u, v), fun _ => ⟨hu.1, hv.2, j, ⟨le_rfl, j.le⟩, ?_⟩⟩
        rwa [abs_of_pos (sub_pos.2 j), abs_of_nonneg (sub_nonneg.2 (hg hu hv j.le))] at k
      · rw [j] at k; simp at k
      · refine ⟨(v, u), fun _ => ⟨hv.1, hu.2, j, ⟨j.le, le_rfl⟩, ?_⟩⟩
        rwa [abs_of_neg (sub_neg.2 j), abs_of_nonpos (sub_nonpos.2 (hg hv hu j.le)), neg_sub, neg_sub] at k
    · exact ⟨0, fun j => absurd j h⟩
  choose p hp using ch
  set B := Bad g a b θ
  let x : ℝ → ℝ := fun u => ((p u).1 + (p u).2) / 2
  let r : ℝ → ℝ := fun u => ((p u).2 - (p u).1) / 2
  have ball : ∀ u, Metric.closedBall (x u) (r u) = Icc (p u).1 (p u).2 := fun u => by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> simp only [x, r] <;> ring
  obtain ⟨S, SB, dis, cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall B x r ((b - a) / 2) (fun u hu => by
    have := hp u hu; simp only [r]; linarith [this.1, this.2.1]) 5 (by norm_num)
  have cS : S.Countable := dis.countable_of_nonempty_interior fun u hu => by
    rw [ball, interior_Icc]; exact nonempty_Ioo.2 (hp u (SB hu)).2.2.1
  have D : ∀ u ∈ S, g (p u).1 ∈ Icc (g a) (g b) ∧ g (p u).2 ∈ Icc (g a) (g b) := fun u hu => by
    obtain ⟨h1, h2, h3, -⟩ := hp u (SB hu)
    have m1 : (p u).1 ∈ Icc a b := ⟨h1, h3.le.trans h2⟩
    have m2 : (p u).2 ∈ Icc a b := ⟨h1.trans h3.le, h2⟩
    exact ⟨⟨hg ma m1 h1, hg m1 mb m1.2⟩, ⟨hg ma m2 m2.1, hg m2 mb h2⟩⟩
  -- the increments are disjoint intervals
  have dis' : S.PairwiseDisjoint fun u => Ioo (g (p u).1) (g (p u).2) := fun u hu v hv uv => by
    have := dis hu hv uv
    simp only [Function.onFun, ball] at this
    obtain ⟨h1, h2, h3, -⟩ := hp u (SB hu)
    obtain ⟨k1, k2, k3, -⟩ := hp v (SB hv)
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨y1, y2⟩ ⟨y3, y4⟩
    rcases lt_or_ge (p u).2 (p v).1 with j | j
    · have := hg ⟨h1.trans h3.le, h2⟩ ⟨k1, k3.le.trans k2⟩ j.le; linarith
    · rcases lt_or_ge (p v).2 (p u).1 with j' | j'
      · have := hg ⟨k1.trans k3.le, k2⟩ ⟨h1, h3.le.trans h2⟩ j'.le; linarith
      · exact Set.disjoint_left.1 this (show max (p u).1 (p v).1 ∈ Icc (p u).1 (p u).2 from ⟨le_max_left _ _, max_le h3.le j⟩) ⟨le_max_right _ _, max_le j' k3.le⟩
  have sum : ∑' u : S, ENNReal.ofReal (g (p u).2 - g (p u).1) ≤ ENNReal.ofReal (g b - g a) := by
    have := measure_biUnion (μ := volume) cS dis' fun u _ => measurableSet_Ioo
    simp only [Real.volume_Ioo] at this
    rw [← this, ← Real.volume_Icc]
    exact measure_mono (iUnion₂_subset fun u hu y hy => ⟨(D u hu).1.1.trans hy.1.le, hy.2.le.trans (D u hu).2.2⟩)
  calc volume B ≤ volume (⋃ u ∈ S, Metric.closedBall (x u) (5 * r u)) := measure_mono fun u hu => by
        obtain ⟨v, hv, k⟩ := cov u hu
        exact mem_biUnion hv (k (by rw [ball]; exact (hp u hu).2.2.2.1))
    _ ≤ ∑' u : S, volume (Metric.closedBall (x u) (5 * r u)) := measure_biUnion_le _ cS _
    _ ≤ ∑' u : S, ENNReal.ofReal (5 / θ) * ENNReal.ofReal (g (p u).2 - g (p u).1) := ENNReal.tsum_le_tsum fun u => by
        rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := (hp u (SB u.2)).2.2.2.2
        rw [div_mul_eq_mul_div, le_div_iff₀ θ0]; simp only [r]; nlinarith
    _ = ENNReal.ofReal (5 / θ) * ∑' u : S, ENNReal.ofReal (g (p u).2 - g (p u).1) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (5 / θ) * ENNReal.ofReal (g b - g a) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Preimages under a map of the line that expands by `≥ 1/2`. -/
lemma pre_small {A : ℝ → ℝ} (hA : ∀ t t', |t - t'| ≤ 2 * |A t - A t'|) (N : Set ℝ) : volume (A ⁻¹' N) ≤ 2 * volume N := by
  have h : AntilipschitzWith 2 A := AntilipschitzWith.of_le_mul_dist fun t t' => by simpa [Real.dist_eq] using hA t t'
  have := h.hausdorffMeasure_preimage_le (d := 1) zero_le_one N
  rw [hausdorffMeasure_real] at this
  simpa using this

/-- Images under a Lipschitz map. -/
lemma image_small {A : ℝ → ℝ} {L : ℝ≥0} {S : Set ℝ} (hA : LipschitzOnWith L A S) : volume (A '' S) ≤ L * volume S := by
  have := hA.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real] at this
  simpa using this

/-- **Three points at once.** `f` has a small Lipschitz constant and `N` is a small set. For `p = (p₁, p₂)` there is `t ∈ [l, l + h]` such that `t`, `a`, `b` avoid `N`, where `2 p = (1 - i) (t, f t) + i (a, f a) + (b, f b)`. -/
theorem three {f : ℝ → ℝ} {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 16) (hf : ∀ t t', |f t - f t'| ≤ θ * |t - t'|) {N : Set ℝ} {l h : ℝ} (hN : 5 * volume N < ENNReal.ofReal h) (p₁ p₂ : ℝ) :
    ∃ t ∈ Icc l (l + h), ∃ a b : ℝ, t ∉ N ∧ a ∉ N ∧ b ∉ N ∧ a = 2 * p₂ + t - f t - f b ∧ b = 2 * p₁ - t - f t + f a := by
  -- the solution for each `t`
  have ex : ∀ t, ∃ a, a = 2 * p₂ + t - f t - f (2 * p₁ - t - f t + f a) := fun t => by
    have c : ContractingWith (1 / 2) fun a => 2 * p₂ + t - f t - f (2 * p₁ - t - f t + f a) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a a' => ?_⟩
      rw [Real.dist_eq, Real.dist_eq]
      have e1 := hf (2 * p₁ - t - f t + f a) (2 * p₁ - t - f t + f a')
      have e2 := hf a a'
      rw [show 2 * p₁ - t - f t + f a - (2 * p₁ - t - f t + f a') = f a - f a' by ring] at e1
      rw [show 2 * p₂ + t - f t - f (2 * p₁ - t - f t + f a) - (2 * p₂ + t - f t - f (2 * p₁ - t - f t + f a')) = -(f (2 * p₁ - t - f t + f a) - f (2 * p₁ - t - f t + f a')) by ring, abs_neg]
      push_cast
      have := abs_nonneg (a - a')
      have := abs_nonneg (f a - f a')
      nlinarith
    exact ⟨_, c.fixedPoint_isFixedPt.symm⟩
  choose A hA using ex
  let B : ℝ → ℝ := fun t => 2 * p₁ - t - f t + f (A t)
  have hA' : ∀ t, A t = 2 * p₂ + t - f t - f (B t) := hA
  have key : ∀ t t', |t - t'| ≤ 2 * |A t - A t'| ∧ |t - t'| ≤ 2 * |B t - B t'| := fun t t' => by
    have e1 : A t - A t' = (t - t') - (f t - f t') - (f (B t) - f (B t')) := by rw [hA' t, hA' t']; ring
    have e2 : B t - B t' = -(t - t') - (f t - f t') + (f (A t) - f (A t')) := by simp only [B]; ring
    have f1 := abs_le.1 (hf t t')
    have f2 := abs_le.1 (hf (B t) (B t'))
    have f3 := abs_le.1 (hf (A t) (A t'))
    have n1 := abs_nonneg (t - t')
    have n2 := abs_nonneg (A t - A t')
    have n3 := abs_nonneg (B t - B t')
    have g1 : θ * |t - t'| ≤ 1 / 16 * |t - t'| := mul_le_mul_of_nonneg_right θ1 n1
    have g2 : θ * |A t - A t'| ≤ 1 / 16 * |A t - A t'| := mul_le_mul_of_nonneg_right θ1 n2
    have g3 : θ * |B t - B t'| ≤ 1 / 16 * |B t - B t'| := mul_le_mul_of_nonneg_right θ1 n3
    rcases abs_cases (t - t') with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases abs_cases (A t - A t') with ⟨y, _⟩ | ⟨y, _⟩ <;> rcases abs_cases (B t - B t') with ⟨z, _⟩ | ⟨z, _⟩ <;> constructor <;> linarith
  -- one good place
  have small : volume (N ∪ A ⁻¹' N ∪ B ⁻¹' N) < volume (Icc l (l + h)) := by
    rw [Real.volume_Icc, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ hN
    calc volume (N ∪ A ⁻¹' N ∪ B ⁻¹' N) ≤ volume N + 2 * volume N + 2 * volume N :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl (pre_small (fun t t' => (key t t').1) N))) (pre_small (fun t t' => (key t t').2) N))
      _ = 5 * volume N := by ring
  obtain ⟨t, ht, k⟩ : ∃ t ∈ Icc l (l + h), t ∉ N ∪ A ⁻¹' N ∪ B ⁻¹' N := by
    by_contra j; push Not at j
    exact absurd (measure_mono (μ := volume) j) (not_le.2 small)
  simp only [mem_union, mem_preimage, not_or] at k
  exact ⟨t, ht, A t, B t, k.1.1, k.1.2, k.2, hA' t, rfl⟩

#print axioms bad_small
#print axioms three
end Gap.ParW564
