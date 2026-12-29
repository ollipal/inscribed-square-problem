import Mathlib
import Gap.ParW471
import Gap.ParW473
import Gap.ParW474
import Gap.ParW476
import Gap.ParW477

/-!
# ParW478: vertical translates of a graph

Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem B.

`EssT g J C` (`ParW473`): an essential square on four translates `g + c`, `c ∈ C`, with abscissae in `J`. `LocHol g J`: every point of `J` has a neighbourhood on which `g` is Hölder; the exponent (`> 0`) and the constant may depend on the point.

* **`theoremT`**: `J` an open interval, `g` locally Hölder on `J`, `C` open and not empty: there is no essential square if and only if `g` is affine on `J`.
* **`theoremT_square`**: if `g` is not affine, four translates carry a square of positive size.
* `local_affine`: the local form on `[A, B]`. `affine_of_lip`: the case of Lipschitz functions, from Rademacher's theorem in dimension one and `ParW473.two_slopes`.

That the sides can be arbitrarily short is proved in the paper only.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology MeasureTheory

namespace Gap.ParW478
open Gap.ParW470 Gap.ParW471 Gap.ParW473 Gap.ParW474 Gap.ParW475 Gap.ParW476 Gap.ParW477

variable {g : ℝ → ℝ} {C : Set ℝ} {a A B H : ℝ}

/-! ## A Lipschitz function without essential square is affine -/

theorem affine_of_lip {u₀ v₀ N c c₀ : ℝ} (huv : u₀ < v₀) (N0 : 0 < N) (hN : ∀ u ∈ Icc u₀ v₀, ∀ v ∈ Icc u₀ v₀, |g v - g u| ≤ N * |v - u|)
    (small : (1 + N) * (v₀ - u₀) < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (nE : ¬ EssT g (Icc u₀ v₀) C) : ∃ m k, ∀ x ∈ Icc u₀ v₀, g x = m * x + k := by
  have L : LipschitzOnWith N.toNNReal g (Icc u₀ v₀) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.coe_toNNReal _ N0.le, Real.dist_eq, Real.dist_eq]; exact hN y hy x hx
  have uI : uIcc u₀ v₀ = Icc u₀ v₀ := uIcc_of_le huv.le
  have AC : AbsolutelyContinuousOnInterval g u₀ v₀ := LipschitzOnWith.absolutelyContinuousOnInterval (uI ▸ L)
  have D := AC.ae_differentiableAt
  rw [uI] at D
  obtain ⟨u, hu, du⟩ : ∃ u ∈ Ioo u₀ v₀, DifferentiableAt ℝ g u := by
    by_contra h; push Not at h
    have : volume (Ioo u₀ v₀) = 0 := measure_mono_null (fun x hx => fun k => h x hx (k (Ioo_subset_Icc_self hx))) (ae_iff.1 D)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this; linarith
  set m := deriv g u
  have slopes : ∀ v ∈ Ioo u₀ v₀, DifferentiableAt ℝ g v → HasDerivAt g m v := fun v hv dv => by
    by_cases e : u = v
    · rw [← e]; exact du.hasDerivAt
    by_contra hne
    have pq : m ≠ deriv g v := fun h => hne (h ▸ dv.hasDerivAt)
    refine nE (two_slopes L.continuousOn (Icc_mem_nhds hu.1 hu.2) (Icc_mem_nhds hv.1 hv.2) e du.hasDerivAt dv.hasDerivAt pq ?_ hC)
    have k1 : |v - u| ≤ v₀ - u₀ := abs_le.2 ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
    have k2 := hN u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)
    have := mul_le_mul_of_nonneg_left k1 N0.le
    linarith
  have AC' : AbsolutelyContinuousOnInterval (fun x => g x - m * x) u₀ v₀ := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := (N + |m|).toNNReal) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [uI] at hx hy
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, show g x - m * x - (g y - m * y) = (g x - g y) - m * (x - y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul]; gcongr; exact hN y hy x hx
  have z : ∀ᵐ x, x ∈ uIcc u₀ v₀ → HasDerivAt (fun x => g x - m * x) 0 x := by
    have n1 : ∀ᵐ x : ℝ, x ≠ u₀ := Measure.ae_ne volume u₀
    have n2 : ∀ᵐ x : ℝ, x ≠ v₀ := Measure.ae_ne volume v₀
    filter_upwards [D, n1, n2] with x hx h1 h2 hx'
    rw [uI] at hx'
    have := (slopes x ⟨lt_of_le_of_ne hx'.1 (Ne.symm h1), lt_of_le_of_ne hx'.2 h2⟩ (hx hx')).sub ((hasDerivAt_id x).const_mul m)
    exact this.congr_deriv (by ring)
  obtain ⟨k, hk⟩ := AC'.const_of_ae_hasDerivAt_zero z
  rw [uI] at hk
  exact ⟨m, k, fun x hx => by linarith [hk x hx]⟩

/-! ## The local theorem -/

/-- **Local form**: `g` Hölder on `[A, B]` without essential square is affine near every inner point. -/
theorem local_affine (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (nE : ¬ EssT g (Icc A B) C)
    {x₀ : ℝ} (h1 : A < x₀) (h2 : x₀ < B) : ∃ m k, ∀ᶠ x in 𝓝 x₀, g x = m * x + k := by
  set d := min (x₀ - A) (B - x₀) / 4
  have d0 : 0 < d := by have : 0 < min (x₀ - A) (B - x₀) := lt_min (by linarith) (by linarith)
                        positivity
  have dA : 4 * d ≤ x₀ - A := by simp only [d]; linarith [min_le_left (x₀ - A) (B - x₀)]
  have dB : 4 * d ≤ B - x₀ := by simp only [d]; linarith [min_le_right (x₀ - A) (B - x₀)]
  obtain ⟨K, K0, hK⟩ := zyg ha ha' hg hc hC nE d0
  have sub : ∀ {r}, r ≤ 4 * d → Icc (x₀ - r) (x₀ + r) ⊆ Icc A B := fun {r} hr => Icc_subset_Icc (by linarith) (by linarith)
  have nE' : ∀ {r}, r ≤ 4 * d → ¬ EssT g (Icc (x₀ - r) (x₀ + r)) C := fun {r} hr h => nE (h.mono (sub hr) subset_rfl)
  have s3 := sub (show 3 * d ≤ 4 * d by linarith)
  obtain ⟨N, N0, hN⟩ := lip (A := x₀ - 3 * d) (B := x₀ + 3 * d) ha ha' (fun x hx y hy => hg x (s3 hx) y (s3 hy)) hc hC (nE' (by linarith)) K0
    (fun x t t0 l r => hK x t t0 (by linarith) (by linarith) (by linarith) (by linarith)) (A' := x₀ - 2 * d) (B' := x₀ + 2 * d) (by linarith) (by linarith) (by linarith)
  set r := min d (c₀ / (4 * (1 + N)))
  have r0 : 0 < r := lt_min d0 (by positivity)
  have rd : r ≤ d := min_le_left _ _
  have s2 : Icc (x₀ - r) (x₀ + r) ⊆ Icc (x₀ - 2 * d) (x₀ + 2 * d) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨m, k, hm⟩ := affine_of_lip (u₀ := x₀ - r) (v₀ := x₀ + r) (by linarith) N0 (fun u hu v hv => hN u (s2 hu) v (s2 hv)) (by
    have : r * (4 * (1 + N)) ≤ c₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith) hC (nE' (by linarith))
  exact ⟨m, k, by filter_upwards [Icc_mem_nhds (show x₀ - r < x₀ by linarith) (show x₀ < x₀ + r by linarith)] with x hx using hm x hx⟩

/-! ## Theorem B -/

/-- `g` is locally Hölder on `J`; exponent and constant may depend on the place. -/
def LocHol (g : ℝ → ℝ) (J : Set ℝ) : Prop := ∀ x ∈ J, ∃ a : ℝ, 0 < a ∧ ∃ H δ : ℝ, 0 < δ ∧ ∀ y ∈ Icc (x - δ) (x + δ), ∀ z ∈ Icc (x - δ) (x + δ), |g y - g z| ≤ H * |y - z| ^ a

/-- Locally affine on an interval ⟹ affine. -/
lemma affine_of_local {J : Set ℝ} (oJ : IsOpen J) (ocJ : J.OrdConnected) (h : ∀ x ∈ J, ∃ m k, ∀ᶠ y in 𝓝 x, g y = m * y + k) : ∃ m k, ∀ x ∈ J, g x = m * x + k := by
  rcases J.eq_empty_or_nonempty with e | ⟨x₀, h0⟩
  · exact ⟨0, 0, fun x hx => absurd (e ▸ hx) (notMem_empty x)⟩
  have dv : ∀ {x m k : ℝ}, (∀ᶠ y in 𝓝 x, g y = m * y + k) → deriv g x = m := fun {x m k} h => by
    have : HasDerivAt (fun y => m * y + k) m x := by simpa using ((hasDerivAt_id x).const_mul m).add_const k
    exact (this.congr_of_eventuallyEq h).deriv
  have l1 : J ⊆ LC (deriv g) := fun x hx => by
    obtain ⟨m, k, hm⟩ := h x hx
    show ∀ᶠ y in 𝓝 x, deriv g y = deriv g x
    filter_upwards [eventually_eventually_nhds.2 hm] with y hy
    rw [dv hy, dv hm]
  set m := deriv g x₀
  have c1 : ∀ x ∈ J, deriv g x = m := fun x hx => LC_const oJ ocJ.isPreconnected l1 hx h0
  have l2 : J ⊆ LC (fun x => g x - m * x) := fun x hx => by
    obtain ⟨m', k, hm⟩ := h x hx
    have : m' = m := by rw [← c1 x hx, dv hm]
    show ∀ᶠ y in 𝓝 x, g y - m * y = g x - m * x
    filter_upwards [hm] with y hy
    rw [hy, hm.self_of_nhds, this]; ring
  exact ⟨m, g x₀ - m * x₀, fun x hx => by have : g x - m * x = g x₀ - m * x₀ := LC_const oJ ocJ.isPreconnected l2 hx h0; linarith⟩

/-- **Theorem B.** `g` locally Hölder on the open interval `J`, `C` open and not empty: the translates `g + c`, `c ∈ C`, have no essential square with abscissae in `J` if and only if `g` is affine on `J`. -/
theorem theoremT {J : Set ℝ} (oJ : IsOpen J) (ocJ : J.OrdConnected) (hg : LocHol g J) (oC : IsOpen C) (nC : C.Nonempty) :
    ¬ EssT g J C ↔ ∃ m k, ∀ x ∈ J, g x = m * x + k := by
  refine ⟨fun nE => affine_of_local oJ ocJ fun x hx => ?_, fun ⟨m, k, h⟩ => not_essT_affine h⟩
  obtain ⟨c, hc⟩ := nC
  obtain ⟨c₀, c0, hC⟩ := Metric.isOpen_iff.1 oC c hc
  obtain ⟨a, ha, H, δ, δ0, hH⟩ := hg x hx
  obtain ⟨δ', δ0', hJ⟩ := Metric.isOpen_iff.1 oJ x hx
  set r := min (min δ (δ' / 2)) (1 / 2)
  have r0 : 0 < r := lt_min (lt_min δ0 (by positivity)) (by norm_num)
  have r1 : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ δ' / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ 1 / 2 := min_le_right _ _
  have sJ : Icc (x - r) (x + r) ⊆ J := fun y hy => hJ (by
    rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have s1 : Icc (x - r) (x + r) ⊆ Icc (x - δ) (x + δ) := Icc_subset_Icc (by linarith) (by linarith)
  have hol : Hol g (max H 0) (min a (1 / 2)) (x - r) (x + r) := fun y hy z hz => by
    refine (hH y (s1 hy) z (s1 hz)).trans ?_
    rcases eq_or_ne y z with e | e
    · rw [e, sub_self, abs_zero, Real.zero_rpow ha.ne', mul_zero]; exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg le_rfl _)
    · have p : 0 < |y - z| := abs_pos.2 (sub_ne_zero.2 e)
      have q : |y - z| ≤ 1 := abs_le.2 ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge p q (min_le_left _ _)) (Real.rpow_nonneg p.le _) (le_max_right _ _)
  exact local_affine (lt_min ha (by norm_num)) (min_le_right _ _) hol c0 (fun t ht => hC (by rw [Metric.mem_ball, Real.dist_eq]; exact ht)) (fun h => nE (h.mono sJ subset_rfl))
    (by linarith) (by linarith)

/-- **The squares**: if `g` is locally Hölder on `J` and not affine, there are four translates `g + w_j`, `w_j ∈ C`, and a square of positive size with one corner on each, abscissae in `J`. -/
theorem theoremT_square {J : Set ℝ} (oJ : IsOpen J) (ocJ : J.OrdConnected) (hg : LocHol g J) (oC : IsOpen C) (nC : C.Nonempty) (na : ¬ ∃ m k, ∀ x ∈ J, g x = m * x + k) :
    ∃ (w x y : Fin 4 → ℝ) (ρ σ : ℝ), (∀ j, x j ∈ J ∧ w j ∈ C ∧ y j = g (x j) + w j) ∧ (ρ, σ) ≠ (0, 0) ∧
      x 1 = x 0 + σ ∧ y 1 = y 0 + ρ ∧ x 2 = x 1 + ρ ∧ y 2 = y 1 - σ ∧ x 3 = x 0 + ρ ∧ y 3 = y 0 - σ :=
  (not_not.1 fun h => na ((theoremT oJ ocJ hg oC nC).1 h)).square

end Gap.ParW478
