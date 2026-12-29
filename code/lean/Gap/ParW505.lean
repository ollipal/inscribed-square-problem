import Mathlib
import Gap.ParW474
import Gap.ParW476
import Gap.ParW478
import Gap.ParW500
import Gap.ParW503
import Gap.ParW504

/-!
# ParW505: dilates in a sector

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem A; compare Section 5 there.

* `jensen`, `aff_of_jensen`: without essential square `ψ = arctan g'` satisfies `ψ(u - φ) + ψ(u + φ) = 2ψ(u)` for small `φ`, so `ψ` is affine.
* **`local_dil`**: the statement near a point. `glue_dil`, `entire`: for a function on the whole line `ψ` is constant.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW505
open Gap.ParW470 Gap.ParW471 Gap.ParW473 Gap.ParW474 Gap.ParW476 Gap.ParW478 Gap.ParW500 Gap.ParW503 Gap.ParW504

variable {g m : ℝ → ℝ} {I C : Set ℝ} {a A B H : ℝ}

/-! ## The direction of the leaves satisfies Jensen's equation -/

lemma jensen {q₀ q₁ q₃ : ℝ} (h : (q₀ - q₁) * (1 + q₀ * q₃) + (q₀ - q₃) * (1 + q₀ * q₁) = 0) (hs : |2 * Real.arctan q₀ - Real.arctan q₁ - Real.arctan q₃| < Real.pi) :
    2 * Real.arctan q₀ - Real.arctan q₁ - Real.arctan q₃ = 0 := by
  have k : ∀ q, Real.sin (Real.arctan q) = q * Real.cos (Real.arctan q) := fun q => by
    have c := Real.cos_arctan_pos q
    have := Real.tan_arctan q
    rw [Real.tan_eq_sin_div_cos, div_eq_iff c.ne'] at this; exact this
  have : Real.sin (2 * Real.arctan q₀ - Real.arctan q₁ - Real.arctan q₃) = 0 := by
    rw [show 2 * Real.arctan q₀ - Real.arctan q₁ - Real.arctan q₃ = (Real.arctan q₀ - Real.arctan q₁) + (Real.arctan q₀ - Real.arctan q₃) by ring,
      Real.sin_add, Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.cos_sub, k, k, k]
    linear_combination Real.cos (Real.arctan q₀) ^ 2 * Real.cos (Real.arctan q₁) * Real.cos (Real.arctan q₃) * h
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hs).1 (abs_lt.1 hs).2).1 this

/-- Jensen's equation in all windows of an interval ⟹ affine. -/
lemma aff_of_jensen {ψ : ℝ → ℝ} {A B : ℝ} (hAB : A < B) (cψ : ContinuousOn ψ (Icc A B)) (h : ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → d2 ψ x t = 0) : ∃ k b, ∀ x ∈ Icc A B, ψ x = k * x + b := by
  let k := (ψ B - ψ A) / (B - A)
  have n : B - A ≠ 0 := by linarith
  let p : ℝ → ℝ := fun x => ψ x - ψ A - k * (x - A)
  have := bd_of_d2 (q := p) (Λ := 0) hAB.le ((cψ.sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop))) (by simp [p]) (by simp only [p, k]; field_simp; ring) le_rfl fun x t t0 l r => by
    have : d2 p x t = d2 ψ x t := by simp only [d2, p]; ring
    rw [this, h x t t0 l r, abs_zero]
  refine ⟨k, ψ A - k * A, fun x hx => ?_⟩
  have := abs_nonpos_iff.1 (this x hx)
  simp only [p] at this; linarith

/-! ## The local theorem -/

/-- **Local form of Theorem A**: `g` Hölder on `[A, B]`, its dilates without essential square: near each inner point `arctan g'` is an affine function of the angle. -/
theorem local_dil (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) (oC : IsOpen C) (nC : C.Nonempty) {r : ℝ} (r0 : 0 < r) (nE : ¬ EssP g (Icc A B) C r)
    {x₀ : ℝ} (h1 : A < x₀) (h2 : x₀ < B) : ∃ ε > 0, ∃ k b, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), HasDerivAt g (Real.tan (k * x + b)) x ∧ |k * x + b| < Real.pi / 2 := by
  obtain ⟨c, hc⟩ := nC
  obtain ⟨c₀, c0, hC⟩ := Metric.isOpen_iff.1 oC c hc
  obtain ⟨δ, δ0, sub, q, cq, dq⟩ := c1 ha ha' hg c0 (fun t ht => hC (by rw [Metric.mem_ball, Real.dist_eq]; exact ht)) r0 nE h1 h2
  set J := Ioo (x₀ - δ) (x₀ + δ)
  have xJ : x₀ ∈ J := ⟨by linarith, by linarith⟩
  have oJ : IsOpen J := isOpen_Ioo
  have cg : ContinuousOn g J := fun x hx => (dq x hx).continuousAt.continuousWithinAt
  have cg0 := (dq x₀ xJ).continuousAt
  have cq0 := cq.continuousAt (oJ.mem_nhds xJ)
  set r' := min r (1 / 2)
  have r0' : 0 < r' := by positivity
  have nE' : ¬ EssP g J (Metric.ball c c₀) r' := fun h => nE (h.mono (Ioo_subset_Icc_self.trans sub) hC (min_le_left _ _))
  -- the squares near the base point
  let Z : ℝ × ℝ → (Fin 4 → ℝ) := fun p => dg (c + g p.1) p.1 p.2
  have Z0 : Z (x₀, 0) = ![c + g x₀, x₀, x₀, x₀] := by simp [Z, dg]
  have cZ : ContinuousAt Z (x₀, 0) := by
    have f : ContinuousAt (fun p : ℝ × ℝ => p.1) (x₀, 0) := continuousAt_fst
    have gf : ContinuousAt (fun p : ℝ × ℝ => g p.1) (x₀, 0) := ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (g := g) cg0 f
    have s : ContinuousAt (fun p : ℝ × ℝ => Real.sin p.2 / (Real.cos p.2 - Real.sin p.2)) (x₀, 0) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact continuousAt_const.add gf
    · exact f
    · exact f.sub s
    · exact f
  have W0 : W (Z (x₀, 0)) = 0 := by rw [Z0]; apply Complex.ext <;> simp [W]
  have X0 : ∀ j, X (Z (x₀, 0)) j = x₀ := fun j => by unfold X; rw [W0, mul_zero, add_zero, Complex.log_one, Z0]; simp
  have Y0 : ∀ j, Y (Z (x₀, 0)) j = c + g x₀ := fun j => by unfold Y; rw [W0, mul_zero, add_zero, Complex.log_one, Z0]; simp
  have nh : {z : Fin 4 → ℝ | ‖W z‖ < 1 / 2} ∈ 𝓝 (Z (x₀, 0)) := (isOpen_lt W_cont.norm continuous_const).mem_nhds (by show ‖W (Z (x₀, 0))‖ < 1 / 2; rw [W0, norm_zero]; norm_num)
  have cX : ∀ j, ContinuousAt (fun p => X (Z p) j) (x₀, 0) := fun j => ContinuousAt.comp (g := fun z => X z j) ((XY_cont j).1.continuousAt nh) cZ
  have cY : ∀ j, ContinuousAt (fun p => Y (Z p) j) (x₀, 0) := fun j => ContinuousAt.comp (g := fun z => Y z j) ((XY_cont j).2.continuousAt nh) cZ
  have cL : ∀ j, ContinuousAt (fun p => LabP g (Z p) j) (x₀, 0) := fun j =>
    (cY j).sub (ContinuousAt.comp (g := g) (f := fun p => X (Z p) j) (by rw [X0]; exact cg0) (cX j))
  have L0 : ∀ j, LabP g (Z (x₀, 0)) j = c := fun j => by unfold LabP; rw [X0, Y0]; ring
  have cψ : ContinuousAt (fun x => Real.arctan (q x)) x₀ := Real.continuous_arctan.continuousAt.comp cq0
  have cJ : ContinuousAt (fun p : ℝ × ℝ => 2 * Real.arctan (q p.1) - Real.arctan (q (p.1 - p.2)) - Real.arctan (q (p.1 + p.2))) (x₀, 0) := by
    refine ((continuousAt_const.mul (ContinuousAt.comp (g := fun x => Real.arctan (q x)) (f := fun p : ℝ × ℝ => p.1) cψ continuousAt_fst)).sub
      (ContinuousAt.comp (g := fun x => Real.arctan (q x)) (f := fun p : ℝ × ℝ => p.1 - p.2) (by simpa using cψ) (by fun_prop))).sub
      (ContinuousAt.comp (g := fun x => Real.arctan (q x)) (f := fun p : ℝ × ℝ => p.1 + p.2) (by simpa using cψ) (by fun_prop))
  have pp := Real.pi_pos
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, 0), ‖W (Z p)‖ < r' ∧ (∀ j, LabP g (Z p) j ∈ Metric.ball c c₀) ∧ |2 * Real.arctan (q p.1) - Real.arctan (q (p.1 - p.2)) - Real.arctan (q (p.1 + p.2))| < Real.pi ∧ p.2 < Real.pi / 4 ∧ p.1 ∈ J ∧ p.1 - p.2 ∈ J ∧ p.1 + p.2 ∈ J := by
    refine Eventually.and ?_ (Eventually.and (eventually_all.2 fun j => ?_) (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))))
    · exact (W_cont.norm.continuousAt.comp cZ).eventually_lt continuousAt_const (by show ‖W (Z (x₀, 0))‖ < r'; rw [W0, norm_zero]; exact r0')
    · exact (cL j).eventually_mem (Metric.isOpen_ball.mem_nhds (by rw [L0]; exact Metric.mem_ball_self c0))
    · refine cJ.abs.eventually_lt continuousAt_const ?_
      simp only [sub_zero, add_zero]
      rw [show ∀ t : ℝ, 2 * t - t - t = 0 from fun t => by ring, abs_zero]; exact pp
    · exact continuousAt_snd.eventually_lt continuousAt_const (by show (0 : ℝ) < _; positivity)
    · exact (continuousAt_fst (p := ((x₀, 0) : ℝ × ℝ))).eventually_mem (oJ.mem_nhds xJ)
    · exact (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => p.1 - p.2) (x₀, 0)).eventually_mem (oJ.mem_nhds (by simpa using xJ))
    · exact (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => p.1 + p.2) (x₀, 0)).eventually_mem (oJ.mem_nhds (by simpa using xJ))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev
  have J2 : ∀ u φ, |u - x₀| < ε → 0 < φ → φ < ε → d2 (fun x => Real.arctan (q x)) u φ = 0 := fun u φ hu φ0 hφ => by
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := @hε (u, φ) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hu, by simpa [abs_of_pos φ0] using hφ⟩)
    simp only at k3 k4 k5 k6 k7
    have T : (q u - q (u - φ)) * (1 + q u * q (u + φ)) + (q u - q (u + φ)) * (1 + q u * q (u - φ)) = 0 := by
      by_contra ne
      obtain ⟨ρ, ρ0, eW, -, x0, x1, x2, x3, sl⟩ := dg_facts (y := c + g u) (u := u) φ0 k4
      refine nE' (three_slopes (y := c + g u) φ0 k4 (dq _ k5) (dq _ k6) (dq _ k7) oJ Metric.isOpen_ball cg (min_le_right _ _) k1 (fun j => ?_) k2 ne)
      fin_cases j
      · show X _ 0 ∈ J; rw [x0]; exact k5
      · show X _ 1 ∈ J; rw [x1]; exact k6
      · show X _ 2 ∈ J; rw [x2]; exact k5
      · show X _ 3 ∈ J; rw [x3]; exact k7
    have := jensen T k3
    unfold d2; linarith
  set η := min (ε / 3) (δ / 2)
  have η0 : 0 < η := by positivity
  have η1 : η ≤ ε / 3 := min_le_left _ _
  have η2 : η ≤ δ / 2 := min_le_right _ _
  have sJ : Icc (x₀ - η) (x₀ + η) ⊆ J := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨k, b, hk⟩ := aff_of_jensen (ψ := fun x => Real.arctan (q x)) (A := x₀ - η) (B := x₀ + η) (by linarith) (Real.continuous_arctan.comp_continuousOn (cq.mono sJ)) fun x t t0 l r =>
    J2 x t (abs_lt.2 ⟨by linarith, by linarith⟩) t0 (by linarith)
  refine ⟨η, η0, k, b, fun x hx => ?_⟩
  have e := hk x (Ioo_subset_Icc_self hx)
  rw [← e, Real.tan_arctan]
  exact ⟨dq x (sJ (Ioo_subset_Icc_self hx)), abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (q x)], Real.arctan_lt_pi_div_two _⟩⟩

/-- A locally Hölder function is Hölder with exponent `≤ 1/2` on a short interval round each point. -/
lemma hol_of_loc {J : Set ℝ} (oJ : IsOpen J) (hg : LocHol g J) {x : ℝ} (hx : x ∈ J) : ∃ a H ρ : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ Icc (x - ρ) (x + ρ) ⊆ J ∧ Hol g H a (x - ρ) (x + ρ) := by
  obtain ⟨a, ha, H, δ, δ0, hH⟩ := hg x hx
  obtain ⟨δ', δ0', hJ⟩ := Metric.isOpen_iff.1 oJ x hx
  set r := min (min δ (δ' / 2)) (1 / 2)
  have r0 : 0 < r := lt_min (lt_min δ0 (by positivity)) (by norm_num)
  have r1 : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ δ' / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ 1 / 2 := min_le_right _ _
  have s1 : Icc (x - r) (x + r) ⊆ Icc (x - δ) (x + δ) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min a (1 / 2), max H 0, r, lt_min ha (by norm_num), min_le_right _ _, r0, r3, fun y hy => hJ (by
    rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩), fun y hy z hz => ?_⟩
  refine (hH y (s1 hy) z (s1 hz)).trans ?_
  rcases eq_or_ne y z with e | e
  · rw [e, sub_self, abs_zero, Real.zero_rpow ha.ne', mul_zero]; exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg le_rfl _)
  · have p : 0 < |y - z| := abs_pos.2 (sub_ne_zero.2 e)
    have q : |y - z| ≤ 1 := abs_le.2 ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge p q (min_le_left _ _)) (Real.rpow_nonneg p.le _) (le_max_right _ _)

lemma glue_dil {J : Set ℝ} (oJ : IsOpen J) (ocJ : J.OrdConnected) (h : ∀ x₀ ∈ J, ∃ ε > 0, ∃ k b, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), HasDerivAt g (Real.tan (k * x + b)) x ∧ |k * x + b| < Real.pi / 2) :
    ∃ k b, ∀ x ∈ J, HasDerivAt g (Real.tan (k * x + b)) x ∧ |k * x + b| < Real.pi / 2 := by
  have at' : ∀ {k b x : ℝ}, |k * x + b| < Real.pi / 2 → Real.arctan (Real.tan (k * x + b)) = k * x + b := fun h => Real.arctan_tan (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2
  obtain ⟨k, b, hk⟩ := affine_of_local (g := fun x => Real.arctan (deriv g x)) oJ ocJ fun x hx => by
    obtain ⟨ε, ε0, k, b, hk⟩ := h x hx
    refine ⟨k, b, ?_⟩
    filter_upwards [Ioo_mem_nhds (show x - ε < x by linarith) (show x < x + ε by linarith)] with y hy
    rw [(hk y hy).1.deriv, at' (hk y hy).2]
  refine ⟨k, b, fun x hx => ?_⟩
  obtain ⟨ε, ε0, k', b', hk'⟩ := h x hx
  obtain ⟨d, l⟩ := hk' x ⟨by linarith, by linarith⟩
  have := hk x hx
  simp only [d.deriv, at' l] at this
  rw [← this]; exact ⟨d, l⟩

/-- On the whole line only constant slopes are left. -/
lemma entire {k b : ℝ} (h : ∀ x : ℝ, |k * x + b| < Real.pi / 2) : k = 0 := by
  by_contra hk
  have := h ((Real.pi - b) / k)
  rw [mul_div_cancel₀ _ hk, sub_add_cancel, abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

end Gap.ParW505
