import Mathlib
import Gap.ParW474
import Gap.ParW476
import Gap.ParW500
import Gap.ParW502

/-!
# ParW503: a Hölder function whose dilates have no essential square is continuously differentiable inside

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem A; it takes the place of Proposition 4.6(i) there.

* **`second`**: `|Δ²_t g(x)| ≤ K·t^{1+a}` for centres at a fixed distance from the ends, `a` the Hölder exponent.
* `c1_of_d2`: such a bound gives a continuous derivative. **`c1`**: the local statement.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology MeasureTheory

namespace Gap.ParW503
open Gap.ParW470 Gap.ParW473 Gap.ParW474 Gap.ParW476 Gap.ParW500

variable {g : ℝ → ℝ} {C : Set ℝ} {a A B H : ℝ}

lemma om_ge1 (ha : 0 < a) (ha' : a ≤ 1 / 2) {T : ℝ} (hT : 0 < T) : T ^ (1 + a) ≤ om a T := by
  rcases le_total T 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge hT h (by linarith)).trans (om_ge a T)
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans (le_max_right _ _)

/-! ## Point picking -/

/-- **The gain of one derivative**: `g` Hölder with exponent `a`, its dilates without essential square ⟹ `|Δ²_t g(x)| ≤ K·t^{1+a}` for centres `x` at distance `≥ d` from the ends. -/
theorem second (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ r : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (r0 : 0 < r) (nE : ¬ EssP g (Icc A B) C r)
    {d : ℝ} (d0 : 0 < d) : ∃ K, 0 < K ∧ ∀ x t, 0 < t → A + d ≤ x → x + d ≤ B → A ≤ x - t → x + t ≤ B → |d2 g x t| ≤ K * t ^ (1 + a) := by
  obtain ⟨S, N, τ, S1, N0, τ0, hk⟩ := Gap.ParW502.key ha ha' hg hc hC r0 nE
  set H₂ := 2 * max H 0 + 1
  have H20 : 0 < H₂ := by have := le_max_right H 0; simp only [H₂]; linarith
  have HH : H ≤ H₂ := by have := le_max_right H 0; have := le_max_left H 0; simp only [H₂]; linarith
  set D := 2 * S * H₂
  have D0 : 0 < D := by positivity
  set K := N * (1 + H₂) + H₂ + H₂ / τ + D / d
  have q0 : 0 < N * (1 + H₂) := by positivity
  have q1 : 0 < H₂ / τ := by positivity
  have q2 : 0 < D / d := by positivity
  have K0 : 0 < K := by positivity
  have hb : ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → |d2 g x t| ≤ H₂ * t ^ a := fun x t t0 l r => by
    refine (hg.d2_le t0 l r).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg t0.le a))
    have := le_max_left H 0; simp only [H₂]; linarith
  have pw : ∀ t : ℝ, 0 < t → t ^ (1 + a) = t * t ^ a := fun t t0 => by rw [Real.rpow_add t0, Real.rpow_one]
  have claim : ∀ m : ℕ, ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → K * t ^ (1 + a) < |d2 g x t| → A + D * (t ^ (1 + a) / |d2 g x t|) ≤ x → x + D * (t ^ (1 + a) / |d2 g x t|) ≤ B →
      H₂ * t ^ a < 2 ^ m * |d2 g x t| → False := by
    intro m
    induction m with
    | zero => intro x t t0 l r _ _ _ h; rw [pow_zero, one_mul] at h; exact absurd (hb x t t0 l r) (not_le.2 h)
    | succ m ih =>
      intro x t t0 l r rough dl dr h
      set e := |d2 g x t|
      set z := t ^ (1 + a)
      have z0 : 0 < z := Real.rpow_pos_of_pos t0 _
      have ta : 0 < t ^ a := Real.rpow_pos_of_pos t0 _
      have zt : z = t * t ^ a := pw t t0
      have e0 : 0 < e := (by positivity : 0 < K * z).trans rough
      have Kt : K * t < H₂ := by
        have : K * t * t ^ a < H₂ * t ^ a := by
          calc K * t * t ^ a = K * z := by rw [zt]; ring
            _ < e := rough
            _ ≤ _ := hb x t t0 l r
        exact lt_of_mul_lt_mul_right this ta.le
      have t1 : t < 1 := by
        have : H₂ * t ≤ K * t := by gcongr; simp only [K]; linarith
        by_contra k; push Not at k
        have := le_mul_of_one_le_right H20.le k; linarith
      have tτ : t ≤ τ := by
        have : H₂ / τ * t ≤ K * t := by gcongr; simp only [K]; linarith
        have : H₂ / τ * t < H₂ := this.trans_lt Kt
        rw [div_mul_eq_mul_div, div_lt_iff₀ τ0] at this
        exact (lt_of_mul_lt_mul_left this H20.le).le
      set y := z / e
      have y0 : 0 < y := by positivity
      have ty : t ≤ H₂ * y := by
        simp only [y]; rw [← mul_div_assoc, le_div_iff₀ e0]
        calc t * e ≤ t * (H₂ * t ^ a) := by gcongr; exact hb x t t0 l r
          _ = _ := by rw [zt]; ring
      have Ky : K * y < 1 := by simp only [y]; rw [← mul_div_assoc, div_lt_one e0]; exact rough
      have Sy : S * t ≤ D * y / 2 := by simp only [D]; nlinarith
      have Dy : 0 < D * y := by positivity
      have cond : N * ((1 + |sl g x t|) * t ^ 2) ≤ e := by
        have s1 := hg.sl_le t0 l r
        have s2 : (1 + |sl g x t|) * t ^ 2 ≤ (1 + H₂) * z := by
          have k1 : t ^ 2 ≤ z := by
            rw [zt, sq]; gcongr
            calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge t0 t1.le (by linarith)
          have k2 : |sl g x t| * t ^ 2 ≤ H₂ * z := by
            calc |sl g x t| * t ^ 2 = |sl g x t| * t * t := by ring
              _ ≤ H * t ^ a * t := by gcongr
              _ ≤ H₂ * t ^ a * t := by gcongr
              _ = _ := by rw [zt]; ring
          linarith
        calc N * ((1 + |sl g x t|) * t ^ 2) ≤ N * ((1 + H₂) * z) := by gcongr
          _ = N * (1 + H₂) * z := by ring
          _ ≤ K * z := by gcongr; simp only [K]; linarith
          _ ≤ e := rough.le
      have G := hk x t t0 tτ (by linarith) (by linarith) (abs_pos.1 e0) cond
      push Not at G
      obtain ⟨x', t', t0', l', r', viol⟩ := G
      set T := t' / t
      have T0 : 0 < T := by positivity
      have tT : t' = T * t := by simp only [T]; field_simp
      have o1 := om_ge1 ha ha' T0
      have o0 := om_pos (a := a) T0
      set e' := |d2 g x' t'|
      have viol : 4 * om a T * e < e' := viol
      have e0' : 0 < e' := (by positivity : 0 < 4 * om a T * e).trans viol
      have z' : t' ^ (1 + a) = T ^ (1 + a) * z := by rw [tT, Real.mul_rpow T0.le t0.le]
      have y' : t' ^ (1 + a) / e' ≤ y / 4 := by
        rw [div_le_iff₀ e0', z']
        have : y * e = z := by simp only [y]; field_simp
        calc T ^ (1 + a) * z ≤ om a T * z := by gcongr
          _ = y / 4 * (4 * om a T * e) := by rw [← this]; ring
          _ ≤ _ := by gcongr
      have y0' : 0 < t' ^ (1 + a) / e' := by positivity
      refine ih x' t' t0' (by linarith) (by linarith) ?_ ?_ ?_ ?_
      · have : K * (t' ^ (1 + a) / e') < 1 := (mul_le_mul_of_nonneg_left (y'.trans (by linarith)) K0.le).trans_lt Ky
        rwa [← mul_div_assoc, div_lt_one e0'] at this
      · have := mul_le_mul_of_nonneg_left y' D0.le
        show A + D * (t' ^ (1 + a) / e') ≤ x'; linarith
      · have := mul_le_mul_of_nonneg_left y' D0.le
        show x' + D * (t' ^ (1 + a) / e') ≤ B; linarith
      · have Ta : 0 < T ^ a := Real.rpow_pos_of_pos T0 a
        have p2 : (0 : ℝ) < 2 ^ m := by positivity
        rw [show t' ^ a = T ^ a * t ^ a by rw [tT, Real.mul_rpow T0.le t0.le]]
        have h : H₂ * t ^ a < 2 ^ m * 2 * e := by rw [← pow_succ]; exact h
        have k1 := mul_lt_mul_of_pos_left h Ta
        have k2 : 4 * T ^ a * e ≤ 4 * om a T * e := by gcongr; exact om_ge a T
        have k3 := mul_lt_mul_of_pos_left (k2.trans_lt viol) p2
        have : 0 < T ^ a * (2 ^ m * 2 * e) := by positivity
        calc H₂ * (T ^ a * t ^ a) = T ^ a * (H₂ * t ^ a) := by ring
          _ < T ^ a * (2 ^ m * 2 * e) := k1
          _ ≤ 2 ^ m * (4 * T ^ a * e) := by linarith
          _ < _ := k3
  refine ⟨K, K0, fun x t t0 l r l' r' => ?_⟩
  by_contra k; push Not at k
  have z0 : 0 < t ^ (1 + a) := Real.rpow_pos_of_pos t0 _
  have e0 : 0 < |d2 g x t| := (by positivity : 0 < K * t ^ (1 + a)).trans k
  have Dd : D * (t ^ (1 + a) / |d2 g x t|) ≤ d := by
    have : D / d * t ^ (1 + a) ≤ |d2 g x t| := (mul_le_mul_of_nonneg_right (by simp only [K]; linarith) z0.le).trans k.le
    rw [← mul_div_assoc, div_le_iff₀ e0]
    rw [div_mul_eq_mul_div, div_le_iff₀ d0] at this; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (H₂ * t ^ a / |d2 g x t|) (one_lt_two : (1 : ℝ) < 2)
  exact claim m x t t0 l' r' k (by linarith) (by linarith) ((div_lt_iff₀ e0).1 hm)

/-! ## Second differences `≤ K·t^{1+a}` give a continuous derivative -/

theorem c1_of_d2 {F : ℝ → ℝ} (cF : Continuous F) (ha : 0 < a) {K A' B' t₀ : ℝ} (t00 : 0 < t₀) (K0 : 0 ≤ K) (h : ∀ x ∈ Icc A' B', ∀ t, 0 < t → t ≤ t₀ → |d2 F x t| ≤ K * t ^ (1 + a)) :
    ∃ q : ℝ → ℝ, ContinuousOn q (Ioo A' (B' - t₀)) ∧ ∀ x ∈ Ioo A' (B' - t₀), HasDerivAt F (q x) x := by
  let τ : ℕ → ℝ := fun n => t₀ / 2 ^ n
  have τ0 : ∀ n, 0 < τ n := fun n => by positivity
  have τ1 : ∀ n, τ n ≤ t₀ := fun n => div_le_self t00.le (one_le_pow₀ one_le_two)
  have τs : ∀ n, τ n = 2 * τ (n + 1) := fun n => by simp only [τ, pow_succ]; field_simp
  have τz : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall τ0⟩
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul t₀
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [τ]; rw [one_div, inv_pow]; rfl
  let Dn : ℕ → ℝ → ℝ := fun n x => (F (x + τ n) - F x) / τ n
  set ρ := (1 / 2 : ℝ) ^ a
  have ρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have ρ0 : 0 < ρ := by positivity
  set M := K * t₀ ^ a
  have M0 : 0 ≤ M := by positivity
  have step : ∀ x ∈ Ioo A' (B' - t₀), ∀ n, dist (Dn n x) (Dn (n + 1) x) ≤ M * ρ ^ n := fun x hx n => by
    have t1 := τ0 (n + 1)
    have k := h (x + τ (n + 1)) ⟨by linarith [hx.1], by linarith [hx.2, τ1 (n + 1)]⟩ (τ (n + 1)) t1 (τ1 _)
    have e : Dn n x - Dn (n + 1) x = d2 F (x + τ (n + 1)) (τ (n + 1)) / (2 * τ (n + 1)) := by
      simp only [Dn, d2]; rw [τs n, show x + τ (n + 1) + τ (n + 1) = x + 2 * τ (n + 1) by ring, show x + τ (n + 1) - τ (n + 1) = x by ring]; field_simp; ring
    rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : 0 < 2 * τ (n + 1)), div_le_iff₀ (by positivity)]
    refine k.trans ?_
    rw [Real.rpow_add t1, Real.rpow_one]
    have p : τ (n + 1) ^ a = t₀ ^ a * ρ ^ (n + 1) := by
      simp only [τ, ρ]
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ a), ← Real.rpow_mul (by norm_num), mul_comm a, Real.rpow_mul (by norm_num), ← Real.mul_rpow t00.le (by positivity), Real.rpow_natCast, one_div, inv_pow]; rfl
    rw [p]
    have : ρ ^ (n + 1) ≤ ρ ^ n := pow_le_pow_of_le_one ρ0.le ρ1.le (Nat.le_succ n)
    have w : 0 ≤ M * τ (n + 1) := by positivity
    have w2 : 0 ≤ ρ ^ n := by positivity
    calc K * (τ (n + 1) * (t₀ ^ a * ρ ^ (n + 1))) = M * τ (n + 1) * ρ ^ (n + 1) := by simp only [M]; ring
      _ ≤ M * τ (n + 1) * ρ ^ n := by gcongr
      _ ≤ _ := by nlinarith
  have lim : ∀ x, ∃ l, x ∈ Ioo A' (B' - t₀) → Tendsto (fun n => Dn n x) atTop (𝓝 l) := fun x => by
    by_cases hx : x ∈ Ioo A' (B' - t₀)
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ M ρ1 (step x hx))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose q hq using lim
  have unif : TendstoUniformlyOn Dn q atTop (Ioo A' (B' - t₀)) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => ?_
    have : Tendsto (fun n : ℕ => M * ρ ^ n / (1 - ρ)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul M).div_const (1 - ρ)
      rwa [mul_zero, zero_div] at this
    filter_upwards [this.eventually_lt_const ε0] with n hn x hx
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto ρ M ρ1 (step x hx) (hq x hx) n).trans_lt hn
  have cD : ∀ n, Continuous (Dn n) := fun n => by simp only [Dn]; fun_prop
  refine ⟨q, unif.continuousOn (Eventually.of_forall fun n => (cD n).continuousOn).frequently, fun x hx => ?_⟩
  let G : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, F s
  have dG : ∀ x, HasDerivAt G (F x) x := fun x => intervalIntegral.integral_hasDerivAt_right (cF.intervalIntegrable _ _) (cF.stronglyMeasurableAtFilter _ _) cF.continuousAt
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n x => (τ n)⁻¹ * (G (x + τ n) - G x)) isOpen_Ioo unif.tendstoLocallyUniformlyOn (Eventually.of_forall fun n x _ => ?_) (fun x _ => ?_) hx
  · have h1 : HasDerivAt (fun x => G (x + τ n)) (F (x + τ n)) x := by simpa using (dG (x + τ n)).comp_add_const x (τ n)
    have := (h1.sub (dG x)).const_mul (τ n)⁻¹
    exact this.congr_deriv (by simp only [Dn]; rw [div_eq_inv_mul])
  · have := ((dG x).tendsto_slope_zero_right).comp τz
    simpa [Function.comp_def, smul_eq_mul] using this

/-- **Regularity**: a Hölder function whose dilates have no essential square is `C¹` inside. -/
theorem c1 (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ r : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (r0 : 0 < r) (nE : ¬ EssP g (Icc A B) C r)
    {x₀ : ℝ} (h1 : A < x₀) (h2 : x₀ < B) : ∃ δ > 0, Icc (x₀ - δ) (x₀ + δ) ⊆ Icc A B ∧ ∃ q : ℝ → ℝ, ContinuousOn q (Ioo (x₀ - δ) (x₀ + δ)) ∧ ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), HasDerivAt g (q x) x := by
  set d := min (x₀ - A) (B - x₀) / 4
  have d0 : 0 < d := by have : 0 < min (x₀ - A) (B - x₀) := lt_min (by linarith) (by linarith)
                        positivity
  have dA : 4 * d ≤ x₀ - A := by simp only [d]; linarith [min_le_left (x₀ - A) (B - x₀)]
  have dB : 4 * d ≤ B - x₀ := by simp only [d]; linarith [min_le_right (x₀ - A) (B - x₀)]
  obtain ⟨K, K0, hK⟩ := second ha ha' hg hc hC r0 nE d0
  have hAB : A ≤ B := by linarith
  let F : ℝ → ℝ := IccExtend hAB ((Icc A B).restrict g)
  have cF : Continuous F := (continuousOn_iff_continuous_restrict.1 (hg.cont ha)).Icc_extend'
  have eF : ∀ x ∈ Icc A B, F x = g x := fun x hx => IccExtend_of_mem hAB _ hx
  obtain ⟨q, cq, hq⟩ := c1_of_d2 (A' := x₀ - 2 * d) (B' := x₀ + 2 * d) (t₀ := d) cF ha d0 K0.le fun x hx t t0 td => by
    have : d2 F x t = d2 g x t := by
      simp only [d2]; rw [eF _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, eF _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, eF _ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    rw [this]; exact hK x t t0 (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hx.2])
  have s : Ioo (x₀ - d) (x₀ + d) ⊆ Ioo (x₀ - 2 * d) (x₀ + 2 * d - d) := Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨d, d0, Icc_subset_Icc (by linarith) (by linarith), q, cq.mono s, fun x hx => (hq x (s hx)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (eF y ⟨by linarith [hy.1], by linarith [hy.2]⟩).symm

end Gap.ParW503
