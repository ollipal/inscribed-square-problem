import Gap.ParW394

/-!
# ParW397: the area formula for a moving square, over a line

Used in the files on the paper "Folded spirals without inscribed squares".

A graph `w` lies above a graph `u`; both have slope bound `K ≤ 1/8`. For the point `(s, u s)` let `(p, q)` be the lower side of the square with lower right corner `(s, u s)` and both upper corners on the graph of `w`; `L = (s - p, u s - q)` is its free corner.

* **`incr`, Lemma 4 (b) of the paper over a line, without derivatives.** `G = ∫ w - ∫ u - (p² - q²)/2`, the area of the gap over the square minus half a square, satisfies `ΔG = 𝔇 · Δ(s - p) + O((Δs)²)`, where `𝔇` is the height of `u` over `L`.
  The free corner moves strictly forward: `Δ(s - p) ≥ Δs/2` (`moves`, Lemma 2 of the paper over a line). Only the identity `Σ(-1)ᵏ z̄ₖ Δzₖ = 0` is used.
* `G_bounds`: `(1/2 - K) p² ≤ G ≤ (1/2 + K) p² + q²/2`.
-/

namespace Gap.ParW397

open Set MeasureTheory
open Gap.ParW394 (Slope)
open Gap.ParW389.Geom (IsSq)

variable {w u l p q : ℝ → ℝ} {K : ℝ}

/-! ## The area formula -/

/-- The family of squares: lower right corner `(s, u s)`, lower side `(p s, q s)`, upper corners on the graph of `w`. -/
structure Fam (w u p q : ℝ → ℝ) : Prop where
  e1 : ∀ s, p s = w (s - q s) - u s
  e2 : ∀ s, q s = w (s - q s) - w (s - q s - p s)

/-- The area between the two graphs over the square, minus half a square. -/
noncomputable def G (w u p q : ℝ → ℝ) (s : ℝ) : ℝ := (∫ x in (s - q s - p s)..(s - q s), w x) - (∫ x in (s - p s)..s, u x) - (p s ^ 2 - q s ^ 2) / 2

lemma slope_cont (h0 : 0 ≤ K) (h : Slope K w) : Continuous w := (LipschitzWith.of_dist_le_mul (K := ⟨K, h0⟩) fun s t => h s t).continuous

/-- Increments of the family. -/
lemma moves (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) {s t : ℝ} (h : s ≤ t) :
    |p t - p s| ≤ (t - s) / 2 ∧ |q t - q s| ≤ (t - s) / 2 ∧ (t - s) / 2 ≤ (t - p t) - (s - p s) := by
  set d := t - s with hd
  have d0 : 0 ≤ d := by linarith
  have A := hw (t - q t) (s - q s)
  have B := hw (t - q t - p t) (s - q s - p s)
  have U := hu t s
  rw [show |t - s| = d from abs_of_nonneg d0] at U
  set a := t - q t - (s - q s) with ha
  set b := t - q t - p t - (s - q s - p s) with hb
  have e1 : p t - p s = (w (t - q t) - w (s - q s)) - (u t - u s) := by rw [F.e1 t, F.e1 s]; ring
  have e2 : q t - q s = (w (t - q t) - w (s - q s)) - (w (t - q t - p t) - w (s - q s - p s)) := by linear_combination F.e2 t - F.e2 s
  have ka : K * |a| ≤ 1 / 8 * |a| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have kb : K * |b| ≤ 1 / 8 * |b| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have kd : K * d ≤ 1 / 8 * d := mul_le_mul_of_nonneg_right h1 d0
  have A' := abs_le.1 (A.trans ka); have B' := abs_le.1 (B.trans kb); have U' := abs_le.1 (U.trans kd)
  have a1 : |a| ≤ d + 1 / 8 * |a| + 1 / 8 * |b| := abs_le.2 ⟨by linarith, by linarith⟩
  have b1 : |b| ≤ |a| + 1 / 8 * |a| + 1 / 8 * d := abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

lemma int_crude (h0 : 0 ≤ K) (h : Slope K w) (a b : ℝ) : |(∫ x in a..b, w x) - w a * (b - a)| ≤ K * (b - a) ^ 2 := by
  have c := slope_cont h0 h
  have e : (∫ x in a..b, w x) - w a * (b - a) = ∫ x in a..b, (w x - w a) := by
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun x => w x - w a) (C := K * |b - a|) fun x hx => by
    rw [Real.norm_eq_abs]
    exact (h x a).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)) h0)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by rw [mul_assoc, abs_mul_abs_self]; ring))

/-- **The area formula** (Karasev, Tao), without derivatives. -/
theorem incr (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) {s t : ℝ} (h : s ≤ t) :
    |G w u p q t - G w u p q s - (u (s - p s) - (u s - q s)) * ((t - p t) - (s - p s))| ≤ 10 * (t - s) ^ 2 := by
  obtain ⟨m1, m2, -⟩ := moves h1 hw hu F h
  have cw := slope_cont h0 hw
  have cu := slope_cont h0 hu
  have iw : ∀ a b : ℝ, IntervalIntegrable w volume a b := fun a b => cw.intervalIntegrable _ _
  have iu : ∀ a b : ℝ, IntervalIntegrable u volume a b := fun a b => cu.intervalIntegrable _ _
  set d := t - s with hd
  have d0 : 0 ≤ d := by linarith
  have IA := int_crude h0 hw (s - q s) (t - q t)
  have IB := int_crude h0 hw (s - q s - p s) (t - q t - p t)
  have IC := int_crude h0 hu (s - p s) (t - p t)
  have ID := int_crude h0 hu s t
  have split1 : (∫ x in (t - q t - p t)..(t - q t), w x) - (∫ x in (s - q s - p s)..(s - q s), w x) = (∫ x in (s - q s)..(t - q t), w x) - ∫ x in (s - q s - p s)..(t - q t - p t), w x := by
    have := intervalIntegral.integral_add_adjacent_intervals (iw (s - q s - p s) (s - q s)) (iw (s - q s) (t - q t))
    have := intervalIntegral.integral_add_adjacent_intervals (iw (s - q s - p s) (t - q t - p t)) (iw (t - q t - p t) (t - q t))
    linarith
  have split2 : (∫ x in (t - p t)..t, u x) - (∫ x in (s - p s)..s, u x) = (∫ x in s..t, u x) - ∫ x in (s - p s)..(t - p t), u x := by
    have := intervalIntegral.integral_add_adjacent_intervals (iu (s - p s) s) (iu s t)
    have := intervalIntegral.integral_add_adjacent_intervals (iu (s - p s) (t - p t)) (iu (t - p t) t)
    linarith
  -- the values at the corners
  have yA : w (s - q s) = u s + p s := by linarith [F.e1 s]
  have yB : w (s - q s - p s) = u s + p s - q s := by linarith [F.e1 s, F.e2 s]
  have eu : u t - u s = (w (t - q t) - w (s - q s)) - (p t - p s) := by rw [F.e1 t, F.e1 s]; ring
  have U := (hu t s).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  rw [show |t - s| = d from abs_of_nonneg d0] at U
  set P := p t - p s with hP
  set Q := q t - q s with hQ
  have eA : t - q t - (s - q s) = d - Q := by rw [hd, hQ]; ring
  have eB : t - q t - p t - (s - q s - p s) = d - Q - P := by rw [hd, hQ, hP]; ring
  have eC : t - p t - (s - p s) = d - P := by rw [hd, hP]; ring
  rw [eA, yA] at IA; rw [eB, yB] at IB; rw [eC] at IC
  rw [eC]
  have m1' := abs_le.1 m1; have m2' := abs_le.1 m2
  have sq : ∀ x : ℝ, |x| ≤ 2 * d → K * x ^ 2 ≤ 1 / 2 * d ^ 2 := fun x hx => by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    calc K * x ^ 2 ≤ 1 / 8 * x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ _ := by linarith
  have IA' := abs_le.1 (IA.trans (sq _ (abs_le.2 ⟨by linarith, by linarith⟩)))
  have IB' := abs_le.1 (IB.trans (sq _ (abs_le.2 ⟨by linarith, by linarith⟩)))
  have IC' := abs_le.1 (IC.trans (sq _ (abs_le.2 ⟨by linarith, by linarith⟩)))
  have ID' := abs_le.1 (ID.trans (sq _ (abs_le.2 ⟨by linarith, by linarith⟩)))
  have e : G w u p q t - G w u p q s = ((∫ x in (s - q s)..(t - q t), w x) - ∫ x in (s - q s - p s)..(t - q t - p t), w x) - ((∫ x in s..t, u x) - ∫ x in (s - p s)..(t - p t), u x)
      - ((p s + P) ^ 2 - (q s + Q) ^ 2 - (p s ^ 2 - q s ^ 2)) / 2 := by
    have ep : p t = p s + P := by rw [hP]; ring
    have eq : q t = q s + Q := by rw [hQ]; ring
    simp only [G]; rw [← split1, ← split2, ← ep, ← eq]; ring
  -- the identity for squares: what is left is quadratic in the increments
  have P2 : P ^ 2 ≤ (d / 2) ^ 2 := sq_le_sq' (by linarith) m1'.2
  have Q2 : Q ^ 2 ≤ (d / 2) ^ 2 := sq_le_sq' (by linarith) m2'.2
  rw [e]
  have d2 := sq_nonneg d
  have P0 := sq_nonneg P
  have Q0 := sq_nonneg Q
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [IA'.1, IA'.2, IB'.1, IB'.2, IC'.1, IC'.2, ID'.1, ID'.2]

/-- A function whose increments are `≥ -C (Δs)²` is monotone. -/
lemma mono_of_quad {f : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → -(C * (t - s) ^ 2) ≤ f t - f s) : MonotoneOn f (Icc a b) := fun s hs t ht hst => by
  by_contra hn
  push Not at hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (C * (t - s) ^ 2 / (f s - f t))
  have pos : 0 < f s - f t := by linarith
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  set δ := (t - s) / n with hδ
  have δ0 : 0 ≤ δ := div_nonneg (by linarith) n0.le
  have nδ : n * δ = t - s := by rw [hδ]; field_simp
  have step : ∀ k : ℕ, k ≤ n → -(k * (C * δ ^ 2)) ≤ f (s + k * δ) - f s := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have k1 : ((k : ℝ) + 1) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) δ0
      have k0 : 0 ≤ (k : ℝ) * δ := by positivity
      have := h (s + k * δ) ⟨by linarith [hs.1], by linarith [ht.2]⟩ (s + (k + 1) * δ) ⟨by linarith [hs.1], by linarith [ht.2]⟩ (by linarith)
      rw [show s + (k + 1) * δ - (s + k * δ) = δ by ring] at this
      push_cast; linarith [ih (by omega)]
  have := step n le_rfl
  rw [nδ, show s + (t - s) = t by ring] at this
  rw [div_lt_iff₀ pos] at hn'
  have e : n * (n * (C * δ ^ 2)) = C * (t - s) ^ 2 := by rw [← nδ]; ring
  nlinarith

/-! ## Bounds for `G` -/

lemma int_half {f : ℝ → ℝ} {M : ℝ} (h0 : 0 ≤ M) (h : Slope M f) {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, f x) - f a * (b - a)| ≤ M * (b - a) ^ 2 / 2 ∧ |(∫ x in a..b, f x) - f b * (b - a)| ≤ M * (b - a) ^ 2 / 2 := by
  have c := slope_cont h0 h
  have e : ∀ v : ℝ, (∫ x in a..b, f x) - v * (b - a) = ∫ x in a..b, (f x - v) := fun v => by
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
  constructor
  · rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => M * (x - a)) hab (Filter.Eventually.of_forall fun x hx => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; have := h x a; rwa [abs_of_nonneg (show 0 ≤ x - a by linarith [hx.1])] at this
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => M * (b - x)) hab (Filter.Eventually.of_forall fun x hx => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; have := h x b; rwa [abs_sub_comm x b, abs_of_nonneg (show 0 ≤ b - x by linarith [hx.2])] at this
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

theorem G_bounds (h0 : 0 ≤ K) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) {s : ℝ} (hp : 0 ≤ p s) :
    (1 / 2 - K) * p s ^ 2 + q s ^ 2 / 2 ≤ G w u p q s ∧ G w u p q s ≤ (1 / 2 + K) * p s ^ 2 + q s ^ 2 / 2 := by
  have a := abs_le.1 (int_half h0 hw (show s - q s - p s ≤ s - q s by linarith)).2
  have b := abs_le.1 (int_half h0 hu (show s - p s ≤ s by linarith)).2
  have yA : w (s - q s) = u s + p s := by linarith [F.e1 s]
  rw [yA, show s - q s - (s - q s - p s) = p s by ring] at a
  rw [show s - (s - p s) = p s by ring] at b
  simp only [G]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ## Continuity -/

lemma p_cont (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) : Continuous p := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · rw [abs_sub_comm (p s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h)]; linarith [(moves h1 hw hu F h).1]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith [(moves h1 hw hu F h).1]

end Gap.ParW397
