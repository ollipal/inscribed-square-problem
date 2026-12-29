import Mathlib
import Gap.ParW342

/-!
# ParW344: Theorem B, equal turns for approximate squares

Paper: "The turning of a curve along a moving square", Theorem B, with the constants `c = 1/160000` and `C = 80` of Remark 2.

`theorem_B'`: four points move continuously on four curves of unit speed with `1/R`-Lipschitz tangents, at each time within `δ` of the
corners of some square, of any size; the square may be a point. If at no time three of the four rotated tangents agree up to `80√(δ/R)` (the sine of
the angle between any two of the three), the tangents turn by the same angle, up to less than `180°`. Nothing is assumed about
exact squares nearby, and there is no lower bound for the size. The curves need not be closed, simple or disjoint.

**Proof.**
* `step_square`: let two rotated tangents be parallel at the time `t`. If at some time `t'` the largest displacement of a parameter is `√(δR)`, the
  displacements along the tangents are, up to `5√(δ/R)` of their size, those of a motion of a square.
* `parallel_three`: by the inscribed angle, `||T| - |V||` is then small, and so is `|w_a||w_b||sin|` for every pair of corners.
  All but one of the `w_a` are large (`three_fast`), so three rotated tangents agree.
* `angle_stays`: if no parameter ever gets as far as `√(δR)`, no tangent turns by more than `(π/2)√(δ/R)`.
-/

namespace Gap.ParW344

open Complex Set
open Gap.ParW340 (IsSquare4 mot cen vec N₁ N₂ N_zero_iff_square dist_square pair_key al om om_norm sin_al_ge psi Tri z0 z1 z2 z3 fin_wrap)
open Gap.Corners (z z_norm)
open Gap.ParW341 (IsAngle N_sub N_le change_lt_pi)

/-! ## A displacement that is almost one of a square, with two parallel rotated directions -/

/-- `α_jk` is the difference of the frame angles, mod `π`. -/
lemma al_eq (j k : Fin 4) : ∃ m : ℤ, al j k = ((j : ℕ) : ℝ) * (Real.pi / 4) - ((k : ℕ) : ℝ) * (Real.pi / 4) + m * Real.pi := by
  unfold al
  by_cases c : k ≤ j
  · exact ⟨0, by rw [Fin.sub_val_of_le c, Nat.cast_sub c]; push_cast; ring⟩
  · refine ⟨1, ?_⟩
    have : ((j - k : Fin 4) : ℕ) + (k : ℕ) = (j : ℕ) + 4 := fin_wrap j k c
    have : (((j - k : Fin 4) : ℕ) : ℝ) = (j : ℕ) + 4 - (k : ℕ) := by rw [eq_sub_iff_add_eq]; exact_mod_cast this
    rw [this]; push_cast; ring

lemma sin_al (θ : Fin 4 → ℝ) (j k : Fin 4) : |Real.sin (θ j - θ k - al j k)| = |Real.sin (psi θ j - psi θ k)| := by
  obtain ⟨m, hm⟩ := al_eq j k
  rw [show θ j - θ k - al j k = (psi θ j - psi θ k) - m * Real.pi by rw [hm]; unfold psi; ring, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- **The inscribed angle with an error:** `w_a = s_a e^{iθ_a}` with `|s_a| ≤ 1`, within `κ` of the motion `T + i^a V` of a square. -/
lemma pair_err {T V : ℂ} {s θ : Fin 4 → ℝ} {κ : ℝ} (hs : ∀ a, |s a| ≤ 1) (h : ∀ a, ‖s a * exp (θ a * I) - mot T V a‖ ≤ κ) (a b : Fin 4) :
    |s a * s b * Real.sin (θ a - θ b - al a b) - (‖V‖ ^ 2 - ‖T‖ ^ 2) * Real.sin (al a b)| ≤ κ * (2 + κ) := by
  set u := (s a : ℂ) * exp (θ a * I) with hu
  set v := (s b : ℂ) * exp (θ b * I) with hv
  have k0 : 0 ≤ κ := (norm_nonneg _).trans (h a)
  have nu : ‖u‖ ≤ 1 := by rw [hu, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]; exact hs a
  have nv : ‖v‖ ≤ 1 := by rw [hv, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]; exact hs b
  have ny : ‖mot T V a‖ ≤ 1 + κ := by
    have := norm_sub_le u (u - mot T V a)
    rw [sub_sub_cancel] at this
    linarith [h a]
  have e1 : (u * (starRingEnd ℂ) v * (starRingEnd ℂ) (om a b)).im = s a * s b * Real.sin (θ a - θ b - al a b) := by
    rw [hu, hv, om, map_mul, conj_ofReal, Corners.conj_exp, Corners.conj_exp,
      show (s a : ℂ) * exp (θ a * I) * (s b * exp (-(θ b * I))) * exp (-(al a b * I)) = ((s a * s b : ℝ) : ℂ) * (exp (θ a * I) * exp (-(θ b * I)) * exp (-(al a b * I))) by push_cast; ring,
      ← exp_add, ← exp_add, show (θ a : ℂ) * I + -(θ b * I) + -(al a b * I) = ((θ a - θ b - al a b : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [← e1, ← pair_key, ← sub_im, show u * (starRingEnd ℂ) v * (starRingEnd ℂ) (om a b) - mot T V a * (starRingEnd ℂ) (mot T V b) * (starRingEnd ℂ) (om a b) =
    ((u - mot T V a) * (starRingEnd ℂ) v + mot T V a * (starRingEnd ℂ) (v - mot T V b)) * (starRingEnd ℂ) (om a b) by rw [map_sub]; ring]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_conj, om_norm, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_conj, norm_conj]
  have := h b
  rw [← hv] at this
  nlinarith [mul_le_mul (h a) nv (norm_nonneg _) k0, mul_le_mul ny this (norm_nonneg _) (by linarith), norm_nonneg (u - mot T V a), norm_nonneg (v - mot T V b)]

/-- **Three corners of a moving square are not slow:** one corner left out, any two others have `|w_a|²|w_b|² ≥ 2|T|²|V|²`. -/
lemma three_fast (T V : ℂ) : ∃ l, ∀ a b, a ≠ b → a ≠ l → b ≠ l → 2 * ‖T‖ ^ 2 * ‖V‖ ^ 2 ≤ ‖mot T V a‖ ^ 2 * ‖mot T V b‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = ‖T‖ ^ 2 + ‖V‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * (T.re * V.re + T.im * V.im) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * (T.im * V.re - T.re * V.im) := ⟨_, rfl⟩
  have q : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have n0 : ‖mot T V 0‖ ^ 2 = A + X := by rw [hA, hX, q, q, q]; simp [mot, z0]; ring
  have n1 : ‖mot T V 1‖ ^ 2 = A + Y := by rw [hA, hY, q, q, q]; simp [mot, z1]; ring
  have n2 : ‖mot T V 2‖ ^ 2 = A - X := by rw [hA, hX, q, q, q]; simp [mot, z2]; ring
  have n3 : ‖mot T V 3‖ ^ 2 = A - Y := by rw [hA, hY, q, q, q]; simp [mot, z3]; ring
  have C : X ^ 2 + Y ^ 2 = 4 * (‖T‖ ^ 2 * ‖V‖ ^ 2) := by rw [hX, hY, q, q]; ring
  have A2 : 4 * (‖T‖ ^ 2 * ‖V‖ ^ 2) ≤ A ^ 2 := by rw [hA]; nlinarith [sq_nonneg (‖T‖ ^ 2 - ‖V‖ ^ 2)]
  have A0 : 0 ≤ A := by rw [hA]; positivity
  -- the arithmetic: `P ≥ |Q|`
  have ar1 : ∀ P Q : ℝ, |Q| ≤ P → P ^ 2 + Q ^ 2 = X ^ 2 + Y ^ 2 → 2 * ‖T‖ ^ 2 * ‖V‖ ^ 2 ≤ (A + P) * (A - Q) ∧ 2 * ‖T‖ ^ 2 * ‖V‖ ^ 2 ≤ (A + P) * (A + Q) ∧ 2 * ‖T‖ ^ 2 * ‖V‖ ^ 2 ≤ (A + Q) * (A - Q) := fun P Q h e => by
    have h1 := (abs_le.1 h).1
    have h2 := (abs_le.1 h).2
    have s := sq_nonneg (P - Q)
    have s' := sq_nonneg (P + Q)
    have g1 := mul_nonneg A0 (sub_nonneg.2 h2)
    have g2 := mul_nonneg A0 (show 0 ≤ P + Q by linarith)
    have g3 : Q ^ 2 ≤ P ^ 2 := sq_le_sq' h1 h2
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have fin : ∀ l : Fin 4, (∀ a b : Fin 4, a < b → a ≠ l → b ≠ l → 2 * ‖T‖ ^ 2 * ‖V‖ ^ 2 ≤ ‖mot T V a‖ ^ 2 * ‖mot T V b‖ ^ 2) → ∃ l, ∀ a b, a ≠ b → a ≠ l → b ≠ l → 2 * ‖T‖ ^ 2 * ‖V‖ ^ 2 ≤ ‖mot T V a‖ ^ 2 * ‖mot T V b‖ ^ 2 :=
    fun l h => ⟨l, fun a b hab ha hb => by
      rcases lt_or_gt_of_ne hab with c | c
      · exact h a b c ha hb
      · rw [mul_comm (‖mot T V a‖ ^ 2)]; exact h b a c hb ha⟩
  rcases le_total |Y| |X| with h | h
  · rcases abs_choice X with e | e <;> rw [e] at h
    · obtain ⟨r1, r2, r3⟩ := ar1 X Y h rfl
      refine fin 2 fun a b hab ha hb => ?_
      fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;> simp only [n0, n1, n3] <;> linarith
    · obtain ⟨r1, r2, r3⟩ := ar1 (-X) Y h (by ring)
      refine fin 0 fun a b hab ha hb => ?_
      fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;> simp only [n1, n2, n3] <;> linarith
  · rcases abs_choice Y with e | e <;> rw [e] at h
    · obtain ⟨r1, r2, r3⟩ := ar1 Y X h (by ring)
      refine fin 3 fun a b hab ha hb => ?_
      fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;> simp only [n0, n1, n2] <;> linarith
    · obtain ⟨r1, r2, r3⟩ := ar1 (-Y) X h (by ring)
      refine fin 1 fun a b hab ha hb => ?_
      fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;> simp only [n0, n2, n3] <;> linarith

/-- **The algebra of Theorem B.** Displacements `s_a e^{iθ_a}`, `max|s_a| = 1`, that are up to `5r/2` in each component of `N` those of a square (`N = 0`), `r ≤ 1/400`. If two of the rotated directions are parallel, three of them agree up to `80r`. -/
theorem parallel_three {s θ : Fin 4 → ℝ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1 / 400) (hs : ∀ a, |s a| ≤ 1) {c : Fin 4} (hc : |s c| = 1) (h1 : ‖N₁ fun a => s a * exp (θ a * I)‖ ≤ 5 / 2 * r)
    (h2 : ‖N₂ fun a => s a * exp (θ a * I)‖ ≤ 5 / 2 * r) {j k : Fin 4} (hjk : j ≠ k) (par : Real.sin (psi θ j - psi θ k) = 0) : ∃ l, Tri (80 * r) (psi θ) l := by
  set w : Fin 4 → ℂ := fun a => s a * exp (θ a * I) with hw
  set T := cen w
  set V := vec w
  have nw : ∀ a, ‖w a‖ = |s a| := fun a => by rw [hw]; simp only; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
  have D : ∀ a, ‖w a - mot T V a‖ ≤ 5 * r := fun a => (dist_square w a).trans (by linarith)
  have P := pair_err (T := T) (V := V) (κ := 5 * r) hs D
  obtain ⟨b1, b2⟩ := Gap.ParW340.two_bounds
  -- `|T|` and `|V|` are almost equal
  have dc : |‖V‖ ^ 2 - ‖T‖ ^ 2| ≤ 14.32 * r := by
    have p := P j k
    have z : Real.sin (θ j - θ k - al j k) = 0 := by rw [← abs_eq_zero, sin_al, par, abs_zero]
    have g := sin_al_ge hjk
    rw [z, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ Real.sin (al j k) by linarith)] at p
    nlinarith [mul_le_mul_of_nonneg_left g (abs_nonneg (‖V‖ ^ 2 - ‖T‖ ^ 2))]
  have dc' := abs_le.1 dc
  -- and not small
  have sum : 1 - 5 * r ≤ ‖T‖ + ‖V‖ := by
    have g1 : ‖mot T V c‖ ≤ ‖T‖ + ‖V‖ := (norm_add_le _ _).trans (by rw [norm_mul, z_norm, one_mul])
    have g2 := norm_sub_norm_le (w c) (mot T V c)
    rw [nw, hc] at g2
    linarith [D c]
  have nT := norm_nonneg T
  have nV := norm_nonneg V
  have TV : 0.9394 / 4 ≤ ‖T‖ * ‖V‖ := by
    have d2 : (‖V‖ - ‖T‖) ^ 2 ≤ 14.32 * r := by
      have e : |‖V‖ - ‖T‖| ≤ ‖V‖ + ‖T‖ := abs_le.2 ⟨by linarith, by linarith⟩
      have : (‖V‖ - ‖T‖) ^ 2 ≤ |‖V‖ ^ 2 - ‖T‖ ^ 2| := by
        rw [show ‖V‖ ^ 2 - ‖T‖ ^ 2 = (‖V‖ - ‖T‖) * (‖V‖ + ‖T‖) by ring, abs_mul, abs_of_nonneg (show 0 ≤ ‖V‖ + ‖T‖ by linarith), ← sq_abs]
        nlinarith [abs_nonneg (‖V‖ - ‖T‖)]
      linarith
    nlinarith
  obtain ⟨l, hl⟩ := three_fast T V
  refine ⟨l, fun a b ha hb => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · simpa using r0
  rw [← sin_al]
  -- the two displacements are not small
  have pr : 0.332 ≤ ‖mot T V a‖ * ‖mot T V b‖ := by
    have := hl a b hab ha hb
    have q : 0.332 ^ 2 ≤ (‖mot T V a‖ * ‖mot T V b‖) ^ 2 := by
      rw [mul_pow]
      refine le_trans ?_ this
      have : (0.9394 / 4) ^ 2 ≤ (‖T‖ * ‖V‖) ^ 2 := pow_le_pow_left₀ (by norm_num) TV 2
      rw [mul_pow] at this
      nlinarith
    exact le_of_sq_le_sq q (by positivity)
  have ma : ‖mot T V a‖ ≤ |s a| + 5 * r := by
    have := norm_sub_norm_le (mot T V a) (w a)
    rw [norm_sub_rev, nw] at this
    linarith [D a]
  have mb : ‖mot T V b‖ ≤ |s b| + 5 * r := by
    have := norm_sub_norm_le (mot T V b) (w b)
    rw [norm_sub_rev, nw] at this
    linarith [D b]
  have ss : 0.332 - 10.0625 * r ≤ |s a| * |s b| := by
    have := mul_le_mul ma mb (norm_nonneg _) (by positivity)
    nlinarith [hs a, hs b, abs_nonneg (s a), abs_nonneg (s b)]
  have p := P a b
  have p' := (abs_le.1 p)
  have up : |s a| * |s b| * |Real.sin (θ a - θ b - al a b)| ≤ 24.383 * r := by
    rw [← abs_mul, ← abs_mul]
    have g := abs_sub_abs_le_abs_sub (s a * s b * Real.sin (θ a - θ b - al a b)) ((‖V‖ ^ 2 - ‖T‖ ^ 2) * Real.sin (al a b))
    have g' : |(‖V‖ ^ 2 - ‖T‖ ^ 2) * Real.sin (al a b)| ≤ 14.32 * r := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans dc
    nlinarith
  have low : 0.3068 ≤ |s a| * |s b| := by linarith
  have := mul_le_mul_of_nonneg_right low (abs_nonneg (Real.sin (θ a - θ b - al a b)))
  linarith

/-! ## Theorem B -/

/-- A curve of unit speed with a `1/R`-Lipschitz tangent leaves its tangent line by at most `s²/(2R)`. -/
lemma taylor {R : ℝ} {γ γ' : ℝ → ℂ} (hγ : ∀ x, HasDerivAt γ (γ' x) x) (curv : ∀ x y, ‖γ' x - γ' y‖ ≤ |x - y| / R) (p s : ℝ) : ‖γ (p + s) - γ p - s * γ' p‖ ≤ s ^ 2 / (2 * R) := by
  -- for `s ≥ 0`, with a sign `e = ±1`
  have main : ∀ e : ℝ, |e| = 1 → ∀ x : ℝ, 0 ≤ x → ‖γ (p + e * x) - γ p - (e * x : ℝ) * γ' p‖ ≤ x ^ 2 / (2 * R) := fun e he x hx => by
    have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => γ (p + e * y) - γ p - (e * y : ℝ) * γ' p) ((e : ℂ) * (γ' (p + e * y) - γ' p)) y := fun y => by
      have a : HasDerivAt (fun y : ℝ => p + e * y) e y := by simpa using ((hasDerivAt_id y).const_mul e).const_add p
      have b := (hγ (p + e * y)).scomp y a
      have c : HasDerivAt (fun y : ℝ => ((e * y : ℝ) : ℂ) * γ' p) ((e : ℂ) * γ' p) y := by
        have : HasDerivAt (fun y : ℝ => e * y) e y := by simpa using (hasDerivAt_id y).const_mul e
        exact this.ofReal_comp.mul_const _
      refine ((b.sub_const (γ p)).sub c).congr_deriv ?_
      rw [real_smul]; ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x) (f := fun y : ℝ => γ (p + e * y) - γ p - (e * y : ℝ) * γ' p) (f' := fun y => (e : ℂ) * (γ' (p + e * y) - γ' p))
      (B := fun y => y ^ 2 / (2 * R)) (B' := fun y => y / R) (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y _ => (d y).hasDerivWithinAt) (by simp)
      (fun y => by
        refine ((hasDerivAt_pow 2 y).div_const (2 * R)).congr_deriv ?_
        rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
        exact mul_div_mul_left y R two_ne_zero)
      (fun y hy => by
        rw [norm_mul, norm_real, Real.norm_eq_abs, he, one_mul]
        refine (curv _ _).trans_eq ?_
        rw [add_sub_cancel_left, abs_mul, he, one_mul, abs_of_nonneg hy.1])
    exact this ⟨hx, le_rfl⟩
  rcases le_total 0 s with h | h
  · have := main 1 abs_one s h
    simpa using this
  · have := main (-1) (by simp) (-s) (by linarith)
    simpa using this

/-- If the directions `e^{iθ(x)}` of a continuous angle `θ` on an interval stay within `c ≤ 1` of the one at `t`, then `|θ(x) - θ(t)| ≤ (π/2)c`. -/
lemma angle_stays {J : Set ℝ} (hJ : J.OrdConnected) {θ : ℝ → ℝ} (hθ : ContinuousOn θ J) {t : ℝ} (ht : t ∈ J) {c : ℝ} (hc : c ≤ 1) (h : ∀ x ∈ J, ‖exp (θ x * I) - exp (θ t * I)‖ ≤ c) : ∀ x ∈ J, |θ x - θ t| ≤ Real.pi / 2 * c := by
  have chord : ∀ y ∈ J, 2 * |Real.sin ((θ y - θ t) / 2)| ≤ c := fun y hy => by
    have := h y hy
    have e : exp (θ y * I) - exp (θ t * I) = exp (θ t * I) * (exp ((θ y - θ t : ℝ) * I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rwa [e, norm_mul, norm_exp_ofReal_mul_I, one_mul, mul_comm ((_ : ℝ) : ℂ) I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two] at this
  intro x hx
  have lt : |θ x - θ t| < Real.pi := by
    by_contra! k
    obtain ⟨y, hy, e⟩ := hJ.isPreconnected.intermediate_value ht hx (hθ.sub continuousOn_const).abs (show Real.pi ∈ Icc |θ t - θ t| |θ x - θ t| from ⟨by simpa using Real.pi_pos.le, k⟩)
    have h := chord y hy
    have : |Real.sin ((θ y - θ t) / 2)| = 1 := by
      have e' : |θ y - θ t| = Real.pi := e
      rcases abs_choice (θ y - θ t) with a | a <;> rw [a] at e'
      · rw [e', Real.sin_pi_div_two, abs_one]
      · rw [show (θ y - θ t) / 2 = -(Real.pi / 2) by linarith, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one]
    linarith
  have h := chord x hx
  have j := Real.mul_abs_le_abs_sin (x := (θ x - θ t) / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at j
  have : 2 / Real.pi * (|θ x - θ t| / 2) * Real.pi = |θ x - θ t| := by field_simp
  nlinarith [Real.pi_pos]

/-- **The main step of the proof.** At the times `t` and `t'` the four points are within `δ` of squares (of any size), and the largest displacement of a parameter between the two times is `√(δR) = Rr`, `r = √(δ/R) ≤ 1/400`.
If two rotated tangents are parallel at the time `t`, three of them agree up to `80r`. -/
theorem step_square {R r : ℝ} (hR : 0 < R) (r0 : 0 < r) (r1 : r ≤ 1 / 400) {γ γ' : Fin 4 → ℝ → ℂ} (hγ : ∀ k x, HasDerivAt (γ k) (γ' k x) x) (curv : ∀ k x y, ‖γ' k x - γ' k y‖ ≤ |x - y| / R) {p p' θ : Fin 4 → ℝ}
    (hθ : ∀ k, γ' k (p k) = exp (θ k * I)) {q q' : Fin 4 → ℂ} (hq : IsSquare4 q) (hq' : IsSquare4 q') (near : ∀ k, ‖γ k (p k) - q k‖ ≤ R * r ^ 2) (near' : ∀ k, ‖γ k (p' k) - q' k‖ ≤ R * r ^ 2)
    (hs : ‖p' - p‖ = R * r) {j k : Fin 4} (hjk : j ≠ k) (par : Real.sin (psi θ j - psi θ k) = 0) : ∃ l, Tri (80 * r) (psi θ) l := by
  have m0 : 0 < R * r := by positivity
  have sle : ∀ a, |p' a - p a| ≤ R * r := fun a => by rw [← hs]; exact norm_le_pi_norm (p' - p) a
  obtain ⟨c, hc⟩ : ∃ c, |p' c - p c| = R * r := by
    obtain ⟨c, hc⟩ := Finite.exists_max fun i => ‖(p' - p) i‖
    refine ⟨c, le_antisymm (sle c) ?_⟩
    rw [← hs]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hc
  -- `N` of the displacement along the tangents
  have err : ∀ a, ‖((p' a - p a : ℝ) : ℂ) * exp (θ a * I) - (q' a - q a)‖ ≤ 5 / 2 * (R * r ^ 2) := fun a => by
    have t := taylor (hγ a) (curv a) (p a) (p' a - p a)
    rw [add_sub_cancel, hθ] at t
    have t' : (p' a - p a) ^ 2 / (2 * R) ≤ R * r ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), ← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (sle a) 2
      nlinarith
    rw [show ((p' a - p a : ℝ) : ℂ) * exp (θ a * I) - (q' a - q a) = -(γ a (p' a) - γ a (p a) - ((p' a - p a : ℝ) : ℂ) * exp (θ a * I)) + (γ a (p' a) - q' a) - (γ a (p a) - q a) by ring]
    have := norm_sub_le (-(γ a (p' a) - γ a (p a) - ((p' a - p a : ℝ) : ℂ) * exp (θ a * I)) + (γ a (p' a) - q' a)) (γ a (p a) - q a)
    have := norm_add_le (-(γ a (p' a) - γ a (p a) - ((p' a - p a : ℝ) : ℂ) * exp (θ a * I))) (γ a (p' a) - q' a)
    rw [norm_neg] at this
    linarith [near a, near' a]
  have hqq : N₁ (fun a => q' a - q a) = 0 ∧ N₂ (fun a => q' a - q a) = 0 := by
    have a := (N_zero_iff_square q).2 hq
    have b := (N_zero_iff_square q').2 hq'
    rw [(N_sub q' q).1, (N_sub q' q).2, a.1, a.2, b.1, b.2, sub_zero]; exact ⟨rfl, rfl⟩
  have n := N_le err
  rw [(N_sub _ _).1, (N_sub _ _).2, hqq.1, hqq.2, sub_zero, sub_zero] at n
  -- divided by the largest displacement
  have sc : ∀ a, (((p' a - p a) / (R * r) : ℝ) : ℂ) * exp (θ a * I) = ((p' a - p a : ℝ) : ℂ) * exp (θ a * I) / ((R * r : ℝ) : ℂ) := fun a => by push_cast; ring
  have mn : ‖((R * r : ℝ) : ℂ)‖ = R * r := by rw [norm_real, Real.norm_of_nonneg m0.le]
  have q1 : 5 / 2 * (R * r ^ 2) / (R * r) = 5 / 2 * r := by field_simp
  refine parallel_three (s := fun a => (p' a - p a) / (R * r)) r0.le r1 (fun a => ?_) (c := c) ?_ ?_ ?_ hjk par
  · rw [abs_div, abs_of_pos m0, div_le_one m0]; exact sle a
  · rw [abs_div, abs_of_pos m0, hc, div_self m0.ne']
  · simp only [sc]
    rw [show N₁ (fun a => ((p' a - p a : ℝ) : ℂ) * exp (θ a * I) / ((R * r : ℝ) : ℂ)) = N₁ (fun a => ((p' a - p a : ℝ) : ℂ) * exp (θ a * I)) / ((R * r : ℝ) : ℂ) by unfold N₁; ring, norm_div, mn, ← q1]
    exact div_le_div_of_nonneg_right n.1 m0.le
  · simp only [sc]
    rw [show N₂ (fun a => ((p' a - p a : ℝ) : ℂ) * exp (θ a * I) / ((R * r : ℝ) : ℂ)) = N₂ (fun a => ((p' a - p a : ℝ) : ℂ) * exp (θ a * I)) / ((R * r : ℝ) : ℂ) by unfold N₂; ring, norm_div, mn, ← q1]
    exact div_le_div_of_nonneg_right n.2 m0.le

/-- **THEOREM B, with constants.** Four curves of unit speed with `1/R`-Lipschitz tangents (closed or not, simple or not, one curve four times is allowed); `0 < δ`, `400√(δ/R) ≤ 1`, that is `δ ≤ R/160000`. Four points
`γ_k(p_k(t))` move continuously, `t` in an interval `J`. (i) At each time they are within `δ` of the corners of some square, **of any size, one point allowed**. (iii) At no time three of the four rotated tangents agree up to
`80√(δ/R)` (the sine of the angle between any two of the three). Then the tangents at the four points turn by the same angle, up to less than `180°`. *Nothing is assumed about exact squares nearby, and no lower bound for the size.* -/
theorem theorem_B' {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (small : 400 * √(δ / R) ≤ 1) {γ γ' : Fin 4 → ℝ → ℂ} (hγ : ∀ k x, HasDerivAt (γ k) (γ' k x) x) (unit : ∀ k x, ‖γ' k x‖ = 1)
    (curv : ∀ k x y, ‖γ' k x - γ' k y‖ ≤ |x - y| / R) {J : Set ℝ} (hJ : J.OrdConnected) {p θ : Fin 4 → ℝ → ℝ} (hp : ∀ k, ContinuousOn (p k) J) (hθc : ∀ k, ContinuousOn (θ k) J)
    (hθ : ∀ t ∈ J, ∀ k, IsAngle (θ k t) (γ' k (p k t))) (near : ∀ t ∈ J, ∃ q, IsSquare4 q ∧ ∀ k, ‖γ k (p k t) - q k‖ ≤ δ) (h3 : ∀ t ∈ J, ∀ l, ¬ Tri (80 * √(δ / R)) (psi fun k => θ k t) l) (j k : Fin 4) :
    ∀ t ∈ J, ∀ t' ∈ J, |(θ j t - θ j t') - (θ k t - θ k t')| < Real.pi := by
  set r := √(δ / R) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r1 : r ≤ 1 / 400 := by linarith
  have r2 : δ = R * r ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  have ang : ∀ t ∈ J, ∀ k, γ' k (p k t) = exp (θ k t * I) := fun t ht k => by have := hθ t ht k; rwa [IsAngle, unit, ofReal_one, one_mul] at this
  by_cases hjk : j = k
  · intro t _ t' _; subst hjk; simpa using Real.pi_pos
  by_cases par : ∃ t ∈ J, Real.sin (psi (fun k => θ k t) j - psi (fun k => θ k t) k) = 0
  · obtain ⟨t₀, h₀, par⟩ := par
    -- no parameter ever gets as far as `√(δR)`
    have stay : ∀ t ∈ J, ‖(fun k => p k t) - fun k => p k t₀‖ ≤ R * r := by
      intro t ht
      by_contra! c
      have cont : ContinuousOn (fun t => ‖(fun k => p k t) - fun k => p k t₀‖) J := ((continuousOn_pi.2 hp).sub continuousOn_const).norm
      obtain ⟨t', ht', e⟩ := hJ.isPreconnected.intermediate_value h₀ ht cont (show R * r ∈ Icc _ _ from ⟨by simpa using (by positivity : 0 ≤ R * r), c.le⟩)
      obtain ⟨q, q1, q2⟩ := near t₀ h₀
      obtain ⟨q', q1', q2'⟩ := near t' ht'
      rw [r2] at q2 q2'
      obtain ⟨l, hl⟩ := step_square hR r0 r1 hγ curv (p := fun k => p k t₀) (p' := fun k => p k t') (θ := fun k => θ k t₀) (ang t₀ h₀) q1 q1' q2 q2' e hjk par
      exact h3 t₀ h₀ l hl
    have turn : ∀ l, ∀ t ∈ J, |θ l t - θ l t₀| ≤ Real.pi / 2 * r := fun l => angle_stays hJ (hθc l) h₀ (by linarith) fun t ht => by
      rw [← ang t ht, ← ang t₀ h₀]
      refine (curv l _ _).trans ?_
      rw [div_le_iff₀ hR, mul_comm r]
      exact (norm_le_pi_norm ((fun k => p k t) - fun k => p k t₀) l).trans (stay t ht)
    intro t ht t' ht'
    have a := abs_le.1 (turn j t ht)
    have b := abs_le.1 (turn j t' ht')
    have c := abs_le.1 (turn k t ht)
    have d := abs_le.1 (turn k t' ht')
    have e : Real.pi / 2 * r ≤ Real.pi / 2 * (1 / 400) := mul_le_mul_of_nonneg_left r1 (by linarith [Real.pi_pos])
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  · push Not at par
    have c : ContinuousOn (fun s => psi (fun k => θ k s) j - psi (fun k => θ k s) k) J := ((hθc j).sub continuousOn_const).sub ((hθc k).sub continuousOn_const)
    intro t ht t' ht'
    have := change_lt_pi hJ c (Or.inl par) t ht t' ht'
    convert this using 2; simp only [psi]; ring

end Gap.ParW344

