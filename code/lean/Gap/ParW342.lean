import Mathlib
import Gap.ParW341

/-!
# ParW342: approximate squares on curves

Paper: "The turning of a curve along a moving square", Lemma 14 and a part of the proof of Theorem 15.

* `form_near` (Lemma 14): four points within `δ` of a square lie on pieces of curve whose chords have the direction `θ_k` up to `η`,
  within arc length `ρ`. If no exact square is reached by moving each point by at most `ρ` along its curve, then `|D| ≤ 32(η + δ/ρ)`. With
  `ρ = √(δR)` and `η = √(δ/R)` this is `64 √(δ/R)`; the paper has the constant 24.
* `square_of_lower`: an exact square next to an approximate one, by the contraction principle. The paper uses the degree of a map.
* `NearSquares`: a finite sequence of quadruples on four `C¹` curves, each within `δ` of a square. `NearSquares.form`: the bound for `|D|` at each time.
  `NearSquares.equal_turns`: equal turns if each step changes the angles by less than `σ²/8`. `ParW343` removes this condition on the steps.
-/

namespace Gap.ParW342

open Complex Set Filter Topology
open Gap.ParW340 (IsSquare4)

variable {γ : ℝ → ℂ} {L b w : ℝ} {f g : ℝ → ℝ}

variable {X : Type*} [TopologicalSpace X] {c : Fin 4 → X → ℂ}

/-! ## An approximate square on nearly straight pieces of curve without an exact square nearby -/

open Gap.ParW340 (mot N₁ N₂ N_zero_iff_square harm psi Adm harm_quant adm_of_N Dprint harm_eq_D Tri Dirs)
open Gap.ParW341 (dirL N_sub N_le harm_le_two)

/-- **Straight pieces of curve.** Within `ρ` of the parameters `p_k` every chord of the piece of curve `γ_k` is, up to the factor `η`, the chord of the line in the direction `θ_k` run through with speed 1. -/
def Straight (ρ η : ℝ) (γ : Fin 4 → ℝ → ℂ) (p θ : Fin 4 → ℝ) : Prop :=
  ∀ k (x y : ℝ), |x| ≤ ρ → |y| ≤ ρ → ‖(γ k (p k + x) - γ k (p k + y)) - (x - y : ℝ) * exp (θ k * I)‖ ≤ η * |x - y|

/-- `C¹` pieces of curve of about unit speed whose derivative stays within `η` of `e^{iθ_k}` are straight. -/
theorem straight_of_deriv {ρ η : ℝ} {γ γ' : Fin 4 → ℝ → ℂ} {p θ : Fin 4 → ℝ} (hγ : ∀ k x, HasDerivAt (γ k) (γ' k x) x) (h : ∀ k x, |x - p k| ≤ ρ → ‖γ' k x - exp (θ k * I)‖ ≤ η) : Straight ρ η γ p θ := by
  intro k x y hx hy
  have h := (convex_Icc (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => γ k (p k + x) - (x : ℂ) * exp (θ k * I)) (f' := fun x => γ' k (p k + x) - exp (θ k * I)) (C := η)
    (fun x _ => (((hγ k (p k + x)).comp_const_add (p k) x).sub (by simpa using (hasDerivAt_id x).ofReal_comp.mul_const (exp (θ k * I)))).hasDerivWithinAt)
    (fun x hx => h k _ (by rw [add_sub_cancel_left]; exact abs_le.2 hx)) (abs_le.1 hy) (abs_le.1 hx)
  rw [Real.norm_eq_abs] at h
  convert h using 2
  push_cast; ring

/-- **An exact square next to an approximate square, on straight pieces of curve** (contraction principle). If `|N(x_k e^{iθ_k})| ≥ m·max|x_k|` for all real `x`, and
`η + δ/ρ ≤ m`, four points within `δ` of a square can be moved by at most `ρ` along the pieces of curve into an exact square. -/
theorem square_of_lower {ρ η δ m : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (m0 : 0 < m) {γ : Fin 4 → ℝ → ℂ} {p θ : Fin 4 → ℝ} (st : Straight ρ η γ p θ) {q : Fin 4 → ℂ} (hq : IsSquare4 q)
    (hd : ∀ k, ‖γ k (p k) - q k‖ ≤ δ) (low : ∀ x : Fin 4 → ℝ, m * ‖x‖ ≤ ‖dirL θ x‖) (hm : η + δ / ρ ≤ m) : ∃ u : Fin 4 → ℝ, (∀ k, |u k - p k| ≤ ρ) ∧ IsSquare4 fun k => γ k (u k) := by
  have inj : Function.Injective (dirL θ) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have := low x
    rw [hx, norm_zero] at this
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this m0) (norm_nonneg _))
  have sur : Function.Surjective (dirL θ) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 inj
  choose g hg using sur
  let A : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ := LinearMap.toContinuousLinearMap (dirL θ)
  let B : A.NonlinearRightInverse := ⟨g, ⟨m⁻¹, by positivity⟩, fun y => by
    have := low (g y)
    rw [hg] at this
    show ‖g y‖ ≤ m⁻¹ * ‖y‖
    rw [← div_eq_inv_mul, le_div_iff₀ m0]; linarith, hg⟩
  let F : (Fin 4 → ℝ) → ℂ × ℂ := fun x => (N₁ fun k => γ k (p k + x k), N₂ fun k => γ k (p k + x k))
  have app : ApproximatesLinearOn F A (Metric.closedBall 0 ρ) ⟨η, hη⟩ := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    have b : ∀ k, ‖(γ k (p k + x k) - γ k (p k + y k)) - (x k - y k : ℝ) * exp (θ k * I)‖ ≤ η * ‖x - y‖ := fun k =>
      (st k _ _ ((norm_le_pi_norm x k).trans hx) ((norm_le_pi_norm y k).trans hy)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) k) hη)
    have e : F x - F y - A (x - y) = (N₁ fun k => (γ k (p k + x k) - γ k (p k + y k)) - (x k - y k : ℝ) * exp (θ k * I), N₂ fun k => (γ k (p k + x k) - γ k (p k + y k)) - (x k - y k : ℝ) * exp (θ k * I)) := by
      show ((_, _) : ℂ × ℂ) - (_, _) - (_, _) = _
      ext1
      · rw [(N_sub _ _).1, (N_sub _ _).1]; rfl
      · rw [(N_sub _ _).2, (N_sub _ _).2]; rfl
    rw [e]
    exact max_le (N_le b).1 (N_le b).2
  have sur := app.surjOn_closedBall_of_nonlinearRightInverse B hρ.le subset_rfl
  have z : (0 : ℂ × ℂ) ∈ Metric.closedBall (F 0) ((((⟨m⁻¹, by positivity⟩ : NNReal) : ℝ)⁻¹ - (⟨η, hη⟩ : NNReal)) * ρ) := by
    show dist (0 : ℂ × ℂ) (F 0) ≤ (m⁻¹⁻¹ - η) * ρ
    rw [inv_inv, dist_zero_left]
    have n := (N_zero_iff_square q).2 hq
    have e : F 0 = (N₁ fun k => γ k (p k) - q k, N₂ fun k => γ k (p k) - q k) := by
      rw [(N_sub _ _).1, (N_sub _ _).2, n.1, n.2, sub_zero, sub_zero]; simp [F]
    rw [e]
    have : δ ≤ (m - η) * ρ := (div_le_iff₀ hρ).1 (by linarith)
    exact (max_le (N_le hd).1 (N_le hd).2).trans this
  obtain ⟨x, hx, e⟩ := sur z
  rw [mem_closedBall_zero_iff] at hx
  exact ⟨fun k => p k + x k, fun k => by rw [add_sub_cancel_left]; exact (norm_le_pi_norm x k).trans hx, (N_zero_iff_square _).1 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩

/-- **A motion of the square.** Four points within `δ` of a square, on pieces of curve that are `(ρ, η)`-straight there; no exact square can be reached by moving each point by at most `ρ` along its piece of curve. Then the square has an
admissible motion with error `κ = 4(η + δ/ρ)` (if this is `≤ 1/2`). -/
theorem lemma_R3 {ρ η δ : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ) {γ : Fin 4 → ℝ → ℂ} {p θ : Fin 4 → ℝ} (st : Straight ρ η γ p θ) {q : Fin 4 → ℂ} (hq : IsSquare4 q)
    (hd : ∀ k, ‖γ k (p k) - q k‖ ≤ δ) (nosq : ∀ u : Fin 4 → ℝ, (∀ k, |u k - p k| ≤ ρ) → ¬ IsSquare4 fun k => γ k (u k)) (small : η + δ / ρ ≤ 1 / 8) :
    ∃ T V, Adm (4 * (η + δ / ρ)) (fun k => exp (θ k * I)) T V := by
  have m0 : 0 < η + δ / ρ := by positivity
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℝ, ‖dirL θ x‖ < (η + δ / ρ) * ‖x‖ := by
    by_contra! low
    obtain ⟨u, h1, h2⟩ := square_of_lower hρ hη m0 st hq hd low le_rfl
    exact nosq u h1 h2
  have n0 : 0 < ‖x‖ := by
    by_contra! c
    have := norm_nonneg (dirL θ x)
    nlinarith
  set y := ‖x‖⁻¹ • x with hy
  have c' : ‖dirL θ y‖ < η + δ / ρ := by
    rw [hy, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ n0]; linarith
  obtain ⟨j, hj⟩ : ∃ j, ‖y j‖ = 1 := by
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => ‖x i‖
    refine ⟨j, ?_⟩
    have : ‖x‖ = ‖x j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) (norm_le_pi_norm x j)
    rw [hy, Pi.smul_apply, norm_smul, norm_inv, norm_norm, ← this, inv_mul_cancel₀ n0.ne']
  have a1 : ‖N₁ fun k => y k * exp (θ k * I)‖ ≤ ‖dirL θ y‖ := norm_fst_le (dirL θ y)
  have a2 : ‖N₂ fun k => y k * exp (θ k * I)‖ ≤ ‖dirL θ y‖ := norm_snd_le (dirL θ y)
  obtain ⟨T, V, A⟩ := adm_of_N (τ := fun k => exp (θ k * I)) (t := y) (σ := 2 * (η + δ / ρ)) (by linarith) (by linarith) j (by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, hj])
  exact ⟨T, V, by rwa [show 4 * (η + δ / ρ) = 2 * (2 * (η + δ / ρ)) by ring]⟩

/-- **The relation of the four directions for an approximate square:** under the hypotheses of `lemma_R3` (Lemma 14) the form `D` is `≤ 32(η + δ/ρ)`. -/
theorem form_near {ρ η δ : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ) {γ : Fin 4 → ℝ → ℂ} {p θ : Fin 4 → ℝ} (st : Straight ρ η γ p θ) {q : Fin 4 → ℂ} (hq : IsSquare4 q)
    (hd : ∀ k, ‖γ k (p k) - q k‖ ≤ δ) (nosq : ∀ u : Fin 4 → ℝ, (∀ k, |u k - p k| ≤ ρ) → ¬ IsSquare4 fun k => γ k (u k)) : |Dprint θ| ≤ 32 * (η + δ / ρ) := by
  rw [← harm_eq_D]
  rcases le_or_gt (η + δ / ρ) (1 / 8) with h | h
  · obtain ⟨T, V, A⟩ := lemma_R3 hρ hη hδ st hq hd nosq h
    linarith [harm_quant A (by linarith)]
  · linarith [harm_le_two (psi θ)]

/-! ## Equal turns for quadruples that move in steps on curves -/

/-- **A sequence of approximate squares on four curves of class `C¹`** (one curve four times is allowed; closed or not, crossings allowed). Times `0, …, N`; corner `k` sits at `γ_k(t_k(i))`. `γ_k` has unit speed and `Θ_k` is a
continuous angle of its tangent, a function of the place on the curve. `straight`: within `ρ` of a corner, along the piece of curve, the tangent changes by at most `η`. `near`: the corners are within `δ` of a square with
diagonal `≥ 2f`, `f > ρ + δ`. `nosq`: no exact square of positive size is reached by moving the corners by at most `ρ` along their pieces of curve. -/
structure NearSquares (N : ℕ) (ρ η δ f : ℝ) (γ γ' : Fin 4 → ℝ → ℂ) (Θ : Fin 4 → ℝ → ℝ) (t : Fin 4 → ℕ → ℝ) : Prop where
  rho : 0 < ρ
  eta : 0 ≤ η
  del : 0 < δ
  size : ρ + δ < f
  deriv : ∀ k x, HasDerivAt (γ k) (γ' k x) x
  angle : ∀ k x, γ' k x = exp (Θ k x * I)
  angle_cont : ∀ k, Continuous (Θ k)
  straight : ∀ i ≤ N, ∀ k x, |x - t k i| ≤ ρ → ‖γ' k x - γ' k (t k i)‖ ≤ η
  near : ∀ i ≤ N, ∃ q, IsSquare4 q ∧ 2 * f ≤ ‖q 2 - q 0‖ ∧ ∀ k, ‖γ k (t k i) - q k‖ ≤ δ
  nosq : ∀ i ≤ N, ∀ u : Fin 4 → ℝ, (∀ k, |u k - t k i| ≤ ρ) → (IsSquare4 fun k => γ k (u k)) → γ 0 (u 0) = γ 2 (u 2)

namespace NearSquares

variable {N : ℕ} {ρ η δ f σ ε : ℝ} {γ γ' : Fin 4 → ℝ → ℂ} {Θ : Fin 4 → ℝ → ℝ} {t : Fin 4 → ℕ → ℝ}

lemma strands (S : NearSquares N ρ η δ f γ γ' Θ t) {i : ℕ} (hi : i ≤ N) : Straight ρ η γ (fun k => t k i) (fun k => Θ k (t k i)) :=
  straight_of_deriv S.deriv fun k x hx => by rw [← S.angle]; exact S.straight i hi k x hx

lemma no_square (S : NearSquares N ρ η δ f γ γ' Θ t) {i : ℕ} (hi : i ≤ N) (u : Fin 4 → ℝ) (hu : ∀ k, |u k - t k i| ≤ ρ) : ¬ IsSquare4 fun k => γ k (u k) := by
  intro h
  obtain ⟨q, -, q2, q3⟩ := S.near i hi
  have same := S.nosq i hi u hu h
  have lip : ∀ k, ‖γ k (u k) - γ k (t k i)‖ ≤ ρ := fun k => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ k) (f' := γ' k) (C := 1) (fun x _ => (S.deriv k x).hasDerivWithinAt)
      (fun x _ => by rw [S.angle, norm_exp_ofReal_mul_I]) (mem_univ (t k i)) (mem_univ (u k))
    rw [one_mul, Real.norm_eq_abs] at this
    exact this.trans (hu k)
  have a : ∀ k, ‖γ k (u k) - q k‖ ≤ ρ + δ := fun k => by simpa using (norm_add_le (γ k (u k) - γ k (t k i)) (γ k (t k i) - q k)).trans (add_le_add (lip k) (q3 k))
  have : ‖q 2 - q 0‖ ≤ ‖γ 0 (u 0) - q 0‖ + ‖γ 2 (u 2) - q 2‖ := by
    rw [show q 2 - q 0 = (γ 0 (u 0) - q 0) - (γ 2 (u 2) - q 2) by rw [same]; ring]; exact norm_sub_le _ _
  linarith [a 0, a 2, S.size]

/-- **The form `D` at every time:** `|D| ≤ 32(η + δ/ρ)`. -/
theorem form (S : NearSquares N ρ η δ f γ γ' Θ t) {i : ℕ} (hi : i ≤ N) : |Dprint fun k => Θ k (t k i)| ≤ 32 * (η + δ / ρ) := by
  obtain ⟨q, q1, -, q3⟩ := S.near i hi
  exact form_near S.rho S.eta S.del (S.strands hi) q1 q3 (S.no_square hi)

/-- **The hypotheses `Dirs` of ParW340 hold** with `H = 32(η + δ/ρ)`; only the bound `ε` for one step remains a hypothesis. -/
theorem dirs (S : NearSquares N ρ η δ f γ γ' Θ t) (step : ∀ i < N, ∀ k, |Θ k (t k (i + 1)) - Θ k (t k i)| < ε) : Dirs N (32 * (η + δ / ρ)) ε fun k i => Θ k (t k i) :=
  ⟨fun _ hi => S.form hi, step⟩

/-- **A small step along the piece of curve turns the tangent little:** if corner `k` moves by at most `ρ` along its curve, the angle changes by at most `(π/2)·η`, `η < 2`. For such steps nothing remains to be assumed. -/
theorem small_step (S : NearSquares N ρ η δ f γ γ' Θ t) (h2 : η < 2) {i : ℕ} (hi : i ≤ N) {k : Fin 4} {x : ℝ} (hx : |x - t k i| ≤ ρ) : |Θ k x - Θ k (t k i)| ≤ Real.pi / 2 * η := by
  set p := t k i
  have chord : ∀ y, |y - p| ≤ ρ → 2 * |Real.sin ((Θ k y - Θ k p) / 2)| ≤ η := fun y hy => by
    have := S.straight i hi k y hy
    rw [S.angle, S.angle] at this
    have e : exp (Θ k y * I) - exp (Θ k p * I) = exp (Θ k p * I) * (exp ((Θ k y - Θ k p : ℝ) * I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul, mul_comm ((_ : ℝ) : ℂ) I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two] at this
    exact this
  have lt : |Θ k x - Θ k p| < Real.pi := by
    by_contra! c
    have cont : ContinuousOn (fun y => |Θ k y - Θ k p|) (Metric.closedBall p ρ) := ((S.angle_cont k).sub continuous_const).abs.continuousOn
    obtain ⟨y, hy, e⟩ := (convex_closedBall p ρ).isPreconnected.intermediate_value (Metric.mem_closedBall_self S.rho.le) (show x ∈ Metric.closedBall p ρ by rwa [Metric.mem_closedBall, Real.dist_eq]) cont
      (show Real.pi ∈ Icc |Θ k p - Θ k p| |Θ k x - Θ k p| from ⟨by simpa using Real.pi_pos.le, c⟩)
    have h := chord y (by rwa [Metric.mem_closedBall, Real.dist_eq] at hy)
    have : |Real.sin ((Θ k y - Θ k p) / 2)| = 1 := by
      have e' : |Θ k y - Θ k p| = Real.pi := e
      rcases abs_choice (Θ k y - Θ k p) with a | a <;> rw [a] at e'
      · rw [e', Real.sin_pi_div_two, abs_one]
      · rw [show (Θ k y - Θ k p) / 2 = -(Real.pi / 2) by linarith, Real.sin_neg, Real.sin_pi_div_two, abs_neg, abs_one]
    linarith
  have h := chord x hx
  have j := Real.mul_abs_le_abs_sin (x := (Θ k x - Θ k p) / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at j
  have : 2 / Real.pi * (|Θ k x - Θ k p| / 2) * Real.pi = |Θ k x - Θ k p| := by field_simp
  nlinarith [Real.pi_pos]

lemma steps (S : NearSquares N ρ η δ f γ γ' Θ t) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hH : 128 * (η + δ / ρ) ≤ σ ^ 2)
    (step : ∀ i < N, ∀ k, |t k (i + 1) - t k i| ≤ ρ ∨ |Θ k (t k (i + 1)) - Θ k (t k i)| < σ ^ 2 / 8) : ∀ i < N, ∀ k, |Θ k (t k (i + 1)) - Θ k (t k i)| < σ ^ 2 / 8 := by
  intro i hi k
  rcases step i hi k with h | h
  · have d : 0 < δ / ρ := div_pos S.del S.rho
    have := S.small_step (by nlinarith) hi.le h
    nlinarith [Real.pi_lt_four, S.eta, Real.pi_pos, sq_pos_of_pos hσ]
  · exact h

/-- **EQUAL TURNS FOR QUADRUPLES ON CURVES.** A sequence of approximate squares on `C¹` curves, `128(η + δ/ρ) ≤ σ² ≤ 1/4`. In each step every corner moves by at most `ρ` along its curve, or it jumps and the
angle of the tangent changes by less than `σ²/8` (`step`; for jumps see ParW343). As long as no three of the four rotated tangents agree up to `σ`, each difference of two of the four angles changes by less
than `180°`, however long the sequence is. -/
theorem equal_turns (S : NearSquares N ρ η δ f γ γ' Θ t) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hH : 128 * (η + δ / ρ) ≤ σ ^ 2)
    (step : ∀ i < N, ∀ k, |t k (i + 1) - t k i| ≤ ρ ∨ |Θ k (t k (i + 1)) - Θ k (t k i)| < σ ^ 2 / 8) {a b : ℕ} (hb : b ≤ N)
    (h3 : ∀ i, a ≤ i → i ≤ b → ∀ l, ¬ Tri σ (psi fun k => Θ k (t k i)) l) (j k : Fin 4) {s s' : ℕ} (hs : a ≤ s ∧ s ≤ b) (hs' : a ≤ s' ∧ s' ≤ b) :
    |(Θ j (t j s) - Θ k (t k s)) - (Θ j (t j s') - Θ k (t k s'))| < Real.pi :=
  (S.dirs (S.steps hσ hσ1 hH step)).equal_turns hσ hσ1 (by linarith) le_rfl hb h3 j k hs hs'

end NearSquares

end Gap.ParW342

