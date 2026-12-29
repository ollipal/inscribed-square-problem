import Mathlib
import Gap.TurnsBasic

/-!
# ParW340: motions of a square and four directions

Paper: "The turning of a curve along a moving square", Section 2. Here the corners have the numbers `0, 1, 2, 3`, the angle of
the tangent at corner `k` is `θ_k` (or `t_k`), and `φ_k` is the angle of the rotated tangent, `θ_k` minus `k·45°`.

* `mot T V k = T + a_k V`: the velocity of corner `k` when the square moves with `T` = velocity of the centre and `V` = derivative of the vector from the centre to corner `0`.
  `N_zero_iff`, `N_zero_iff_square`: the linear form `N` vanishes exactly on such quadruples, that is, exactly on the corners of
  squares in this order and on four equal points.
* `pair_key`: the inscribed angle as an identity, `Im(w_j · conj w_k · e^{-iα_jk}) = (|V|² - |T|²) · sin α_jk`.
* `harm`: the form `D = sin(φ₁ - φ₂) sin(φ₃ - φ₄) + sin(φ₂ - φ₃) sin(φ₄ - φ₁)`. `harm_quant`: if each velocity is within `κ ≤ 1/2`
  of the line of its tangent, `|D| ≤ 8κ`.
* `third`, `two_three` (Lemma 5): if two rotated tangents are parallel, three are; up to `η ≤ 1/2`, three agree up to `η + √(H + 2η)`, where
  `H` is a bound for `|D|`. The paper has `ε + s` where the formal proof has `ε + 2s`.
* `Dirs.equal_turns`: for a finite sequence of four directions with `|D| ≤ H ≤ ρ²/4` and small steps, the four turnings agree up to
  less than `180°` as long as no three rotated tangents agree up to `ρ`. It is used for Theorem 15.
-/

namespace Gap.ParW340

open Complex Set
open Gap.Corners (z z_norm z_add chord_key)

/-! ## The form `N` and the motions of an exact square -/

/-- The motion `w_k = T + a_k V` of the square with corners `a_k = i^{k−1}` (here `z k`, `k = 0, …, 3`). -/
noncomputable def mot (T V : ℂ) (k : Fin 4) : ℂ := T + z k * V

/-- First component of `N`: Fourier component of period 2. -/
noncomputable def N₁ (w : Fin 4 → ℂ) : ℂ := (w 0 - w 1 + w 2 - w 3) / 4
/-- Second component of `N`: Fourier component of frequency 3. -/
noncomputable def N₂ (w : Fin 4 → ℂ) : ℂ := (w 0 + I * w 1 - w 2 - I * w 3) / 4
/-- The centre. -/
noncomputable def cen (w : Fin 4 → ℂ) : ℂ := (w 0 + w 1 + w 2 + w 3) / 4
/-- The component of frequency 1. -/
noncomputable def vec (w : Fin 4 → ℂ) : ℂ := (w 0 - I * w 1 - w 2 + I * w 3) / 4

/-- **Four points in this order are the corners of a square (counter-clockwise), or one point:** each side is the one before it, turned by 90°. -/
def IsSquare4 (w : Fin 4 → ℂ) : Prop := ∀ k, w (k + 2) - w (k + 1) = I * (w (k + 1) - w k)

lemma z0 : z 0 = 1 := by simp [z]
lemma z1 : z 1 = I := by simp [z]
lemma z2 : z 2 = -1 := by simp [z]
lemma z3 : z 3 = -I := by simp [z, I_pow_three]

/-- The Fourier decomposition of a quadruple. -/
theorem fourier (w : Fin 4 → ℂ) (k : Fin 4) : w k = mot (cen w) (vec w) k + (-1) ^ (k : ℕ) * N₁ w + (starRingEnd ℂ) (z k) * N₂ w := by
  fin_cases k
  · simp [mot, cen, vec, N₁, N₂, z0]; ring
  · simp [mot, cen, vec, N₁, N₂, z1]; linear_combination (w 1 - w 3) / 2 * I_sq
  · simp [mot, cen, vec, N₁, N₂, z2]; ring
  · simp [mot, cen, vec, N₁, N₂, z3]; linear_combination (w 3 - w 1) / 2 * I_sq

theorem N₁_mot (T V : ℂ) : N₁ (mot T V) = 0 := by simp [N₁, mot, z0, z1, z2, z3]; ring
theorem N₂_mot (T V : ℂ) : N₂ (mot T V) = 0 := by simp [N₂, mot, z0, z1, z2, z3]; linear_combination (2 * V) * I_sq

/-- **`N(w) = 0` exactly for `w_k = T + a_k V`.** -/
theorem N_zero_iff (w : Fin 4 → ℂ) : (N₁ w = 0 ∧ N₂ w = 0) ↔ ∃ T V, w = mot T V := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨cen w, vec w, funext fun k => by rw [fourier w k, h1, h2]; simp⟩
  · rintro ⟨T, V, rfl⟩
    exact ⟨N₁_mot T V, N₂_mot T V⟩

/-- **`N(w) = 0` exactly for the corners of a square in this order, or one point.** -/
theorem N_zero_iff_square (w : Fin 4 → ℂ) : (N₁ w = 0 ∧ N₂ w = 0) ↔ IsSquare4 w := by
  constructor
  · rw [N_zero_iff]
    rintro ⟨T, V, rfl⟩ k
    fin_cases k <;> simp [mot, z0, z1, z2, z3] <;> ring_nf <;> simp <;> ring
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [zero_add, show (1 : Fin 4) + 2 = 3 from rfl, show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 2 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl] at h0 h1 h2
    unfold N₁ N₂
    constructor
    · linear_combination (1 - I) / 8 * (h0 + h2) + (w 0 - w 1 + w 2 - w 3) / 8 * I_sq
    · linear_combination (h1 + h2) / 4

/-- `|N|` controls the distance to the exact squares. -/
theorem dist_square (w : Fin 4 → ℂ) (k : Fin 4) : ‖w k - mot (cen w) (vec w) k‖ ≤ ‖N₁ w‖ + ‖N₂ w‖ := by
  have : w k - mot (cen w) (vec w) k = (-1) ^ (k : ℕ) * N₁ w + (starRingEnd ℂ) (z k) * N₂ w := by
    conv_lhs => rw [fourier w k]
    ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, z_norm]; simp

/-! ## Uniqueness of the motion off the circumcircle -/

/-- **An admissible motion** for the four directions `τ_k`, with error `κ`: normed, and each `w_k` is within `κ` of a real multiple of `τ_k`. -/
structure Adm (κ : ℝ) (τ : Fin 4 → ℂ) (T V : ℂ) : Prop where
  normed : ‖T‖ ^ 2 + ‖V‖ ^ 2 = 1
  near : ∀ k, ∃ t : ℝ, ‖mot T V k - t * τ k‖ ≤ κ

/-- **From small `N` to a motion:** real `t_k`, not all small, for which `(t_kτ_k)` has small `N`, give an admissible motion: `T`, `V` are the centre and the vector of `(t_kτ_k)`, normed. -/
theorem adm_of_N {τ : Fin 4 → ℂ} {t : Fin 4 → ℝ} {σ : ℝ} (hσ : ‖N₁ fun k => t k * τ k‖ + ‖N₂ fun k => t k * τ k‖ ≤ σ) (hσ' : σ ≤ 1 / 4) (j : Fin 4) (hj : 1 ≤ ‖(t j * τ j : ℂ)‖) :
    ∃ T V, Adm (2 * σ) τ T V := by
  set w : Fin 4 → ℂ := fun k => t k * τ k with hw
  have D := fun k => (dist_square w k).trans hσ
  set T := cen w
  set V := vec w
  have b : 3 / 4 ≤ ‖T‖ + ‖V‖ := by
    have h1 : ‖mot T V j‖ ≤ ‖T‖ + ‖V‖ := (norm_add_le _ _).trans (by rw [norm_mul, z_norm, one_mul])
    have h2 : ‖w j‖ ≤ ‖w j - mot T V j‖ + ‖mot T V j‖ := by simpa using norm_add_le (w j - mot T V j) (mot T V j)
    have h3 : 1 ≤ ‖w j‖ := hj
    linarith [D j]
  set n := √(‖T‖ ^ 2 + ‖V‖ ^ 2) with hn
  have n2 : n ^ 2 = ‖T‖ ^ 2 + ‖V‖ ^ 2 := Real.sq_sqrt (by positivity)
  have n1 : 1 / 2 ≤ n := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖T‖ - ‖V‖)])
  have n0 : 0 < n := by linarith
  have nn : ‖((n⁻¹ : ℝ) : ℂ)‖ = n⁻¹ := by rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨((n⁻¹ : ℝ) : ℂ) * T, ((n⁻¹ : ℝ) : ℂ) * V, ?_, fun k => ⟨n⁻¹ * t k, ?_⟩⟩
  · rw [norm_mul, norm_mul, nn, mul_pow, mul_pow, ← mul_add, ← n2]; field_simp
  · have : mot (((n⁻¹ : ℝ) : ℂ) * T) (((n⁻¹ : ℝ) : ℂ) * V) k - ((n⁻¹ * t k : ℝ) : ℂ) * τ k = ((n⁻¹ : ℝ) : ℂ) * -(w k - mot T V k) := by
      simp only [mot, hw]; push_cast; ring
    rw [this, norm_mul, nn, norm_neg, inv_mul_le_iff₀ n0]
    have := D k
    have := norm_nonneg (w k - mot T V k)
    nlinarith

/-! ## The inscribed angle, for two corners -/

/-- `α_jk`, the constant direction of `(a_j − P)/(a_k − P)` for `P` on the unit circle: `(j − k)·45°`, so `±45°` for neighbours and `90°` for opposite corners, mod `π`. -/
noncomputable def al (j k : Fin 4) : ℝ := ((j - k : Fin 4) : ℕ) * (Real.pi / 4)

/-- `e^{iα_jk}`. -/
noncomputable def om (j k : Fin 4) : ℂ := exp (al j k * I)

lemma om_norm (j k : Fin 4) : ‖om j k‖ = 1 := norm_exp_ofReal_mul_I _
lemma om_im (j k : Fin 4) : (om j k).im = Real.sin (al j k) := exp_ofReal_mul_I_im _

lemma om_sq (j k : Fin 4) : z j = z k * om j k ^ 2 := by
  have h : om j k ^ 2 = z (j - k) := by
    have i : exp ((Real.pi / 2 : ℝ) * I) = I := by rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]; simp
    rw [om, ← exp_nat_mul, z, ← i, ← exp_nat_mul, i]
    congr 1; unfold al; push_cast; ring
  rw [h, ← z_add, add_sub_cancel]

/-- The size of the angle: `sin α_jk = √2/2` for neighbours. -/
lemma sin_al_next {j k : Fin 4} (h : j = k + 1 ∨ k = j + 1) : Real.sin (al j k) = √2 / 2 := by
  have e : j - k = 1 ∨ j - k = 3 := by revert h; revert j k; decide
  unfold al
  rcases e with e | e <;> rw [e]
  · simp
  · rw [show (((3 : Fin 4) : ℕ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by simp; ring, Real.sin_pi_sub, Real.sin_pi_div_four]

/-- `sin α_jk = 1` for opposite corners. -/
lemma sin_al_opp (k : Fin 4) : Real.sin (al (k + 2) k) = 1 := by
  unfold al
  rw [add_sub_cancel_left, show (((2 : Fin 4) : ℕ) : ℝ) * (Real.pi / 4) = Real.pi / 2 by simp; ring, Real.sin_pi_div_two]

lemma sin_al_ge {j k : Fin 4} (h : j ≠ k) : √2 / 2 ≤ Real.sin (al j k) := by
  have e : (j = k + 1 ∨ k = j + 1) ∨ j = k + 2 := by revert h; revert j k; decide
  rcases e with e | rfl
  · exact (sin_al_next e).ge
  · rw [sin_al_opp]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]

/-- **The inscribed angle as an identity:** `Im(w_j·conj w_k·e^{−iα_jk}) = (|V|² − |T|²)·sin α_jk`. (`V = 0` allowed.) -/
theorem pair_key (T V : ℂ) (j k : Fin 4) :
    (mot T V j * (starRingEnd ℂ) (mot T V k) * (starRingEnd ℂ) (om j k)).im = (‖V‖ ^ 2 - ‖T‖ ^ 2) * Real.sin (al j k) := by
  have h := chord_key V (-T) (z k) (om j k) (z_norm k) (om_norm j k)
  rw [← om_sq, norm_neg, om_im] at h
  rw [← h]; congr 2
  simp only [mot]; congr 1
  · ring
  · congr 1; ring

/-- `|sin y|` bounds the distance of `y` from `πℤ` from below. -/
lemma sin_le_dist (y : ℝ) (m : ℤ) : |Real.sin y| ≤ |y - m * Real.pi| := by
  have : |Real.sin y| = |Real.sin (y - m * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul]; simp
  rw [this]; exact Real.abs_sin_le_abs

/-! ## Sequences with small steps -/

/-- **Sequences with small steps:** a sequence with steps `< ε` and distance `≥ ε` from `α + πℤ` stays in one interval between two neighbouring points of `α + πℤ`, with the margin `ε`. (Times `a, …, b`.) -/
theorem one_interval {x : ℕ → ℝ} {α ε : ℝ} {a b : ℕ} (hs : ∀ i, a ≤ i → i < b → |x (i + 1) - x i| < ε)
    (hd : ∀ i, a ≤ i → i ≤ b → ∀ m : ℤ, ε ≤ |x i - (α + m * Real.pi)|) :
    ∃ m : ℤ, ∀ i, a ≤ i → i ≤ b → α + m * Real.pi + ε ≤ x i ∧ x i ≤ α + (m + 1) * Real.pi - ε := by
  have p := Real.pi_pos
  rcases lt_or_ge b a with h | h
  · exact ⟨0, fun i h1 h2 => by omega⟩
  set m := ⌊(x a - α) / Real.pi⌋
  have m1 : m * Real.pi ≤ x a - α := (le_div_iff₀ p).1 (Int.floor_le _)
  have m2 : x a - α < (m + 1) * Real.pi := (div_lt_iff₀ p).1 (Int.lt_floor_add_one _)
  -- between two neighbouring points the margin holds
  have mar : ∀ i, a ≤ i → i ≤ b → α + m * Real.pi ≤ x i → x i ≤ α + (m + 1) * Real.pi → α + m * Real.pi + ε ≤ x i ∧ x i ≤ α + (m + 1) * Real.pi - ε := by
    intro i h1 h2 h3 h4
    have k1 := hd i h1 h2 m
    have k2 := hd i h1 h2 (m + 1)
    push_cast at k2
    rw [abs_of_nonneg (by linarith)] at k1
    rw [abs_of_nonpos (by linarith)] at k2
    constructor <;> linarith
  refine ⟨m, fun i h1 => ?_⟩
  induction i, h1 using Nat.le_induction with
  | base => intro _; exact mar a le_rfl h (by linarith) (by linarith)
  | succ i hi ih =>
    intro h2
    have k := ih (by omega)
    have s := abs_lt.1 (hs i hi (by omega))
    exact mar (i + 1) (by omega) h2 (by linarith) (by linarith)

/-- **Sequences with small steps:** all differences are `< π`, however long the sequence is. -/
theorem diff_lt_pi {x : ℕ → ℝ} {α ε : ℝ} {a b : ℕ} (hε : 0 < ε) (hs : ∀ i, a ≤ i → i < b → |x (i + 1) - x i| < ε)
    (hd : ∀ i, a ≤ i → i ≤ b → ∀ m : ℤ, ε ≤ |x i - (α + m * Real.pi)|) {i j : ℕ} (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) : |x i - x j| < Real.pi := by
  obtain ⟨m, h⟩ := one_interval hs hd
  have h1 := h i hi.1 hi.2; have h2 := h j hj.1 hj.2
  rw [abs_lt]; constructor <;> linarith

/-! ## Directions of a sequence -/

lemma two_bounds : 1.4142 ≤ √2 ∧ √2 ≤ 1.4143 := ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

lemma z_dist {j k : Fin 4} (h : j ≠ k) : 1.4142 ≤ ‖z j - z k‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_apply]
  revert h; fin_cases j <;> fin_cases k <;> simp [z0, z1, z2, z3] <;> norm_num

variable {N : ℕ} {κ ε r : ℝ} {φ : Fin 4 → ℕ → ℝ} {θ : ℕ → ℝ} {T V : ℕ → ℂ}

/-! ## The relation of the four directions -/

/-- `φ_k = T_k − (k − 1)·45°`. -/
noncomputable def psi (t : Fin 4 → ℝ) (k : Fin 4) : ℝ := t k - (k : ℕ) * (Real.pi / 4)

/-- **The harmonic form** `sin(φ₁ − φ₂)·sin(φ₃ − φ₄) + sin(φ₂ − φ₃)·sin(φ₄ − φ₁)`. It is 0 exactly if the pairs `{φ₁, φ₃}`, `{φ₂, φ₄}` of lines are harmonic (or three lines agree). -/
noncomputable def harm (p : Fin 4 → ℝ) : ℝ := Real.sin (p 0 - p 1) * Real.sin (p 2 - p 3) + Real.sin (p 1 - p 2) * Real.sin (p 3 - p 0)

/-- The part of `w_k` across the direction with angle `t_k`. -/
noncomputable def across (T V : ℂ) (t : Fin 4 → ℝ) (k : Fin 4) : ℝ := (mot T V k * exp (-(t k * I))).im

/-- `√2·a·(cos, sin)(x − π/4)`-formulas. -/
lemma shift (x : ℝ) : Real.cos x = √2 / 2 * (Real.cos (x - Real.pi / 4) - Real.sin (x - Real.pi / 4)) ∧ Real.sin x = √2 / 2 * (Real.cos (x - Real.pi / 4) + Real.sin (x - Real.pi / 4)) := by
  have h := Real.cos_add (x - Real.pi / 4) (Real.pi / 4)
  have h' := Real.sin_add (x - Real.pi / 4) (Real.pi / 4)
  rw [sub_add_cancel, Real.cos_pi_div_four, Real.sin_pi_div_four] at h h'
  exact ⟨by rw [h]; ring, by rw [h']; ring⟩

/-- **The reason.** Put `A = T + V`, `B = i(V − T)`. Then `A` has the direction `φ₁`, `B` the direction `φ₃`, `A + B` the direction `φ₂` and `B − A` the direction `φ₄`. -/
lemma across_eq (T V : ℂ) (t : Fin 4 → ℝ) :
    across T V t 0 = (T + V).im * Real.cos (psi t 0) - (T + V).re * Real.sin (psi t 0) ∧
    across T V t 1 = √2 / 2 * (((T + V).im + (I * (V - T)).im) * Real.cos (psi t 1) - ((T + V).re + (I * (V - T)).re) * Real.sin (psi t 1)) ∧
    across T V t 2 = (I * (V - T)).im * Real.cos (psi t 2) - (I * (V - T)).re * Real.sin (psi t 2) ∧
    across T V t 3 = √2 / 2 * (((I * (V - T)).im - (T + V).im) * Real.cos (psi t 3) - ((I * (V - T)).re - (T + V).re) * Real.sin (psi t 3)) := by
  have g : ∀ (w : ℂ) (x : ℝ), (w * exp (-(x * I))).im = w.im * Real.cos x - w.re * Real.sin x := fun w x => by
    rw [show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]; ring
  have c2 : Real.cos (t 2) = -Real.sin (psi t 2) ∧ Real.sin (t 2) = Real.cos (psi t 2) := by
    have e : psi t 2 = t 2 - Real.pi / 2 := by simp [psi]; ring
    rw [e, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]; simp
  have c3 := shift (t 3)
  have c3' : Real.cos (t 3 - Real.pi / 4) = -Real.sin (psi t 3) ∧ Real.sin (t 3 - Real.pi / 4) = Real.cos (psi t 3) := by
    have e : psi t 3 = t 3 - Real.pi / 4 - Real.pi / 2 := by simp [psi]; ring
    rw [e, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]; simp
  have c1 := shift (t 1)
  have e1 : psi t 1 = t 1 - Real.pi / 4 := by simp [psi]
  have e0 : psi t 0 = t 0 := by simp [psi]
  rw [c3'.1, c3'.2] at c3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold across <;> rw [g]
  · rw [e0]; simp [mot, z0]
  · rw [e1, c1.1, c1.2]; simp [mot, z1]; ring
  · rw [c2.1, c2.2]; simp [mot, z2]; ring
  · rw [c3.1, c3.2]; simp [mot, z3]; ring

/-- The form times the two lengths `r`, `s` of `A`, `B` along `φ₁`, `φ₃`, in terms of the errors. -/
lemma harm_raw (T V : ℂ) (t : Fin 4 → ℝ) : ∃ r s e₁ e₂ : ℝ, r ^ 2 + s ^ 2 = 2 * (‖T‖ ^ 2 + ‖V‖ ^ 2) - across T V t 0 ^ 2 - across T V t 2 ^ 2 ∧
    |e₁| ≤ √2 * |across T V t 1| + |across T V t 0| + |across T V t 2| ∧ |e₂| ≤ √2 * |across T V t 3| + |across T V t 0| + |across T V t 2| ∧
    r * harm (psi t) = Real.sin (psi t 2 - psi t 3) * e₁ + Real.sin (psi t 1 - psi t 2) * e₂ ∧ s * harm (psi t) = Real.sin (psi t 0 - psi t 1) * e₂ - Real.sin (psi t 3 - psi t 0) * e₁ := by
  obtain ⟨h0, h1, h2, h3⟩ := across_eq T V t
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  set p := psi t
  set p0 := across T V t 0
  set p1 := across T V t 1
  set p2 := across T V t 2
  set p3 := across T V t 3
  set x := (T + V).re with hx
  set y := (T + V).im with hy
  set u := (I * (V - T)).re with hu
  set v := (I * (V - T)).im with hv
  have n : x ^ 2 + y ^ 2 + (u ^ 2 + v ^ 2) = 2 * (‖T‖ ^ 2 + ‖V‖ ^ 2) := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, hx, hy, hu, hv]; simp; ring
  have t0 := Real.sin_sq_add_cos_sq (p 0)
  have t2 := Real.sin_sq_add_cos_sq (p 2)
  have h1' : √2 * p1 = (y + v) * Real.cos (p 1) - (x + u) * Real.sin (p 1) := by rw [h1]; linear_combination ((y + v) * Real.cos (p 1) - (x + u) * Real.sin (p 1)) / 2 * q
  have h3' : √2 * p3 = (v - y) * Real.cos (p 3) - (u - x) * Real.sin (p 3) := by rw [h3]; linear_combination ((v - y) * Real.cos (p 3) - (u - x) * Real.sin (p 3)) / 2 * q
  set r := x * Real.cos (p 0) + y * Real.sin (p 0) with hr
  set s := u * Real.cos (p 2) + v * Real.sin (p 2) with hs
  have x' : x = r * Real.cos (p 0) - p0 * Real.sin (p 0) := by rw [hr, h0]; linear_combination (-x) * t0
  have y' : y = r * Real.sin (p 0) + p0 * Real.cos (p 0) := by rw [hr, h0]; linear_combination (-y) * t0
  have u' : u = s * Real.cos (p 2) - p2 * Real.sin (p 2) := by rw [hs, h2]; linear_combination (-u) * t2
  have v' : v = s * Real.sin (p 2) + p2 * Real.cos (p 2) := by rw [hs, h2]; linear_combination (-v) * t2
  have E1 : r * Real.sin (p 0 - p 1) - s * Real.sin (p 1 - p 2) = √2 * p1 - p0 * Real.cos (p 0 - p 1) - p2 * Real.cos (p 1 - p 2) := by
    rw [h1']; simp only [Real.sin_sub, Real.cos_sub]
    linear_combination (-Real.cos (p 1)) * (y' + v') + Real.sin (p 1) * (x' + u')
  have E2 : s * Real.sin (p 2 - p 3) + r * Real.sin (p 3 - p 0) = √2 * p3 - p2 * Real.cos (p 2 - p 3) + p0 * Real.cos (p 3 - p 0) := by
    rw [h3']; simp only [Real.sin_sub, Real.cos_sub]
    linear_combination (-Real.cos (p 3)) * (v' - y') + Real.sin (p 3) * (u' - x')
  have cb : ∀ a c : ℝ, |a * Real.cos c| ≤ |a| := fun a c => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have s2 : ∀ a : ℝ, |√2 * a| = √2 * |a| := fun a => by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨r, s, √2 * p1 - p0 * Real.cos (p 0 - p 1) - p2 * Real.cos (p 1 - p 2), √2 * p3 - p2 * Real.cos (p 2 - p 3) + p0 * Real.cos (p 3 - p 0), ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · rw [← E1, ← E2]; unfold harm; ring
  · rw [← E1, ← E2]; unfold harm; ring
  · rw [← n, hr, hs, h0, h2]; linear_combination (x ^ 2 + y ^ 2) * t0 + (u ^ 2 + v ^ 2) * t2
  · have a1 := cb p0 (p 0 - p 1); have a2 := cb p2 (p 1 - p 2)
    have := abs_sub (√2 * p1 - p0 * Real.cos (p 0 - p 1)) (p2 * Real.cos (p 1 - p 2))
    have := abs_sub (√2 * p1) (p0 * Real.cos (p 0 - p 1))
    rw [s2] at this; linarith
  · have a1 := cb p0 (p 3 - p 0); have a2 := cb p2 (p 2 - p 3)
    have := abs_add_le (√2 * p3 - p2 * Real.cos (p 2 - p 3)) (p0 * Real.cos (p 3 - p 0))
    have := abs_sub (√2 * p3) (p2 * Real.cos (p 2 - p 3))
    rw [s2] at this; linarith

/-- **(iii) The quantitative form:** for an admissible motion with error `κ ≤ 1/2` the form is `≤ 8κ`. -/
theorem harm_quant {T V : ℂ} {κ : ℝ} {t : Fin 4 → ℝ} (h : Adm κ (fun k => exp (t k * I)) T V) (hκ : κ ≤ 1 / 2) : |harm (psi t)| ≤ 8 * κ := by
  have b2 := two_bounds.2
  have k0 : 0 ≤ κ := by obtain ⟨s, hs⟩ := h.near 0; exact (norm_nonneg _).trans hs
  have a : ∀ k, |across T V t k| ≤ κ := fun k => by
    obtain ⟨s, hs⟩ := h.near k
    have : across T V t k = ((mot T V k - s * exp (t k * I)) * exp (-(t k * I))).im := by
      rw [sub_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one, sub_im, ofReal_im, sub_zero, across]
    rw [this]
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, show -((t k : ℂ) * I) = ((-t k : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
    exact hs
  obtain ⟨r, s, e1, e2, n, b1, b3, k1, k2⟩ := harm_raw T V t
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  have s0 := Real.sqrt_nonneg 2
  have c1 : |e1| ≤ 3.4143 * κ := by nlinarith [abs_nonneg (across T V t 1)]
  have c2 : |e2| ≤ 3.4143 * κ := by nlinarith [abs_nonneg (across T V t 3)]
  have sb : ∀ c e : ℝ, |e| ≤ 3.4143 * κ → |Real.sin c * e| ≤ 3.4143 * κ := fun c e he => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans he
  have r1 : |r * harm (psi t)| ≤ 6.8286 * κ := by
    rw [k1]; exact (abs_add_le _ _).trans (by linarith [sb (psi t 2 - psi t 3) _ c1, sb (psi t 1 - psi t 2) _ c2])
  have r2 : |s * harm (psi t)| ≤ 6.8286 * κ := by
    rw [k2]; exact (abs_sub _ _).trans (by linarith [sb (psi t 0 - psi t 1) _ c2, sb (psi t 3 - psi t 0) _ c1])
  have q1 := sq_le_sq' (abs_le.1 r1).1 (abs_le.1 r1).2
  have q2 := sq_le_sq' (abs_le.1 r2).1 (abs_le.1 r2).2
  have p0 := sq_le_sq' (abs_le.1 a0).1 (abs_le.1 a0).2
  have p2 := sq_le_sq' (abs_le.1 a2).1 (abs_le.1 a2).2
  rw [h.normed] at n
  have l : 3 / 2 ≤ r ^ 2 + s ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq ?_ (by positivity) |> fun k => k
  nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (harm (psi t)))]

/-- The three lines without number `l` agree up to `σ` (in terms of the sine), mod `π`. -/
def Tri (σ : ℝ) (p : Fin 4 → ℝ) (l : Fin 4) : Prop := ∀ j k, j ≠ l → k ≠ l → |Real.sin (p j - p k)| ≤ σ

lemma sin_tri (a b c : ℝ) : |Real.sin (a - c)| ≤ |Real.sin (a - b)| + |Real.sin (b - c)| := by
  rw [show a - c = (a - b) + (b - c) by ring, Real.sin_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma sin_swap (a b : ℝ) : |Real.sin (a - b)| = |Real.sin (b - a)| := by rw [← neg_sub, Real.sin_neg, abs_neg]

lemma tri_of {p : Fin 4 → ℝ} {σ τ : ℝ} {a b c l : Fin 4} (hl : ∀ j, j ≠ l → j = a ∨ j = b ∨ j = c) (h1 : |Real.sin (p b - p a)| ≤ σ) (h2 : |Real.sin (p b - p c)| ≤ τ) : Tri (σ + τ) p l := by
  have s0 := (abs_nonneg _).trans h1
  have t0 := (abs_nonneg _).trans h2
  have h1' := h1; have h2' := h2
  rw [sin_swap] at h1' h2'
  have h3 := (sin_tri (p a) (p b) (p c)).trans (add_le_add h1' h2)
  have h3' := h3
  rw [sin_swap] at h3'
  intro j k hj hk
  rcases hl j hj with rfl | rfl | rfl <;> rcases hl k hk with rfl | rfl | rfl <;> first | (rw [sub_self, Real.sin_zero, abs_zero]; linarith) | linarith

/-- One of two factors is small. -/
lemma small_factor {x y Q : ℝ} (h : |x * y| ≤ Q) : |x| ≤ √Q ∨ |y| ≤ √Q := by
  by_contra! c
  have Q0 := (abs_nonneg _).trans h
  have := mul_lt_mul'' c.1 c.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt Q0, ← abs_mul] at this
  linarith

/-- The form does not change when the corners are numbered from another corner. -/
lemma harm_shift (p : Fin 4 → ℝ) (j : Fin 4) : harm (fun i => p (i + j)) = harm p := by
  unfold harm
  fin_cases j
  · simp
  · simp [show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]; ring
  · simp [show (1 : Fin 4) + 2 = 3 from rfl, show (2 : Fin 4) + 2 = 0 from rfl, show (3 : Fin 4) + 2 = 1 from rfl]; ring
  · simp [show (1 : Fin 4) + 3 = 0 from rfl, show (2 : Fin 4) + 3 = 1 from rfl, show (3 : Fin 4) + 3 = 2 from rfl]; ring

lemma fin_cases4 : ∀ k : Fin 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3 := by decide
lemma fin_wrap : ∀ j k : Fin 4, ¬ k ≤ j → ((j - k : Fin 4) : ℕ) + (k : ℕ) = (j : ℕ) + 4 := by decide

lemma third0 {p : Fin 4 → ℝ} {H η : ℝ} (h : |harm p| ≤ H) (hη : η ≤ 1 / 2) {k : Fin 4} (hk : k ≠ 0) (hs : |Real.sin (p 0 - p k)| ≤ η) :
    ∃ l, l ≠ 0 ∧ l ≠ k ∧ Tri (η + √(H + 2 * η)) p l := by
  have η0 := (abs_nonneg _).trans hs
  have one : ∀ a b : ℝ, |a| ≤ η → |a * Real.sin b| ≤ η := fun a b ha => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ha
  have cases4 := fin_cases4 k hk
  rcases cases4 with rfl | rfl | rfl
  · have b : |Real.sin (p 1 - p 2) * Real.sin (p 0 - p 3)| ≤ H + 2 * η := by
      have := one _ (p 2 - p 3) hs
      have e : Real.sin (p 1 - p 2) * Real.sin (p 0 - p 3) = Real.sin (p 0 - p 1) * Real.sin (p 2 - p 3) - harm p := by
        unfold harm; rw [← neg_sub (p 0) (p 3), Real.sin_neg]; ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rcases small_factor b with c | c
    · exact ⟨3, by decide, by decide, tri_of (a := 0) (b := 1) (c := 2) (by decide) (by rwa [sin_swap]) c⟩
    · exact ⟨2, by decide, by decide, tri_of (a := 1) (b := 0) (c := 3) (by decide) hs c⟩
  · -- opposite lines: the form is `2 sin(φ₁ − φ₂) sin(φ₁ − φ₄) cos δ` up to `2 sin δ`
    have b : |Real.sin (p 0 - p 1) * Real.sin (p 0 - p 3)| ≤ H + 2 * η := by
      set d := p 0 - p 2 with hd
      set a := p 0 - p 1
      set c := p 0 - p 3
      have e : harm p = 2 * Real.cos d * (Real.sin a * Real.sin c) - Real.sin d * (Real.sin a * Real.cos c + Real.cos a * Real.sin c) := by
        unfold harm
        rw [show p 2 - p 3 = c - d by simp only [c, hd]; ring, show p 1 - p 2 = d - a by simp only [a, hd]; ring, show p 3 - p 0 = -c by simp only [c]; ring, Real.sin_neg, Real.sin_sub c d, Real.sin_sub d a]
        ring
      rw [← Real.sin_add] at e
      have k1 := one _ (a + c) hs
      have k2 : |2 * Real.cos d * (Real.sin a * Real.sin c)| ≤ H + η := by
        rw [show 2 * Real.cos d * (Real.sin a * Real.sin c) = harm p + Real.sin d * Real.sin (a + c) by rw [e]; ring]
        exact (abs_add_le _ _).trans (by linarith)
      have k3 : 1 ≤ |2 * Real.cos d| := by
        have := Real.sin_sq_add_cos_sq d
        have m := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
        rw [← abs_one]; refine sq_le_sq.1 ?_
        nlinarith
      rw [abs_mul] at k2
      have := le_mul_of_one_le_left (abs_nonneg (Real.sin a * Real.sin c)) k3
      linarith
    rcases small_factor b with c | c
    · exact ⟨3, by decide, by decide, tri_of (a := 2) (b := 0) (c := 1) (by decide) hs c⟩
    · exact ⟨1, by decide, by decide, tri_of (a := 2) (b := 0) (c := 3) (by decide) hs c⟩
  · have b : |Real.sin (p 0 - p 1) * Real.sin (p 3 - p 2)| ≤ H + 2 * η := by
      have hs' := hs
      rw [sin_swap] at hs'
      have := one _ (p 1 - p 2) hs'
      have e : Real.sin (p 0 - p 1) * Real.sin (p 3 - p 2) = Real.sin (p 3 - p 0) * Real.sin (p 1 - p 2) - harm p := by
        unfold harm; rw [← neg_sub (p 2) (p 3), Real.sin_neg]; ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    rcases small_factor b with c | c
    · exact ⟨2, by decide, by decide, tri_of (a := 3) (b := 0) (c := 1) (by decide) hs c⟩
    · exact ⟨1, by decide, by decide, tri_of (a := 0) (b := 3) (c := 2) (by decide) (by rwa [sin_swap]) c⟩

/-- **(ii), quantitative: if two lines agree up to `η`, three agree up to `η + √(H + 2η)`,** `H` a bound for the form. The two may be neighbours or opposite. -/
theorem third {p : Fin 4 → ℝ} {H η : ℝ} (h : |harm p| ≤ H) (hη : η ≤ 1 / 2) {j k : Fin 4} (hjk : j ≠ k) (hs : |Real.sin (p j - p k)| ≤ η) :
    ∃ l, l ≠ j ∧ l ≠ k ∧ Tri (η + √(H + 2 * η)) p l := by
  obtain ⟨l, h1, h2, h3⟩ := third0 (p := fun i => p (i + j)) (H := H) (by rwa [harm_shift]) hη (k := k - j) (sub_ne_zero.2 hjk.symm) (by simpa using hs)
  refine ⟨l + j, fun e => h1 (by simpa using e), fun e => h2 (eq_sub_of_add_eq e), fun a b ha hb => ?_⟩
  have := h3 (a - j) (b - j) (fun e => ha (sub_eq_iff_eq_add.1 e)) (fun e => hb (sub_eq_iff_eq_add.1 e))
  simpa using this

/-- **(ii) Two agree ⟹ three agree** (mod `π`), exact. -/
theorem two_three {p : Fin 4 → ℝ} (h : harm p = 0) {j k : Fin 4} (hjk : j ≠ k) (hs : Real.sin (p j - p k) = 0) :
    ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ a b, a ≠ l → b ≠ l → Real.sin (p a - p b) = 0 := by
  obtain ⟨l, h1, h2, h3⟩ := third (p := p) (H := 0) (η := 0) (by rw [h]; simp) (by norm_num) hjk (by rw [hs]; simp)
  exact ⟨l, h1, h2, fun a b ha hb => by simpa using h3 a b ha hb⟩

/-- The form for the angles `t_k` themselves: `D = sin(t₁ − t₃) sin(t₂ − t₄) + sin(t₁ − t₂ + t₃ − t₄)`. -/
noncomputable def Dprint (t : Fin 4 → ℝ) : ℝ := Real.sin (t 0 - t 2) * Real.sin (t 1 - t 3) + Real.sin (t 0 - t 1 + t 2 - t 3)

/-- **The two forms are equal**. -/
theorem harm_eq_D (t : Fin 4 → ℝ) : harm (psi t) = Dprint t := by
  have e2 : t 0 - t 2 = (psi t 0 - psi t 1) + (psi t 1 - psi t 2) - Real.pi / 2 := by simp [psi]; ring
  have e3 : t 1 - t 3 = (psi t 1 - psi t 2) + (psi t 2 - psi t 3) - Real.pi / 2 := by simp [psi]; ring
  have e4 : t 0 - t 1 + t 2 - t 3 = (psi t 0 - psi t 1) + (psi t 2 - psi t 3) - Real.pi / 2 := by simp [psi]; ring
  have e5 : psi t 3 - psi t 0 = -((psi t 0 - psi t 1) + (psi t 1 - psi t 2) + (psi t 2 - psi t 3)) := by ring
  unfold Dprint harm
  rw [e2, e3, e4, e5]
  generalize psi t 0 - psi t 1 = a
  generalize psi t 1 - psi t 2 = b
  generalize psi t 2 - psi t 3 = c
  simp only [Real.sin_sub_pi_div_two, Real.sin_neg, Real.sin_add, Real.cos_add]
  linear_combination (-(Real.cos a * Real.cos c)) * Real.sin_sq_add_cos_sq b

/-! ### The theorem for sequences of four directions -/

/-- **What the theorem on sequences needs:** at each time `0, …, N` the form `D` of the four directions is `≤ H`, and the turnings `φ k i = T_k(i)` move by less than `ε` in a step.
* `form`: a bound for the form `D` at each time.
* `step`: small steps. -/
structure Dirs (N : ℕ) (H ε : ℝ) (φ : Fin 4 → ℕ → ℝ) : Prop where
  form : ∀ i ≤ N, |Dprint fun k => φ k i| ≤ H
  step : ∀ i < N, ∀ k, |φ k (i + 1) - φ k i| < ε

/-- **Off the triple coincidences no two lines agree:** if no three agree up to `ρ ≤ 1/2` and `H ≤ ρ²/4`, any two differ by `≥ ρ²/4`. -/
theorem pair_off {p : Fin 4 → ℝ} {H ρ : ℝ} (h : |harm p| ≤ H) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hH : H ≤ ρ ^ 2 / 4) (hn : ∀ l, ¬ Tri ρ p l) {j k : Fin 4} (hjk : j ≠ k) :
    ρ ^ 2 / 4 ≤ |Real.sin (p j - p k)| := by
  by_contra! c
  obtain ⟨l, -, -, hl⟩ := third h (η := ρ ^ 2 / 4) (by nlinarith) hjk c.le
  have q : √(H + 2 * (ρ ^ 2 / 4)) ≤ 0.87 * ρ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  exact hn l fun a b ha hb => (hl a b ha hb).trans (by nlinarith)

variable {H ρ : ℝ}

/-- The direction `α_jk = (j − k)·45°`. -/
noncomputable def al' (j k : Fin 4) : ℝ := (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (Real.pi / 4)

lemma psi_sub (φ : Fin 4 → ℕ → ℝ) (i : ℕ) (j k : Fin 4) (m : ℤ) : φ j i - φ k i - (al' j k + m * Real.pi) = psi (fun k => φ k i) j - psi (fun k => φ k i) k - m * Real.pi := by
  unfold psi al'; ring

lemma Dirs.step2 {ε' : ℝ} (P : Dirs N H ε φ) (hε : 2 * ε ≤ ε') (j k : Fin 4) {i : ℕ} (hi : i < N) : |(φ j (i + 1) - φ k (i + 1)) - (φ j i - φ k i)| < ε' := by
  have h1 := abs_lt.1 (P.step i hi j); have h2 := abs_lt.1 (P.step i hi k)
  rw [abs_lt]; constructor <;> linarith

lemma Dirs.off (P : Dirs N H ε φ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hH : H ≤ ρ ^ 2 / 4) {j k : Fin 4} (hjk : j ≠ k) {i : ℕ} (hi : i ≤ N) (h : ∀ l, ¬ Tri ρ (psi fun k => φ k i) l) (m : ℤ) :
    ρ ^ 2 / 4 ≤ |φ j i - φ k i - (al' j k + m * Real.pi)| := by
  rw [psi_sub]
  exact (pair_off (by rw [harm_eq_D]; exact P.form i hi) hρ hρ1 hH h hjk).trans (sin_le_dist _ m)

/-- **EQUAL TURNS FOR SEQUENCES.** Four directions with `|D| ≤ H ≤ ρ²/4` at each time and steps `< ρ²/8`. As long as no three of the four lines `φ_k = T_k − (k − 1)·45°` agree up to `ρ ≤ 1/2`, each difference `T_j − T_k` changes by less than half a turn, however long the part is. -/
theorem Dirs.equal_turns (P : Dirs N H ε φ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hH : H ≤ ρ ^ 2 / 4) (hε : ε ≤ ρ ^ 2 / 8) {a b : ℕ} (hb : b ≤ N)
    (hO : ∀ i, a ≤ i → i ≤ b → ∀ l, ¬ Tri ρ (psi fun k => φ k i) l) (j k : Fin 4) {s t : ℕ} (hs : a ≤ s ∧ s ≤ b) (ht : a ≤ t ∧ t ≤ b) :
    |(φ j s - φ k s) - (φ j t - φ k t)| < Real.pi := by
  rcases eq_or_ne j k with rfl | hjk
  · simp [Real.pi_pos]
  exact diff_lt_pi (x := fun i => φ j i - φ k i) (α := al' j k) (ε := ρ ^ 2 / 4) (by positivity) (fun i _ h2 => P.step2 (by linarith) j k (by omega))
    (fun i h1 h2 m => P.off hρ hρ1 hH hjk (by omega) (hO i h1 h2) m) hs ht

end Gap.ParW340

