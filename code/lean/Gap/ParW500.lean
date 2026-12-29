import Mathlib
import Gap.ParW470
import Gap.ParW473
import Gap.ParW475

/-!
# ParW500: squares on dilates of a star-shaped curve, in logarithmic polar coordinates

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem A.

A square with base point `exp(z₀ + i z₁)` has the corners `exp(z₀ + i z₁)·(1 + c_j w)`, `c = (0, 1, 1 + i, i)`, `w = ρ + iσ`, `σ = z₂ - z₁`, `ρ = z₃ - z₂`. `X z j`, `Y z j`: angle and logarithm of the radius of the corner `j`. `LabP g`: the four numbers `Y - g(X)`,
that is, the logarithms of the factors of the dilates of `r = exp(g θ)` through the corners.
`EssP g I C r`: an essential square with angles in `I`, logarithms of the factors in `C`, and relative size `0 < |w| < r`.

**Proved.** `chart_err`: angle and radius are linear in the coordinates up to `4|w|²`. **`err`**: so in a small window the squares differ from those of `ParW473` by an error of second order.
`limit_cell`: if the limit of rescaled maps has an essential point, so has every map near it.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW500
open Gap.ParW470 Gap.ParW473 Gap.ParW475

variable {g : ℝ → ℝ} {I C : Set ℝ}

/-! ## Essential points of a map of the 4-space -/

/-- `L` has degree `±1` on an injective image of the 4-cube inside `Dm`. -/
def EssG (L : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (Dm : Set (Fin 4 → ℝ)) : Prop :=
  ∃ (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ), ContinuousOn h (Q 4) ∧ InjOn h (Q 4) ∧ M.det ≠ 0 ∧ (∀ x ∈ Q 4, h x ∈ Dm) ∧ TCell (fun x => M.mulVec (L (h x))) v

lemma EssG.mono {L} {D D' : Set (Fin 4 → ℝ)} (h : EssG L D) (s : D ⊆ D') : EssG L D' := by
  obtain ⟨h, M, v, a, b, c, d, e⟩ := h
  exact ⟨h, M, v, a, b, c, fun x hx => s (d x hx), e⟩

/-- `ρ + iσ`, `σ = z₂ - z₁`, `ρ = z₃ - z₂`. -/
def W (z : Fin 4 → ℝ) : ℂ := ⟨z 3 - z 2, z 2 - z 1⟩

lemma W_ne {z : Fin 4 → ℝ} : W z ≠ 0 ↔ ¬ (z 1 = z 2 ∧ z 2 = z 3) := by
  rw [Ne, Complex.ext_iff]
  simp only [W, Complex.zero_re, Complex.zero_im, sub_eq_zero]
  exact not_congr ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩

lemma W_cont : Continuous W := by
  have : W = fun z => ((z 3 - z 2 : ℝ) : ℂ) + ((z 2 - z 1 : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [W]
  rw [this]; fun_prop

/-- The corners of a square with base point `1`: `1 + cz j * w`. -/
noncomputable def cz : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]

lemma cz_norm (j : Fin 4) : ‖cz j‖ ≤ 2 := by
  fin_cases j
  · simp [cz]
  · simp [cz]
  · show ‖1 + Complex.I‖ ≤ 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_I]; norm_num
  · simp [cz]

/-- Angle of the corner `j`, from the base point `exp (z₀ + i z₁)`. -/
noncomputable def X (z : Fin 4 → ℝ) (j : Fin 4) : ℝ := z 1 + (Complex.log (1 + cz j * W z)).im
/-- Logarithm of the radius of the corner `j`. -/
noncomputable def Y (z : Fin 4 → ℝ) (j : Fin 4) : ℝ := z 0 + (Complex.log (1 + cz j * W z)).re

/-- **The labels of a square of the plane** on the dilates of `r = exp (g θ)`: `log |p_j| - g(arg p_j)`. -/
noncomputable def LabP (g : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ := fun j => Y z j - g (X z j)

/-- The first order parts of `X`, `Y`. -/
def lX (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 1, z 2, z 3, z 1 - z 2 + z 3]
def lY (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 0, z 0 + (z 3 - z 2), z 0 + ((z 3 - z 2) - (z 2 - z 1)), z 0 - (z 2 - z 1)]

lemma Lab_eq (g : ℝ → ℝ) (z) (j) : Lab 1 g z j = lY z j - g (lX z j) := by
  fin_cases j <;> simp [Lab, lX, lY]

lemma lin_eq (z) (j) : lX z j = z 1 + (cz j * W z).im ∧ lY z j = z 0 + (cz j * W z).re := by
  fin_cases j <;> simp [cz, W, lX, lY] <;> constructor <;> ring

lemma small_norm {z} (h : ‖W z‖ < 1 / 2) (j) : ‖cz j * W z‖ < 1 := by
  rw [norm_mul]; nlinarith [cz_norm j, norm_nonneg (cz j), norm_nonneg (W z)]

/-- The chart is linear up to the second order. -/
lemma chart_err {z} (h : ‖W z‖ ≤ 1 / 4) (j) : |X z j - lX z j| ≤ 4 * ‖W z‖ ^ 2 ∧ |Y z j - lY z j| ≤ 4 * ‖W z‖ ^ 2 := by
  have n0 := norm_nonneg (W z)
  have n1 : ‖cz j * W z‖ ≤ 2 * ‖W z‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (cz_norm j) n0
  have n2 : ‖cz j * W z‖ ≤ 1 / 2 := by linarith
  have k : ‖Complex.log (1 + cz j * W z) - cz j * W z‖ ≤ 4 * ‖W z‖ ^ 2 := by
    refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
    have : (1 - ‖cz j * W z‖)⁻¹ ≤ 2 := by
      rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (by linarith)
    have i0 : 0 ≤ (1 - ‖cz j * W z‖)⁻¹ := inv_nonneg.2 (by linarith)
    have p : ‖cz j * W z‖ ^ 2 ≤ (2 * ‖W z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    calc ‖cz j * W z‖ ^ 2 * (1 - ‖cz j * W z‖)⁻¹ / 2 ≤ (2 * ‖W z‖) ^ 2 * 2 / 2 := by gcongr
      _ = _ := by ring
  obtain ⟨l1, l2⟩ := lin_eq z j
  constructor
  · rw [l1, show X z j - (z 1 + (cz j * W z).im) = (Complex.log (1 + cz j * W z) - cz j * W z).im by simp only [X, Complex.sub_im]; ring]
    exact (Complex.abs_im_le_norm _).trans k
  · rw [l2, show Y z j - (z 0 + (cz j * W z).re) = (Complex.log (1 + cz j * W z) - cz j * W z).re by simp only [Y, Complex.sub_re]; ring]
    exact (Complex.abs_re_le_norm _).trans k

lemma XY_cont (j) : ContinuousOn (fun z => X z j) {z | ‖W z‖ < 1 / 2} ∧ ContinuousOn (fun z => Y z j) {z | ‖W z‖ < 1 / 2} := by
  have c : ContinuousOn (fun z => Complex.log (1 + cz j * W z)) {z | ‖W z‖ < 1 / 2} :=
    (Continuous.continuousOn (by have := W_cont; fun_prop)).clog fun z hz => Complex.mem_slitPlane_of_norm_lt_one (small_norm hz j)
  exact ⟨(continuous_apply 1).continuousOn.add (Complex.continuous_im.comp_continuousOn c), (continuous_apply 0).continuousOn.add (Complex.continuous_re.comp_continuousOn c)⟩

lemma LabP_cont {n : ℕ} {h : (Fin n → ℝ) → (Fin 4 → ℝ)} {D : Set (Fin n → ℝ)} (cg : ContinuousOn g I) (ch : ContinuousOn h D) (hh : ∀ x ∈ D, ‖W (h x)‖ < 1 / 2 ∧ ∀ j, X (h x) j ∈ I) :
    ContinuousOn (fun x => LabP g (h x)) D :=
  continuousOn_pi.2 fun j => ((XY_cont j).2.comp ch fun x hx => (hh x hx).1).sub (cg.comp ((XY_cont j).1.comp ch fun x hx => (hh x hx).1) fun x hx => (hh x hx).2 j)

/-- The admitted squares: relative size in `(0, r)`, angles in `I`, labels in `C`. -/
def Dom (g : ℝ → ℝ) (I C : Set ℝ) (r : ℝ) : Set (Fin 4 → ℝ) := {z | W z ≠ 0 ∧ ‖W z‖ < r ∧ ∀ j, X z j ∈ I ∧ LabP g z j ∈ C}

/-- **An essential square on dilates of `r = exp (g θ)`**: logarithms of the factors in `C`, angles in `I`, relative size `< r`. -/
def EssP (g : ℝ → ℝ) (I C : Set ℝ) (r : ℝ) : Prop := EssG (LabP g) (Dom g I C r)

lemma EssP.mono {I' C' : Set ℝ} {r r' : ℝ} (h : EssP g I C r) (hI : I ⊆ I') (hC : C ⊆ C') (hr : r ≤ r') : EssP g I' C' r' :=
  EssG.mono h fun z ⟨a, b, c⟩ => ⟨a, b.trans_le hr, fun j => ⟨hI (c j).1, hC (c j).2⟩⟩

/-! ## The error in a window -/

/-- **The error of second order**: in the window `g(x + tξ) = g(x) + κtξ + e·p(ξ)` the labels of squares of the plane and of the chart differ by `≤ 64T²(1 + |κ|)t² + e·ω`. -/
theorem err {p : ℝ → ℝ} {x t κ e T ω : ℝ} (T1 : 1 ≤ T) (t0 : 0 < t) (sm : 64 * T ^ 2 * t ≤ 1) (e0 : 0 ≤ e)
    (hg : ∀ ξ ∈ Icc (-(4 * T)) (4 * T), g (x + t * ξ) = g x + κ * t * ξ + e * p ξ)
    (hω : ∀ ξ ∈ Icc (-(4 * T)) (4 * T), ∀ ξ' ∈ Icc (-(4 * T)) (4 * T), |ξ - ξ'| ≤ 64 * T ^ 2 * t → |p ξ - p ξ'| ≤ ω)
    {z : Fin 4 → ℝ} {ξ₁ ξ₂ ξ₃ : ℝ} (h1 : z 1 = x + t * ξ₁) (h2 : z 2 = x + t * ξ₂) (h3 : z 3 = x + t * ξ₃) (b1 : |ξ₁| ≤ T) (b2 : |ξ₂| ≤ T) (b3 : |ξ₃| ≤ T) :
    ‖W z‖ ≤ 4 * T * t ∧ (∀ j, ∃ ξ ∈ Icc (-(4 * T)) (4 * T), X z j = x + t * ξ) ∧ ∀ j, |LabP g z j - Lab 1 g z j| ≤ 64 * T ^ 2 * (1 + |κ|) * t ^ 2 + e * ω := by
  have T0 : 0 < T := by linarith
  have a1 := abs_le.1 b1; have a2 := abs_le.1 b2; have a3 := abs_le.1 b3
  have nW : ‖W z‖ ≤ 4 * T * t := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    show |z 3 - z 2| + |z 2 - z 1| ≤ _
    rw [h1, h2, h3, show x + t * ξ₃ - (x + t * ξ₂) = t * (ξ₃ - ξ₂) by ring, show x + t * ξ₂ - (x + t * ξ₁) = t * (ξ₂ - ξ₁) by ring, abs_mul, abs_mul, abs_of_pos t0]
    have q1 : |ξ₃ - ξ₂| ≤ 2 * T := abs_le.2 ⟨by linarith, by linarith⟩
    have q2 : |ξ₂ - ξ₁| ≤ 2 * T := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have n4 : ‖W z‖ ≤ 1 / 4 := nW.trans (by nlinarith)
  have sq : 4 * ‖W z‖ ^ 2 ≤ 64 * T ^ 2 * t ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg (W z)) nW 2
    calc 4 * ‖W z‖ ^ 2 ≤ 4 * (4 * T * t) ^ 2 := by linarith
      _ = _ := by ring
  have lin : ∀ j, ∃ ξ, |ξ| ≤ 3 * T ∧ lX z j = x + t * ξ := fun j => by
    fin_cases j
    · exact ⟨ξ₁, by linarith, h1⟩
    · exact ⟨ξ₂, by linarith, h2⟩
    · exact ⟨ξ₃, by linarith, h3⟩
    · exact ⟨ξ₁ - ξ₂ + ξ₃, abs_le.2 ⟨by linarith, by linarith⟩, by show z 1 - z 2 + z 3 = _; rw [h1, h2, h3]; ring⟩
  have cor : ∀ j, ∃ ξ ∈ Icc (-(4 * T)) (4 * T), ∃ ξ' ∈ Icc (-(4 * T)) (4 * T), X z j = x + t * ξ ∧ lX z j = x + t * ξ' ∧ |ξ - ξ'| ≤ 64 * T ^ 2 * t := fun j => by
    obtain ⟨ξ', b, e'⟩ := lin j
    have c := (chart_err n4 j).1.trans sq
    have d : |(X z j - lX z j) / t| ≤ 64 * T ^ 2 * t := by
      rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]; linarith
    have b := abs_le.1 b; have d' := abs_le.1 (d.trans sm)
    refine ⟨ξ' + (X z j - lX z j) / t, ⟨by linarith, by linarith⟩, ξ', ⟨by linarith, by linarith⟩, ?_, e', by rw [add_sub_cancel_left]; exact d⟩
    rw [mul_add, mul_div_cancel₀ _ t0.ne', e']; ring
  refine ⟨nW, fun j => ?_, fun j => ?_⟩
  · obtain ⟨ξ, m, -, -, k, -⟩ := cor j; exact ⟨ξ, m, k⟩
  · obtain ⟨ξ, m, ξ', m', k, k', d⟩ := cor j
    have c := (chart_err n4 j).2.trans sq
    have w := hω ξ m ξ' m' d
    rw [Lab_eq, LabP, k, k', hg _ m, hg _ m']
    have : Y z j - (g x + κ * t * ξ + e * p ξ) - (lY z j - (g x + κ * t * ξ' + e * p ξ')) = (Y z j - lY z j) - κ * t * (ξ - ξ') - e * (p ξ - p ξ') := by ring
    rw [this]
    have k1 : |κ * t * (ξ - ξ')| ≤ |κ| * t * (64 * T ^ 2 * t) := by
      rw [abs_mul, abs_mul, abs_of_pos t0]; gcongr
    have k2 : |e * (p ξ - p ξ')| ≤ e * ω := by rw [abs_mul, abs_of_nonneg e0]; gcongr
    calc _ ≤ |Y z j - lY z j - κ * t * (ξ - ξ')| + |e * (p ξ - p ξ')| := abs_sub _ _
      _ ≤ |Y z j - lY z j| + |κ * t * (ξ - ξ')| + |e * (p ξ - p ξ')| := by gcongr; exact abs_sub _ _
      _ ≤ 64 * T ^ 2 * t ^ 2 + |κ| * t * (64 * T ^ 2 * t) + e * ω := by gcongr
      _ = _ := by ring

/-! ## A cell of the limit is a cell of the window -/

/-- The window: heights scaled by `s`, abscissae by `t`. -/
def wc (y x s t : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![y + s * z 0, x + t * z 1, x + t * z 2, x + t * z 3]

lemma W_wc {y x s t : ℝ} (t0 : t ≠ 0) {z} : W (wc y x s t z) ≠ 0 ↔ W z ≠ 0 := by
  rw [W_ne, W_ne]
  show ¬ (x + t * z 1 = x + t * z 2 ∧ x + t * z 2 = x + t * z 3) ↔ _
  rw [add_right_inj, add_right_inj, mul_right_inj' t0, mul_right_inj' t0]

/-- **Limit cells**: if the limit `G` has an essential point, so has every map near `c + s·G` in a window. -/
theorem limit_cell {G : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (cG : Continuous G) (E : EssG G {z | W z ≠ 0}) :
    ∃ T ≥ 1, ∃ ε > 0, ∃ Λ > 0, ∀ (L : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (Dm : Set (Fin 4 → ℝ)) (y x s t c : ℝ), 0 < s → 0 < t →
      ContinuousOn (fun z => L (wc y x s t z)) {z | ∀ i, |z i| ≤ T} →
      (∀ z, (∀ i, |z i| ≤ T) → ∀ j, |L (wc y x s t z) j - c - s * G z j| ≤ s * ε) →
      (∀ z, (∀ i, |z i| ≤ T) → W z ≠ 0 → (∀ j, |L (wc y x s t z) j - c| ≤ s * Λ) → wc y x s t z ∈ Dm) → EssG L Dm := by
  obtain ⟨h, M, v, ch, ih, dM, hh, H⟩ := E
  obtain ⟨T₀, hT₀⟩ := (isCompact_Icc : IsCompact (Q 4)).exists_bound_of_continuousOn ch
  have hT : ∀ a ∈ Q 4, ∀ i, |h a i| ≤ max T₀ 1 := fun a ha i => (norm_le_pi_norm _ i).trans ((hT₀ a ha).trans (le_max_left _ _))
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc : IsCompact (Q 4)).exists_bound_of_continuousOn (cG.comp_continuousOn ch)
  obtain ⟨ε₀, ε00, near⟩ := tcell_near H
  obtain ⟨K, K0, hK⟩ := mulVec_bd M
  set ε := min 1 (ε₀ / (K + 1))
  have ε0 : 0 < ε := by positivity
  refine ⟨max T₀ 1, le_max_right _ _, ε, ε0, max Λ 0 + 1, by positivity, fun L Dm y x s t c s0 t0 cL hL hD => ?_⟩
  let F' : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun a j => (L (wc y x s t (h a)) j - c) / s
  have cLh : ContinuousOn (fun a => L (wc y x s t (h a))) (Q 4) := cL.comp ch fun a ha i => hT a ha i
  have cF' : ContinuousOn F' (Q 4) := continuousOn_pi.2 fun j => (((continuous_apply j).comp_continuousOn cLh).sub continuousOn_const).div_const s
  have dF : ∀ a ∈ Q 4, ∀ j, |F' a j - G (h a) j| ≤ ε := fun a ha j => by
    have := hL (h a) (hT a ha) j
    have e : F' a j - G (h a) j = (L (wc y x s t (h a)) j - c - s * G (h a) j) / s := by simp only [F']; field_simp
    rw [e, abs_div, abs_of_pos s0, div_le_iff₀ s0]; linarith
  have T1 := near (fun a => M.mulVec (F' a)) ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn cF') fun a ha i => by
    have := hK (fun j => F' a j - G (h a) j) _ (dF a ha) i
    have e' : M.mulVec (fun j => F' a j - G (h a) j) = M.mulVec (F' a) - M.mulVec (G (h a)) := Matrix.mulVec_sub _ _ _
    rw [e'] at this
    refine this.trans ?_
    calc K * ε ≤ (K + 1) * (ε₀ / (K + 1)) := by gcongr <;> [linarith; exact min_le_right _ _]
      _ = ε₀ := by field_simp
  have T2 := tcell_scale T1 s0 (M.mulVec fun _ => c)
  have ev : ∀ a, M.mulVec (L (wc y x s t (h a))) = M.mulVec (fun _ => c) + s • M.mulVec (F' a) := fun a => by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1; funext j; simp only [F', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  refine ⟨fun a => wc y x s t (h a), M, _, ?_, fun a ha b hb k => ih ha hb ?_, dM, fun a ha => ?_, by simp only [ev]; exact T2⟩
  · have cc : ∀ i, ContinuousOn (fun a => h a i) (Q 4) := fun i => (continuous_apply i).comp_continuousOn ch
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (cc 0))
    · exact continuousOn_const.add (continuousOn_const.mul (cc 1))
    · exact continuousOn_const.add (continuousOn_const.mul (cc 2))
    · exact continuousOn_const.add (continuousOn_const.mul (cc 3))
  · have k0 : y + s * h a 0 = y + s * h b 0 := congrFun k 0
    have k1 : x + t * h a 1 = x + t * h b 1 := congrFun k 1
    have k2 : x + t * h a 2 = x + t * h b 2 := congrFun k 2
    have k3 : x + t * h a 3 = x + t * h b 3 := congrFun k 3
    funext i; fin_cases i
    · exact mul_left_cancel₀ s0.ne' (add_left_cancel k0)
    · exact mul_left_cancel₀ t0.ne' (add_left_cancel k1)
    · exact mul_left_cancel₀ t0.ne' (add_left_cancel k2)
    · exact mul_left_cancel₀ t0.ne' (add_left_cancel k3)
  · refine hD (h a) (hT a ha) (hh a ha) fun j => ?_
    have l1 := (norm_le_pi_norm _ j).trans (hΛ a ha)
    rw [Real.norm_eq_abs] at l1
    have e : L (wc y x s t (h a)) j - c = s * F' a j := by simp only [F']; field_simp
    rw [e, abs_mul, abs_of_pos s0]
    refine mul_le_mul_of_nonneg_left ?_ s0.le
    have := abs_sub_abs_le_abs_sub (F' a j) (G (h a) j)
    have l1 : |G (h a) j| ≤ Λ := l1
    linarith [dF a ha j, min_le_left 1 (ε₀ / (K + 1)), le_max_left Λ 0]

end Gap.ParW500
