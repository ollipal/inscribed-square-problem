import Mathlib
import Gap.ParW470
import Gap.ParW473
import Gap.ParW500

/-!
# ParW504: squares with a diagonal on a ray from the centre

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem A; compare Lemma 5.1 there.

* **`ess_of_deriv`**: a map of the 4-space with an injective derivative at a point has an essential point there.
* `LabP_deriv`: the derivative of the four values of a square.
* **`three_slopes`**: take the square with the corners 0, 2 on the ray of angle `u` and the corners 1, 3 at the angles `u ∓ φ`. If the derivatives of `g` at `u - φ`, `u`, `u + φ` do not satisfy one equation, the square is essential.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW504
open Gap.ParW470 Gap.ParW473 Gap.ParW500

variable {g : ℝ → ℝ} {I C : Set ℝ} {a A B H : ℝ}

/-! ## An invertible derivative gives an essential point -/

theorem ess_of_deriv {L : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {Dm : Set (Fin 4 → ℝ)} {z : Fin 4 → ℝ} {L' : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} (hL : HasFDerivAt L L' z)
    (ker : ∀ d, L' d = 0 → d = 0) (hD : Dm ∈ 𝓝 z) (cL : ContinuousOn L Dm) : EssG L Dm := by
  have inj : Function.Injective (L' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := (injective_iff_map_eq_zero _).2 ker
  let E := LinearEquiv.ofInjectiveEndo _ inj
  let B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  have EB : ∀ w, L' (B w) = w := fun w => E.apply_symm_apply w
  let β : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => B (fun i => 2 * x i - 1)
  have cβ : Continuous β := B.continuous.comp (by fun_prop)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc : IsCompact (Q 4)).exists_bound_of_continuousOn cβ.continuousOn
  set K := max K₀ 1
  have K1 : 1 ≤ K := le_max_right _ _
  have hK : ∀ x ∈ Q 4, ‖β x‖ ≤ K := fun x hx => (hK₀ x hx).trans (le_max_left _ _)
  have lo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL).bound (show (0 : ℝ) < 1 / (2 * K) by positivity)
  have nD : ∀ᶠ d in 𝓝 (0 : Fin 4 → ℝ), z + d ∈ Dm := by
    have : Tendsto (fun d : Fin 4 → ℝ => z + d) (𝓝 0) (𝓝 z) := by simpa using (continuous_const.add continuous_id).tendsto (0 : Fin 4 → ℝ) (f := fun d : Fin 4 → ℝ => z + d)
    exact this hD
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (lo.and nD)
  have hr : ∀ d : Fin 4 → ℝ, ‖d‖ < r → _ := fun d hd => @hr d (by simpa using hd)
  set δ := r / (2 * K)
  have δ0 : 0 < δ := by positivity
  have sz : ∀ x ∈ Q 4, ‖δ • β x‖ ≤ δ * K := fun x hx => by rw [norm_smul, Real.norm_of_nonneg δ0.le]; gcongr; exact hK x hx
  have sz' : δ * K < r := by simp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have inD : ∀ x ∈ Q 4, z + δ • β x ∈ Dm := fun x hx => (hr _ ((sz x hx).trans_lt sz')).2
  have ch : Continuous fun x => z + δ • β x := continuous_const.add (cβ.const_smul δ)
  refine ⟨fun x => z + δ • β x, 1, L z, ch.continuousOn, fun x hx y hy e => ?_, by simp, inD, ?_⟩
  · have e1 : β x = β y := smul_right_injective _ δ0.ne' (add_left_cancel e)
    have e2 := congrArg L' e1
    rw [show L' (β x) = fun i => 2 * x i - 1 from EB _, show L' (β y) = fun i => 2 * y i - 1 from EB _] at e2
    funext i; have := congrFun e2 i; linarith
  · simp only [Matrix.one_mulVec]
    refine tcell_box (δ := δ) (cL.comp ch.continuousOn inD) fun x hx i => ?_
    have h := (hr _ ((sz x hx).trans_lt sz')).1
    have h2 := (norm_le_pi_norm _ i).trans (h.trans (mul_le_mul_of_nonneg_left (sz x hx) (by positivity)))
    have e : (L (z + δ • β x) - L z - L' (δ • β x)) i = L (z + δ • β x) i - L z i - δ * (2 * x i - 1) := by
      rw [map_smul, show L' (β x) = fun i => 2 * x i - 1 from EB _]; simp
    rw [e, Real.norm_eq_abs] at h2
    refine h2.trans_lt ?_
    have : 1 / (2 * K) * (δ * K) = δ / 2 := by field_simp
    rw [this]; linarith

/-! ## The derivative of the labels -/

noncomputable def WL : (Fin 4 → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := W
    map_add' := fun x y => by apply Complex.ext <;> simp [W] <;> ring
    map_smul' := fun c x => by apply Complex.ext <;> simp [W] <;> ring }

noncomputable def EL : (Fin 4 → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun z => ⟨z 0, z 1⟩
    map_add' := fun x y => by apply Complex.ext <;> simp
    map_smul' := fun c x => by apply Complex.ext <;> simp }

lemma EL_apply (z) : EL z = ⟨z 0, z 1⟩ := rfl

/-- Logarithm of the corner `j`. -/
noncomputable def Φ (j : Fin 4) (z : Fin 4 → ℝ) : ℂ := EL z + Complex.log (1 + cz j * W z)

lemma Φ_re (j z) : (Φ j z).re = Y z j := by simp [Φ, Y, EL_apply]
lemma Φ_im (j z) : (Φ j z).im = X z j := by simp [Φ, X, EL_apply]

lemma Φ_deriv {j z} (h : 1 + cz j * W z ∈ Complex.slitPlane) : HasFDerivAt (Φ j) (EL + ((1 + cz j * W z)⁻¹ * cz j) • WL) z := by
  have h1 : HasFDerivAt (fun z => 1 + cz j * W z) (cz j • WL) z := (WL.hasFDerivAt.const_smul (cz j)).const_add 1
  have h2 := (Complex.hasStrictFDerivAt_log_real h).hasFDerivAt.comp z h1
  refine (EL.hasFDerivAt.add h2).congr_fderiv ?_
  ext d <;> simp [mul_assoc]

theorem LabP_deriv {z : Fin 4 → ℝ} (h : ∀ j, 1 + cz j * W z ∈ Complex.slitPlane) {q : Fin 4 → ℝ} (hq : ∀ j, HasDerivAt g (q j) (X z j)) :
    ∃ L' : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ), HasFDerivAt (LabP g) L' z ∧ ∀ d j, L' d j = (EL d + (1 + cz j * W z)⁻¹ * cz j * W d).re - q j * (EL d + (1 + cz j * W z)⁻¹ * cz j * W d).im := by
  let T : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℂ := fun j => EL + ((1 + cz j * W z)⁻¹ * cz j) • WL
  refine ⟨ContinuousLinearMap.pi fun j => Complex.reCLM.comp (T j) - q j • Complex.imCLM.comp (T j), hasFDerivAt_pi.2 fun j => ?_, fun d j => rfl⟩
  have hY : HasFDerivAt (fun z => Y z j) (Complex.reCLM.comp (T j)) z := by
    have := Complex.reCLM.hasFDerivAt.comp z (Φ_deriv (h j))
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => (Φ_re j z).symm)
  have hX : HasFDerivAt (fun z => X z j) (Complex.imCLM.comp (T j)) z := by
    have := Complex.imCLM.hasFDerivAt.comp z (Φ_deriv (h j))
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => (Φ_im j z).symm)
  exact hY.sub ((hq j).comp_hasFDerivAt z hX)

/-! ## Squares with a diagonal on a ray -/

/-- The square with the corners `0`, `2` on the ray of angle `u`, the corners `1`, `3` at the angles `u ∓ φ`. -/
noncomputable def dg (y u φ : ℝ) : Fin 4 → ℝ := ![y, u, u - Real.sin φ / (Real.cos φ - Real.sin φ), u]

lemma dg_facts {y u φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi / 4) : ∃ ρ > 0, W (dg y u φ) = ⟨ρ, -ρ⟩ ∧ ρ = Real.sin φ / (Real.cos φ - Real.sin φ) ∧
    X (dg y u φ) 0 = u ∧ X (dg y u φ) 1 = u - φ ∧ X (dg y u φ) 2 = u ∧ X (dg y u φ) 3 = u + φ ∧ ∀ j, 1 + cz j * W (dg y u φ) ∈ Complex.slitPlane := by
  have pp := Real.pi_pos
  have s0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have sc : Real.sin φ < Real.cos φ := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have R0 : 0 < Real.cos φ - Real.sin φ := by linarith
  set R := 1 / (Real.cos φ - Real.sin φ)
  have R1 : 0 < R := by positivity
  set ρ := Real.sin φ / (Real.cos φ - Real.sin φ)
  have ρ0 : 0 < ρ := by positivity
  have hW : W (dg y u φ) = ⟨ρ, -ρ⟩ := by
    apply Complex.ext <;> simp [W, dg, ρ]
  have e1 : R * Real.sin φ = ρ := by simp only [R, ρ]; ring
  have e2 : R * Real.cos φ = 1 + ρ := by simp only [R, ρ]; field_simp; ring
  have c0 : 1 + cz 0 * W (dg y u φ) = 1 := by simp [cz]
  have c1 : 1 + cz 1 * W (dg y u φ) = R * (Complex.cos ((-φ : ℝ) : ℂ) + Complex.sin ((-φ : ℝ) : ℂ) * Complex.I) := by
    rw [hW, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [cz, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> linarith
  have c2 : 1 + cz 2 * W (dg y u φ) = ((1 + 2 * ρ : ℝ) : ℂ) := by
    rw [hW]; apply Complex.ext <;> simp [cz] <;> ring
  have c3 : 1 + cz 3 * W (dg y u φ) = R * (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I) := by
    rw [hW, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [cz, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> linarith
  refine ⟨ρ, ρ0, hW, rfl, ?_, ?_, ?_, ?_, fun j => ?_⟩
  · unfold X; rw [c0]; simp [dg]
  · unfold X; rw [Complex.log_im, c1, Complex.arg_mul_cos_add_sin_mul_I R1 ⟨by linarith, by linarith⟩]; simp [dg]; ring
  · unfold X; rw [Complex.log_im, c2, Complex.arg_ofReal_of_nonneg (by positivity)]; simp [dg]
  · unfold X; rw [Complex.log_im, c3, Complex.arg_mul_cos_add_sin_mul_I R1 ⟨by linarith, by linarith⟩]; simp [dg]
  · refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    fin_cases j
    · show 0 < (1 + cz 0 * W (dg y u φ)).re; rw [c0]; simp
    · show 0 < (1 + cz 1 * W (dg y u φ)).re; rw [hW]; simp [cz]; linarith
    · show 0 < (1 + cz 2 * W (dg y u φ)).re; rw [c2, Complex.ofReal_re]; linarith
    · show 0 < (1 + cz 3 * W (dg y u φ)).re; rw [hW]; simp [cz]; linarith

/-- The kernel is trivial if the three slopes do not satisfy the equation of tangents. -/
lemma ker_diag {q₀ q₁ q₃ ρ d0 d1 r s : ℝ} (ρ0 : 0 < ρ) (ne : (q₀ - q₁) * (1 + q₀ * q₃) + (q₀ - q₃) * (1 + q₀ * q₁) ≠ 0)
    (h0 : d0 - q₀ * d1 = 0) (h2 : (r - s) - q₀ * (r + s) = 0)
    (h1 : d0 + (r * (1 + ρ) - s * ρ) / ((1 + ρ) ^ 2 + ρ ^ 2) - q₁ * (d1 + (r * ρ + s * (1 + ρ)) / ((1 + ρ) ^ 2 + ρ ^ 2)) = 0)
    (h3 : d0 + (r * ρ - s * (1 + ρ)) / ((1 + ρ) ^ 2 + ρ ^ 2) - q₃ * (d1 + (r * (1 + ρ) + s * ρ) / ((1 + ρ) ^ 2 + ρ ^ 2)) = 0) : d0 = 0 ∧ d1 = 0 ∧ r = 0 ∧ s = 0 := by
  have N0 : 0 < (1 + ρ) ^ 2 + ρ ^ 2 := by positivity
  set N := (1 + ρ) ^ 2 + ρ ^ 2
  obtain ⟨β, hβ⟩ : ∃ β, β = (r + s) / 2 := ⟨_, rfl⟩
  have hr : r = β * (1 + q₀) := by rw [hβ]; linarith
  have hs : s = β * (1 - q₀) := by rw [hβ]; linarith
  have hd : d0 = q₀ * d1 := by linarith
  subst hd; subst hr; subst hs
  field_simp at h1 h3
  set Z := d1 * N + β * (1 + 2 * ρ) with hZ
  have E1 : (q₀ - q₁) * Z + β * (1 + q₀ * q₁) = 0 := by rw [hZ]; linear_combination h1
  have E3 : (q₀ - q₃) * Z - β * (1 + q₀ * q₃) = 0 := by rw [hZ]; linear_combination h3
  have b0 : β = 0 := by
    have : β * ((q₀ - q₁) * (1 + q₀ * q₃) + (q₀ - q₃) * (1 + q₀ * q₁)) = 0 := by linear_combination (q₀ - q₃) * E1 - (q₀ - q₁) * E3
    exact (mul_eq_zero.1 this).resolve_right ne
  have z0 : Z = 0 := by
    by_contra zn
    rw [b0] at E1 E3
    have k1 : q₀ - q₁ = 0 := (mul_eq_zero.1 (by linarith : (q₀ - q₁) * Z = 0)).resolve_right zn
    have k3 : q₀ - q₃ = 0 := (mul_eq_zero.1 (by linarith : (q₀ - q₃) * Z = 0)).resolve_right zn
    exact ne (by rw [k1, k3]; ring)
  have : d1 = 0 := by
    rw [b0] at hZ; rw [hZ] at z0
    exact (mul_eq_zero.1 (by linarith : d1 * N = 0)).resolve_right N0.ne'
  rw [b0, this]; simp

/-- **Three slopes**: `g` differentiable at `u - φ, u, u + φ` with slopes that do not satisfy the equation of tangents ⟹ the square with a diagonal on the ray `u` is essential. -/
theorem three_slopes {y u φ q₀ q₁ q₃ r : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi / 4) (d0 : HasDerivAt g q₀ u) (d1 : HasDerivAt g q₁ (u - φ)) (d3 : HasDerivAt g q₃ (u + φ))
    (oI : IsOpen I) (oC : IsOpen C) (cg : ContinuousOn g I) (hr : r ≤ 1 / 2) (hW : ‖W (dg y u φ)‖ < r) (hI : ∀ j, X (dg y u φ) j ∈ I) (hC : ∀ j, LabP g (dg y u φ) j ∈ C)
    (ne : (q₀ - q₁) * (1 + q₀ * q₃) + (q₀ - q₃) * (1 + q₀ * q₁) ≠ 0) : EssP g I C r := by
  obtain ⟨ρ, ρ0, eW, -, x0, x1, x2, x3, sl⟩ := dg_facts (y := y) (u := u) h0 h1
  obtain ⟨L', hL, form⟩ := LabP_deriv (g := g) sl (q := ![q₀, q₁, q₀, q₃]) fun j => by
    fin_cases j
    · show HasDerivAt g q₀ (X _ 0); rw [x0]; exact d0
    · show HasDerivAt g q₁ (X _ 1); rw [x1]; exact d1
    · show HasDerivAt g q₀ (X _ 2); rw [x2]; exact d0
    · show HasDerivAt g q₃ (X _ 3); rw [x3]; exact d3
  have cX : ∀ j, ContinuousAt (fun z => X z j) (dg y u φ) := fun j =>
    (Complex.continuous_im.continuousAt.comp (Φ_deriv (sl j)).continuousAt).congr (Eventually.of_forall fun z => Φ_im j z)
  refine ess_of_deriv hL (fun d hd => ?_) ?_ (LabP_cont (h := fun z => z) cg continuousOn_id fun z hz => ⟨hz.2.1.trans_le hr, fun j => (hz.2.2 j).1⟩)
  · have N0 : 0 < (1 + ρ) ^ 2 + ρ ^ 2 := by positivity
    have f : ∀ j, (EL d + (1 + cz j * W (dg y u φ))⁻¹ * cz j * W d).re - (![q₀, q₁, q₀, q₃] : Fin 4 → ℝ) j * (EL d + (1 + cz j * W (dg y u φ))⁻¹ * cz j * W d).im = 0 := fun j => by rw [← form, hd]; rfl
    set r' := (W d).re with hr'
    set s' := (W d).im with hs'
    have w : W d = ⟨r', s'⟩ := rfl
    have f0 := f 0; have f1 := f 1; have f2 := f 2; have f3 := f 3
    have i1 : (1 + cz 1 * W (dg y u φ))⁻¹ * cz 1 * W d = ⟨(r' * (1 + ρ) - s' * ρ) / ((1 + ρ) ^ 2 + ρ ^ 2), (r' * ρ + s' * (1 + ρ)) / ((1 + ρ) ^ 2 + ρ ^ 2)⟩ := by
      have n0 := Complex.slitPlane_ne_zero (sl 1)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ n0, eW, w]
      apply Complex.ext <;> simp [cz] <;> field_simp <;> ring
    have i2 : (1 + cz 2 * W (dg y u φ))⁻¹ * cz 2 * W d = ⟨(r' - s') / (1 + 2 * ρ), (r' + s') / (1 + 2 * ρ)⟩ := by
      have n0 := Complex.slitPlane_ne_zero (sl 2)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ n0, eW, w]
      apply Complex.ext <;> simp [cz] <;> field_simp <;> ring
    have i3 : (1 + cz 3 * W (dg y u φ))⁻¹ * cz 3 * W d = ⟨(r' * ρ - s' * (1 + ρ)) / ((1 + ρ) ^ 2 + ρ ^ 2), (r' * (1 + ρ) + s' * ρ) / ((1 + ρ) ^ 2 + ρ ^ 2)⟩ := by
      have n0 := Complex.slitPlane_ne_zero (sl 3)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ n0, eW, w]
      apply Complex.ext <;> simp [cz] <;> field_simp <;> ring
    rw [i1] at f1; rw [i2] at f2; rw [i3] at f3
    have f0 : d 0 - q₀ * d 1 = 0 := by simpa [cz, EL_apply] using f0
    have f1 : d 0 + (r' * (1 + ρ) - s' * ρ) / ((1 + ρ) ^ 2 + ρ ^ 2) - q₁ * (d 1 + (r' * ρ + s' * (1 + ρ)) / ((1 + ρ) ^ 2 + ρ ^ 2)) = 0 := by simpa [EL_apply] using f1
    have f2 : d 0 + (r' - s') / (1 + 2 * ρ) - q₀ * (d 1 + (r' + s') / (1 + 2 * ρ)) = 0 := by simpa [EL_apply] using f2
    have f3 : d 0 + (r' * ρ - s' * (1 + ρ)) / ((1 + ρ) ^ 2 + ρ ^ 2) - q₃ * (d 1 + (r' * (1 + ρ) + s' * ρ) / ((1 + ρ) ^ 2 + ρ ^ 2)) = 0 := by simpa [EL_apply] using f3
    have f2 : (r' - s') - q₀ * (r' + s') = 0 := by
      have p : 0 < 1 + 2 * ρ := by linarith
      have : ((r' - s') - q₀ * (r' + s')) / (1 + 2 * ρ) = 0 := by linear_combination f2 - f0
      exact (div_eq_zero_iff.1 this).resolve_right p.ne'
    obtain ⟨k0, k1, k2, k3⟩ := ker_diag ρ0 ne f0 f2 f1 f3
    have k2 : d 3 - d 2 = 0 := k2
    have k3 : d 2 - d 1 = 0 := k3
    funext i; fin_cases i
    · exact k0
    · exact k1
    · show d 2 = 0; linarith
    · show d 3 = 0; linarith
  · have w0 : W (dg y u φ) ≠ 0 := fun h => by rw [eW] at h; exact ρ0.ne' (congrArg Complex.re h)
    have cL : ∀ j, ContinuousAt (fun z => LabP g z j) (dg y u φ) := fun j => (continuous_apply j).continuousAt.comp hL.continuousAt
    filter_upwards [W_cont.continuousAt.eventually_ne w0, W_cont.norm.continuousAt.eventually_lt continuousAt_const hW, eventually_all.2 fun j => (cX j).eventually_mem (oI.mem_nhds (hI j)),
      eventually_all.2 fun j => (cL j).eventually_mem (oC.mem_nhds (hC j))] with z k1 k2 k3 k4
    exact ⟨k1, k2, fun j => ⟨k3 j, k4 j⟩⟩

end Gap.ParW504
