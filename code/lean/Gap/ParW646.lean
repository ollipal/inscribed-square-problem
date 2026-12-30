import Gap.AreaIdentity

/-!
# ParW646: the exact area law for a moving square, in polar coordinates

Paper: "Folded spirals without inscribed squares", Lemma 4 (b).

Corners `0, 1, 2, 3 = R, D, A, L` in cyclic order, `P k = r k · e^{iθ k}`; the angles are real numbers, so a curve may wind around the centre. `D`, `A` lie on the outer graph `r = W(θ)` (in the paper `v`), `R` on the graph `r = C(θ)`, `L` is free.
`𝒬 = ½∫_{θ_A}^{θ_D} W² - ½∫_{θ_L}^{θ_R} C²` (`Q`), formula (4) of the paper.

* `alt_polar`: `Σ(-1)^k r_k² θ_k' = 0`, formula (5).
* `exact_deriv`, `exact_integral`: `½r_R² dθ_R - ½r_L² dθ_L = d(½∫_{θ_A}^{θ_D} W²)`, at a point and integrated along a path.
* **`law_deriv`, `law_integral`: Lemma 4 (b)**, `d𝒬 = -½(r_L² - C(θ_L)²) dθ_L`.
* `strip_le`, `strip_ge`: what Proposition 5 takes from it. For any continuous `B` and `θ_L` nondecreasing: `r_L² ≤ B(θ_L)²` along the path gives `½∫_{θ_L(a)}^{θ_L(b)} (C² - B²) ≤ 𝒬(b) - 𝒬(a)`, and `r_L² ≥ B(θ_L)²` gives `≥`.
  With `B = C`: `𝒬` is monotone (`Q_mono`, `Q_anti`). With `B` the other leg: the area of the strip.

The integrated forms ask only that the eight functions `r k`, `θ k` are *absolutely continuous* (Lipschitz is enough); `W`, `C`, `B` are continuous. Hypotheses, not proved here: the squares exist and move like this, and `θ_L` is nondecreasing.
-/

namespace Gap.ParW646

open Set Filter Topology MeasureTheory Finset
open scoped NNReal

/-- The point with polar coordinates `r`, `θ`. -/
noncomputable def P (r θ : ℝ) : ℂ := r * Complex.exp (θ * Complex.I)

/-- The four points `R, D, A, L` are the corners of a square in cyclic order, with orientation `σ = ±i` (one point is allowed). -/
def IsSqr (σ : ℂ) (r θ : Fin 4 → ℝ) : Prop := ∃ m v : ℂ, ∀ k : Fin 4, P (r k) (θ k) = m + σ ^ (k : ℕ) * v

/-- `½ Im(z̄ dz) = ½ r² dθ`. -/
lemma cross_polar {r θ : ℝ → ℝ} {r' θ' t : ℝ} (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    ∃ d, HasDerivAt (fun τ => P (r τ) (θ τ)) d t ∧ cross (P (r t) (θ t)) d = r t ^ 2 * θ' := by
  refine ⟨_, hr.ofReal_comp.mul ((hθ.ofReal_comp.mul_const Complex.I).cexp), ?_⟩
  have e : Complex.exp (θ t * Complex.I) = ⟨Real.cos (θ t), Real.sin (θ t)⟩ := by
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _
  simp only [P, e, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination (r t ^ 2 * θ') * Real.sin_sq_add_cos_sq (θ t)

/-- **The alternating sum in polar coordinates:** `r_R² dθ_R - r_D² dθ_D + r_A² dθ_A - r_L² dθ_L = 0` for a moving square. -/
theorem alt_polar {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I) {r θ : Fin 4 → ℝ → ℝ} {r' θ' : Fin 4 → ℝ} {t : ℝ} (hr : ∀ k, HasDerivAt (r k) (r' k) t) (hθ : ∀ k, HasDerivAt (θ k) (θ' k) t)
    (sq : ∀ᶠ τ in 𝓝 t, IsSqr σ (fun k => r k τ) fun k => θ k τ) : r 0 t ^ 2 * θ' 0 - r 1 t ^ 2 * θ' 1 + r 2 t ^ 2 * θ' 2 - r 3 t ^ 2 * θ' 3 = 0 := by
  choose d hd cd using fun k => cross_polar (hr k) (hθ k)
  have s2 : σ ^ 2 = -1 := by rcases hσ with h | h <;> rw [h] <;> simp
  -- two of the corners are fixed linear combinations of the two others
  have L : ∀ᶠ τ in 𝓝 t, P (r 0 τ) (θ 0 τ) = (P (r 1 τ) (θ 1 τ) + P (r 3 τ) (θ 3 τ) - σ * (P (r 1 τ) (θ 1 τ) - P (r 3 τ) (θ 3 τ))) / 2 ∧
      P (r 2 τ) (θ 2 τ) = (P (r 1 τ) (θ 1 τ) + P (r 3 τ) (θ 3 τ) + σ * (P (r 1 τ) (θ 1 τ) - P (r 3 τ) (θ 3 τ))) / 2 := by
    filter_upwards [sq] with τ ⟨m, v, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, show ((3 : Fin 4) : ℕ) = 3 from rfl] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    constructor
    · linear_combination (v * (1 - σ ^ 2) / 2 - σ * v / 2 + v / 2) * s2
    · linear_combination (v * (1 + σ ^ 2) / 2 - σ * v / 2 - v / 2) * s2
  have D0 : d 0 = (d 1 + d 3 - σ * (d 1 - d 3)) / 2 := (hd 0).unique ((((hd 1).add (hd 3)).sub (((hd 1).sub (hd 3)).const_mul σ)).div_const 2 |>.congr_of_eventuallyEq (L.mono fun τ h => h.1))
  have D2 : d 2 = (d 1 + d 3 + σ * (d 1 - d 3)) / 2 := (hd 2).unique ((((hd 1).add (hd 3)).add (((hd 1).sub (hd 3)).const_mul σ)).div_const 2 |>.congr_of_eventuallyEq (L.mono fun τ h => h.2))
  obtain ⟨L0, L2⟩ := L.self_of_nhds
  rw [← cd 0, ← cd 1, ← cd 2, ← cd 3, D0, D2, L0, L2]
  generalize P (r 1 t) (θ 1 t) = p; generalize P (r 3 t) (θ 3 t) = q
  have half : ∀ z : ℂ, z / 2 = ⟨z.re / 2, z.im / 2⟩ := fun z => by apply Complex.ext <;> simp
  rcases hσ with h | h <;> rw [h] <;>
    simp only [half, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] <;> ring

/-! ## The law at a point -/

variable {W C B : ℝ → ℝ} {σ : ℂ} {r θ : Fin 4 → ℝ → ℝ}

/-- The area `½∫_{x}^{y} F² dθ` between two moving rays. -/
noncomputable def Ar (F : ℝ → ℝ) (x y : ℝ) : ℝ := (∫ s in x..y, F s ^ 2) / 2

/-- `𝒬 = ½∫_{θ_A}^{θ_D} W² - ½∫_{θ_L}^{θ_R} C²`. -/
noncomputable def Q (W C : ℝ → ℝ) (θ : Fin 4 → ℝ → ℝ) (t : ℝ) : ℝ := Ar W (θ 2 t) (θ 1 t) - Ar C (θ 3 t) (θ 0 t)

lemma Ar_split (cW : Continuous W) (x y : ℝ) : Ar W x y = Ar W 0 y - Ar W 0 x := by
  have i : ∀ a b, IntervalIntegrable (fun s => W s ^ 2) volume a b := fun a b => (cW.pow 2).intervalIntegrable a b
  simp only [Ar]; rw [← intervalIntegral.integral_interval_sub_left (i 0 y) (i 0 x)]; ring

lemma Ar_deriv (cW : Continuous W) (x : ℝ) : HasDerivAt (Ar W 0) (W x ^ 2 / 2) x :=
  (intervalIntegral.integral_hasDerivAt_right ((cW.pow 2).intervalIntegrable _ _) ((cW.pow 2).stronglyMeasurableAtFilter _ _) (cW.pow 2).continuousAt).div_const 2

lemma Ar_deriv₂ (cW : Continuous W) {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ => Ar W (x τ) (y τ)) (W (y t) ^ 2 / 2 * y' - W (x t) ^ 2 / 2 * x') t := by
  simp_rw [Ar_split cW (x _) (y _)]
  exact ((Ar_deriv cW (y t)).comp t hy).sub ((Ar_deriv cW (x t)).comp t hx)

/-- **`½r_R² dθ_R - ½r_L² dθ_L` is exact** along squares with `A`, `D` on the graph of `W`: it is the differential of `½∫_{θ_A}^{θ_D} W²`. Nothing is asked of `R`, `L`. -/
theorem exact_deriv (hσ : σ = Complex.I ∨ σ = -Complex.I) (cW : Continuous W) {r' θ' : Fin 4 → ℝ} {t : ℝ} (hr : ∀ k, HasDerivAt (r k) (r' k) t) (hθ : ∀ k, HasDerivAt (θ k) (θ' k) t)
    (sq : ∀ᶠ τ in 𝓝 t, IsSqr σ (fun k => r k τ) fun k => θ k τ) (hD : r 1 t = W (θ 1 t)) (hA : r 2 t = W (θ 2 t)) :
    HasDerivAt (fun τ => Ar W (θ 2 τ) (θ 1 τ)) (r 0 t ^ 2 / 2 * θ' 0 - r 3 t ^ 2 / 2 * θ' 3) t := by
  convert Ar_deriv₂ cW (hθ 2) (hθ 1) using 1
  have := alt_polar hσ hr hθ sq
  rw [← hD, ← hA]; linear_combination this / 2

/-- **Lemma 4 (b) of the paper, at a point:** `d𝒬 = -½(r_L² - C(θ_L)²) dθ_L`. -/
theorem law_deriv (hσ : σ = Complex.I ∨ σ = -Complex.I) (cW : Continuous W) (cC : Continuous C) {r' θ' : Fin 4 → ℝ} {t : ℝ} (hr : ∀ k, HasDerivAt (r k) (r' k) t) (hθ : ∀ k, HasDerivAt (θ k) (θ' k) t)
    (sq : ∀ᶠ τ in 𝓝 t, IsSqr σ (fun k => r k τ) fun k => θ k τ) (hD : r 1 t = W (θ 1 t)) (hA : r 2 t = W (θ 2 t)) (hR : r 0 t = C (θ 0 t)) :
    HasDerivAt (Q W C θ) (-((r 3 t ^ 2 - C (θ 3 t) ^ 2) / 2 * θ' 3)) t := by
  refine HasDerivAt.congr_deriv (f := Q W C θ) ((exact_deriv hσ cW hr hθ sq hD hA).sub (Ar_deriv₂ cC (hθ 3) (hθ 0))) ?_
  rw [← hR]; ring

/-! ## The integrated law, for absolutely continuous paths -/

/-- A path of squares over `[a, b]` with `D`, `A` on the graph of `W` and `R` on that of `C`; the eight coordinates are absolutely continuous. -/
structure Path (σ : ℂ) (W C : ℝ → ℝ) (r θ : Fin 4 → ℝ → ℝ) (a b : ℝ) : Prop where
  hσ : σ = Complex.I ∨ σ = -Complex.I
  cW : Continuous W
  cC : Continuous C
  hr : ∀ k, AbsolutelyContinuousOnInterval (r k) a b
  hθ : ∀ k, AbsolutelyContinuousOnInterval (θ k) a b
  sq : ∀ t ∈ uIcc a b, IsSqr σ (fun k => r k t) fun k => θ k t
  hD : ∀ t ∈ uIcc a b, r 1 t = W (θ 1 t)
  hA : ∀ t ∈ uIcc a b, r 2 t = W (θ 2 t)
  hR : ∀ t ∈ uIcc a b, r 0 t = C (θ 0 t)

variable {a b : ℝ}

/-- `t ↦ ½∫_0^{x(t)} W²` is absolutely continuous if `x` is. -/
lemma Ar_ac (cW : Continuous W) {x : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x a b) : AbsolutelyContinuousOnInterval (fun t => Ar W 0 (x t)) a b := by
  have c1 : ContDiff ℝ 1 (Ar W 0) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (Ar_deriv cW s).differentiableAt, ?_⟩
    rw [show deriv (Ar W 0) = fun s => W s ^ 2 / 2 from funext fun s => (Ar_deriv cW s).deriv]
    fun_prop
  obtain ⟨c, hc⟩ := (c1.locallyLipschitz.locallyLipschitzOn (s := x '' uIcc a b)).exists_lipschitzOnWith_of_compact (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact hc.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx

lemma Ar_ac₂ (cW : Continuous W) {x y : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x a b) (hy : AbsolutelyContinuousOnInterval y a b) : AbsolutelyContinuousOnInterval (fun t => Ar W (x t) (y t)) a b := by
  simp_rw [Ar_split cW (x _) (y _)]
  exact (Ar_ac cW hy).fun_sub (Ar_ac cW hx)

/-- Almost every parameter is an inner point of `[a, b]` where all eight coordinates have derivatives. -/
lemma Path.ae (H : Path σ W C r θ a b) : ∀ᵐ t, t ∈ uIoc a b → uIcc a b ∈ 𝓝 t ∧ t ∈ uIcc a b ∧ (∀ k, HasDerivAt (r k) (deriv (r k) t) t) ∧ ∀ k, HasDerivAt (θ k) (deriv (θ k) t) t := by
  have h1 : ∀ᵐ t, ∀ k, t ∈ uIcc a b → DifferentiableAt ℝ (r k) t := ae_all_iff.2 fun k => (H.hr k).ae_differentiableAt
  have h2 : ∀ᵐ t, ∀ k, t ∈ uIcc a b → DifferentiableAt ℝ (θ k) t := ae_all_iff.2 fun k => (H.hθ k).ae_differentiableAt
  have h3 : ∀ᵐ t : ℝ, t ≠ max a b := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, h2, h3] with t h1 h2 h3 ht
  have m := uIoc_subset_uIcc ht
  refine ⟨Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 h3), m, fun k => (h1 k m).hasDerivAt, fun k => (h2 k m).hasDerivAt⟩

/-- **The exact form, integrated:** `½∫_{θ_A}^{θ_D} W²` changes by `∫ ½r_R² dθ_R - ½r_L² dθ_L`. -/
theorem exact_integral (H : Path σ W C r θ a b) :
    Ar W (θ 2 b) (θ 1 b) - Ar W (θ 2 a) (θ 1 a) = ∫ t in a..b, (r 0 t ^ 2 / 2 * deriv (θ 0) t - r 3 t ^ 2 / 2 * deriv (θ 3) t) := by
  rw [← (Ar_ac₂ H.cW (H.hθ 2) (H.hθ 1)).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [H.ae] with t h ht
  obtain ⟨n, m, h1, h2⟩ := h ht
  exact (exact_deriv H.hσ H.cW h1 h2 (eventually_of_mem n H.sq) (H.hD t m) (H.hA t m)).deriv

lemma Q_ac (H : Path σ W C r θ a b) : AbsolutelyContinuousOnInterval (Q W C θ) a b := (Ar_ac₂ H.cW (H.hθ 2) (H.hθ 1)).fun_sub (Ar_ac₂ H.cC (H.hθ 3) (H.hθ 0))

lemma Q_ae (H : Path σ W C r θ a b) : ∀ᵐ t, t ∈ uIoc a b → deriv (Q W C θ) t = -((r 3 t ^ 2 - C (θ 3 t) ^ 2) / 2 * deriv (θ 3) t) := by
  filter_upwards [H.ae] with t h ht
  obtain ⟨n, m, h1, h2⟩ := h ht
  exact (law_deriv H.hσ H.cW H.cC h1 h2 (eventually_of_mem n H.sq) (H.hD t m) (H.hA t m) (H.hR t m)).deriv

/-- **Lemma 4 (b) of the paper, integrated:** `𝒬(b) - 𝒬(a) = -∫ ½(r_L² - C(θ_L)²) dθ_L`, without error term. -/
theorem law_integral (H : Path σ W C r θ a b) : Q W C θ b - Q W C θ a = -∫ t in a..b, (r 3 t ^ 2 - C (θ 3 t) ^ 2) / 2 * deriv (θ 3) t := by
  rw [← (Q_ac H).integral_deriv_eq_sub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr_ae (Q_ae H)

/-! ## What Proposition 5 of the paper uses -/

/-- `½∫_{θ_L(a)}^{θ_L(b)} (C² - B²)` as an integral along the path. -/
lemma strip_integral (cC : Continuous C) (cB : Continuous B) {x : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t => Ar C 0 (x t) - Ar B 0 (x t)) a b ∧
    (Ar C 0 (x b) - Ar B 0 (x b)) - (Ar C 0 (x a) - Ar B 0 (x a)) = (∫ s in x a..x b, (C s ^ 2 - B s ^ 2)) / 2 := by
  refine ⟨(Ar_ac cC hx).fun_sub (Ar_ac cB hx), ?_⟩
  rw [intervalIntegral.integral_sub (f := fun s => C s ^ 2) (g := fun s => B s ^ 2) ((cC.pow 2).intervalIntegrable _ _) ((cB.pow 2).intervalIntegrable _ _)]
  have h1 := Ar_split cC (x a) (x b); have h2 := Ar_split cB (x a) (x b)
  simp only [Ar] at h1 h2 ⊢; linarith

/-- Comparison of two absolutely continuous functions by their derivatives. -/
lemma compare {f g : ℝ → ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) (h : ∀ᵐ t, t ∈ uIoc a b → deriv f t ≤ deriv g t) : f b - f a ≤ g b - g a := by
  rw [← hf.integral_deriv_eq_sub, ← hg.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv hg.intervalIntegrable_deriv ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have h3 : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  filter_upwards [h, h3] with t ht h3 m
  exact ht (by rw [uIoc_of_le hab]; exact ⟨lt_of_le_of_ne m.1 h3.symm, m.2⟩)

lemma mono_deriv {x : ℝ → ℝ} {t : ℝ} (mx : MonotoneOn x (uIcc a b)) (n : uIcc a b ∈ 𝓝 t) (d : HasDerivAt x (deriv x t) t) : 0 ≤ deriv x t := by
  rw [← d.hasDerivWithinAt.derivWithin (s := uIcc a b) (uniqueDiffWithinAt_of_mem_nhds n)]
  exact mx.derivWithin_nonneg

lemma strip_ae (H : Path σ W C r θ a b) (cB : Continuous B) (mL : MonotoneOn (θ 3) (uIcc a b)) :
    ∀ᵐ t, t ∈ uIoc a b → t ∈ uIcc a b ∧ 0 ≤ deriv (θ 3) t ∧ deriv (Q W C θ) t = -((r 3 t ^ 2 - C (θ 3 t) ^ 2) / 2 * deriv (θ 3) t) ∧
      deriv (fun t => Ar C 0 (θ 3 t) - Ar B 0 (θ 3 t)) t = (C (θ 3 t) ^ 2 - B (θ 3 t) ^ 2) / 2 * deriv (θ 3) t := by
  filter_upwards [H.ae, Q_ae H] with t h q ht
  obtain ⟨n, m, -, h2⟩ := h ht
  refine ⟨m, mono_deriv mL n (h2 3), q ht, ?_⟩
  have e : HasDerivAt (fun t => Ar C 0 (θ 3 t) - Ar B 0 (θ 3 t)) _ t := ((Ar_deriv H.cC _).comp t (h2 3)).sub ((Ar_deriv cB _).comp t (h2 3))
  rw [e.deriv]; ring

/-- **The strip from below:** if the free corner stays below `B` (`r_L² ≤ B(θ_L)²`) and moves forward, `½∫_{θ_L(a)}^{θ_L(b)} (C² - B²) ≤ 𝒬(b) - 𝒬(a)`. With `B = C₋`, `C = C₊` the left side is the area of the strip. -/
theorem strip_le (H : Path σ W C r θ a b) (hab : a ≤ b) (cB : Continuous B) (mL : MonotoneOn (θ 3) (uIcc a b)) (hL : ∀ t ∈ uIcc a b, r 3 t ^ 2 ≤ B (θ 3 t) ^ 2) :
    (∫ s in θ 3 a..θ 3 b, (C s ^ 2 - B s ^ 2)) / 2 ≤ Q W C θ b - Q W C θ a := by
  obtain ⟨ac, e⟩ := strip_integral H.cC cB (H.hθ 3)
  rw [← e]
  refine compare hab ac (Q_ac H) ?_
  filter_upwards [strip_ae H cB mL] with t h ht
  obtain ⟨m, d0, q, s⟩ := h ht
  rw [q, s]
  have := mul_le_mul_of_nonneg_right (hL t m) d0
  linarith

/-- **The strip from above:** if the free corner stays above `B` and moves forward, `𝒬(b) - 𝒬(a) ≤ ½∫_{θ_L(a)}^{θ_L(b)} (C² - B²)`. With `B = C₊`, `C = C₋`: the area of the strip is at most `𝒬(a) - 𝒬(b)`. -/
theorem strip_ge (H : Path σ W C r θ a b) (hab : a ≤ b) (cB : Continuous B) (mL : MonotoneOn (θ 3) (uIcc a b)) (hL : ∀ t ∈ uIcc a b, B (θ 3 t) ^ 2 ≤ r 3 t ^ 2) :
    Q W C θ b - Q W C θ a ≤ (∫ s in θ 3 a..θ 3 b, (C s ^ 2 - B s ^ 2)) / 2 := by
  obtain ⟨ac, e⟩ := strip_integral H.cC cB (H.hθ 3)
  rw [← e]
  refine compare hab (Q_ac H) ac ?_
  filter_upwards [strip_ae H cB mL] with t h ht
  obtain ⟨m, d0, q, s⟩ := h ht
  rw [q, s]
  have := mul_le_mul_of_nonneg_right (hL t m) d0
  linarith

/-- Free corner above the graph of `C`: `𝒬` does not grow. -/
theorem Q_anti (H : Path σ W C r θ a b) (hab : a ≤ b) (mL : MonotoneOn (θ 3) (uIcc a b)) (hL : ∀ t ∈ uIcc a b, C (θ 3 t) ^ 2 ≤ r 3 t ^ 2) : Q W C θ b ≤ Q W C θ a := by
  have := strip_ge H hab H.cC mL hL
  simp only [sub_self, intervalIntegral.integral_zero, zero_div] at this; linarith

/-- Free corner below the graph of `C`: `𝒬` does not fall. -/
theorem Q_mono (H : Path σ W C r θ a b) (hab : a ≤ b) (mL : MonotoneOn (θ 3) (uIcc a b)) (hL : ∀ t ∈ uIcc a b, r 3 t ^ 2 ≤ C (θ 3 t) ^ 2) : Q W C θ a ≤ Q W C θ b := by
  have := strip_le H hab H.cC mL hL
  simp only [sub_self, intervalIntegral.integral_zero, zero_div] at this; linarith

end Gap.ParW646
