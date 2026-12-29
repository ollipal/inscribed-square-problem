import Mathlib
import Gap.ParW470

/-!
# ParW473: essential squares on four vertical translates of a graph

Paper: "Homothets and translates of a Hölder curve without stable squares", Section 2 (definition; Lemma 2.7), for Theorem B.

`Lab s P (η, ξ₀, ξ₁, ξ₂)`: the numbers `y_j - P(x_j)` for the corners `(ξ₀, η)`, `(ξ₁, η + sρ)`, `(ξ₂, η + s(ρ - σ))`, `(ξ₀ - ξ₁ + ξ₂, η - sσ)`, `σ = ξ₁ - ξ₀`, `ρ = ξ₂ - ξ₁`. For `s = 1` these are the corners of a square, for `s = 0` a level quadruple.
`EssT g I C`: **an essential square on the translates `g + c`, `c ∈ C`, with abscissae in `I`**: an injective continuous image of the 4-cube in the space of squares, all of positive size, with abscissae in `I` and values in `C`,
on which the four values form a cell (`ParW470.TCell`) after an invertible linear map. This is the form in which "stable" is used here.

**Proved.** `EssT.square`: a square of positive size with its corners on four given translates. `tcell_near`, `tcell_scale`, `tcell_box`: near maps and rescaled maps keep the cell. `not_essT_affine`: affine functions have no essential square.
`two_slopes` (Lemma 2.7): a function with different derivatives at two points has one.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW473
open Gap.ParW470

variable {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {v : Fin n → ℝ} {g : ℝ → ℝ} {I C : Set ℝ}

/-! ## Cells: near maps, scaling, boxes -/

/-- **Stability in the map**: a near map has the same cell. -/
theorem tcell_near (h : TCell F v) : ∃ ε > 0, ∀ F' : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn F' (Q n) → (∀ x ∈ Q n, ∀ i, |F' x i - F x i| ≤ ε) → TCell F' v := by
  obtain ⟨m, m0, hm⟩ := h.margin
  have n0 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨m / (2 * (n + 1)), by positivity, fun F' cF' hF => ⟨cF', fun i x hx e e0 => ?_, fun i x hx e e0 => ?_⟩⟩
  all_goals
    have b := abs_le.1 (hF x hx i)
    have q1 : m / (2 * ((n : ℝ) + 1)) ≤ m / 2 := by gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have s : sm F v i x < m := by
      calc sm F v i x ≤ ∑ j ∈ Finset.Iio i, m / (2 * ((n : ℝ) + 1)) := Finset.sum_le_sum fun j hj => by rw [← e j (Finset.mem_Iio.1 hj), abs_sub_comm]; exact hF x hx j
        _ = (i : ℕ) * (m / (2 * ((n : ℝ) + 1))) := by rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (m / (2 * ((n : ℝ) + 1))) := by
          gcongr
          have : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.2.le
          linarith
        _ = m / 2 := by field_simp
        _ < m := by linarith
  · rcases le_max_iff.1 ((hm i x hx).1 e0) with g | g
    · linarith
    · linarith [b.2]
  · rcases le_max_iff.1 ((hm i x hx).2 e0) with g | g
    · linarith
    · linarith [b.1]

theorem tcell_scale (h : TCell F v) {e : ℝ} (he : 0 < e) (w : Fin n → ℝ) : TCell (fun x => w + e • F x) (w + e • v) := by
  refine ⟨continuousOn_const.add (h.cont.const_smul e), fun i x hx p e0 => ?_, fun i x hx p e0 => ?_⟩
  all_goals
    have p' : ∀ j < i, F x j = v j := fun j hj => by
      have := p j hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
      exact mul_left_cancel₀ he.ne' this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have := mul_lt_mul_of_pos_left (h.lo i x hx p' e0) he; linarith
  · have := mul_lt_mul_of_pos_left (h.hi i x hx p' e0) he; linarith

/-- A map near a dilation of the cube is a cell. -/
theorem tcell_box (cF : ContinuousOn F (Q n)) {δ : ℝ} (h : ∀ x ∈ Q n, ∀ i, |F x i - v i - δ * (2 * x i - 1)| < δ) : TCell F v :=
  ⟨cF, fun i x hx _ e => by have := abs_lt.1 (h x hx i); rw [e] at this; linarith, fun i x hx _ e => by have := abs_lt.1 (h x hx i); rw [e] at this; linarith⟩

/-! ## True squares on four translates -/

/-- The four labels for the parameter `s`. The corners are `(z₁, z₀)`, `(z₂, z₀ + sρ)`, `(z₃, z₀ + s(ρ - σ))`, `(z₁ - z₂ + z₃, z₀ - sσ)` with `σ = z₂ - z₁`, `ρ = z₃ - z₂`. `s = 1`: the corners of a true square. `s = 0`: `Psi`. -/
def Lab (s : ℝ) (P : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 - P (z 1), z 0 + s * (z 3 - z 2) - P (z 2), z 0 + s * ((z 3 - z 2) - (z 2 - z 1)) - P (z 3), z 0 - s * (z 2 - z 1) - P (z 1 - z 2 + z 3)]

lemma Lab_zero (P : ℝ → ℝ) (z) : Lab 0 P z = Psi P z := by simp [Lab, Psi]

/-- **An essential square** on four translates `g + c`, `c ∈ C`, with abscissae in `I`. -/
def EssT (g : ℝ → ℝ) (I C : Set ℝ) : Prop :=
  ∃ (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ), ContinuousOn h (Q 4) ∧ InjOn h (Q 4) ∧ M.det ≠ 0 ∧
    (∀ x ∈ Q 4, h x 1 ∈ I ∧ h x 2 ∈ I ∧ h x 3 ∈ I ∧ h x 1 - h x 2 + h x 3 ∈ I ∧ ¬ (h x 1 = h x 2 ∧ h x 2 = h x 3) ∧ ∀ j, Lab 1 g (h x) j ∈ C) ∧
    TCell (fun x => M.mulVec (Lab 1 g (h x))) v

lemma EssT.mono {I' C' : Set ℝ} (h : EssT g I C) (hI : I ⊆ I') (hC : C ⊆ C') : EssT g I' C' := by
  obtain ⟨h, M, v, ch, ih, dM, hh, T⟩ := h
  exact ⟨h, M, v, ch, ih, dM, fun x hx => by obtain ⟨a, b, c, d, e, f⟩ := hh x hx; exact ⟨hI a, hI b, hI c, hI d, e, fun j => hC (f j)⟩, T⟩

/-- **The square**: four translates `g + w_j`, `w_j ∈ C`, and a square `p₀p₁p₂p₃` of positive size, `p_j` on the graph of `g + w_j`. The sides `p₁ - p₀ = p₂ - p₃ = (σ, ρ)` and `p₂ - p₁ = p₃ - p₀ = (ρ, -σ)` are orthogonal and of equal length. -/
theorem EssT.square (h : EssT g I C) : ∃ (w x y : Fin 4 → ℝ) (ρ σ : ℝ), (∀ j, x j ∈ I ∧ w j ∈ C ∧ y j = g (x j) + w j) ∧ (ρ, σ) ≠ (0, 0) ∧
    x 1 = x 0 + σ ∧ y 1 = y 0 + ρ ∧ x 2 = x 1 + ρ ∧ y 2 = y 1 - σ ∧ x 3 = x 0 + ρ ∧ y 3 = y 0 - σ := by
  obtain ⟨h, M, v, ch, ih, dM, hh, T⟩ := h
  obtain ⟨x, hx, -⟩ := tcell_zero T
  obtain ⟨a, b, c, d, e, f⟩ := hh x hx
  refine ⟨Lab 1 g (h x), ![h x 1, h x 2, h x 3, h x 1 - h x 2 + h x 3], ![h x 0, h x 0 + (h x 3 - h x 2), h x 0 + ((h x 3 - h x 2) - (h x 2 - h x 1)), h x 0 - (h x 2 - h x 1)], h x 3 - h x 2, h x 2 - h x 1, fun j => ⟨?_, f j, ?_⟩, fun k => e ?_, ?_⟩
  · fin_cases j <;> simp <;> assumption
  · fin_cases j <;> simp [Lab]
  · have := Prod.ext_iff.1 k; simp only at this; constructor <;> linarith [this.1, this.2]
  · simp; refine ⟨by ring, by ring⟩

/-- **Negative case**: affine functions have no essential square. -/
theorem not_essT_affine {m c : ℝ} (hP : ∀ x ∈ I, g x = m * x + c) : ¬ EssT g I C := by
  rintro ⟨h, M, v, ch, ih, dM, hh, T⟩
  have lin : ∀ x ∈ Q 4, Lab 1 g (h x) 0 - Lab 1 g (h x) 1 + Lab 1 g (h x) 2 - Lab 1 g (h x) 3 = 0 := fun x hx => by
    obtain ⟨a, b, c', d, -⟩ := hh x hx
    simp only [Lab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hP _ a, hP _ b, hP _ c', hP _ d]; ring
  have inj : ∀ w w' : Fin 4 → ℝ, M.mulVec w = M.mulVec w' → w = w' := fun w w' e => Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 dM)) e
  obtain ⟨ε, ε0, op⟩ := tcell_open T
  obtain ⟨x, hx, ex⟩ := tcell_zero T
  let e : Fin 4 → ℝ := ![1, 0, 0, 0]
  set B := ‖M.mulVec e‖
  have B0 : 0 ≤ B := norm_nonneg _
  let t := ε / (B + 1)
  have t0 : 0 < t := by positivity
  obtain ⟨y, hy, ey⟩ := tcell_zero (op (v + t • M.mulVec e) fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos t0]
    calc t * |M.mulVec e i| ≤ t * (B + 1) := by gcongr; exact (norm_le_pi_norm (M.mulVec e) i).trans (by linarith)
      _ = ε := by simp only [t]; field_simp)
  have ex : M.mulVec (Lab 1 g (h x)) = v := ex
  have ey : M.mulVec (Lab 1 g (h y)) = v + t • M.mulVec e := ey
  have := inj (Lab 1 g (h y)) (Lab 1 g (h x) + t • e) (by rw [ey, Matrix.mulVec_add, Matrix.mulVec_smul, ex])
  have l1 := lin y hy; have l2 := lin x hx
  rw [this] at l1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero] at l1
  linarith

lemma Lab_cont {s : ℝ} {h : (Fin n → ℝ) → (Fin 4 → ℝ)} {D : Set (Fin n → ℝ)} (cg : ContinuousOn g I) (ch : ContinuousOn h D)
    (hh : ∀ x ∈ D, h x 1 ∈ I ∧ h x 2 ∈ I ∧ h x 3 ∈ I ∧ h x 1 - h x 2 + h x 3 ∈ I) : ContinuousOn (fun x => Lab s g (h x)) D := by
  have c : ∀ i, ContinuousOn (fun x => h x i) D := fun i => (continuous_apply i).comp_continuousOn ch
  have k1 := cg.comp (c 1) fun x hx => (hh x hx).1
  have k2 := cg.comp (c 2) fun x hx => (hh x hx).2.1
  have k3 := cg.comp (c 3) fun x hx => (hh x hx).2.2.1
  have k4 := cg.comp (((c 1).sub (c 2)).add (c 3)) fun x hx => (hh x hx).2.2.2
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (c 0).sub k1
  · exact ((c 0).add (continuousOn_const.mul ((c 3).sub (c 2)))).sub k2
  · exact ((c 0).add (continuousOn_const.mul (((c 3).sub (c 2)).sub ((c 2).sub (c 1))))).sub k3
  · exact ((c 0).sub (continuousOn_const.mul ((c 2).sub (c 1)))).sub k4

/-! ## Two slopes -/

/-- The inverse of the linear part of the labels at the square over `u`, `v`, slopes `p`, `q`. -/
noncomputable def B (p q : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let σ := (w 1 - w 0 - w 2 + w 3) / (q - p)
  let ρ := w 1 - w 0 + p * σ
  let a := (w 0 - w 3 - σ - q * ρ) / (q - p)
  ![w 0 + p * a, a, a + σ, a + σ + ρ]

lemma B_eq {p q : ℝ} (h : p ≠ q) (w : Fin 4 → ℝ) :
    B p q w 0 - p * B p q w 1 = w 0 ∧ B p q w 0 + (B p q w 3 - B p q w 2) - p * B p q w 2 = w 1 ∧
    B p q w 0 + ((B p q w 3 - B p q w 2) - (B p q w 2 - B p q w 1)) - q * B p q w 3 = w 2 ∧
    B p q w 0 - (B p q w 2 - B p q w 1) - q * (B p q w 1 - B p q w 2 + B p q w 3) = w 3 := by
  have : q - p ≠ 0 := sub_ne_zero.2 h.symm
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Two slopes**: if `g` is differentiable at `u ≠ v` with different slopes, the square with vertical sides over `u` and `v` is essential. -/
theorem two_slopes (cg : ContinuousOn g I) {u v p q c c₀ : ℝ} (hu : I ∈ 𝓝 u) (hv : I ∈ 𝓝 v) (uv : u ≠ v) (dp : HasDerivAt g p u) (dq : HasDerivAt g q v) (pq : p ≠ q)
    (small : |v - u| + |g v - g u| < c₀) (hC : ∀ t, |t - c| < c₀ → t ∈ C) : EssT g I C := by
  have cB : Continuous fun x : Fin 4 → ℝ => B p q (fun i => 2 * x i - 1) := continuous_pi fun i => by fin_cases i <;> (simp [B]; fun_prop)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc : IsCompact (Q 4)).exists_bound_of_continuousOn cB.continuousOn
  set K := max K₀ 1
  have K1 : 1 ≤ K := le_max_right _ _
  have K0 : 0 < K := by linarith
  have hK : ∀ x ∈ Q 4, ∀ i, |B p q (fun i => 2 * x i - 1) i| ≤ K := fun x hx i => (norm_le_pi_norm _ i).trans ((hK₀ x hx).trans (le_max_left _ _))
  have lo : ∀ {r w : ℝ}, HasDerivAt g r w → ∀ᶠ s in 𝓝 (0 : ℝ), |g (w + s) - g w - r * s| ≤ 1 / (4 * K) * |s| := fun {r w} d => by
    have := (hasDerivAt_iff_isLittleO_nhds_zero.1 d).bound (show (0 : ℝ) < 1 / (4 * K) by positivity)
    filter_upwards [this] with s hs
    simpa [mul_comm r s] using hs
  have nI : ∀ {w : ℝ}, I ∈ 𝓝 w → ∀ᶠ s in 𝓝 (0 : ℝ), w + s ∈ I := fun {w} hw => by
    have : Tendsto (fun s : ℝ => w + s) (𝓝 0) (𝓝 w) := by simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => w + s)
    exact this hw
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((lo dp).and ((lo dq).and ((nI hu).and (nI hv))))
  have hr : ∀ s, |s| < r → _ := fun s hs => @hr s (by simpa using hs)
  have uv' : 0 < |v - u| := abs_pos.2 (sub_ne_zero.2 uv.symm)
  obtain ⟨δ, δ0, h1, h2, h3⟩ : ∃ δ > 0, 3 * K * δ < r ∧ 2 * K * δ < |v - u| ∧ 2 * δ < c₀ - (|v - u| + |g v - g u|) := by
    have t : ∀ a b : ℝ, 0 < b → ∀ᶠ δ in 𝓝[>] (0 : ℝ), a * δ < b := fun a b hb => by
      have : Tendsto (fun δ : ℝ => a * δ) (𝓝[>] 0) (𝓝 0) := by simpa using ((continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun δ : ℝ => a * δ)).mono_left nhdsWithin_le_nhds
      exact this.eventually_lt_const hb
    obtain ⟨δ, ⟨⟨a, b⟩, d⟩, e⟩ := ((((t (3 * K) r r0).and (t (2 * K) _ uv')).and (t 2 _ (sub_pos.2 small))).and self_mem_nhdsWithin).exists
    exact ⟨δ, e, a, b, d⟩
  let β : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => B p q (fun i => 2 * x i - 1)
  let h : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![c + g u, u, u, v] + δ • β x
  have e0 : ∀ x, h x 0 = c + g u + δ * β x 0 := fun x => rfl
  have e1 : ∀ x, h x 1 = u + δ * β x 1 := fun x => rfl
  have e2 : ∀ x, h x 2 = u + δ * β x 2 := fun x => rfl
  have e3 : ∀ x, h x 3 = v + δ * β x 3 := fun x => rfl
  have e4 : ∀ x, h x 1 - h x 2 + h x 3 = v + δ * (β x 1 - β x 2 + β x 3) := fun x => by rw [e1, e2, e3]; ring
  have ch : Continuous h := continuous_const.add (cB.const_smul δ)
  have sz : ∀ s : ℝ, |s| ≤ 3 * K → |δ * s| ≤ 3 * K * δ := fun s hs => by rw [abs_mul, abs_of_pos δ0]; nlinarith
  have s1 : ∀ x ∈ Q 4, ∀ i, |β x i| ≤ 3 * K := fun x hx i => (hK x hx i).trans (by linarith)
  have s4 : ∀ x ∈ Q 4, |β x 1 - β x 2 + β x 3| ≤ 3 * K := fun x hx => by
    have a := abs_le.1 (hK x hx 1); have b := abs_le.1 (hK x hx 2); have d := abs_le.1 (hK x hx 3)
    exact abs_le.2 ⟨by simp only [β]; linarith, by simp only [β]; linarith⟩
  have er : ∀ s : ℝ, |δ * s| ≤ 3 * K * δ → 1 / (4 * K) * |δ * s| ≤ 3 / 4 * δ := fun s hs => by
    calc 1 / (4 * K) * |δ * s| ≤ 1 / (4 * K) * (3 * K * δ) := by gcongr
      _ = _ := by field_simp
  have inI : ∀ x ∈ Q 4, h x 1 ∈ I ∧ h x 2 ∈ I ∧ h x 3 ∈ I ∧ h x 1 - h x 2 + h x 3 ∈ I := fun x hx => by
    rw [e4, e1, e2, e3]
    exact ⟨(hr _ ((sz _ (s1 x hx 1)).trans_lt h1)).2.2.1, (hr _ ((sz _ (s1 x hx 2)).trans_lt h1)).2.2.1, (hr _ ((sz _ (s1 x hx 3)).trans_lt h1)).2.2.2, (hr _ ((sz _ (s4 x hx)).trans_lt h1)).2.2.2⟩
  let v₀ : Fin 4 → ℝ := ![c, c + (v - u), c + (v - u) - (g v - g u), c - (g v - g u)]
  have main : ∀ x ∈ Q 4, ∀ i, |Lab 1 g (h x) i - v₀ i - δ * (2 * x i - 1)| ≤ 3 / 4 * δ := fun x hx i => by
    obtain ⟨b0, b1, b2, b3⟩ := B_eq pq (fun i => 2 * x i - 1)
    have q1 := ((hr _ ((sz _ (s1 x hx 1)).trans_lt h1)).1).trans (er _ (sz _ (s1 x hx 1)))
    have q2 := ((hr _ ((sz _ (s1 x hx 2)).trans_lt h1)).1).trans (er _ (sz _ (s1 x hx 2)))
    have q3 := ((hr _ ((sz _ (s1 x hx 3)).trans_lt h1)).2.1).trans (er _ (sz _ (s1 x hx 3)))
    have q4 := ((hr _ ((sz _ (s4 x hx)).trans_lt h1)).2.1).trans (er _ (sz _ (s4 x hx)))
    rw [← abs_neg] at q1 q2 q3 q4
    fin_cases i
    · refine le_of_eq_of_le (congrArg abs ?_) q1
      simp only [Lab, v₀, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]; rw [e0, e1]
      linear_combination δ * b0
    · refine le_of_eq_of_le (congrArg abs ?_) q2
      simp only [Lab, v₀, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.isValue]; rw [e0, e2, e3]
      linear_combination δ * b1
    · refine le_of_eq_of_le (congrArg abs ?_) q3
      simp only [Lab, v₀, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; rw [e0, e1, e2, e3]
      linear_combination δ * b2
    · refine le_of_eq_of_le (congrArg abs ?_) q4
      simp only [Lab, v₀, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; rw [e4, e0, e1, e2]
      linear_combination δ * b3
  refine ⟨h, 1, v₀, ch.continuousOn, fun x hx y hy e => ?_, by simp, fun x hx => ?_, ?_⟩
  · have be : β x = β y := by
      have : δ • β x = δ • β y := add_left_cancel e
      exact smul_right_injective _ δ0.ne' this
    obtain ⟨a0, a1, a2, a3⟩ := B_eq pq (fun i => 2 * x i - 1)
    obtain ⟨b0, b1, b2, b3⟩ := B_eq pq (fun i => 2 * y i - 1)
    have be : B p q (fun i => 2 * x i - 1) = B p q (fun i => 2 * y i - 1) := be
    rw [be] at a0 a1 a2 a3
    funext i; fin_cases i
    · show x 0 = y 0; linarith
    · show x 1 = y 1; linarith
    · show x 2 = y 2; linarith
    · show x 3 = y 3; linarith
  · obtain ⟨a, b, d, e⟩ := inI x hx
    refine ⟨a, b, d, e, fun k => ?_, fun j => hC _ ?_⟩
    · have k := k.2
      rw [e2, e3] at k
      have : v - u = δ * (β x 2 - β x 3) := by linarith
      rw [this, abs_mul, abs_of_pos δ0] at h2
      have := (abs_sub (β x 2) (β x 3)).trans (add_le_add (hK x hx 2) (hK x hx 3))
      nlinarith
    · have m := abs_le.1 (main x hx j)
      have w := ParW470.Q 4
      have xj : 0 ≤ x j ∧ x j ≤ 1 := ⟨hx.1 j, hx.2 j⟩
      have : |v₀ j - c| ≤ |v - u| + |g v - g u| := by
        have a1 := abs_nonneg (v - u); have a2 := abs_nonneg (g v - g u)
        fin_cases j
        · simp [v₀]; linarith
        · simp [v₀]
        · have : v₀ 2 - c = (v - u) - (g v - g u) := by simp [v₀]; ring
          show |v₀ 2 - c| ≤ _; rw [this]; exact abs_sub _ _
        · have : v₀ 3 - c = - (g v - g u) := by simp [v₀]
          show |v₀ 3 - c| ≤ _; rw [this, abs_neg]; linarith
      have a := abs_le.1 this
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  · simp only [Matrix.one_mulVec]
    exact tcell_box (δ := δ) (Lab_cont cg ch.continuousOn inI) fun x hx i => (main x hx i).trans_lt (by linarith)

end Gap.ParW473
