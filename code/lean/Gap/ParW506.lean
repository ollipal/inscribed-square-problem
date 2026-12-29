import Mathlib
import Gap.ParW470
import Gap.ParW476
import Gap.ParW478
import Gap.ParW500
import Gap.ParW504
import Gap.ParW505

/-!
# ParW506: dilates of one star-shaped curve

Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem A.

`dil m λ = {z ≠ 0 : |z| = λ·exp(m(arg z))}` is the dilate `λK` of `K = {r = exp(m θ)}`; `lb m z = log|z| - m(arg z)` is the logarithm of the factor of the dilate through `z`.
`EssD m C r`: an essential square on dilates with `log λ ∈ C`: on an injective continuous image of the 4-cube in the space `{(p, w)}` of the squares `p, p + w, p + (1 + i)w, p + iw`, `0 < |w| < r|p|`, the four logarithms form a cell after an invertible linear map.

* **`theoremD`**: `m` `2π`-periodic and locally Hölder, `C` open and not empty, `r > 0`: there is no essential square if and only if `m` is constant, that is, `K` is a circle about the centre.
* **`theoremD_square`**: if `K` is not such a circle, four dilates `λ_jK`, `λ₀ < λ_j < λ₁`, carry a square with `0 < |w| < r|p|`, for any given `r > 0`.
* `not_essD_const`: concentric circles have none, since `|p₀|² + |p₂|² = |p₁|² + |p₃|²`.

That the corners can be asked to lie in a narrow sector is proved in the paper only.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW506
open Gap.ParW470 Gap.ParW471 Gap.ParW473 Gap.ParW474 Gap.ParW476 Gap.ParW478 Gap.ParW500 Gap.ParW503 Gap.ParW504 Gap.ParW505

variable {m : ℝ → ℝ} {I C : Set ℝ}

/-! ## Rings of dilates and their squares in the plane -/

/-- The dilate `λK` of the star-shaped curve `K = {r = exp (m θ)}`. -/
def dil (m : ℝ → ℝ) (l : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ = l * Real.exp (m (Complex.arg z))}

/-- The label of a point: the logarithm of the factor of its dilate. -/
noncomputable def lb (m : ℝ → ℝ) (z : ℂ) : ℝ := Real.log ‖z‖ - m (Complex.arg z)

lemma mem_dil {z : ℂ} (hz : z ≠ 0) : z ∈ dil m (Real.exp (lb m z)) := by
  refine ⟨hz, ?_⟩
  rw [← Real.exp_add, lb, sub_add_cancel, Real.exp_log (norm_pos_iff.2 hz)]

/-- The corners `p, p + w, p + (1 + i)w, p + iw` of the square `(p, w)`. -/
noncomputable def corner (s : ℂ × ℂ) (j : Fin 4) : ℂ := s.1 + cz j * s.2

/-- **An essential square on the dilates `λK`, `log λ ∈ C`**, of relative size `< r`: on an injective image of the 4-cube in the space of squares of the plane the four labels have degree `±1`. -/
def EssD (m : ℝ → ℝ) (C : Set ℝ) (r : ℝ) : Prop :=
  ∃ (h : (Fin 4 → ℝ) → ℂ × ℂ) (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ), ContinuousOn h (Q 4) ∧ InjOn h (Q 4) ∧ M.det ≠ 0 ∧
    (∀ x ∈ Q 4, (h x).2 ≠ 0 ∧ ‖(h x).2‖ < r * ‖(h x).1‖ ∧ ∀ j, corner (h x) j ≠ 0 ∧ lb m (corner (h x) j) ∈ C) ∧ TCell (fun x => M.mulVec fun j => lb m (corner (h x) j)) v

lemma lb_exp (hm : Function.Periodic m (2 * Real.pi)) (w : ℂ) : lb m (Complex.exp w) = w.re - m w.im := by
  obtain ⟨n, hn⟩ := Complex.log_exp_exists w
  have : Complex.arg (Complex.exp w) = w.im + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    rw [Complex.log_im] at this; rw [this]; simp
  rw [lb, this, Complex.norm_exp, Real.log_exp, hm.int_mul n w.im]

lemma corner_chart {z : Fin 4 → ℝ} {j} (h : 1 + cz j * W z ≠ 0) : corner (Complex.exp (EL z), Complex.exp (EL z) * W z) j = Complex.exp (Φ j z) := by
  rw [Φ, Complex.exp_add, Complex.exp_log h, corner]; ring

/-- An essential square of the chart is one of the plane. -/
theorem essD_of_essP (hm : Function.Periodic m (2 * Real.pi)) {α β r : ℝ} (hI : I ⊆ Icc α β) (hab : β - α < 2 * Real.pi) (hr : r ≤ 1 / 2) (h : EssP m I C r) : EssD m C r := by
  obtain ⟨h, M, v, ch, ih, dM, hh, T⟩ := h
  have n1 : ∀ x ∈ Q 4, ∀ j, 1 + cz j * W (h x) ≠ 0 := fun x hx j => Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (small_norm ((hh x hx).2.1.trans_le hr) j))
  let Ψ : (Fin 4 → ℝ) → ℂ × ℂ := fun z => (Complex.exp (EL z), Complex.exp (EL z) * W z)
  have cΨ : Continuous Ψ := by have := W_cont; exact (Complex.continuous_exp.comp EL.continuous).prodMk ((Complex.continuous_exp.comp EL.continuous).mul W_cont)
  have lab : ∀ x ∈ Q 4, ∀ j, lb m (corner (Ψ (h x)) j) = LabP m (h x) j := fun x hx j => by
    rw [corner_chart (n1 x hx j), lb_exp hm, Φ_re, Φ_im]; rfl
  have x0 : ∀ z, X z 0 = z 1 := fun z => by simp [X, cz]
  refine ⟨fun x => Ψ (h x), M, v, cΨ.comp_continuousOn ch, fun x hx y hy e => ih hx hy ?_, dM, fun x hx => ?_, ?_⟩
  · have e1 : Complex.exp (EL (h x)) = Complex.exp (EL (h y)) := congrArg Prod.fst e
    have e2 : Complex.exp (EL (h x)) * W (h x) = Complex.exp (EL (h y)) * W (h y) := congrArg Prod.snd e
    rw [e1] at e2
    have e2 := mul_left_cancel₀ (Complex.exp_ne_zero _) e2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
    have r0 : h x 0 = h y 0 := by have := congrArg Complex.re hn; simpa [EL_apply] using this
    have i0 : h x 1 = h y 1 + n * (2 * Real.pi) := by have := congrArg Complex.im hn; simpa [EL_apply] using this
    have bx := hI ((hh x hx).2.2 0).1; have bY := hI ((hh y hy).2.2 0).1
    rw [x0] at bx bY
    have n0 : n = 0 := by
      have pp := Real.pi_pos
      have u1 : (n : ℝ) < 1 := by by_contra k; push Not at k; nlinarith [bx.1, bx.2, bY.1, bY.2]
      have u2 : (-1 : ℝ) < n := by by_contra k; push Not at k; nlinarith [bx.1, bx.2, bY.1, bY.2]
      have u1 : n < 1 := by exact_mod_cast u1
      have u2 : -1 < n := by exact_mod_cast u2
      omega
    rw [n0, Int.cast_zero, zero_mul, add_zero] at i0
    have w1 : h x 3 - h x 2 = h y 3 - h y 2 := congrArg Complex.re e2
    have w2 : h x 2 - h x 1 = h y 2 - h y 1 := congrArg Complex.im e2
    funext i; fin_cases i
    · exact r0
    · exact i0
    · show h x 2 = h y 2; linarith
    · show h x 3 = h y 3; linarith
  · obtain ⟨k1, k2, k3⟩ := hh x hx
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) k1, ?_, fun j => ⟨by rw [corner_chart (n1 x hx j)]; exact Complex.exp_ne_zero _, by rw [lab x hx]; exact (k3 j).2⟩⟩
    show ‖Complex.exp (EL (h x)) * W (h x)‖ < r * ‖Complex.exp (EL (h x))‖
    rw [norm_mul, mul_comm]
    exact mul_lt_mul_of_pos_right k2 (norm_pos_iff.2 (Complex.exp_ne_zero _))
  · have ev : ∀ x ∈ Q 4, (M.mulVec fun j => lb m (corner (Ψ (h x)) j)) = M.mulVec (LabP m (h x)) := fun x hx => by congr 1; funext j; exact lab x hx j
    exact ⟨T.cont.congr fun x hx => ev x hx, fun i x hx p q => by simp only [ev x hx] at p ⊢; exact T.lo i x hx p q, fun i x hx p q => by simp only [ev x hx] at p ⊢; exact T.hi i x hx p q⟩

/-! ## Circles: the negative case -/

/-- The labels of a cell fill an open set. -/
lemma fill {X' : Type*} {h : (Fin 4 → ℝ) → X'} {L : X' → Fin 4 → ℝ} {M : Matrix (Fin 4) (Fin 4) ℝ} {v : Fin 4 → ℝ} (dM : M.det ≠ 0) (T : TCell (fun x => M.mulVec (L (h x))) v) :
    ∃ t > (0 : ℝ), ∃ x ∈ Q 4, ∃ y ∈ Q 4, L (h y) = L (h x) + t • ![1, 0, 0, 0] := by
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
  have ex : M.mulVec (L (h x)) = v := ex
  have ey : M.mulVec (L (h y)) = v + t • M.mulVec e := ey
  exact ⟨t, t0, x, hx, y, hy, inj _ _ (by rw [ey, Matrix.mulVec_add, Matrix.mulVec_smul, ex])⟩

/-- **Negative case**: concentric circles have no essential square, because `|p₀|² + |p₂|² = |p₁|² + |p₃|²`. -/
theorem not_essD_const {c r : ℝ} (h : ∀ x, m x = c) : ¬ EssD m C r := by
  rintro ⟨h', M, v, -, -, dM, hh, T⟩
  have rel : ∀ x ∈ Q 4, Real.exp (2 * lb m (corner (h' x) 0)) + Real.exp (2 * lb m (corner (h' x) 2)) = Real.exp (2 * lb m (corner (h' x) 1)) + Real.exp (2 * lb m (corner (h' x) 3)) := fun x hx => by
    have k : ∀ j, Real.exp (2 * lb m (corner (h' x) j)) = Complex.normSq (corner (h' x) j) * Real.exp (-(2 * c)) := fun j => by
      have p := norm_pos_iff.2 ((hh x hx).2.2 j).1
      rw [lb, h, show 2 * (Real.log ‖corner (h' x) j‖ - c) = Real.log ‖corner (h' x) j‖ + Real.log ‖corner (h' x) j‖ + -(2 * c) by ring, Real.exp_add, Real.exp_add, Real.exp_log p, Complex.normSq_eq_norm_sq]; ring
    rw [k, k, k, k, ← add_mul, ← add_mul]
    congr 1
    simp only [corner, Complex.normSq_apply]
    simp [cz]; ring
  obtain ⟨t, t0, x, hx, y, hy, e⟩ := fill (h := h') (L := fun s j => lb m (corner s j)) dM T
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2; have e3 := congrFun e 3
  simp at e0 e1 e2 e3
  have r1 := rel x hx; have r2 := rel y hy
  rw [e0, e1, e2, e3] at r2
  have : Real.exp (2 * lb m (corner (h' x) 0)) < Real.exp (2 * (lb m (corner (h' x) 0) + t)) := Real.exp_lt_exp.2 (by linarith)
  linarith

/-! ## Theorem A -/

/-- **Theorem A.** `K = {r = exp (m θ)}` star-shaped, `m` locally Hölder and `2π`-periodic; `C` open and not empty, `r > 0`. The dilates `λK`, `log λ ∈ C`, have no essential square of relative size `< r` if and only if `K` is a circle about the centre. -/
theorem theoremD (hm : Function.Periodic m (2 * Real.pi)) (hol : LocHol m univ) (oC : IsOpen C) (nC : C.Nonempty) {r : ℝ} (r0 : 0 < r) : ¬ EssD m C r ↔ ∃ c, ∀ x, m x = c := by
  refine ⟨fun nE => ?_, fun ⟨c, h⟩ => not_essD_const h⟩
  have pp := Real.pi_gt_three
  obtain ⟨k, b, hk⟩ := glue_dil (g := m) isOpen_univ ordConnected_univ fun x hx => by
    obtain ⟨a, H, ρ, ha, ha', ρ0, ρ1, -, hh⟩ := hol_of_loc isOpen_univ hol hx
    refine local_dil ha ha' hh oC nC (r := min r (1 / 2)) (by positivity) (fun h => nE ?_) (by linarith) (by linarith)
    obtain ⟨h', M, v, a1, a2, a3, a4, a5⟩ := essD_of_essP hm subset_rfl (by linarith) (min_le_right _ _) h
    exact ⟨h', M, v, a1, a2, a3, fun x hx => ⟨(a4 x hx).1, (a4 x hx).2.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)), (a4 x hx).2.2⟩, a5⟩
  have k0 : k = 0 := entire fun x => (hk x (mem_univ x)).2
  subst k0
  set s := Real.tan b
  have d : ∀ x, HasDerivAt (fun x => m x - s * x) 0 x := fun x => by
    have := (hk x (mem_univ x)).1
    rw [zero_mul, zero_add] at this
    exact (this.sub ((hasDerivAt_id x).const_mul s)).congr_deriv (by simp [s])
  have cst := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) fun x => (d x).deriv
  have s0 : s = 0 := by
    have h1 := cst (2 * Real.pi) 0
    have h2 := hm 0
    rw [zero_add] at h2
    simp only [h2, mul_zero, sub_zero] at h1
    have : s * (2 * Real.pi) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  exact ⟨m 0, fun x => by have := cst x 0; simp only [s0, zero_mul, sub_zero] at this; exact this⟩

/-- **The squares.** If `K` is not a circle about the centre, then four dilates `λ_jK`, `λ₀ < λ_j < λ₁`, carry a square `(p, w)` of positive size, `|w| < r|p|`. All four factors may be asked to lie in any given open interval, `r` may be as small as one likes. -/
theorem theoremD_square (hm : Function.Periodic m (2 * Real.pi)) (hol : LocHol m univ) {l₀ l₁ r : ℝ} (h0 : 0 < l₀) (h1 : l₀ < l₁) (r0 : 0 < r) (na : ¬ ∃ c, ∀ x, m x = c) :
    ∃ (p w : ℂ) (l : Fin 4 → ℝ), w ≠ 0 ∧ ‖w‖ < r * ‖p‖ ∧ (∀ j, l₀ < l j ∧ l j < l₁) ∧ p ∈ dil m (l 0) ∧ p + w ∈ dil m (l 1) ∧ p + (1 + Complex.I) * w ∈ dil m (l 2) ∧ p + Complex.I * w ∈ dil m (l 3) := by
  obtain ⟨h, M, v, -, -, -, hh, T⟩ := not_not.1 fun h => na ((theoremD hm hol (isOpen_Ioo (a := Real.log l₀) (b := Real.log l₁)) (nonempty_Ioo.2 (Real.log_lt_log h0 h1)) r0).1 h)
  obtain ⟨x, hx, -⟩ := tcell_zero T
  obtain ⟨w0, wr, hj⟩ := hh x hx
  have mem := fun j => mem_dil (m := m) (hj j).1
  refine ⟨(h x).1, (h x).2, fun j => Real.exp (lb m (corner (h x) j)), w0, wr, fun j => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := Real.exp_lt_exp.2 (hj j).2.1; rwa [Real.exp_log h0] at this
  · have := Real.exp_lt_exp.2 (hj j).2.2; rwa [Real.exp_log (h0.trans h1)] at this
  · simpa [corner, cz] using mem 0
  · simpa [corner, cz] using mem 1
  · simpa [corner, cz] using mem 2
  · simpa [corner, cz] using mem 3

end Gap.ParW506
