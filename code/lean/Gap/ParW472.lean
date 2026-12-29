import Mathlib
import Gap.ParW468
import Gap.ParW470
import Gap.ParW471

/-!
# ParW472: continuous functions on an interval without essential level quadruple

Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem 3.1.

**`theoremW4_interval`**: let `P` be continuous on the open interval `I`; nothing is asked at its ends. `P` has no essential level quadruple in `I` if and only if `P = m·x + c` on `I`, or `P = μ·log|x - p| + c` on `I` with `p ∉ I`.

Steps (1) to (3) are those of `ParW471`, on compact windows (`window`). `globI`: if `a - b + c = d` and all four heights are moved by the same number, inside `I`, the relation is kept.
Step (4), `shift` and `list_of_shift`: raising the height by a small number is then an affine map of the abscissae; it is a translation for all small numbers, or not, and these two cases give the two forms.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW472
open Gap.ParW470 Gap.ParW471

variable {P : ℝ → ℝ} {I : Set ℝ}

/-! ## The logarithm has no essential level quadruple -/

/-- One equation between the four labels excludes essential level quadruples. -/
theorem not_ess_rel {φ : ℝ → ℝ} (iφ : Function.Injective φ) (rel : ∀ z : Fin 4 → ℝ, z 1 ∈ I → z 2 ∈ I → z 3 ∈ I → z 1 - z 2 + z 3 ∈ I → φ (Psi P z 0) - φ (Psi P z 1) + φ (Psi P z 2) - φ (Psi P z 3) = 0) : ¬ Ess P I := by
  rintro ⟨h, M, v, ch, ih, dM, hh, T⟩
  have lin : ∀ x ∈ Q 4, φ (Psi P (h x) 0) - φ (Psi P (h x) 1) + φ (Psi P (h x) 2) - φ (Psi P (h x) 3) = 0 := fun x hx => by
    obtain ⟨a, b, c', d, -⟩ := hh x hx
    exact rel _ a b c' d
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
  have ex : M.mulVec (Psi P (h x)) = v := ex
  have ey : M.mulVec (Psi P (h y)) = v + t • M.mulVec e := ey
  have := inj (Psi P (h y)) (Psi P (h x) + t • e) (by rw [ey, Matrix.mulVec_add, Matrix.mulVec_smul, ex])
  have l1 := lin y hy; have l2 := lin x hx
  rw [this] at l1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero] at l1
  have := iφ (show φ (Psi P (h x) 0 + t) = φ (Psi P (h x) 0) by linarith)
  linarith

/-- The points of an interval that misses `p` lie on one side of `p`. -/
lemma side (oc : I.OrdConnected) {p : ℝ} (hp : p ∉ I) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ I, 0 < s * (x - p) := by
  by_cases h : ∃ x ∈ I, x < p
  · obtain ⟨x, hx, l⟩ := h
    refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
    have : y < p := by
      by_contra hc; push Not at hc
      exact hp (oc.out hx hy ⟨l.le, hc⟩)
    linarith
  · push Not at h
    refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
    have := lt_of_le_of_ne (h y hy) (fun e => hp (e ▸ hy))
    linarith

lemma abs_side {s x p : ℝ} (hs : s = 1 ∨ s = -1) (h : 0 < s * (x - p)) : |x - p| = s * (x - p) := by
  rcases hs with rfl | rfl
  · rw [one_mul] at h ⊢; exact abs_of_pos h
  · rw [abs_of_neg (by linarith)]; ring

/-- **Logarithms have no essential level quadruple.** -/
theorem not_ess_log (oc : I.OrdConnected) {μ p c : ℝ} (hp : p ∉ I) (h : ∀ x ∈ I, P x = μ * Real.log |x - p| + c) : ¬ Ess P I := by
  by_cases m0 : μ = 0
  · exact not_ess_affine (m := 0) (c := c) fun x hx => by rw [h x hx, m0]; ring
  obtain ⟨s, hs, ps⟩ := side oc hp
  refine not_ess_rel (φ := fun y => Real.exp (-y / μ)) (fun a b e => ?_) (fun z h1 h2 h3 h4 => ?_)
  · have := Real.exp_injective e
    field_simp at this; linarith
  · have key : ∀ x ∈ I, Real.exp (-(z 0 - P x) / μ) = Real.exp ((c - z 0) / μ) * (s * (x - p)) := fun x hx => by
      rw [h x hx, abs_side hs (ps x hx), show -(z 0 - (μ * Real.log (s * (x - p)) + c)) / μ = (c - z 0) / μ + Real.log (s * (x - p)) by field_simp; ring, Real.exp_add, Real.exp_log (ps x hx)]
    show Real.exp (-(z 0 - P (z 1)) / μ) - Real.exp (-(z 0 - P (z 2)) / μ) + Real.exp (-(z 0 - P (z 3)) / μ) - Real.exp (-(z 0 - P (z 1 - z 2 + z 3)) / μ) = 0
    rw [key _ h1, key _ h2, key _ h3, key _ h4]; ring

/-! ## Windows -/

lemma ess_congr {F : ℝ → ℝ} {J : Set ℝ} (h : ∀ x ∈ J, F x = P x) (hE : Ess F J) : Ess P J := by
  obtain ⟨g, M, v, cg, ig, dM, hh, T⟩ := hE
  have e : ∀ x ∈ Q 4, M.mulVec (Psi P (g x)) = M.mulVec (Psi F (g x)) := fun x hx => by
    obtain ⟨a, b, c, d, -⟩ := hh x hx
    simp only [Psi]; rw [h _ a, h _ b, h _ c, h _ d]
  exact ⟨g, M, v, cg, ig, dM, hh, T.cont.congr e, fun i x hx pr => by simp only [e x hx] at pr ⊢; exact T.lo i x hx pr, fun i x hx pr => by simp only [e x hx] at pr ⊢; exact T.hi i x hx pr⟩

/-- Continuation by constants. -/
lemma clamp {A B : ℝ} (hAB : A ≤ B) (cP : ContinuousOn P (Icc A B)) : ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x ∈ Icc A B, F x = P x :=
  ⟨IccExtend hAB ((Icc A B).restrict P), (continuousOn_iff_continuous_restrict.1 cP).Icc_extend', fun x hx => IccExtend_of_mem hAB _ hx⟩

/-- A compact window in `I` round finitely many points. -/
lemma hull (oI : IsOpen I) (oc : I.OrdConnected) (s : Finset ℝ) (hs : s.Nonempty) (h : ∀ x ∈ s, x ∈ I) : ∃ A B, Icc A B ⊆ I ∧ ∀ x ∈ s, A < x ∧ x < B := by
  obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 oI _ (h _ (s.min'_mem hs))
  obtain ⟨δ, d0, hd⟩ := Metric.isOpen_iff.1 oI _ (h _ (s.max'_mem hs))
  refine ⟨s.min' hs - ε / 2, s.max' hs + δ / 2, oc.out (he ?_) (hd ?_), fun x hx => ⟨by linarith [s.min'_le x hx], by linarith [s.le_max' x hx]⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith

/-- **Steps (1) to (3) on a window** on which `P` is not constant. -/
theorem window (cP : ContinuousOn P I) (nE : ¬ Ess P I) {A B x₀ x₁ : ℝ} (hI : Icc A B ⊆ I) (h0 : x₀ ∈ Ioo A B) (h1 : x₁ ∈ Ioo A B) (ne : P x₀ ≠ P x₁) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ x ∈ Icc A B, F x = P x) ∧ ¬ Ess F (Ioo A B) ∧ Ioo A B ⊆ O F (Ioo A B) ∧ InjOn F (Ioo A B) := by
  have hAB : A < B := h0.1.trans h0.2
  obtain ⟨F, cF, hF⟩ := clamp hAB.le (cP.mono hI)
  have nF : ¬ Ess F (Ioo A B) := fun h => nE ((ess_congr (fun x hx => hF x (Ioo_subset_Icc_self hx)) h).mono (Ioo_subset_Icc_self.trans hI))
  have nl := nlc cF isOpen_Ioo ordConnected_Ioo nF ⟨x₀, h0, x₁, h1, by rwa [hF _ (Ioo_subset_Icc_self h0), hF _ (Ioo_subset_Icc_self h1)]⟩
  obtain ⟨x, hx, ρ, r0, i, s⟩ := mono_piece cF nF nl (u := x₀) (v := (x₀ + B) / 2) (by linarith [h0.2]) (fun y hy => ⟨by linarith [h0.1, hy.1], by linarith [hy.2, h0.2]⟩)
  have hO := spread cF isOpen_Ioo ordConnected_Ioo nF ⟨x, ρ, r0, i, s⟩
  exact ⟨F, cF, hF, nF, hO, inj cF ordConnected_Ioo hO⟩

/-- `P` is injective on `I`. -/
theorem injI (cP : ContinuousOn P I) (oI : IsOpen I) (oc : I.OrdConnected) (nE : ¬ Ess P I) {x₀ x₁ : ℝ} (h0 : x₀ ∈ I) (h1 : x₁ ∈ I) (ne : P x₀ ≠ P x₁) : InjOn P I := fun a ha b hb e => by
  obtain ⟨A, B, hI, hs⟩ := hull oI oc {x₀, x₁, a, b} ⟨x₀, by simp⟩ (by simp [h0, h1, ha, hb])
  have m0 := hs x₀ (by simp); have m1 := hs x₁ (by simp); have ma := hs a (by simp); have mb := hs b (by simp)
  obtain ⟨F, cF, hF, -, -, iF⟩ := window cP nE hI m0 m1 ne
  exact iF ma mb (by rw [hF _ (Ioo_subset_Icc_self ma), hF _ (Ioo_subset_Icc_self mb), e])

/-- The relation `a - b + c = d` is kept under small common moves of the heights. -/
theorem locI (cP : ContinuousOn P I) (oI : IsOpen I) (oc : I.OrdConnected) (nE : ¬ Ess P I) {x₀ x₁ : ℝ} (h0 : x₀ ∈ I) (h1 : x₁ ∈ I) (ne : P x₀ ≠ P x₁) {a b c d : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I) (e : a - b + c = d) :
    ∃ τ > 0, ∀ t, |t| ≤ τ → ∀ a' ∈ I, ∀ b' ∈ I, ∀ c' ∈ I, ∀ d' ∈ I, P a' = P a + t → P b' = P b + t → P c' = P c + t → P d' = P d + t → a' - b' + c' = d' := by
  have iP := injI cP oI oc nE h0 h1 ne
  by_cases nt : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := nt
    refine ⟨1, one_pos, fun t _ a' ha' b' hb' c' hc' d' hd' e1 e2 e3 e4 => ?_⟩
    have : d = a := by linarith
    subst this
    rw [iP ha' hb' (e1.trans e2.symm), iP hb' hc' (e2.trans e3.symm), iP hc' hd' (e3.trans e4.symm)]; ring
  obtain ⟨A, B, hI, hs⟩ := hull oI oc {x₀, x₁, a, b, c, d} ⟨x₀, by simp⟩ (by simp [h0, h1, ha, hb, hc, hd])
  have m0 := hs x₀ (by simp); have m1 := hs x₁ (by simp)
  have ma := hs a (by simp); have mb := hs b (by simp); have mc := hs c (by simp); have md := hs d (by simp)
  obtain ⟨F, cF, hF, nF, hO, iF⟩ := window cP nE hI m0 m1 ne
  have hF' : ∀ x ∈ Ioo A B, F x = P x := fun x hx => hF x (Ioo_subset_Icc_self hx)
  have JI : Ioo A B ⊆ I := Ioo_subset_Icc_self.trans hI
  obtain ⟨ρ₁, r1, i1, s1⟩ := hO ma
  obtain ⟨ρ₂, r2, i2, s2⟩ := hO mb
  obtain ⟨ρ₃, r3, i3, s3⟩ := hO mc
  have hg : 0 < |a - b| + |b - c| := by
    by_contra h
    have h1 := abs_nonneg (a - b); have h2 := abs_nonneg (b - c)
    exact nt ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)), sub_eq_zero.1 (abs_eq_zero.1 (by linarith))⟩
  have ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ < (d - A) / 3 ∧ ρ < (B - d) / 3 ∧ ρ < (|a - b| + |b - c|) / 4 := by
    filter_upwards [Ioc_mem_nhdsGT r1, Ioc_mem_nhdsGT r2, Ioc_mem_nhdsGT r3, Ioo_mem_nhdsGT (show 0 < (d - A) / 3 by linarith [md.1]), Ioo_mem_nhdsGT (show 0 < (B - d) / 3 by linarith [md.2]), Ioo_mem_nhdsGT (show 0 < (|a - b| + |b - c|) / 4 by positivity)] with ρ h1 h2 h3 h4 h4' h5
    exact ⟨h1.2, h2.2, h3.2, h4.2, h4'.2, h5.2⟩
  obtain ⟨ρ, ⟨l1, l2, l3, l4, l4', l5⟩, r0⟩ := (ev.and self_mem_nhdsWithin).exists
  have r0 : 0 < ρ := r0
  have q1 : Icc (a - ρ) (a + ρ) ⊆ Icc (a - ρ₁) (a + ρ₁) := Icc_subset_Icc (by linarith) (by linarith)
  have q2 : Icc (b - ρ) (b + ρ) ⊆ Icc (b - ρ₂) (b + ρ₂) := Icc_subset_Icc (by linarith) (by linarith)
  have q3 : Icc (c - ρ) (c + ρ) ⊆ Icc (c - ρ₃) (c + ρ₃) := Icc_subset_Icc (by linarith) (by linarith)
  have s1 := s1.sub q1; have s2 := s2.sub q2; have s3 := s3.sub q3
  have box : ∀ x ∈ Icc (a - ρ) (a + ρ), ∀ y ∈ Icc (b - ρ) (b + ρ), ∀ z ∈ Icc (c - ρ) (c + ρ), x - y + z ∈ Ioo A B := fun x hx y hy z hz => ⟨by linarith [hx.1, hy.2, hz.1], by linarith [hx.2, hy.1, hz.2]⟩
  obtain ⟨τ, t0, H⟩ := core cF nF r0 s1 s2 s3 (fun x hx y hy z hz => ⟨i1 (q1 hx), i2 (q2 hy), i3 (q3 hz), box x hx y hy z hz, fun e => by
      obtain ⟨rfl, rfl⟩ := e
      have : |a - b| ≤ 2 * ρ := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have : |b - c| ≤ 2 * ρ := abs_le.2 ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩
      linarith⟩)
  obtain ⟨σ₁, g1, X, -, -, hX⟩ := arc cF r0 s1
  obtain ⟨σ₂, g2, Y, -, -, hY⟩ := arc cF r0 s2
  obtain ⟨σ₃, g3, Z, -, -, hZ⟩ := arc cF r0 s3
  refine ⟨min τ (min σ₁ (min σ₂ σ₃)), by positivity, fun t ht a' ha' b' hb' c' hc' d' hd' e1 e2 e3 e4 => ?_⟩
  have A' := hX t (abs_le.1 (ht.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have B' := hY t (abs_le.1 (ht.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))))
  have C' := hZ t (abs_le.1 (ht.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))))
  have ea : X t = a' := iP (JI (i1 (q1 A'.1))) ha' (by rw [e1, ← hF' _ (i1 (q1 A'.1)), ← hF' _ ma]; exact A'.2)
  have eb : Y t = b' := iP (JI (i2 (q2 B'.1))) hb' (by rw [e2, ← hF' _ (i2 (q2 B'.1)), ← hF' _ mb]; exact B'.2)
  have ec : Z t = c' := iP (JI (i3 (q3 C'.1))) hc' (by rw [e3, ← hF' _ (i3 (q3 C'.1)), ← hF' _ mc]; exact C'.2)
  rw [ea] at A'; rw [eb] at B'; rw [ec] at C'
  have a0 : a ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have b0 : b ∈ Icc (b - ρ) (b + ρ) := ⟨by linarith, by linarith⟩
  have c0 : c ∈ Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
  have ht := ht.trans (min_le_left _ _)
  have h0 : |(0 : ℝ)| ≤ τ := by rw [abs_zero]; exact t0.le
  have u := H t 0 ht h0 _ A'.1 _ B'.1 _ C'.1 _ a0 _ b0 _ c0 A'.2 B'.2 C'.2 (add_zero _).symm (add_zero _).symm (add_zero _).symm
  have u' := H 0 t h0 ht _ a0 _ b0 _ c0 _ A'.1 _ B'.1 _ C'.1 (add_zero _).symm (add_zero _).symm (add_zero _).symm A'.2 B'.2 C'.2
  have mm := box _ A'.1 _ B'.1 _ C'.1
  rw [e, hF' _ mm, hF' _ md] at u u'
  exact iP (JI mm) hd' (by rw [e4]; linarith)

/-- A continuous inverse on a compact set. -/
lemma inv_contOn {K : Set ℝ} (hK : IsCompact K) (cP : ContinuousOn P K) (hi : InjOn P K) : ∃ X : ℝ → ℝ, ContinuousOn X (P '' K) ∧ ∀ x ∈ K, X (P x) = x := by
  have l := hi.leftInvOn_invFunOn
  refine ⟨Function.invFunOn P K, continuousOn_iff_isClosed.2 fun C hC => ⟨P '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn (cP.mono inter_subset_left)).isClosed, ?_⟩, l⟩
  ext t; constructor
  · rintro ⟨h, x, hx, rfl⟩
    have h : Function.invFunOn P K (P x) ∈ C := h
    rw [l hx] at h
    exact ⟨⟨x, ⟨hx, h⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, h⟩, rfl⟩, -⟩
    exact ⟨show Function.invFunOn P K (P x) ∈ C by rw [l hx]; exact h, x, hx, rfl⟩

/-- The relation of the abscissae under all common moves upwards of the heights inside `I`. -/
def GlobI (P : ℝ → ℝ) (I : Set ℝ) : Prop := ∀ t, 0 ≤ t → ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ d ∈ I, ∀ a' ∈ I, ∀ b' ∈ I, ∀ c' ∈ I, ∀ d' ∈ I, a - b + c = d → P a' = P a + t → P b' = P b + t → P c' = P c + t → P d' = P d + t → a' - b' + c' = d'

theorem globI (cP : ContinuousOn P I) (oI : IsOpen I) (oc : I.OrdConnected) (nE : ¬ Ess P I) {x₀ x₁ : ℝ} (h0 : x₀ ∈ I) (h1 : x₁ ∈ I) (ne : P x₀ ≠ P x₁) : GlobI P I := by
  have iP := injI cP oI oc nE h0 h1 ne
  have pos : GlobI P I := by
    intro t t0 a ha b hb c hc d hd a' ha' b' hb' c' hc' d' hd' e e1 e2 e3 e4
    have path : ∀ x ∈ I, ∀ x' ∈ I, P x' = P x + t → ∃ X : ℝ → ℝ, ContinuousOn X (Icc 0 t) ∧ X 0 = x ∧ X t = x' ∧ ∀ s ∈ Icc 0 t, X s ∈ I ∧ P (X s) = P x + s := fun x hx x' hx' e => by
      have sub : uIcc x x' ⊆ I := oc.uIcc_subset hx hx'
      obtain ⟨X, cX, hX⟩ := inv_contOn (isCompact_uIcc (a := x) (b := x')) (cP.mono sub) (iP.mono sub)
      have im : ∀ s ∈ Icc 0 t, P x + s ∈ P '' uIcc x x' := fun s hs => intermediate_value_uIcc (cP.mono sub) (mem_uIcc_of_le (by linarith [hs.1]) (by linarith [hs.2]))
      refine ⟨fun s => X (P x + s), cX.comp (by fun_prop) im, ?_, ?_, fun s hs => ?_⟩
      · show X (P x + 0) = x; rw [add_zero]; exact hX x left_mem_uIcc
      · show X (P x + t) = x'; rw [← e]; exact hX x' right_mem_uIcc
      · obtain ⟨y, hy, e'⟩ := im s hs
        show X (P x + s) ∈ I ∧ P (X (P x + s)) = _; rw [← e', hX y hy]; exact ⟨sub hy, rfl⟩
    obtain ⟨X, cX, X0, X1, hX⟩ := path a ha a' ha' e1
    obtain ⟨Y, cY, Y0, Y1, hY⟩ := path b hb b' hb' e2
    obtain ⟨Z, cZ, Z0, Z1, hZ⟩ := path c hc c' hc' e3
    obtain ⟨W, cW, W0, W1, hW⟩ := path d hd d' hd' e4
    have cl : IsClosed ({s | X s - Y s + Z s = W s} ∩ Icc 0 t) := by
      have := (((cX.sub cY).add cZ).sub cW).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton (t := {0})
      convert this using 1
      ext s; constructor
      · rintro ⟨h, hs⟩; exact ⟨hs, sub_eq_zero.2 h⟩
      · rintro ⟨hs, h⟩; exact ⟨sub_eq_zero.1 h, hs⟩
    have all := cl.Icc_subset_of_forall_exists_gt (show X 0 - Y 0 + Z 0 = W 0 by rw [X0, Y0, Z0, W0, e]) (fun s ⟨hs, h0', hl⟩ y hy => by
      have m : s ∈ Icc 0 t := ⟨h0', hl.le⟩
      obtain ⟨τ, τ0, H⟩ := locI cP oI oc nE h0 h1 ne (hX s m).1 (hY s m).1 (hZ s m).1 (hW s m).1 hs
      have hy : s < y := hy
      set r := min τ (min (t - s) (y - s))
      have r0 : 0 < r := lt_min τ0 (lt_min (by linarith) (by linarith))
      have r1 : r ≤ t - s := (min_le_right _ _).trans (min_le_left _ _)
      have r2 : r ≤ y - s := (min_le_right _ _).trans (min_le_right _ _)
      have m' : s + r ∈ Icc 0 t := ⟨by linarith, by linarith⟩
      refine ⟨s + r, ?_, by linarith, by linarith⟩
      exact H r (by rw [abs_of_pos r0]; exact min_le_left _ _) _ (hX _ m').1 _ (hY _ m').1 _ (hZ _ m').1 _ (hW _ m').1 (by rw [(hX _ m').2, (hX _ m).2]; ring) (by rw [(hY _ m').2, (hY _ m).2]; ring) (by rw [(hZ _ m').2, (hZ _ m).2]; ring) (by rw [(hW _ m').2, (hW _ m).2]; ring)) ⟨t0, le_rfl⟩
    have all : X t - Y t + Z t = W t := all
    rwa [X1, Y1, Z1, W1] at all
  exact pos

/-- Reflection of the heights. -/
theorem Ess.neg (h : Ess (fun x => -P x) I) : Ess P I := by
  obtain ⟨g, M, v, cg, ig, dM, hh, T⟩ := h
  have e : ∀ x, (-M).mulVec (Psi P ![-g x 0, g x 1, g x 2, g x 3]) = M.mulVec (Psi (fun x => -P x) (g x)) := fun x => by
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_neg]
    congr 1
    ext i; fin_cases i <;> simp [Psi] <;> ring
  have c := fun i => (continuous_apply i).comp_continuousOn cg
  refine ⟨fun x => ![-g x 0, g x 1, g x 2, g x 3], -M, v, continuousOn_pi.2 fun i => ?_, fun x hx y hy e => ig hx hy ?_, ?_, fun x hx => hh x hx, by simp only [e]; exact T⟩
  · fin_cases i
    exacts [(c 0).neg, c 1, c 2, c 3]
  · have e0 : -g x 0 = -g y 0 := congrFun e 0
    have e1 : g x 1 = g y 1 := congrFun e 1
    have e2 : g x 2 = g y 2 := congrFun e 2
    have e3 : g x 3 = g y 3 := congrFun e 3
    funext i; fin_cases i
    exacts [neg_injective e0, e1, e2, e3]
  · rw [Matrix.det_neg]; exact mul_ne_zero (by norm_num) dM

/-! ## Raising the height is an affine map -/

/-- Small periods up to constants, on a window. -/
lemma aff {p : ℝ → ℝ} {A B B' : ℝ} (hAB : A < B) (hB : B < B') (cp : ContinuousOn p (Icc A B')) (H : ∀ h₀ > 0, ∃ h, 0 < h ∧ h < h₀ ∧ ∃ c, ∀ z ∈ Icc A B, z + h ≤ B' → p (z + h) - p z = c) :
    ∃ m, ∀ z ∈ Icc A B, p z = p A + m * (z - A) := by
  obtain ⟨F, cF, hF⟩ := clamp (hAB.trans hB).le cp
  obtain ⟨m, hm⟩ := Gap.ParW468.affine_of_periods cF hAB (fun h₀ hh => by
    obtain ⟨h, h0, h1, c, hc⟩ := H (min h₀ (B' - B)) (lt_min hh (by linarith))
    have h2 := h1.trans_le (min_le_right _ _)
    refine ⟨h, h0, h1.trans_le (min_le_left _ _), c, fun z hz => ?_⟩
    rw [hF _ ⟨by linarith [hz.1], by linarith [hz.2]⟩, hF _ ⟨hz.1, by linarith [hz.2]⟩]
    exact hc z hz (by linarith [hz.2]))
  exact ⟨m, fun z hz => by rw [← hF z ⟨hz.1, by linarith [hz.2]⟩, ← hF A ⟨le_rfl, by linarith⟩]; exact hm z hz⟩

/-- A window can be made a little longer. -/
lemma ext (oI : IsOpen I) (oc : I.OrdConnected) {A B : ℝ} (hA : A ∈ I) (hB : B ∈ I) : ∃ B' > B, Icc A B' ⊆ I := by
  obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 oI B hB
  refine ⟨B + ε / 2, by linarith, oc.out hA (he ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith

/-- Raising the height by a small `r` is an affine map on each compact window. -/
def Shift (P : ℝ → ℝ) (I : Set ℝ) : Prop := ∀ A ∈ I, ∀ B ∈ I, A < B → ∃ ε > 0, ∀ r, 0 < r → r < ε → ∃ m n, ∀ x ∈ Icc A B, m * x + n ∈ I ∧ P (m * x + n) = P x + r

theorem shift (cP : ContinuousOn P I) (oI : IsOpen I) (oc : I.OrdConnected) (sm : StrictMonoOn P I) (g : GlobI P I) : Shift P I := by
  intro A hA B hB hAB
  obtain ⟨B₁, b1, i1⟩ := ext oI oc hA hB
  have hB₁ : B₁ ∈ I := i1 ⟨by linarith, le_rfl⟩
  obtain ⟨B₂, b2, i2⟩ := ext oI oc hA hB₁
  have mA : A ∈ Icc A B₂ := ⟨le_rfl, by linarith⟩
  have m1 : B₁ ∈ Icc A B₂ := ⟨by linarith, b2.le⟩
  have m2 : B₂ ∈ Icc A B₂ := ⟨by linarith, le_rfl⟩
  obtain ⟨X, cX, hX⟩ := inv_contOn isCompact_Icc (cP.mono i2) (sm.injOn.mono i2)
  refine ⟨P B₂ - P B₁, sub_pos.2 (sm (i2 m1) (i2 m2) b2), fun r r0 r1 => ?_⟩
  have im : ∀ x ∈ Icc A B₁, P x + r ∈ P '' Icc A B₂ := fun x hx => by
    have a := sm.monotoneOn (i2 mA) (i1 hx) hx.1
    have b := sm.monotoneOn (i1 hx) (i2 m1) hx.2
    exact intermediate_value_Icc (by linarith) (cP.mono i2) ⟨by linarith, by linarith⟩
  let U : ℝ → ℝ := fun x => X (P x + r)
  have hU : ∀ x ∈ Icc A B₁, U x ∈ I ∧ P (U x) = P x + r := fun x hx => by
    obtain ⟨y, hy, e⟩ := im x hx
    show X (P x + r) ∈ I ∧ P (X (P x + r)) = _
    rw [← e, hX y hy]; exact ⟨i2 hy, rfl⟩
  have cU : ContinuousOn U (Icc A B₁) := cX.comp ((cP.mono i1).add continuousOn_const) im
  obtain ⟨m, hm⟩ := aff hAB b1 cU (fun h₀ hh => by
    refine ⟨min h₀ (B₁ - A) / 2, half_pos (lt_min hh (by linarith)), by linarith [min_le_left h₀ (B₁ - A), lt_min hh (show 0 < B₁ - A by linarith)], U (A + min h₀ (B₁ - A) / 2) - U A, fun z hz hl => ?_⟩
    have h0 : 0 < min h₀ (B₁ - A) / 2 := half_pos (lt_min hh (by linarith))
    have h1 : min h₀ (B₁ - A) / 2 ≤ B₁ - A := by linarith [min_le_right h₀ (B₁ - A)]
    set h := min h₀ (B₁ - A) / 2
    have k1 : z + h ∈ Icc A B₁ := ⟨by linarith [hz.1], hl⟩
    have k2 : z ∈ Icc A B₁ := ⟨hz.1, by linarith [hz.2]⟩
    have k3 : A ∈ Icc A B₁ := ⟨le_rfl, by linarith⟩
    have k4 : A + h ∈ Icc A B₁ := ⟨by linarith, by linarith⟩
    have := g r r0.le _ (i1 k1) _ (i1 k2) _ (i1 k3) _ (i1 k4) _ (hU _ k1).1 _ (hU _ k2).1 _ (hU _ k3).1 _ (hU _ k4).1 (by ring) (hU _ k1).2 (hU _ k2).2 (hU _ k3).2 (hU _ k4).2
    linarith)
  refine ⟨m, U A - m * A, fun x hx => ?_⟩
  have := hU x ⟨hx.1, by linarith [hx.2]⟩
  rwa [hm x hx, show U A + m * (x - A) = m * x + (U A - m * A) by ring] at this

/-! ## The list -/

/-- One pair of constants for all windows. -/
lemma glue (oc : I.OrdConnected) {G : ℝ → ℝ} {x₀ x₁ : ℝ} (h0 : x₀ ∈ I) (h1 : x₁ ∈ I) (h01 : x₀ < x₁) (ne : G x₀ ≠ G x₁) (H : ∀ A ∈ I, ∀ B ∈ I, A ≤ x₀ → x₁ ≤ B → ∃ m c, ∀ x ∈ Icc A B, P x = m * G x + c) : ∃ m c, ∀ x ∈ I, P x = m * G x + c := by
  have ne' : G x₁ - G x₀ ≠ 0 := fun e => ne (by linarith)
  refine ⟨(P x₁ - P x₀) / (G x₁ - G x₀), P x₀ - (P x₁ - P x₀) / (G x₁ - G x₀) * G x₀, fun x hx => ?_⟩
  obtain ⟨m, c, h⟩ := H (min x₀ x) (by rcases min_choice x₀ x with h | h <;> rw [h] <;> assumption) (max x₁ x) (by rcases max_choice x₁ x with h | h <;> rw [h] <;> assumption) (min_le_left _ _) (le_max_left _ _)
  have a := h x₀ ⟨min_le_left _ _, h01.le.trans (le_max_left _ _)⟩
  have b := h x₁ ⟨(min_le_left _ _).trans h01.le, le_max_left _ _⟩
  have c' := h x ⟨min_le_right _ _, le_max_right _ _⟩
  have : (P x₁ - P x₀) / (G x₁ - G x₀) = m := by rw [a, b]; field_simp; ring
  rw [this, a, c']; ring

theorem list_of_shift (cP : ContinuousOn P I) (oI : IsOpen I) (oc : I.OrdConnected) (sm : StrictMonoOn P I) (sh : Shift P I) {x₀ x₁ : ℝ} (h0 : x₀ ∈ I) (h1 : x₁ ∈ I) (h01 : x₀ < x₁) :
    (∃ m c, ∀ x ∈ I, P x = m * x + c) ∨ ∃ μ p c, p ∉ I ∧ ∀ x ∈ I, P x = μ * Real.log |x - p| + c := by
  have m0 : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, h01.le⟩
  have m1 : x₁ ∈ Icc x₀ x₁ := ⟨h01.le, le_rfl⟩
  -- the affine map is determined on the base window
  have uq : ∀ {r m n m' n' : ℝ}, (∀ x ∈ Icc x₀ x₁, m * x + n ∈ I ∧ P (m * x + n) = P x + r) → (∀ x ∈ Icc x₀ x₁, m' * x + n' ∈ I ∧ P (m' * x + n') = P x + r) → m = m' ∧ n = n' := fun {r m n m' n'} h h' => by
    have a := sm.injOn (h _ m0).1 (h' _ m0).1 ((h _ m0).2.trans (h' _ m0).2.symm)
    have b := sm.injOn (h _ m1).1 (h' _ m1).1 ((h _ m1).2.trans (h' _ m1).2.symm)
    have : (m - m') * (x₁ - x₀) = 0 := by linarith
    have : m = m' := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
    subst this
    exact ⟨rfl, by linarith⟩
  by_cases one : ∀ ε > 0, ∃ r, 0 < r ∧ r < ε ∧ ∃ n, ∀ x ∈ Icc x₀ x₁, 1 * x + n ∈ I ∧ P (1 * x + n) = P x + r
  · -- translations: affine
    refine Or.inl (glue (G := fun x => x) oc h0 h1 h01 h01.ne fun A hA B hB hA0 hB1 => ?_)
    have hAB : A < B := by linarith
    obtain ⟨B', b', i'⟩ := ext oI oc hA hB
    obtain ⟨ε, e0, hε⟩ := sh A hA B hB hAB
    obtain ⟨m, hm⟩ := aff hAB b' (cP.mono i') (fun h₀ hh => by
      have y0 : x₀ < min x₁ (x₀ + h₀) := lt_min h01 (by linarith)
      have yI : min x₁ (x₀ + h₀) ∈ I := oc.out h0 h1 ⟨y0.le, min_le_left _ _⟩
      obtain ⟨r, r0, r1, n, hn⟩ := one (min ε (P (min x₁ (x₀ + h₀)) - P x₀)) (lt_min e0 (sub_pos.2 (sm h0 yI y0)))
      obtain ⟨m', n', h'⟩ := hε r r0 (r1.trans_le (min_le_left _ _))
      obtain ⟨rfl, rfl⟩ := uq hn (fun x hx => h' x ⟨hA0.trans hx.1, hx.2.trans hB1⟩)
      have k := hn _ m0
      have n0 : x₀ < 1 * x₀ + n := (sm.lt_iff_lt h0 k.1).1 (by linarith [k.2])
      have n1 : 1 * x₀ + n < min x₁ (x₀ + h₀) := (sm.lt_iff_lt k.1 yI).1 (by linarith [k.2, min_le_right ε (P (min x₁ (x₀ + h₀)) - P x₀)])
      refine ⟨n, by linarith, by linarith [min_le_right x₁ (x₀ + h₀)], r, fun z hz _ => ?_⟩
      have := (h' z hz).2
      rw [one_mul] at this; linarith)
    exact ⟨m, P A - m * A, fun x hx => by rw [hm x hx]; ring⟩
  -- a common fixed point
  push Not at one
  obtain ⟨ε₀, e0, h₀⟩ := one
  obtain ⟨ε₁, e1, h₁⟩ := sh x₀ h0 x₁ h1 h01
  set ε := min ε₀ (min ε₁ (P x₁ - P x₀))
  have ε0 : 0 < ε := lt_min e0 (lt_min e1 (sub_pos.2 (sm h0 h1 h01)))
  have l0 : ε ≤ ε₀ := min_le_left _ _
  have l1 : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : ε ≤ P x₁ - P x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have B0 : ∀ r, 0 < r → r < ε → ∃ m n, m ≠ 1 ∧ 0 < m ∧ ∀ x ∈ Icc x₀ x₁, m * x + n ∈ I ∧ P (m * x + n) = P x + r := fun r r0 r1 => by
    obtain ⟨m, n, h⟩ := h₁ r r0 (r1.trans_le l1)
    refine ⟨m, n, fun e => ?_, ?_, h⟩
    · subst e
      obtain ⟨x, hx, hne⟩ := h₀ r r0 (r1.trans_le l0) n
      exact hne (h x hx).1 (h x hx).2
    · have := (sm.lt_iff_lt (h _ m0).1 (h _ m1).1).1 (by rw [(h _ m0).2, (h _ m1).2]; linarith [sm h0 h1 h01])
      by_contra hc; push Not at hc
      nlinarith
  obtain ⟨k, l, k1, k0, hk⟩ := B0 (ε / 2) (by linarith) (by linarith)
  have k1' : 1 - k ≠ 0 := fun e => k1 (by linarith)
  set p := l / (1 - k) with hp
  have lp : l = p * (1 - k) := by rw [hp]; field_simp
  have C0 : ∀ r, 0 < r → r < ε → ∃ m, m ≠ 1 ∧ 0 < m ∧ ∀ x ∈ Icc x₀ x₁, m * x + p * (1 - m) ∈ I ∧ P (m * x + p * (1 - m)) = P x + r := fun r r0 r1 => by
    obtain ⟨m, n, hm1, hm0, h⟩ := B0 r r0 r1
    have a := hk _ m0; have b := h _ m0
    have ins : ∀ {y s : ℝ}, 0 < s → s < ε → y ∈ I → P y = P x₀ + s → y ∈ Icc x₀ x₁ := fun {y s} s0 s1 hy e =>
      ⟨((sm.lt_iff_lt h0 hy).1 (by linarith)).le, ((sm.lt_iff_lt hy h1).1 (by linarith)).le⟩
    have a' := h _ (ins (by linarith) (by linarith) a.1 a.2)
    have b' := hk _ (ins r0 r1 b.1 b.2)
    have e := sm.injOn a'.1 b'.1 (by rw [a'.2, b'.2, a.2, b.2]; ring)
    have en : n * (1 - k) = p * (1 - m) * (1 - k) := by
      have : p * (1 - m) * (1 - k) = l * (1 - m) := by rw [lp]; ring
      rw [this]; linarith
    have en := mul_right_cancel₀ k1' en
    rw [en] at h
    exact ⟨m, hm1, hm0, h⟩
  -- the same on each window
  have C : ∀ A ∈ I, ∀ B ∈ I, A ≤ x₀ → x₁ ≤ B → ∃ δ > 0, ∀ r, 0 < r → r < δ → ∃ m, m ≠ 1 ∧ 0 < m ∧ ∀ x ∈ Icc A B, m * x + p * (1 - m) ∈ I ∧ P (m * x + p * (1 - m)) = P x + r := fun A hA B hB hA0 hB1 => by
    obtain ⟨δ, d0, hδ⟩ := sh A hA B hB (by linarith)
    refine ⟨min ε δ, lt_min ε0 d0, fun r r0 r1 => ?_⟩
    obtain ⟨m, a, b, h⟩ := C0 r r0 (r1.trans_le (min_le_left _ _))
    obtain ⟨m', n', h'⟩ := hδ r r0 (r1.trans_le (min_le_right _ _))
    obtain ⟨rfl, rfl⟩ := uq h (fun x hx => h' x ⟨hA0.trans hx.1, hx.2.trans hB1⟩)
    exact ⟨m, a, b, h'⟩
  have pI : p ∉ I := fun hpI => by
    obtain ⟨δ, d0, hδ⟩ := C (min x₀ p) (by rcases min_choice x₀ p with h | h <;> rw [h] <;> assumption) (max x₁ p) (by rcases max_choice x₁ p with h | h <;> rw [h] <;> assumption) (min_le_left _ _) (le_max_left _ _)
    obtain ⟨m, -, -, h⟩ := hδ (δ / 2) (by linarith) (by linarith)
    have := (h p ⟨min_le_right _ _, le_max_right _ _⟩).2
    rw [show m * p + p * (1 - m) = p by ring] at this
    linarith
  -- the logarithmic coordinate
  obtain ⟨s, hs, ps⟩ := side oc pI
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let u : ℝ → ℝ := fun x => s * Real.log (s * (x - p))
  let E : ℝ → ℝ := fun z => p + s * Real.exp (s * z)
  have cE : Continuous E := by unfold E; fun_prop
  have Eu : ∀ x ∈ I, E (u x) = x := fun x hx => by
    show p + s * Real.exp (s * (s * Real.log (s * (x - p)))) = x
    rw [← mul_assoc, ss, one_mul, Real.exp_log (ps x hx), ← mul_assoc, ss]; ring
  have sE : StrictMono E := fun a b hab => by
    show p + s * Real.exp (s * a) < p + s * Real.exp (s * b)
    rcases hs with rfl | rfl
    · have := Real.exp_lt_exp.2 hab; simp only [one_mul]; linarith
    · have := Real.exp_lt_exp.2 (neg_lt_neg hab); simp only [neg_one_mul]; linarith
  have uu : ∀ x ∈ I, ∀ y ∈ I, x < y → u x < u y := fun x hx y hy h => sE.lt_iff_lt.1 (by rwa [Eu x hx, Eu y hy])
  have Es : ∀ z m, 0 < m → E (z + s * Real.log m) = m * E z + p * (1 - m) := fun z m hm => by
    show p + s * Real.exp (s * (z + s * Real.log m)) = m * (p + s * Real.exp (s * z)) + p * (1 - m)
    rw [mul_add, ← mul_assoc s s, ss, one_mul, Real.exp_add, Real.exp_log hm]; ring
  have ul : ∀ x ∈ I, u x = s * Real.log |x - p| := fun x hx => by rw [abs_side hs (ps x hx)]
  obtain ⟨μ, c, h⟩ := glue (P := P) (G := u) oc h0 h1 h01 (uu _ h0 _ h1 h01).ne (fun A hA B hB hA0 hB1 => by
    have hAB : A < B := by linarith
    obtain ⟨B', b', i'⟩ := ext oI oc hA hB
    have hB' : B' ∈ I := i' ⟨by linarith, le_rfl⟩
    obtain ⟨δ, d0, hδ⟩ := C A hA B hB hA0 hB1
    have mE : MapsTo E (Icc (u A) (u B')) (Icc A B') := fun z hz => ⟨by rw [← Eu A hA]; exact sE.monotone hz.1, by rw [← Eu B' hB']; exact sE.monotone hz.2⟩
    obtain ⟨m, hm⟩ := aff (p := P ∘ E) (uu _ hA _ hB hAB) (uu _ hB _ hB' b') ((cP.mono i').comp cE.continuousOn mE) (fun h₀ hh => by
      have y0 : x₀ < min x₁ (E (u x₀ + h₀)) := lt_min h01 (by
        have := sE (show u x₀ < u x₀ + h₀ by linarith)
        rwa [Eu x₀ h0] at this)
      have yI : min x₁ (E (u x₀ + h₀)) ∈ I := oc.out h0 h1 ⟨y0.le, min_le_left _ _⟩
      set y := min x₁ (E (u x₀ + h₀))
      have hr : 0 < min δ (P y - P x₀) := lt_min d0 (sub_pos.2 (sm h0 yI y0))
      obtain ⟨r, hrr⟩ : ∃ r, r = min δ (P y - P x₀) / 2 := ⟨_, rfl⟩
      have r0 : 0 < r := by linarith
      have r1 : r < δ := by linarith [min_le_left δ (P y - P x₀)]
      have r2 : r < P y - P x₀ := by linarith [min_le_right δ (P y - P x₀)]
      obtain ⟨m, -, hm0, hm⟩ := hδ r r0 r1
      have k := hm x₀ ⟨hA0, by linarith⟩
      have k' : E (u x₀ + s * Real.log m) = m * x₀ + p * (1 - m) := by rw [Es _ _ hm0, Eu x₀ h0]
      rw [← k'] at k
      have n0 : u x₀ < u x₀ + s * Real.log m := sE.lt_iff_lt.1 (by rw [Eu x₀ h0]; exact (sm.lt_iff_lt h0 k.1).1 (by linarith [k.2]))
      have n1 : u x₀ + s * Real.log m < u x₀ + h₀ := sE.lt_iff_lt.1 (((sm.lt_iff_lt k.1 yI).1 (by linarith [k.2])).trans_le (min_le_right _ _))
      refine ⟨s * Real.log m, by linarith, by linarith, r, fun z hz _ => ?_⟩
      show P (E (z + s * Real.log m)) - P (E z) = r
      rw [Es _ _ hm0, (hm (E z) ⟨by rw [← Eu A hA]; exact sE.monotone hz.1, by rw [← Eu B hB]; exact sE.monotone hz.2⟩).2]; ring)
    refine ⟨m, P A - m * u A, fun x hx => ?_⟩
    have hxI : x ∈ I := oc.out hA hB hx
    have mono : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → u x ≤ u y := fun x hx y hy h => sE.le_iff_le.1 (by rwa [Eu x hx, Eu y hy])
    have : P (E (u x)) = P (E (u A)) + m * (u x - u A) := hm (u x) ⟨mono _ hA _ hxI hx.1, mono _ hxI _ hB hx.2⟩
    rw [Eu x hxI, Eu A hA] at this
    rw [this]; ring)
  exact Or.inr ⟨μ * s, p, c, pI, fun x hx => by rw [h x hx, ul x hx]; ring⟩

/-- **Theorem 3.1.** `P` continuous on the open interval `I`: no essential level quadruple in `I` if and only if `P` is affine on `I` (constants included) or a logarithm `μ·log|x - p| + c` with `p ∉ I`. -/
theorem theoremW4_interval (cP : ContinuousOn P I) (oI : IsOpen I) (oc : I.OrdConnected) :
    ¬ Ess P I ↔ (∃ m c, ∀ x ∈ I, P x = m * x + c) ∨ ∃ μ p c, p ∉ I ∧ ∀ x ∈ I, P x = μ * Real.log |x - p| + c := by
  constructor
  · intro nE
    by_cases nc : ∃ x₀ ∈ I, ∃ x₁ ∈ I, P x₀ ≠ P x₁
    · -- order the two points
      obtain ⟨x₀, h0, x₁, h1, h01, ne⟩ : ∃ x₀ ∈ I, ∃ x₁ ∈ I, x₀ < x₁ ∧ P x₀ ≠ P x₁ := by
        obtain ⟨x, hx, y, hy, ne⟩ := nc
        rcases lt_trichotomy x y with l | l | l
        · exact ⟨x, hx, y, hy, l, ne⟩
        · exact absurd (congrArg P l) ne
        · exact ⟨y, hy, x, hx, l, ne.symm⟩
      -- the increasing case
      have inc : ∀ R : ℝ → ℝ, ContinuousOn R I → ¬ Ess R I → R x₀ < R x₁ → (∃ m c, ∀ x ∈ I, R x = m * x + c) ∨ ∃ μ p c, p ∉ I ∧ ∀ x ∈ I, R x = μ * Real.log |x - p| + c := fun R cR nR l => by
        have iR := injI cR oI oc nR h0 h1 l.ne
        have sm : StrictMonoOn R I := fun x hx y hy hxy => by
          have sub : Icc (min x₀ x) (max x₁ y) ⊆ I := oc.out (by rcases min_choice x₀ x with h | h <;> rw [h] <;> assumption) (by rcases max_choice x₁ y with h | h <;> rw [h] <;> assumption)
          have a0 : x₀ ∈ Icc (min x₀ x) (max x₁ y) := ⟨min_le_left _ _, h01.le.trans (le_max_left _ _)⟩
          have a1 : x₁ ∈ Icc (min x₀ x) (max x₁ y) := ⟨(min_le_left _ _).trans h01.le, le_max_left _ _⟩
          have ax : x ∈ Icc (min x₀ x) (max x₁ y) := ⟨min_le_right _ _, hxy.le.trans (le_max_right _ _)⟩
          have ay : y ∈ Icc (min x₀ x) (max x₁ y) := ⟨(min_le_right _ _).trans hxy.le, le_max_right _ _⟩
          rcases (cR.mono sub).strictMonoOn_of_injOn_Icc' (a0.1.trans a0.2) (iR.mono sub) with h | h
          · exact h ax ay hxy
          · exact absurd (h a0 a1 h01) l.not_gt
        exact list_of_shift cR oI oc sm (shift cR oI oc sm (globI cR oI oc nR h0 h1 l.ne)) h0 h1 h01
      rcases lt_or_gt_of_ne ne with l | l
      · exact inc P cP nE l
      · rcases inc (fun x => -P x) cP.neg (fun h => nE (Ess.neg h)) (neg_lt_neg l) with ⟨m, c, h⟩ | ⟨μ, p, c, hp, h⟩
        · exact Or.inl ⟨-m, -c, fun x hx => by linarith [h x hx]⟩
        · exact Or.inr ⟨-μ, p, -c, hp, fun x hx => by linarith [h x hx]⟩
    · push Not at nc
      by_cases e : I.Nonempty
      · obtain ⟨y, hy⟩ := e
        exact Or.inl ⟨0, P y, fun x hx => by rw [zero_mul, zero_add]; exact nc x hx y hy⟩
      · exact Or.inl ⟨0, 0, fun x hx => absurd ⟨x, hx⟩ e⟩
  · rintro (⟨m, c, h⟩ | ⟨μ, p, c, hp, h⟩)
    · exact not_ess_affine h
    · exact not_ess_log oc hp h

/-- Example: `log x` has no essential level quadruple on `(0, ∞)`. -/
example : ¬ Ess Real.log (Ioi 0) :=
  (theoremW4_interval (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0)) isOpen_Ioi ordConnected_Ioi).2 (Or.inr ⟨1, 0, 0, self_notMem_Ioi, fun x hx => by rw [sub_zero, abs_of_pos (mem_Ioi.1 hx)]; ring⟩)

end Gap.ParW472
