import Gap.ParW109
import Gap.ParW117
import Gap.ParW120

/-!
# ParW126: squares on a steep graph from a rescaled window

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Uses `Gap.ParW109.tube_L2` (given `PoincareMiranda 3`, which is proved in `Round42`) and the definitions of `Gap.ParW120`.

* (A) `resc`: the rescaled window `(f(x₀ + λξ) − c)/A`. `ZData`: tubes `A`, `B` with margin `m`, signs `(−,+)` on `A`, `(+,−)` on `B`, heights above `0` at `s₁` and below at `s₂`; `ZData.isLimitData`, `ZData.phi_s1`, `ZData.phi_s2`: the relation to `ParW120.IsLimitData`.
* (B) **`transfer`**: `δ := (λ/A)·max(s₂, D) + 2ε < m` ⟹ a square on the graph of `f` with corners `(a, f a), (a + s, ·), (b + s, ·), (b, ·)`, all abscissae in `x₀ + λK`, `s ∈ λ(s₁, s₂)`. `transfer_mirror`: the other signs.
* (C) `transfer_robust` (`‖f̃ − f‖ ≤ η` on `x₀ + λK`, `η < A(m − δ)/2`); `transfer_eventually` (`λ_n/A_n → 0`, `ε_n → 0`).
* (D) `square_of_GG`: the four corners form a square.
* (E) An example `Fex = min(1 + x, |x − 1|)`; a tent, a monotone and a constant function have no such data (`no_zdata_tent`, `no_zdata_monotone`, `const_no_square`, `const_forces_delta`).
* (F) The sawtooth series `fsaw a x = Σ_{n≥0} aⁿ saw(3ⁿx)`: **`fsaw_scaling`** `f(3^{−m}η) = (2/3)^m [f(η) + κ_m φ̃(η)]` at `a = 2/3`; `saw23_squares`: squares at every scale `3^{−m}`, `m ≥ 11`, if `f + φ̃` has data with the stated margin (a hypothesis).

Not formalised: the degree (existence only).
-/

namespace Gap.ParW126

open Set Filter Topology Gap.ParW105 Gap.ParW120

noncomputable section

/-! ## (A) The rescaled window and zero-class tube data -/

/-- The rescaled window `g(ξ) = (f(x₀ + λξ) − c)/A`. -/
def resc (f : ℝ → ℝ) (x₀ lam A c : ℝ) (ξ : ℝ) : ℝ := (f (x₀ + lam * ξ) - c) / A

/-- Zero-class tube data of `F` in lo/hi form: two tubes `A`, `B` over `[s₁, s₂]` whose
points and chord ends lie in `K` (of diameter `≤ D`), with (S⁰) margin `m` (orientation `(−,+)` on `A`, `(+,−)` on `B`)
and the fibre-height gap `≥ 2m` at both ends (`F b − F a > 0` at `s₁`, `< 0` at `s₂`). -/
structure ZData (F : ℝ → ℝ) (A B : Tube) (K : Set ℝ) (s₁ s₂ D m hiA loB loA hiB : ℝ) : Prop where
  s1pos : 0 < s₁
  s12 : s₁ < s₂
  cAlo : Continuous A.lo
  cAhi : Continuous A.hi
  cBlo : Continuous B.lo
  cBhi : Continuous B.hi
  Ale : ∀ s ∈ Icc s₁ s₂, A.lo s ≤ A.hi s
  Ble : ∀ s ∈ Icc s₁ s₂, B.lo s ≤ B.hi s
  memA : ∀ s ∈ Icc s₁ s₂, ∀ x ∈ Icc (A.lo s) (A.hi s), x ∈ K ∧ x + s ∈ K
  memB : ∀ s ∈ Icc s₁ s₂, ∀ x ∈ Icc (B.lo s) (B.hi s), x ∈ K ∧ x + s ∈ K
  diam : ∀ x ∈ K, ∀ y ∈ K, |y - x| ≤ D
  sA1 : ∀ s ∈ Icc s₁ s₂, q F s (A.lo s) ≤ -m
  sA2 : ∀ s ∈ Icc s₁ s₂, m ≤ q F s (A.hi s)
  sB1 : ∀ s ∈ Icc s₁ s₂, m ≤ q F s (B.lo s)
  sB2 : ∀ s ∈ Icc s₁ s₂, q F s (B.hi s) ≤ -m
  hiA1 : ∀ x ∈ Icc (A.lo s₁) (A.hi s₁), min (F x) (F (x + s₁)) ≤ hiA
  loB1 : ∀ x ∈ Icc (B.lo s₁) (B.hi s₁), loB ≤ max (F x) (F (x + s₁))
  loA2 : ∀ x ∈ Icc (A.lo s₂) (A.hi s₂), loA ≤ max (F x) (F (x + s₂))
  hiB2 : ∀ x ∈ Icc (B.lo s₂) (B.hi s₂), min (F x) (F (x + s₂)) ≤ hiB
  gap1 : hiA + 2 * m ≤ loB
  gap2 : hiB + 2 * m ≤ loA

/-- A gap `≥ 3m₀` implies the gap `≥ 2m₀` used here (for `m₀ ≥ 0`). -/
lemma gap_of_three {hi lo m : ℝ} (hm : 0 ≤ m) (h : hi + 3 * m ≤ lo) : hi + 2 * m ≤ lo := by linarith

lemma ZData.s1_mem {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (h : ZData F A B K s₁ s₂ D m hiA loB loA hiB) : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h.s12.le⟩

lemma ZData.s2_mem {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (h : ZData F A B K s₁ s₂ D m hiA loB loA hiB) : s₂ ∈ Icc s₁ s₂ := ⟨h.s12.le, le_rfl⟩

/-- Heights of exact fibre points at `s₁` are `≥ 2m` (the zero gap, `Phi` of `ParW120`). -/
lemma ZData.phi_s1 {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (h : ZData F A B K s₁ s₂ D m hiA loB loA hiB) : ∀ d ∈ Phi F A B s₁, 2 * m ≤ d := by
  rintro d ⟨a, ha, b, hb, hqa, hqb, rfl⟩
  have e1 : F (a + s₁) = F a := by unfold q at hqa; linarith
  have e2 : F (b + s₁) = F b := by unfold q at hqb; linarith
  have h1 := h.hiA1 a ha; have h2 := h.loB1 b hb
  rw [e1, min_self] at h1; rw [e2, max_self] at h2
  linarith [h.gap1]

/-- Heights of exact fibre points at `s₂` are `≤ −2m`. -/
lemma ZData.phi_s2 {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (h : ZData F A B K s₁ s₂ D m hiA loB loA hiB) : ∀ d ∈ Phi F A B s₂, d ≤ -(2 * m) := by
  rintro d ⟨a, ha, b, hb, hqa, hqb, rfl⟩
  have e1 : F (a + s₂) = F a := by unfold q at hqa; linarith
  have e2 : F (b + s₂) = F b := by unfold q at hqb; linarith
  have h1 := h.loA2 a ha; have h2 := h.hiB2 b hb
  rw [e1, max_self] at h1; rw [e2, min_self] at h2
  linarith [h.gap2]

/-- With `m > 0`, zero-class tube data are limit data in the sense of `ParW120`, and `0` lies in the
class gap with margin `2m` (the first-order form of `ParW125.ZeroGap`, mirror orientation). -/
theorem ZData.isLimitData {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (h : ZData F A B K s₁ s₂ D m hiA loB loA hiB) (hm : 0 < m) : IsLimitData F A B s₁ s₂ := by
  have ltA : ∀ s ∈ Icc s₁ s₂, A.lo s < A.hi s := fun s hs => by
    rcases (h.Ale s hs).lt_or_eq with hlt | heq
    · exact hlt
    · have := h.sA1 s hs; have := h.sA2 s hs; rw [heq] at *; linarith
  have ltB : ∀ s ∈ Icc s₁ s₂, B.lo s < B.hi s := fun s hs => by
    rcases (h.Ble s hs).lt_or_eq with hlt | heq
    · exact hlt
    · have := h.sB1 s hs; have := h.sB2 s hs; rw [heq] at *; linarith
  refine ⟨h.s1pos, h.s12, ⟨h.cAlo.continuousOn, h.cAhi.continuousOn, ltA⟩,
    ⟨h.cBlo.continuousOn, h.cBhi.continuousOn, ltB⟩, ?_, ?_, ?_⟩
  · intro s hs; left; exact ⟨by linarith [h.sA1 s hs], by linarith [h.sA2 s hs]⟩
  · intro s hs; right; exact ⟨by linarith [h.sB1 s hs], by linarith [h.sB2 s hs]⟩
  · refine ⟨4 * m, by linarith, Or.inr fun x hx y hy => ?_⟩
    have := h.phi_s1 x hx; have := h.phi_s2 y hy; linarith
/-! ## (B) The transfer at a fixed scale -/

/-- Values of `f` on the window from the closeness of the rescaled window to `F`. -/
lemma f_bounds {f F : ℝ → ℝ} {x₀ lam A c ε ξ : ℝ} (hA : 0 < A)
    (h : |resc f x₀ lam A c ξ - F ξ| ≤ ε) :
    c + A * (F ξ - ε) ≤ f (x₀ + lam * ξ) ∧ f (x₀ + lam * ξ) ≤ c + A * (F ξ + ε) := by
  unfold resc at h
  set g := (f (x₀ + lam * ξ) - c) / A with hg
  have e : f (x₀ + lam * ξ) = c + A * g := by rw [hg]; field_simp; ring
  rw [abs_le] at h
  have h1 := mul_le_mul_of_nonneg_left h.1 hA.le
  have h2 := mul_le_mul_of_nonneg_left h.2 hA.le
  rw [e]; constructor <;> nlinarith

/-- A point of `[x₀ + λ lo, x₀ + λ hi]` is `x₀ + λξ` with `ξ ∈ [lo, hi]`. -/
lemma unscale {x₀ lam lo hi a : ℝ} (hlam : 0 < lam) (ha : a ∈ Icc (x₀ + lam * lo) (x₀ + lam * hi)) :
    (a - x₀) / lam ∈ Icc lo hi ∧ a = x₀ + lam * ((a - x₀) / lam) := by
  refine ⟨⟨(le_div_iff₀ hlam).2 (by linarith [ha.1]), (div_le_iff₀ hlam).2 (by linarith [ha.2])⟩, ?_⟩
  field_simp; ring

/-- Chord differences of `f` on the window against those of `F` (error `2Aε`). -/
lemma q_bounds {f F : ℝ → ℝ} {K : Set ℝ} {x₀ lam A c ε ξ σ : ℝ} (hA : 0 < A)
    (hclose : ∀ ξ ∈ K, |resc f x₀ lam A c ξ - F ξ| ≤ ε) (hξ : ξ ∈ K) (hξ' : ξ + σ ∈ K) :
    A * (q F σ ξ - 2 * ε) ≤ f (x₀ + lam * ξ + lam * σ) - f (x₀ + lam * ξ) ∧
      f (x₀ + lam * ξ + lam * σ) - f (x₀ + lam * ξ) ≤ A * (q F σ ξ + 2 * ε) := by
  have h1 := f_bounds hA (hclose ξ hξ)
  have h2 := f_bounds hA (hclose _ hξ')
  rw [show x₀ + lam * (ξ + σ) = x₀ + lam * ξ + lam * σ by ring] at h2
  unfold q; constructor <;> nlinarith

/-- **The one-strand transfer at a fixed scale**,
given the named `PoincareMiranda 3`. If `F` has zero-class tube data with margin `m` on `K` and the rescaled window
`(f(x₀ + λξ) − c)/A` is within `ε` of `F` on `K`, and `δ := (λ/A)·max(s₂, D) + 2ε < m`, then the graph of `f` has an
inscribed square with corners `(a, f a), (a + s, f(a + s)), (b + s, f(b + s)), (b, f b)` (a zero of `𝔊`), tilt
`s ∈ (λs₁, λs₂)` and all four abscissae in `x₀ + λK`. The steep factor `λ/A` enters through the shear `|b − a| ≤ λD`
of the vertical sides and the tilt `s ≤ λs₂`. -/
theorem transfer (hPM : Gap.Round40.PoincareMiranda 3) {f F : ℝ → ℝ} (hf : Continuous f) {A B : Tube}
    {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ} (hZ : ZData F A B K s₁ s₂ D m hiA loB loA hiB)
    {x₀ lam Aa c ε : ℝ} (hlam : 0 < lam) (hAa : 0 < Aa)
    (hclose : ∀ ξ ∈ K, |resc f x₀ lam Aa c ξ - F ξ| ≤ ε)
    (hδ : lam / Aa * max s₂ D + 2 * ε < m) :
    ∃ a b s, s ∈ Ioo (lam * s₁) (lam * s₂) ∧ GG f a b s = ![0, 0, 0] ∧
      (∃ ξ ∈ K, a = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, a + s = x₀ + lam * ξ) ∧
      (∃ ξ ∈ K, b = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, b + s = x₀ + lam * ξ) := by
  have hM : lam * max s₂ D + 2 * ε * Aa < m * Aa := by
    have h := mul_lt_mul_of_pos_right hδ hAa
    have e : lam / Aa * max s₂ D * Aa = lam * max s₂ D := by field_simp
    rw [add_mul, e] at h; linarith
  have hε : 0 ≤ ε := by
    obtain ⟨hK, -⟩ := hZ.memA s₁ hZ.s1_mem (A.lo s₁) ⟨le_rfl, hZ.Ale _ hZ.s1_mem⟩
    exact (abs_nonneg _).trans (hclose _ hK)
  have hs2M : s₂ ≤ max s₂ D := le_max_left _ _
  have hDM : D ≤ max s₂ D := le_max_right _ _
  have hs2 : 0 < s₂ := hZ.s1pos.trans hZ.s12
  have hεA : 0 ≤ ε * Aa := mul_nonneg hε hAa.le
  have hlD : lam * D ≤ lam * max s₂ D := mul_le_mul_of_nonneg_left hDM hlam.le
  have hls2 : lam * s₂ ≤ lam * max s₂ D := mul_le_mul_of_nonneg_left hs2M hlam.le
  have hls1 : lam * s₁ ≤ lam * s₂ := mul_le_mul_of_nonneg_left hZ.s12.le hlam.le
  have hls1p : 0 < lam * s₁ := mul_pos hlam hZ.s1pos
  have hcl : ∀ σ, lam * σ / lam = σ := fun σ => mul_div_cancel_left₀ σ hlam.ne'
  have hσ : ∀ s ∈ Icc (lam * s₁) (lam * s₂), ∃ σ ∈ Icc s₁ s₂, s = lam * σ := fun s hs =>
    ⟨s / lam, ⟨(le_div_iff₀ hlam).2 (by linarith [hs.1]), (div_le_iff₀ hlam).2 (by linarith [hs.2])⟩,
      by field_simp⟩
  set α : ℝ → ℝ := fun s => x₀ + lam * A.lo (s / lam) with hα
  set β : ℝ → ℝ := fun s => x₀ + lam * A.hi (s / lam) with hβ
  set γ : ℝ → ℝ := fun s => x₀ + lam * B.lo (s / lam) with hγ
  set δ : ℝ → ℝ := fun s => x₀ + lam * B.hi (s / lam) with hδd
  have vα : ∀ σ, α (lam * σ) = x₀ + lam * A.lo σ := fun σ => by simp only [hα, hcl]
  have vβ : ∀ σ, β (lam * σ) = x₀ + lam * A.hi σ := fun σ => by simp only [hβ, hcl]
  have vγ : ∀ σ, γ (lam * σ) = x₀ + lam * B.lo σ := fun σ => by simp only [hγ, hcl]
  have vδ : ∀ σ, δ (lam * σ) = x₀ + lam * B.hi σ := fun σ => by simp only [hδd, hcl]
  have cα : Continuous α := by
    have := hZ.cAlo.comp (continuous_id.div_const lam); simp only [hα]; fun_prop
  have cβ : Continuous β := by
    have := hZ.cAhi.comp (continuous_id.div_const lam); simp only [hβ]; fun_prop
  have cγ : Continuous γ := by
    have := hZ.cBlo.comp (continuous_id.div_const lam); simp only [hγ]; fun_prop
  have cδ : Continuous δ := by
    have := hZ.cBhi.comp (continuous_id.div_const lam); simp only [hδd]; fun_prop
  have hab : ∀ s ∈ Icc (lam * s₁) (lam * s₂), α s ≤ β s := fun s hs => by
    obtain ⟨σ, hσm, rfl⟩ := hσ s hs
    rw [vα, vβ]; nlinarith [hZ.Ale σ hσm]
  have hcd : ∀ s ∈ Icc (lam * s₁) (lam * s₂), γ s ≤ δ s := fun s hs => by
    obtain ⟨σ, hσm, rfl⟩ := hσ s hs
    rw [vγ, vδ]; nlinarith [hZ.Ble σ hσm]
  -- the A-tube end points lie in `K`
  have kAlo : ∀ σ ∈ Icc s₁ s₂, A.lo σ ∈ K ∧ A.lo σ + σ ∈ K := fun σ hσm =>
    hZ.memA σ hσm _ ⟨le_rfl, hZ.Ale σ hσm⟩
  have kAhi : ∀ σ ∈ Icc s₁ s₂, A.hi σ ∈ K ∧ A.hi σ + σ ∈ K := fun σ hσm =>
    hZ.memA σ hσm _ ⟨hZ.Ale σ hσm, le_rfl⟩
  have kBlo : ∀ σ ∈ Icc s₁ s₂, B.lo σ ∈ K ∧ B.lo σ + σ ∈ K := fun σ hσm =>
    hZ.memB σ hσm _ ⟨le_rfl, hZ.Ble σ hσm⟩
  have kBhi : ∀ σ ∈ Icc s₁ s₂, B.hi σ ∈ K ∧ B.hi σ + σ ∈ K := fun σ hσm =>
    hZ.memB σ hσm _ ⟨hZ.Ble σ hσm, le_rfl⟩
  have key := Gap.ParW109.tube_L2 (Y := 0) (d := 0) (lam := lam * D)
    (hiA := c + Aa * (hiA + ε)) (loB := c + Aa * (loB - ε)) (loA := c + Aa * (loA - ε))
    (hiB := c + Aa * (hiB + ε)) hPM hf cα cβ cγ cδ (mul_lt_mul_of_pos_left hZ.s12 hlam) hab hcd
    (by
      intro s hs a ha b hb
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vα, vβ] at ha; rw [vγ, vδ] at hb
      obtain ⟨hξa, ea⟩ := unscale hlam ha
      obtain ⟨hξb, eb⟩ := unscale hlam hb
      have h1 := (hZ.memA σ hσm _ hξa).1
      have h2 := (hZ.memB σ hσm _ hξb).1
      have hd := hZ.diam _ h1 _ h2
      rw [sub_zero, show b - a = lam * ((b - x₀) / lam - (a - x₀) / lam) by
        conv_lhs => rw [ea, eb]
        ring, abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left hd hlam.le)
    (by
      intro s hs
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vα]
      have := (q_bounds (lam := lam) (x₀ := x₀) (c := c) hAa hclose (kAlo σ hσm).1 (kAlo σ hσm).2).2
      have h2 := mul_le_mul_of_nonneg_left (hZ.sA1 σ hσm) hAa.le
      nlinarith)
    (by
      intro s hs
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vβ]
      have := (q_bounds (lam := lam) (x₀ := x₀) (c := c) hAa hclose (kAhi σ hσm).1 (kAhi σ hσm).2).1
      have h2 := mul_le_mul_of_nonneg_left (hZ.sA2 σ hσm) hAa.le
      nlinarith)
    (by
      intro s hs
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vγ]
      have := (q_bounds (lam := lam) (x₀ := x₀) (c := c) hAa hclose (kBlo σ hσm).1 (kBlo σ hσm).2).1
      have h2 := mul_le_mul_of_nonneg_left (hZ.sB1 σ hσm) hAa.le
      nlinarith)
    (by
      intro s hs
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vδ]
      have := (q_bounds (lam := lam) (x₀ := x₀) (c := c) hAa hclose (kBhi σ hσm).1 (kBhi σ hσm).2).2
      have h2 := mul_le_mul_of_nonneg_left (hZ.sB2 σ hσm) hAa.le
      nlinarith)
    (by
      intro x hx
      rw [vα, vβ] at hx
      obtain ⟨hξ, e⟩ := unscale hlam hx
      obtain ⟨k1, k2⟩ := hZ.memA s₁ hZ.s1_mem _ hξ
      have b1 := (f_bounds hAa (hclose _ k1)).2
      have b2 := (f_bounds hAa (hclose _ k2)).2
      rw [show x₀ + lam * ((x - x₀) / lam + s₁) = x + lam * s₁ by rw [mul_add, ← add_assoc, ← e]] at b2
      rw [← e] at b1
      rcases min_le_iff.mp (hZ.hiA1 _ hξ) with h | h
      · exact min_le_of_left_le (b1.trans (by nlinarith))
      · exact min_le_of_right_le (b2.trans (by nlinarith)))
    (by
      intro x hx
      rw [vγ, vδ] at hx
      obtain ⟨hξ, e⟩ := unscale hlam hx
      obtain ⟨k1, k2⟩ := hZ.memB s₁ hZ.s1_mem _ hξ
      have b1 := (f_bounds hAa (hclose _ k1)).1
      have b2 := (f_bounds hAa (hclose _ k2)).1
      rw [show x₀ + lam * ((x - x₀) / lam + s₁) = x + lam * s₁ by rw [mul_add, ← add_assoc, ← e]] at b2
      rw [← e] at b1
      rcases le_max_iff.mp (hZ.loB1 _ hξ) with h | h
      · exact le_max_of_le_left ((by nlinarith : _ ≤ _).trans b1)
      · exact le_max_of_le_right ((by nlinarith : _ ≤ _).trans b2))
    (by
      intro x hx
      rw [vα, vβ] at hx
      obtain ⟨hξ, e⟩ := unscale hlam hx
      obtain ⟨k1, k2⟩ := hZ.memA s₂ hZ.s2_mem _ hξ
      have b1 := (f_bounds hAa (hclose _ k1)).1
      have b2 := (f_bounds hAa (hclose _ k2)).1
      rw [show x₀ + lam * ((x - x₀) / lam + s₂) = x + lam * s₂ by rw [mul_add, ← add_assoc, ← e]] at b2
      rw [← e] at b1
      rcases le_max_iff.mp (hZ.loA2 _ hξ) with h | h
      · exact le_max_of_le_left ((by nlinarith : _ ≤ _).trans b1)
      · exact le_max_of_le_right ((by nlinarith : _ ≤ _).trans b2))
    (by
      intro x hx
      rw [vγ, vδ] at hx
      obtain ⟨hξ, e⟩ := unscale hlam hx
      obtain ⟨k1, k2⟩ := hZ.memB s₂ hZ.s2_mem _ hξ
      have b1 := (f_bounds hAa (hclose _ k1)).2
      have b2 := (f_bounds hAa (hclose _ k2)).2
      rw [show x₀ + lam * ((x - x₀) / lam + s₂) = x + lam * s₂ by rw [mul_add, ← add_assoc, ← e]] at b2
      rw [← e] at b1
      rcases min_le_iff.mp (hZ.hiB2 _ hξ) with h | h
      · exact min_le_of_left_le (b1.trans (by nlinarith))
      · exact min_le_of_right_le (b2.trans (by nlinarith)))
    (by
      have g := mul_le_mul_of_nonneg_left hZ.gap2 hAa.le
      nlinarith)
    (by
      have g := mul_le_mul_of_nonneg_left hZ.gap1 hAa.le
      nlinarith)
  obtain ⟨a, b, s, hs, ha, hb, hG⟩ := key
  obtain ⟨σ, hσm, rfl⟩ := hσ s (Ioo_subset_Icc_self hs)
  rw [vα, vβ] at ha; rw [vγ, vδ] at hb
  obtain ⟨hξa, ea⟩ := unscale hlam (Ioo_subset_Icc_self ha)
  obtain ⟨hξb, eb⟩ := unscale hlam (Ioo_subset_Icc_self hb)
  obtain ⟨ka1, ka2⟩ := hZ.memA σ hσm _ hξa
  obtain ⟨kb1, kb2⟩ := hZ.memB σ hσm _ hξb
  refine ⟨a, b, lam * σ, hs, hG, ⟨_, ka1, ea⟩, ⟨_, ka2, ?_⟩, ⟨_, kb1, eb⟩, ⟨_, kb2, ?_⟩⟩
  · rw [mul_add, ← add_assoc, ← ea]
  · rw [mul_add, ← add_assoc, ← eb]
/-! ## (C) Robustness, the limit form, the mirror -/

/-- The robustness threshold `η < A(m − δ)/2` is the same as `δ + 2η/A < m`. -/
lemma robust_iff {A m δ η : ℝ} (hA : 0 < A) : η < A * (m - δ) / 2 ↔ δ + 2 * η / A < m := by
  constructor
  · intro h
    have : 2 * η / A < m - δ := by rw [div_lt_iff₀ hA]; linarith
    linarith
  · intro h
    have : 2 * η / A < m - δ := by linarith
    rw [div_lt_iff₀ hA] at this; linarith

/-- **Robustness**: a continuous `f̃` with `|f̃ − f| ≤ η` on the window `x₀ + λK`
still has the square, as soon as `δ + 2η/A < m`, i.e. `η < A(m − δ)/2` (`robust_iff`). -/
theorem transfer_robust (hPM : Gap.Round40.PoincareMiranda 3) {f ft F : ℝ → ℝ} (hft : Continuous ft)
    {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ} (hZ : ZData F A B K s₁ s₂ D m hiA loB loA hiB)
    {x₀ lam Aa c ε η : ℝ} (hlam : 0 < lam) (hAa : 0 < Aa)
    (hclose : ∀ ξ ∈ K, |resc f x₀ lam Aa c ξ - F ξ| ≤ ε)
    (hη : ∀ ξ ∈ K, |ft (x₀ + lam * ξ) - f (x₀ + lam * ξ)| ≤ η)
    (hδ : lam / Aa * max s₂ D + 2 * ε + 2 * η / Aa < m) :
    ∃ a b s, s ∈ Ioo (lam * s₁) (lam * s₂) ∧ GG ft a b s = ![0, 0, 0] ∧
      (∃ ξ ∈ K, a = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, a + s = x₀ + lam * ξ) ∧
      (∃ ξ ∈ K, b = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, b + s = x₀ + lam * ξ) := by
  refine transfer hPM hft hZ hlam hAa (c := c) (ε := ε + η / Aa) (fun ξ hξ => ?_) (by
    rw [show 2 * (ε + η / Aa) = 2 * ε + 2 * η / Aa by ring, ← add_assoc]; exact hδ)
  have e : resc ft x₀ lam Aa c ξ - F ξ =
      (ft (x₀ + lam * ξ) - f (x₀ + lam * ξ)) / Aa + (resc f x₀ lam Aa c ξ - F ξ) := by
    unfold resc; field_simp; ring
  rw [e]
  have h1 : |(ft (x₀ + lam * ξ) - f (x₀ + lam * ξ)) / Aa| ≤ η / Aa := by
    rw [abs_div, abs_of_pos hAa]; exact div_le_div_of_nonneg_right (hη ξ hξ) hAa.le
  have h2 := hclose ξ hξ
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε + η / Aa := by linarith

/-- **The limit form**: along a steep normalisation (`λ_n/A_n → 0`) whose rescaled windows converge
uniformly on `K` to `F` (`ε_n → 0`), the graph of `f` has a square of the stated form for all large `n`. -/
theorem transfer_eventually (hPM : Gap.Round40.PoincareMiranda 3) {f F : ℝ → ℝ} (hf : Continuous f) {A B : Tube}
    {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ} (hZ : ZData F A B K s₁ s₂ D m hiA loB loA hiB) (hm : 0 < m)
    {x lam Aa c ε : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hAa : ∀ n, 0 < Aa n)
    (hclose : ∀ n, ∀ ξ ∈ K, |resc f (x n) (lam n) (Aa n) (c n) ξ - F ξ| ≤ ε n)
    (hT1 : Tendsto (fun n => lam n / Aa n) atTop (𝓝 0)) (hT2 : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ a b s, s ∈ Ioo (lam n * s₁) (lam n * s₂) ∧ GG f a b s = ![0, 0, 0] ∧
      (∃ ξ ∈ K, a = x n + lam n * ξ) ∧ (∃ ξ ∈ K, a + s = x n + lam n * ξ) ∧
      (∃ ξ ∈ K, b = x n + lam n * ξ) ∧ (∃ ξ ∈ K, b + s = x n + lam n * ξ) := by
  have hT : Tendsto (fun n => lam n / Aa n * max s₂ D + 2 * ε n) atTop (𝓝 0) := by
    have := (hT1.mul_const (max s₂ D)).add (hT2.const_mul 2)
    simpa using this
  filter_upwards [Filter.Tendsto.eventually_lt_const hm hT] with n hn
  exact transfer hPM hf hZ (hlam n) (hAa n) (hclose n) hn

/-- The rescaled window of `−f` is minus that of `f` (offset `−c`). -/
lemma resc_neg (f : ℝ → ℝ) (x₀ lam A c ξ : ℝ) :
    resc (fun x => -f x) x₀ lam A (-c) ξ = -resc f x₀ lam A c ξ := by
  unfold resc; ring

/-- **The mirror orientation**: zero-class tube data of `−F` (tube signs `(+,−)` on `A`, `(−,+)` on `B`, heights of
`F` below `0` at `s₁`, above at `s₂`) give a zero of `𝔊` for `−f`, i.e. a square of the graph of `f` reflected in
the `x`-axis (`square_of_GG` applied to `−f`). -/
theorem transfer_mirror (hPM : Gap.Round40.PoincareMiranda 3) {f F : ℝ → ℝ} (hf : Continuous f) {A B : Tube}
    {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (hZ : ZData (fun x => -F x) A B K s₁ s₂ D m hiA loB loA hiB)
    {x₀ lam Aa c ε : ℝ} (hlam : 0 < lam) (hAa : 0 < Aa)
    (hclose : ∀ ξ ∈ K, |resc f x₀ lam Aa c ξ - F ξ| ≤ ε)
    (hδ : lam / Aa * max s₂ D + 2 * ε < m) :
    ∃ a b s, s ∈ Ioo (lam * s₁) (lam * s₂) ∧ GG (fun x => -f x) a b s = ![0, 0, 0] ∧
      (∃ ξ ∈ K, a = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, a + s = x₀ + lam * ξ) ∧
      (∃ ξ ∈ K, b = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, b + s = x₀ + lam * ξ) := by
  refine transfer (f := fun x => -f x) hPM (by fun_prop) hZ hlam hAa (c := -c) (fun ξ hξ => ?_) hδ
  rw [resc_neg, show -resc f x₀ lam Aa c ξ - -F ξ = -(resc f x₀ lam Aa c ξ - F ξ) by ring, abs_neg]
  exact hclose ξ hξ

/-! ## (D) The zero of `𝔊` is a square -/

/-- A zero of `𝔊` is an inscribed square: with `P₀ = (a, f a)`, `P₁ = (a + s, f(a + s))`, `P₂ = (b + s, f(b + s))`,
`P₃ = (b, f b)` one has `P₁ − P₀ = (s, a − b)`, `P₃ − P₀ = (b − a, s)` (perpendicular, of equal length) and
`P₂ = P₁ + P₃ − P₀`. -/
theorem square_of_GG {f : ℝ → ℝ} {a b s : ℝ} (h : GG f a b s = ![0, 0, 0]) :
    ((a + s, f (a + s)) - (a, f a) : ℝ × ℝ) = (s, a - b) ∧ ((b, f b) - (a, f a) : ℝ × ℝ) = (b - a, s) ∧
      ((b + s, f (b + s)) : ℝ × ℝ) = (a + s, f (a + s)) + (b, f b) - (a, f a) ∧
      s * (b - a) + (a - b) * s = 0 ∧ s ^ 2 + (a - b) ^ 2 = (b - a) ^ 2 + s ^ 2 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [GG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  refine ⟨?_, ?_, ?_, by ring, by ring⟩
  · ext <;> simp <;> linarith
  · ext <;> simp <;> linarith
  · ext <;> simp <;> linarith
/-! ## (E) Known answer and negative cases -/

/-- Known answer: `Fex = min(1 + x, |x − 1|)` (`1 + x` for `x ≤ 0`, `|x − 1|` for `x ≥ 0`): a strict maximum at `0`
with an exact valley `(0, 2)` to the right and a long slope to the left. -/
def Fex (x : ℝ) : ℝ := min (1 + x) |x - 1|

lemma Fex_continuous : Continuous Fex := by unfold Fex; fun_prop

lemma Fex_pos {x : ℝ} (h : 0 ≤ x) : Fex x = |x - 1| := by
  unfold Fex; apply min_eq_right; rcases abs_cases (x - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

lemma Fex_neg {x : ℝ} (h : x ≤ 0) : Fex x = 1 + x := by
  unfold Fex; apply min_eq_left; rw [abs_of_nonpos (by linarith)]; linarith

/-- The valley tube (chords straddling the bottom `1` of the valley) and the straddle tube at the maximum `0`. -/
def tAex : Tube := ⟨fun s => 5 / 6 - s / 2, fun s => 7 / 6 - s / 2⟩
def tBex : Tube := ⟨fun s => -s, fun _ => 0⟩

/-- `Fex` has zero-class tube data on `[1/3, 4/3]`, `K = [−4/3, 2]`, margin `1/6`: heights `≥ 5/6 − 1/6` at `s₁`,
`≤ 1/3 − 2/3` at `s₂`. -/
theorem Fex_zdata : ZData Fex tAex tBex (Icc (-4 / 3) 2) (1 / 3) (4 / 3) (10 / 3) (1 / 6)
    (1 / 6) (5 / 6) (2 / 3) (1 / 3) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num⟩
  · show Continuous fun s : ℝ => 5 / 6 - s / 2; fun_prop
  · show Continuous fun s : ℝ => 7 / 6 - s / 2; fun_prop
  · show Continuous fun s : ℝ => -s; fun_prop
  · exact continuous_const
  · intro s hs; show 5 / 6 - s / 2 ≤ 7 / 6 - s / 2; linarith
  · intro s hs; show -s ≤ 0; linarith [hs.1]
  · rintro s ⟨h1, h2⟩ x ⟨hx1, hx2⟩
    change 5 / 6 - s / 2 ≤ x at hx1; change x ≤ 7 / 6 - s / 2 at hx2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro s ⟨h1, h2⟩ x ⟨hx1, hx2⟩
    change -s ≤ x at hx1; change x ≤ 0 at hx2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x hx y hy; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rintro s ⟨h1, h2⟩
    show Fex (5 / 6 - s / 2 + s) - Fex (5 / 6 - s / 2) ≤ -(1 / 6)
    rw [Fex_pos (by linarith), Fex_pos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rintro s ⟨h1, h2⟩
    show 1 / 6 ≤ Fex (7 / 6 - s / 2 + s) - Fex (7 / 6 - s / 2)
    rw [Fex_pos (by linarith), Fex_pos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rintro s ⟨h1, h2⟩
    show 1 / 6 ≤ Fex (-s + s) - Fex (-s)
    rw [neg_add_cancel, Fex_pos le_rfl, Fex_neg (by linarith)]; norm_num; linarith
  · rintro s ⟨h1, h2⟩
    show Fex (0 + s) - Fex 0 ≤ -(1 / 6)
    rw [zero_add, Fex_pos (by linarith), Fex_pos le_rfl]; norm_num
    rw [abs_le]; constructor <;> linarith
  · rintro x ⟨hx1, hx2⟩
    change 5 / 6 - 1 / 3 / 2 ≤ x at hx1; change x ≤ 7 / 6 - 1 / 3 / 2 at hx2
    rw [Fex_pos (by linarith), Fex_pos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    rcases le_total x (5 / 6) with h | h
    · exact min_le_of_right_le (by linarith)
    · exact min_le_of_left_le (by linarith)
  · rintro x ⟨hx1, hx2⟩
    change -(1 / 3) ≤ x at hx1; change x ≤ 0 at hx2
    rw [Fex_neg hx2, Fex_pos (by linarith), abs_of_nonpos (by linarith)]
    rcases le_total x (-1 / 6) with h | h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  · rintro x ⟨hx1, hx2⟩
    change 5 / 6 - 4 / 3 / 2 ≤ x at hx1; change x ≤ 7 / 6 - 4 / 3 / 2 at hx2
    rw [Fex_pos (by linarith), Fex_pos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    rcases le_total x (1 / 3) with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · rintro x ⟨hx1, hx2⟩
    change -(4 / 3) ≤ x at hx1; change x ≤ 0 at hx2
    rw [Fex_neg hx2, Fex_pos (by linarith)]
    rcases le_total x (-2 / 3) with h | h
    · exact min_le_of_left_le (by linarith)
    · refine min_le_of_right_le ?_; rw [abs_le]; constructor <;> linarith

/-- **Known answer** (given `PoincareMiranda 3`): for every `k > 20` the graph of `k·Fex` has an inscribed square with
tilt in `(1/3, 4/3)` and all four abscissae in `[−4/3, 2]` (`transfer` with `x₀ = 0`, `λ = 1`, `A = k`, `ε = 0`:
`δ = (10/3)/k < 1/6`). -/
theorem Fex_square (hPM : Gap.Round40.PoincareMiranda 3) {k : ℝ} (hk : 20 < k) :
    ∃ a b s, s ∈ Ioo (1 / 3 : ℝ) (4 / 3) ∧ GG (fun x => k * Fex x) a b s = ![0, 0, 0] ∧
      a ∈ Icc (-4 / 3 : ℝ) 2 ∧ a + s ∈ Icc (-4 / 3 : ℝ) 2 ∧ b ∈ Icc (-4 / 3 : ℝ) 2 ∧ b + s ∈ Icc (-4 / 3 : ℝ) 2 := by
  have hk0 : 0 < k := by linarith
  obtain ⟨a, b, s, hs, hG, ⟨ξ₁, h₁, e₁⟩, ⟨ξ₂, h₂, e₂⟩, ⟨ξ₃, h₃, e₃⟩, ⟨ξ₄, h₄, e₄⟩⟩ :=
    transfer (f := fun x => k * Fex x) (x₀ := 0) (lam := 1) (Aa := k) (c := 0) (ε := 0) hPM
      (by have := Fex_continuous; fun_prop) Fex_zdata one_pos hk0
      (fun ξ _ => by unfold resc; rw [zero_add, one_mul, sub_zero, mul_div_cancel_left₀ _ hk0.ne', sub_self,
        abs_zero])
      (by
        rw [max_eq_right (by norm_num), mul_zero, add_zero, div_mul_eq_mul_div, one_mul,
          div_lt_iff₀ hk0]
        linarith)
  simp only [one_mul, zero_add] at hs e₁ e₂ e₃ e₄
  exact ⟨a, b, s, hs, hG, e₁ ▸ h₁, e₂ ▸ h₂, e₃ ▸ h₃, e₄ ▸ h₄⟩

/-- Negative case: a monotone `F` has no zero-class tube data with `m > 0`. -/
theorem no_zdata_monotone {F : ℝ → ℝ} (hF : Monotone F) {A B : Tube} {K : Set ℝ}
    {s₁ s₂ D m hiA loB loA hiB : ℝ} (hm : 0 < m) : ¬ ZData F A B K s₁ s₂ D m hiA loB loA hiB := by
  intro h
  have h1 := h.sA1 s₁ h.s1_mem
  have h2 : F (A.lo s₁) ≤ F (A.lo s₁ + s₁) := hF (by linarith [h.s1pos])
  unfold q at h1; linarith

/-- Negative case: **a tent has no zero-class tube data** (with `m > 0`): `q_s(x) = |x| − |x + s|` vanishes only at
`x = −s/2`, so every exact fibre point at `s₁` has height `0` (`Φ ≡ {0}`), against `ZData.phi_s1`.
-/
theorem no_zdata_tent {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ} (hm : 0 < m) :
    ¬ ZData (fun x => -|x|) A B K s₁ s₂ D m hiA loB loA hiB := by
  intro h
  have hc : Continuous fun x : ℝ => -|x| := by fun_prop
  have hs := h.s1_mem
  have hs0 := h.s1pos
  obtain ⟨a, ha, hqa⟩ := exists_zero_of_oppSign hc (h.Ale _ hs)
    (Or.inl ⟨by linarith [h.sA1 _ hs], by linarith [h.sA2 _ hs]⟩)
  obtain ⟨b, hb, hqb⟩ := exists_zero_of_oppSign hc (h.Ble _ hs)
    (Or.inr ⟨by linarith [h.sB1 _ hs], by linarith [h.sB2 _ hs]⟩)
  have zero_iff : ∀ x, q (fun x => -|x|) s₁ x = 0 → x = -s₁ / 2 := by
    intro x hx
    unfold q at hx
    have : |x + s₁| = |x| := by linarith
    rcases abs_cases (x + s₁) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases x with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      rw [e1, e2] at this <;> linarith
  have := h.phi_s1 _ ⟨a, ha, b, hb, hqa, hqb, rfl⟩
  rw [zero_iff a hqa, zero_iff b hqb, sub_self] at this
  linarith

/-- Negative case: the graph of a constant function has no square with `s ≠ 0`. -/
theorem const_no_square {k a b s : ℝ} (hs : s ≠ 0) : GG (fun _ => k) a b s ≠ ![0, 0, 0] := by
  intro h
  have := congrFun h 0
  simp only [GG, Matrix.cons_val_zero] at this
  exact hs (by linarith)

/-- **The threshold cannot be dropped**: if a constant `f` is within `ε` of `F` after rescaling, then `m ≤ 2ε ≤ δ`
(so `transfer`'s hypothesis `δ < m` fails, as it must by `const_no_square`). No Poincaré–Miranda needed. -/
theorem const_forces_delta {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m hiA loB loA hiB : ℝ}
    (hZ : ZData F A B K s₁ s₂ D m hiA loB loA hiB) {k x₀ lam Aa c ε : ℝ}
    (hclose : ∀ ξ ∈ K, |resc (fun _ => k) x₀ lam Aa c ξ - F ξ| ≤ ε) : m ≤ 2 * ε := by
  have hs := hZ.s1_mem
  obtain ⟨k1, k2⟩ := hZ.memA s₁ hs (A.hi s₁) ⟨hZ.Ale _ hs, le_rfl⟩
  have h1 := hclose _ k1; have h2 := hclose _ k2
  unfold resc at h1 h2
  rw [abs_le] at h1 h2
  have := hZ.sA2 s₁ hs
  unfold q at this; linarith [h1.1, h2.2]
/-! ## (F) The `a = 2/3` sawtooth: scaling identity and threshold arithmetic -/

open Gap.ParW117 in
/-- The one-sided sawtooth series `f_a(x) = Σ_{n≥0} aⁿ saw(3ⁿx)` (`saw` of `ParW117`: slope `1` on `[0, 2]`, `−2` on
`[2, 3]`, period `3`). -/
def fsaw (a x : ℝ) : ℝ := ∑' n : ℕ, a ^ n * Gap.ParW117.saw (3 ^ n * x)

lemma summable_fsaw {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℝ) :
    Summable fun n : ℕ => a ^ n * Gap.ParW117.saw (3 ^ n * x) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg ha0 n) (Gap.ParW117.saw_nonneg _))
    (fun n => ?_) ((summable_geometric_of_lt_one ha0 ha1).mul_left 2)
  have h := mul_le_mul_of_nonneg_left (Gap.ParW117.saw_le_two (3 ^ n * x)) (pow_nonneg ha0 n)
  linarith

/-- Near `0` the sawtooth is the hinge `φ̃(y) = max(y, −2y)`: `saw y = hinge y` for `y ∈ [−1, 2]`. -/
lemma saw_eq_hinge_small {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 2) : Gap.ParW117.saw y = Gap.ParW117.hinge y := by
  rcases le_or_gt 0 y with h0 | h0
  · rw [Gap.ParW117.saw_of_mem y h0 h2, Gap.ParW117.hinge, max_eq_left (by linarith)]
  · have hf : ⌊y / 3⌋ = -1 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    unfold Gap.ParW117.saw Gap.ParW117.hinge
    rw [hf]; push_cast
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma hinge_mul {c y : ℝ} (hc : 0 ≤ c) : Gap.ParW117.hinge (c * y) = c * Gap.ParW117.hinge y := by
  unfold Gap.ParW117.hinge
  rw [mul_max_of_nonneg _ _ hc]; ring_nf

/-- **The scaling identity**: for `η ∈ [−3, 6]` and every `m`,
`f(3^{−m}η) = (2/3)^m [f(η) + κ_m φ̃(η)]` with `f = f_{2/3}`, `κ_m = 1 − 2^{−m}`, `φ̃ = hinge`. -/
theorem fsaw_scaling (m : ℕ) {η : ℝ} (h1 : -3 ≤ η) (h2 : η ≤ 6) :
    fsaw (2 / 3) (η / 3 ^ m) = (2 / 3) ^ m * (fsaw (2 / 3) η + (1 - (1 / 2) ^ m) * Gap.ParW117.hinge η) := by
  have hs := summable_fsaw (a := 2 / 3) (by norm_num) (by norm_num) (η / 3 ^ m)
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  unfold fsaw
  rw [← hs.sum_add_tsum_nat_add m]
  have tail : ∀ i : ℕ, (2 / 3 : ℝ) ^ (i + m) * Gap.ParW117.saw (3 ^ (i + m) * (η / 3 ^ m)) =
      (2 / 3) ^ m * ((2 / 3) ^ i * Gap.ParW117.saw (3 ^ i * η)) := by
    intro i
    rw [show (3 : ℝ) ^ (i + m) * (η / 3 ^ m) = 3 ^ i * η by rw [pow_add]; field_simp, pow_add]; ring
  have fin : ∀ i ∈ Finset.range m, (2 / 3 : ℝ) ^ i * Gap.ParW117.saw (3 ^ i * (η / 3 ^ m)) =
      2 ^ i / 3 ^ m * Gap.ParW117.hinge η := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : (3 : ℝ) ^ (i + 1) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hi
    have hr0 : 0 ≤ (3 : ℝ) ^ i / 3 ^ m := by positivity
    have hr : (3 : ℝ) ^ i / 3 ^ m ≤ 1 / 3 := by
      rw [div_le_iff₀ h3m]; rw [pow_succ] at hle; linarith
    have e : (3 : ℝ) ^ i * (η / 3 ^ m) = 3 ^ i / 3 ^ m * η := by ring
    rw [e, saw_eq_hinge_small (by nlinarith) (by nlinarith), hinge_mul hr0]
    rw [div_pow]; field_simp
  simp_rw [tail]
  rw [Finset.sum_congr rfl fin, ← Finset.sum_mul, ← Finset.sum_div, tsum_mul_left]
  have geo : ∑ i ∈ Finset.range m, (2 : ℝ) ^ i = 2 ^ m - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
  rw [geo, div_pow, one_div_pow]
  field_simp
  ring_nf

/-- The steep factor of the sawtooth normalisation: `λ_m/A_m = 3^{−m}/(2/3)^m = 2^{−m}`. -/
lemma saw_steep (m : ℕ) : (1 / 3 ^ m : ℝ) / (2 / 3) ^ m = (1 / 2) ^ m := by
  rw [div_pow, div_pow, one_pow]; field_simp

/-- The tangent function `F_∞ = f + κ_∞ φ̃`, `κ_∞ = 1` (at `a = 2/3`, `Σ_{j≥1} (3a)^{−j} = 1`). -/
def Finf (η : ℝ) : ℝ := fsaw (2 / 3) η + Gap.ParW117.hinge η

/-- The rescaled window of the leaf at `0`, scale `3^{−m}`: `F_m = F_∞ − 2^{−m} φ̃` on `[−3, 6]`. -/
lemma resc_saw (m : ℕ) {η : ℝ} (h1 : -3 ≤ η) (h2 : η ≤ 6) :
    resc (fsaw (2 / 3)) 0 (1 / 3 ^ m) ((2 / 3) ^ m) 0 η = Finf η - (1 / 2) ^ m * Gap.ParW117.hinge η := by
  unfold resc Finf
  rw [zero_add, sub_zero, show 1 / 3 ^ m * η = η / 3 ^ m by ring, fsaw_scaling m h1 h2]
  have : (0 : ℝ) < (2 / 3) ^ m := by positivity
  field_simp; ring

/-- **Threshold arithmetic** (exact rationals): with `K ⊆ [123/80 − 1991/58320, 3403/2160]`
(`= [87676/58320, 3403/2160]`, width `4205/58320`), `s₂ ≤ 1991/58320`, `D ≤ 4205/58320`, the transfer's
`δ_m = 2^{−m}·max(s₂, D) + 2·2^{−m}·3403/2160 ≤ 3.225·2^{−m}`, and `3.225·2^{−m} < 0.002101` for every `m ≥ 11`. -/
theorem delta_saw_bound (m : ℕ) (hm : 11 ≤ m) {s₂ D : ℝ} (hs : s₂ ≤ 1991 / 58320) (hD : D ≤ 4205 / 58320) :
    (1 / 2) ^ m * max s₂ D + 2 * ((1 / 2) ^ m * (3403 / 2160)) ≤ 3225 / 1000 * (1 / 2 : ℝ) ^ m ∧
      3225 / 1000 * (1 / 2 : ℝ) ^ m < 2101 / 1000000 := by
  have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hmax : max s₂ D ≤ 4205 / 58320 := max_le (by linarith) hD
  have h11 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hmax hp.le]
  · nlinarith

/-- Interval facts used below: `123/80 − 1991/58320 = 87676/58320`, the width `4205/58320 > 1991/58320`, and
`K ⊂ [−3, 6]` (the range of the scaling identity). -/
theorem saw_window_facts : (123 / 80 : ℝ) - 1991 / 58320 = 87676 / 58320 ∧
    (3403 / 2160 : ℝ) - 87676 / 58320 = 4205 / 58320 ∧ (1991 / 58320 : ℝ) < 4205 / 58320 ∧
    (-3 : ℝ) ≤ 87676 / 58320 ∧ (3403 / 2160 : ℝ) ≤ 6 := by norm_num

/-- **One-strand squares on the `a = 2/3` sawtooth leaf at every scale `3^{−m}`, `m ≥ 11`**, given the
named `PoincareMiranda 3` and, as a hypothesis, zero-class tube data of `F_∞ = f + φ̃` with margin `m₀ ≥ 0.002101` on
`K ⊆ [87676/58320, 3403/2160]` (a gap `≥ 3m₀` gives
the gap `≥ 2m₀` of `ZData` by `gap_of_three`). Then the graph of `f = Σ(2/3)ⁿ saw(3ⁿx)` has an inscribed square with
all four abscissae in `3^{−m}K` and tilt in `3^{−m}(s₁, s₂)`. -/
theorem saw23_squares (hPM : Gap.Round40.PoincareMiranda 3) {A B : Tube} {K : Set ℝ}
    {s₁ s₂ D m₀ hiA loB loA hiB : ℝ} (hZ : ZData Finf A B K s₁ s₂ D m₀ hiA loB loA hiB)
    (hK : K ⊆ Icc (87676 / 58320) (3403 / 2160)) (hs : s₂ ≤ 1991 / 58320) (hD : D ≤ 4205 / 58320)
    (hm₀ : 2101 / 1000000 ≤ m₀) (m : ℕ) (hm : 11 ≤ m) :
    ∃ a b s, s ∈ Ioo (1 / 3 ^ m * s₁) (1 / 3 ^ m * s₂) ∧ GG (fsaw (2 / 3)) a b s = ![0, 0, 0] ∧
      (∃ ξ ∈ K, a = 1 / 3 ^ m * ξ) ∧ (∃ ξ ∈ K, a + s = 1 / 3 ^ m * ξ) ∧
      (∃ ξ ∈ K, b = 1 / 3 ^ m * ξ) ∧ (∃ ξ ∈ K, b + s = 1 / 3 ^ m * ξ) := by
  have hcont : Continuous (fsaw (2 / 3)) := by
    -- uniform limit of continuous partial sums (Weierstrass M-test)
    refine continuous_tsum (fun n => ?_) ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).mul_left 2) (fun n x => ?_)
    · have := Gap.ParW117.saw_continuous; fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Gap.ParW117.saw_nonneg _))]
      have h := mul_le_mul_of_nonneg_left (Gap.ParW117.saw_le_two (3 ^ n * x))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n)
      linarith
  obtain ⟨hb1, hb2⟩ := delta_saw_bound m hm hs hD
  have key := transfer (f := fsaw (2 / 3)) (x₀ := 0) (lam := 1 / 3 ^ m) (Aa := (2 / 3) ^ m) (c := 0)
    (ε := (1 / 2) ^ m * (3403 / 2160)) hPM hcont hZ (by positivity) (by positivity)
    (fun ξ hξ => by
      obtain ⟨k1, k2⟩ := hK hξ
      have hh : Gap.ParW117.hinge ξ = ξ := by
        unfold Gap.ParW117.hinge; exact max_eq_left (by linarith)
      have hp : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
      rw [resc_saw m (by linarith) (by linarith), sub_sub_cancel_left, abs_neg, hh,
        abs_of_nonneg (mul_nonneg hp (by linarith))]
      exact mul_le_mul_of_nonneg_left k2 hp)
    (by rw [saw_steep]; linarith)
  simpa only [zero_add] using key

end

/-! ## Axioms -/

#print axioms Gap.ParW126.gap_of_three
#print axioms Gap.ParW126.ZData.s1_mem
#print axioms Gap.ParW126.ZData.s2_mem
#print axioms Gap.ParW126.ZData.phi_s1
#print axioms Gap.ParW126.ZData.phi_s2
#print axioms Gap.ParW126.ZData.isLimitData
#print axioms Gap.ParW126.f_bounds
#print axioms Gap.ParW126.unscale
#print axioms Gap.ParW126.q_bounds
#print axioms Gap.ParW126.transfer
#print axioms Gap.ParW126.robust_iff
#print axioms Gap.ParW126.transfer_robust
#print axioms Gap.ParW126.transfer_eventually
#print axioms Gap.ParW126.resc_neg
#print axioms Gap.ParW126.transfer_mirror
#print axioms Gap.ParW126.square_of_GG
#print axioms Gap.ParW126.Fex_continuous
#print axioms Gap.ParW126.Fex_pos
#print axioms Gap.ParW126.Fex_neg
#print axioms Gap.ParW126.Fex_zdata
#print axioms Gap.ParW126.Fex_square
#print axioms Gap.ParW126.no_zdata_monotone
#print axioms Gap.ParW126.no_zdata_tent
#print axioms Gap.ParW126.const_no_square
#print axioms Gap.ParW126.const_forces_delta
#print axioms Gap.ParW126.summable_fsaw
#print axioms Gap.ParW126.saw_eq_hinge_small
#print axioms Gap.ParW126.hinge_mul
#print axioms Gap.ParW126.fsaw_scaling
#print axioms Gap.ParW126.saw_steep
#print axioms Gap.ParW126.resc_saw
#print axioms Gap.ParW126.delta_saw_bound
#print axioms Gap.ParW126.saw_window_facts
#print axioms Gap.ParW126.saw23_squares

end Gap.ParW126
