import Mathlib
import Gap.Round84

/-!
# Round85: rectangles between two arcs near a common end

Paper: "Inscribed squares of curves with sharp hull corners", Lemmas 13, 20 and 23.

A rectangle between two arcs has two neighbouring corners on each of them (`IsTyped`).

* `NF`, **`face`**: a condition on two sets at a point `P` under which no rectangle between them has a corner at `P`. **`cone_nf`**: it holds if both sets lie in a closed sector with vertex `P` and opening `< 90°`, for every ratio of the sides (Lemma 13).
* **`sep`** (Lemma 20): if `|z − w| ≥ κ|z|` for all `z ∈ S₁`, `w ∈ S₂`, the rectangles between the two sets have sides comparable to the distance from the origin.
* **`standing_of_typed`**: a rectangle over the graph of an `m`-Lipschitz function, `m < 1`, with one upper corner above the graph is a standing rectangle of `Round84`.
* `forward_chain`, `ChainData`, `chain_core`, **`chain_lens_b`**: the contradiction in the two cases at the end of the proof of Lemma 23. One branch is the graph of an `m`-Lipschitz function, the other lies in `{y ≥ λx}`, `λ > m + 2m²`.
-/

namespace Gap.Round85

open Set Real Filter Topology Metric Complex Matrix
open Gap.Round84

noncomputable section

/-! ## Corners at `P`, and sides that are comparable to the distance -/

def IsTyped (κ : ℝ) (a b b' a' : ℂ) : Prop :=
  a' = a + I * κ * (b - a) ∧ b' = b + I * κ * (b - a)

def NF (P : ℂ) (Fs Bs : Set ℂ) (κ : ℝ) : Prop :=
  ∀ x ∈ Fs, ∀ y ∈ Bs, x ≠ P → y ≠ P →
    y - P ≠ I * κ * (x - P) ∧ y - P ≠ -(I * κ * (x - P)) ∧
    (κ : ℂ) * (y - P) ≠ I * (x - P) ∧ (κ : ℂ) * (y - P) ≠ -(I * (x - P))

theorem face {P : ℂ} {Fs Bs : Set ℂ} {κ : ℝ} (hκ : 0 < κ) (hNF : NF P Fs Bs κ)
    {a b b' a' : ℂ} (ha : a ∈ Fs) (ha' : a' ∈ Fs) (hb : b ∈ Bs) (hb' : b' ∈ Bs)
    (hab : a ≠ b) (hT : IsTyped κ a b b' a') :
    a ≠ P ∧ b ≠ P ∧ a' ≠ P ∧ b' ≠ P := by
  obtain ⟨h1, h2⟩ := hT
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hIk : I * (κ : ℂ) * (b - a) ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero hκ0) hba
  have ha'a : a' ≠ a := by intro h; exact hIk (by linear_combination h1.symm.trans h)
  have hb'b : b' ≠ b := by intro h; exact hIk (by linear_combination h2.symm.trans h)
  have hb'a' : b' ≠ a' := by intro h; exact hba (by linear_combination h2.symm.trans (h.trans h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hP; subst hP
    exact (hNF a' ha' b hb ha'a (Ne.symm hab)).2.2.2 (by linear_combination I * h1 + κ * (b - a) * I_sq)
  · intro hP; subst hP
    exact (hNF a ha b' hb' hab hb'b).2.1 (by linear_combination h2)
  · intro hP; subst hP
    exact (hNF a ha b' hb' (Ne.symm ha'a) hb'a').2.2.1
      (by linear_combination κ * h2 - κ * h1 + I * h1 + κ * (b - a) * I_sq)
  · intro hP; subst hP
    exact (hNF a' ha' b hb (Ne.symm hb'a') (Ne.symm hb'b)).1
      (by linear_combination -h2 - I * κ * h1 + I * κ * h2)

/-- closed sector around the unit direction `e` with apex `P` of half-opening `arccos c`. -/
def Sector (P e : ℂ) (c : ℝ) : Set ℂ := {z | c * ‖z - P‖ ≤ ((z - P) * (starRingEnd ℂ) e).re}

theorem sector_core {e z : ℂ} {c t : ℝ} (he : ‖e‖ = 1) (hc : 0 < c) (hc2 : 1 < 2 * c ^ 2)
    (hz : z ≠ 0) (ht : t ≠ 0) (h1 : c * ‖z‖ ≤ (z * (starRingEnd ℂ) e).re)
    (h2 : c * ‖I * t * z‖ ≤ (I * t * z * (starRingEnd ℂ) e).re) : False := by
  set u := z * (starRingEnd ℂ) e with hu
  have hnu : ‖u‖ = ‖z‖ := by rw [hu, norm_mul, Complex.norm_conj, he, mul_one]
  have hre : (I * t * z * (starRingEnd ℂ) e).re = -t * u.im := by
    rw [show I * t * z * (starRingEnd ℂ) e = I * t * u by rw [hu]; ring]
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] at h2
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : u.re ^ 2 + u.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← hnu, Complex.sq_norm, Complex.normSq_apply]; ring
  have him : c * ‖z‖ ≤ |u.im| := by
    have hta : 0 < |t| := abs_pos.2 ht
    have : |t| * (c * ‖z‖) ≤ |t| * |u.im| := by
      calc |t| * (c * ‖z‖) = c * (|t| * ‖z‖) := by ring
        _ ≤ -t * u.im := h2
        _ ≤ |-t * u.im| := le_abs_self _
        _ = |t| * |u.im| := by rw [abs_mul, abs_neg]
    exact le_of_mul_le_mul_left this hta
  have hcz : 0 ≤ c * ‖z‖ := by positivity
  have e1 : (c * ‖z‖) ^ 2 ≤ u.re ^ 2 := pow_le_pow_left₀ hcz h1 2
  have e2 : (c * ‖z‖) ^ 2 ≤ u.im ^ 2 := by
    have := pow_le_pow_left₀ hcz him 2; rwa [sq_abs] at this
  have : 2 * c ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
  nlinarith [pow_pos hz0 2]

theorem cone_nf {P e : ℂ} {c : ℝ} (he : ‖e‖ = 1) (hc : 0 < c) (hc2 : 1 < 2 * c ^ 2)
    {Fs Bs : Set ℂ} (hF : Fs ⊆ Sector P e c) (hB : Bs ⊆ Sector P e c) {κ : ℝ} (hκ : 0 < κ) :
    NF P Fs Bs κ := by
  intro x hx y hy hxP hyP
  have hx' : c * ‖x - P‖ ≤ ((x - P) * (starRingEnd ℂ) e).re := hF hx
  have hy' : c * ‖y - P‖ ≤ ((y - P) * (starRingEnd ℂ) e).re := hB hy
  have hx0 : x - P ≠ 0 := sub_ne_zero.2 hxP
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hy'; exact sector_core he hc hc2 hx0 hκ.ne' hx' hy'
  · rw [h, show -(I * (κ : ℂ) * (x - P)) = I * ((-κ : ℝ) : ℂ) * (x - P) by push_cast; ring] at hy'
    exact sector_core he hc hc2 hx0 (by linarith) hx' hy'
  · have : y - P = I * ((κ⁻¹ : ℝ) : ℂ) * (x - P) := by
      push_cast; field_simp; linear_combination h
    rw [this] at hy'; exact sector_core he hc hc2 hx0 (inv_ne_zero hκ.ne') hx' hy'
  · have : y - P = I * ((-κ⁻¹ : ℝ) : ℂ) * (x - P) := by
      push_cast; field_simp; linear_combination h
    rw [this] at hy'; exact sector_core he hc hc2 hx0 (by simp [hκ.ne']) hx' hy'

theorem sep {P a b b' a' : ℂ} {κ c : ℝ} {S₁ S₂ : Set ℂ} (hc : 0 < c)
    (hsep : ∀ z ∈ S₁, ∀ w ∈ S₂, c * ‖z‖ ≤ ‖z - w‖)
    (ha : a - P ∈ S₁) (ha' : a' - P ∈ S₁) (hb : b - P ∈ S₂) (hb' : b' - P ∈ S₂)
    (hab : a ≠ b) (hκ : 0 < κ) (hT : IsTyped κ a b b' a') : κ ≤ 2 / c := by
  obtain ⟨h1, h2⟩ := hT
  have e1 := hsep _ ha _ hb
  have e2 := hsep _ ha' _ hb'
  have hd : (a - P) - (b - P) = -(b - a) := by ring
  have hd' : (a' - P) - (b' - P) = -(b - a) := by rw [h1, h2]; ring
  rw [hd, norm_neg] at e1; rw [hd', norm_neg] at e2
  have hn : ‖a' - a‖ = κ * ‖b - a‖ := by
    rw [h1, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hκ, one_mul]
  have htri : ‖a' - a‖ ≤ ‖a' - P‖ + ‖a - P‖ := by
    calc ‖a' - a‖ = ‖(a' - P) - (a - P)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have hba : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
  rw [le_div_iff₀ hc]
  have : κ * ‖b - a‖ * c ≤ 2 * ‖b - a‖ := by nlinarith
  nlinarith

/-! ## Rectangles over a Lipschitz graph -/

/-- typed rectangle over a Lipschitz floor = standing rectangle -/
theorem standing_of_typed {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) {xa xa' μ : ℝ} (hxa' : 0 ≤ xa') (hμ : 0 < μ)
    (hμ1 : μ ≤ 1)
    (hgap : 0 < gap f (xa - μ * (f xa - f xa'), f xa + μ * (xa - xa'))) :
    ∃ ρ : Standing f, ρ.x₂ = xa' ∧ ρ.x₁ = xa ∧ ρ.μ = μ ∧
      ρ.w₄ = (xa - μ * (f xa - f xa'), f xa + μ * (xa - xa')) ∧
      ρ.w₃ = (xa' - μ * (f xa - f xa'), f xa' + μ * (xa - xa')) := by
  have hlt : xa' < xa := by
    by_contra hle; push Not at hle
    simp only [gap] at hgap
    have h1 := hf xa (xa - μ * (f xa - f xa'))
    have h2 := hf xa xa'
    rw [sub_sub_cancel, abs_mul, abs_of_pos hμ] at h1
    rw [abs_of_nonpos (by linarith : xa - xa' ≤ 0)] at h2
    have h3 : |f xa - f (xa - μ * (f xa - f xa'))| ≤ m * (μ * (m * -(xa - xa'))) :=
      h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hμ.le) hm)
    have h4 := le_abs_self (f xa - f (xa - μ * (f xa - f xa')))
    have : μ * (xa - xa') * (1 - m ^ 2) ≤ 0 := by
      have : 0 ≤ 1 - m ^ 2 := by nlinarith
      have : μ * (xa - xa') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
      nlinarith
    nlinarith
  refine ⟨⟨xa', xa, μ, hxa', hlt, hμ, hμ1⟩, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Standing.w₄, Standing.δ, Standing.b, Standing.a]
  · simp [Standing.w₃, Standing.δ, Standing.b, Standing.a]

/-- forward chain over a Lipschitz floor converges to a point of the floor -/
theorem forward_chain {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) (ρ : ℕ → Standing f)
    (hlink : ∀ k, (ρ (k + 1)).w₃ = (ρ k).w₄) {X : ℝ} (hX : ∀ k, (ρ k).w₄.1 ≤ X)
    {S : Set (ℝ × ℝ)} (hS : IsClosed S) (hmem : ∀ k, (ρ k).w₄ ∈ S) :
    ∃ x, 0 < x ∧ x ≤ X ∧ (x, f x) ∈ S := by
  set x : ℕ → ℝ := fun k => (ρ k).w₄.1 with hxdef
  have hstep : ∀ k, x (k + 1) - x k = (ρ (k + 1)).a := by
    intro k; simp only [hxdef]; rw [← hlink k]; exact (ρ (k + 1)).fact1
  have hmono : Monotone x := by
    refine monotone_nat_of_le_succ fun k => ?_
    have := hstep k; have := (ρ (k + 1)).a_pos; linarith
  have hbdd : BddAbove (range x) := ⟨X, by rintro _ ⟨k, rfl⟩; exact hX k⟩
  set xs := ⨆ k, x k with hxs
  have hT : Tendsto x atTop (𝓝 xs) := tendsto_atTop_ciSup hmono hbdd
  have hT1 : Tendsto (fun k => x (k + 1)) atTop (𝓝 xs) := hT.comp (tendsto_add_atTop_nat 1)
  have ha : Tendsto (fun k => (ρ (k + 1)).a) atTop (𝓝 0) := by
    have := hT1.sub hT; rw [sub_self] at this
    exact this.congr (fun k => hstep k)
  have hg : Tendsto (fun k => gap f (ρ (k + 1)).w₄) atTop (𝓝 0) := by
    have hup : Tendsto (fun k => (1 + m ^ 2) * (ρ (k + 1)).a) atTop (𝓝 0) := by
      simpa using ha.const_mul (1 + m ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_) (fun k => ?_)
    · exact ((ρ (k + 1)).gap_w4_pos hm hm1 hf).le
    · exact (ρ (k + 1)).gap_w4_le hm hf
  have hfc : Continuous f := by
    have : LipschitzWith ⟨m, hm⟩ f := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq]; exact hf a b
    exact this.continuous
  have hpt : Tendsto (fun k => (ρ (k + 1)).w₄) atTop (𝓝 (xs, f xs)) := by
    have e : ∀ k, (ρ (k + 1)).w₄ = (x (k + 1), f (x (k + 1)) + gap f (ρ (k + 1)).w₄) := by
      intro k; simp [gap, hxdef]
    have h2 : Tendsto (fun k => f (x (k + 1)) + gap f (ρ (k + 1)).w₄) atTop (𝓝 (f xs + 0)) :=
      ((hfc.tendsto xs).comp hT1).add hg
    rw [add_zero] at h2
    exact (hT1.prodMk_nhds h2).congr (fun k => (e k).symm)
  have hin : (xs, f xs) ∈ S := hS.mem_of_tendsto hpt (Eventually.of_forall fun k => hmem (k + 1))
  refine ⟨xs, ?_, ?_, hin⟩
  · exact lt_of_lt_of_le ((ρ 0).w4_x_pos hm hm1 hf) (le_ciSup hbdd 0)
  · exact ciSup_le hX

/-! ## The end of the proof of Lemma 23 -/

structure ChainData (f : ℝ → ℝ) where
  B : ℝ → ℝ × ℝ
  M : Set (ℝ × ℝ)
  σ₃ : ℝ
  σ₄ : ℝ
  X : ℝ
  S : Set (ℝ × ℝ)
  h3 : 0 < σ₃
  h4 : 0 < σ₄
  proj₂ : ∀ s ∈ Ioc 0 σ₄, ∃ s', (s, s') ∈ M
  proj₄ : ∀ s ∈ Ioc 0 σ₃, ∃ s', (s', s) ∈ M
  range : ∀ p ∈ M, p.1 ∈ Ioc 0 σ₄ ∧ p.2 ∈ Ioc 0 σ₃
  stand : ∀ p ∈ M, ∃ ρ : Standing f, ρ.w₄ = B p.1 ∧ ρ.w₃ = B p.2
  closed : IsClosed S
  memS : ∀ s ∈ Ioc 0 (max σ₃ σ₄), B s ∈ S
  boundX : ∀ s ∈ Ioc 0 (max σ₃ σ₄), (B s).1 ≤ X
  lens : ∀ x, 0 < x → x ≤ X → (x, f x) ∉ S

/-- **The two cases.** Over an `m`-Lipschitz floor (`m < 1`), the data `ChainData` are contradictory as soon
as, in the case `σ₃ ≤ σ₄`, the set `B((0, σ₄])` of far corners cannot be self-supporting (`hSS`). The case
`σ₄ < σ₃` (forward chain) needs nothing else. -/
theorem chain_core {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) (D : ChainData f)
    (hSS : D.σ₃ ≤ D.σ₄ → SelfSupporting f (D.B '' Ioc 0 D.σ₄) → False) : False := by
  rcases le_or_gt D.σ₃ D.σ₄ with h34 | h43
  · -- far corners: `B((0, σ₄])` is self-supporting
    refine hSS h34 ?_
    rintro z ⟨s, hs, rfl⟩
    obtain ⟨s', hs'⟩ := D.proj₂ s hs
    obtain ⟨ρ, h4, h3⟩ := D.stand _ hs'
    have hr := (D.range _ hs').2
    exact ⟨ρ, h4, ⟨s', ⟨hr.1, hr.2.trans h34⟩, h3.symm⟩⟩
  · -- near corners: a forward chain
    have hnext : ∀ s : Ioc 0 D.σ₃, ∃ t : Ioc 0 D.σ₃, ∃ ρ : Standing f,
        ρ.w₃ = D.B s ∧ ρ.w₄ = D.B t := by
      rintro ⟨s, hs⟩
      obtain ⟨s', hs'⟩ := D.proj₄ s hs
      obtain ⟨ρ, h4, h3⟩ := D.stand _ hs'
      have hr := (D.range _ hs').1
      exact ⟨⟨s', hr.1, hr.2.trans h43.le⟩, ρ, h3, h4⟩
    choose nx ρf hρ using hnext
    let s : ℕ → Ioc 0 D.σ₃ := fun k => Nat.rec ⟨D.σ₃, D.h3, le_rfl⟩ (fun _ p => nx p) k
    let ρ : ℕ → Standing f := fun k => ρf (s k)
    have hsub : Ioc 0 D.σ₃ ⊆ Ioc 0 (max D.σ₃ D.σ₄) := fun t ht => ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
    have h4 : ∀ k, (ρ k).w₄ = D.B (s (k + 1)) := fun k => (hρ (s k)).2
    obtain ⟨x, hx0, hxX, hxS⟩ := forward_chain hm hm1 hf ρ
      (fun k => by rw [h4 k]; exact (hρ (s (k + 1))).1)
      (X := D.X) (fun k => by rw [h4 k]; exact D.boundX _ (hsub (s (k + 1)).2))
      D.closed (fun k => by rw [h4 k]; exact D.memS _ (hsub (s (k + 1)).2))
    exact D.lens x hx0 hxX hxS

/-- **The contradiction.** If the floor is `m`-Lipschitz with `f 0 = 0` and the wild branch lies in
the wedge `{x > 0, y ≥ λx}` with `λ > m + 2m²`, the data `ChainData` are contradictory. Case `σ₃ ≤ σ₄`: the
far corner `B(σ₄)` has gap `≥ (λ − m)x > 2m²x`, against the cusp of `Round84.no_nu_b`. -/
theorem chain_lens_b {f : ℝ → ℝ} {m lam : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) (hf0 : f 0 = 0) (hlam : m + 2 * m ^ 2 < lam)
    (D : ChainData f)
    (hwedge : ∀ s ∈ Ioc 0 (max D.σ₃ D.σ₄), 0 < (D.B s).1 ∧ lam * (D.B s).1 ≤ (D.B s).2) : False := by
  refine chain_core hm hm1 hf D fun h34 hC => ?_
  have hs : D.σ₄ ∈ Ioc 0 D.σ₄ := ⟨D.h4, le_rfl⟩
  obtain ⟨-, hcusp⟩ := no_nu_b hm hm1 hf hC (mem_image_of_mem D.B hs)
  obtain ⟨hx, hy⟩ := hwedge D.σ₄ ⟨D.h4, le_max_right _ _⟩
  set z := D.B D.σ₄
  have hfx : f z.1 ≤ m * z.1 := by
    have := hf z.1 0; rw [hf0, sub_zero, sub_zero, abs_of_pos hx] at this
    exact (le_abs_self _).trans this
  have : 2 * m ^ 2 * z.1 < (lam - m) * z.1 := mul_lt_mul_of_pos_right (by linarith) hx
  simp only [gap] at hcusp
  linarith

end

end Gap.Round85
