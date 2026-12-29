import Gap.ParW612

/-!
# ParW613: two functions that are never mixed for the same small vector (Case A)

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

A *label* is a function whose level sets are locally the leaves (a defining function in the paper). **The weak notion of a leaf label**, for `F : ℂ → ℝ` near `p`:
* `NoExt F p r`: no local maximum or minimum at any point of the disc `ball p r`;
* `Chords F p`: near `p` the pairs of different points with equal label can be oriented so that they lie in one connected set of such pairs, inside any given neighbourhood.
A label of a `C⁰` foliation has both (`ParW615`).

* `LipAt F p`: **the leaves near `p` are Lipschitz graphs over one direction**: all chords `y - x` of level sets in a disc about `p` satisfy `|y - x| ≤ |⟨y - x, e⟩|`.
* `const_lip`: a label constant along one direction has parallel segments as leaves.
* `per_lip`: small periods on a fixed disc ⟹ `LipAt`.
* **`caseA`**: if for all small `w ≠ 0` the signs of `F₀(x + w) - F₀(x)` and `F₁(x + w) - F₁(x)` are not both mixed on `|x| < δ`, then `LipAt F₀ 0` or `LipAt F₁ 0`.

**Hypotheses used.** Squares are not used. `Chords` is needed for `F₀` only. `NoExt F₁` is used only if `F₁` has small periods.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW613

open Set Filter Topology Metric Complex
open Gap.ParW610 Gap.ParW612
open scoped RealInnerProductSpace

/-- No local extremum on the disc. -/
def NoExt (F : ℂ → ℝ) (p : ℂ) (r : ℝ) : Prop := ∀ x ∈ ball p r, ¬ IsLocalExtr F x

/-- Small chords of level sets, oriented, lie in small connected sets of such chords. -/
def Chords (F : ℂ → ℝ) (p : ℂ) : Prop := ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, ∃ C : Set (ℂ × ℂ), IsPreconnected C ∧
  (∀ c ∈ C, c.1 ∈ U ∧ c.2 ∈ U ∧ c.1 ≠ c.2 ∧ F c.1 = F c.2) ∧ ∀ x ∈ V, ∀ y ∈ V, x ≠ y → F x = F y → (x, y) ∈ C ∨ (y, x) ∈ C

/-- The leaves near `p` are Lipschitz graphs over the direction `e`, with one constant. -/
def LipAt (F : ℂ → ℝ) (p : ℂ) : Prop := ∃ e : ℂ, ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r, F x = F y → ‖y - x‖ ≤ |⟪y - x, e⟫|

/-- The difference function. -/
def Df (F : ℂ → ℝ) (w : ℂ) : ℂ → ℝ := fun x => F (x + w) - F x

/-- Both signs on `|x| < δ`. -/
def Mixed (g : ℂ → ℝ) (δ : ℝ) : Prop := ∃ p q, ‖p‖ < δ ∧ ‖q‖ < δ ∧ 0 < g p ∧ g q < 0

variable {F : ℂ → ℝ}

lemma NoExt.neg {p : ℂ} {r : ℝ} (h : NoExt F p r) : NoExt (-F) p r := fun x hx H => h x hx (by
  rcases H with H | H
  · exact .inr (by simpa using H.neg)
  · exact .inl (by simpa using H.neg))

lemma LipAt.of_neg {p : ℂ} (h : LipAt (-F) p) : LipAt F p := by
  obtain ⟨e, r, r0, H⟩ := h
  exact ⟨e, r, r0, fun x hx y hy hxy => H x hx y hy (by simp [hxy])⟩

lemma NoPer.neg {r : ℝ} (h : NoPer F r) : NoPer (-F) r := by
  obtain ⟨c, c0, H⟩ := h
  refine ⟨c, c0, fun w h1 h2 => ?_⟩
  obtain ⟨x, hx, hx'⟩ := H w h1 h2
  exact ⟨x, hx, fun h => hx' (neg_injective h)⟩

lemma dec {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) : w = ⟪w, e⟫ • e + ⟪w, I * e⟫ • (I * e) := by
  have hh : e.re * e.re + e.im * e.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, he]; norm_num
  apply Complex.ext
  · simp [Complex.inner]; linear_combination (-w.re) * hh
  · simp [Complex.inner]; linear_combination (-w.im) * hh

/-- **Constant along one direction:** the leaves are parallel segments. -/
theorem const_lip {p e : ℂ} {r : ℝ} (hF : ContinuousOn F (ball p r)) (r0 : 0 < r) (he : ‖e‖ = 1) (H : NoExt F p r)
    (C : ∀ x ∈ ball p r, ∀ τ : ℝ, x + τ • e ∈ ball p r → F (x + τ • e) = F x) : LipAt F p := by
  refine ⟨e, r / 3, by positivity, fun x hx y hy hxy => ?_⟩
  rw [mem_ball, dist_eq_norm] at hx hy
  have nw : ‖y - x‖ < 2 * r / 3 := by
    have := norm_sub_le (y - p) (x - p); rw [sub_sub_sub_cancel_right] at this; linarith
  set α := ⟪y - x, e⟫ with hα
  set β := ⟪y - x, I * e⟫ with hβ
  have d : y - x = α • e + β • (I * e) := dec he (y - x)
  have aw : |α| ≤ ‖y - x‖ := by have := abs_real_inner_le_norm (y - x) e; rwa [he, mul_one] at this
  have ne : ∀ s : ℝ, ‖s • e‖ = |s| := fun s => by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  suffices b0 : β = 0 by rw [d, b0, zero_smul, add_zero, ne]
  by_contra b0
  have xb : x ∈ ball p r := by rw [mem_ball, dist_eq_norm]; linarith
  have yb : y ∈ ball p r := by rw [mem_ball, dist_eq_norm]; linarith
  have e1 : y + (-α) • e = x + β • (I * e) := by rw [← sub_eq_zero]; linear_combination (exp := 1) d + neg_smul α e
  have yb' : x + β • (I * e) ∈ ball p r := by
    rw [← e1, mem_ball, dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [ne, abs_neg]; linarith
  have Fy : F (x + β • (I * e)) = F x := by rw [← e1, C y yb _ (e1 ▸ yb'), hxy]
  let f : ℝ → ℝ := fun s => F (x + (s * β) • (I * e))
  have sg : ∀ s ∈ Icc (0 : ℝ) 1, x + (s * β) • (I * e) ∈ ball p r := fun s hs => by
    have := (convex_ball p r) xb yb' (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert this using 1
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  have cf : ContinuousOn f (Icc 0 1) := hF.comp (by fun_prop) sg
  obtain ⟨s, hs, hs'⟩ := exists_isLocalExtr_Ioo (f := f) zero_lt_one cf (by simp [f] at Fy ⊢; exact Fy.symm)
  set z := x + (s * β) • (I * e) with hz
  have zb : z ∈ ball p r := sg s ⟨hs.1.le, hs.2.le⟩
  refine H z zb ?_
  -- the coordinate across
  let σ : ℂ → ℝ := fun z' => s + ⟪z' - z, I * e⟫ / β
  have cσ : Tendsto σ (𝓝 z) (𝓝 s) := by
    have : Continuous σ := by fun_prop
    exact this.tendsto' z s (by simp [σ])
  have eq : ∀ᶠ z' in 𝓝 z, F z' = f (σ z') := by
    have t1 : Tendsto (fun z' => z' + (-⟪z' - z, e⟫) • e) (𝓝 z) (𝓝 z) := by
      have : Continuous fun z' : ℂ => z' + (-⟪z' - z, e⟫) • e := by fun_prop
      exact this.tendsto' z z (by simp)
    filter_upwards [isOpen_ball.mem_nhds zb, t1.eventually (isOpen_ball.mem_nhds zb)] with z' h1 h2
    rw [← C z' h1 _ h2]
    have d' := dec he (z' - z)
    refine congrArg F ?_
    have : (σ z' * β) • (I * e) = (s * β) • (I * e) + ⟪z' - z, I * e⟫ • (I * e) := by
      rw [← add_smul]; congr 1; simp only [σ]; field_simp
    rw [this, ← add_assoc, ← hz, neg_smul]
    linear_combination (exp := 1) d'
  have fz : f (σ z) = F z := eq.self_of_nhds.symm
  rcases hs' with h | h
  · left
    filter_upwards [eq, cσ.eventually h] with z' h1 h2
    rw [h1]; exact h2
  · right
    filter_upwards [eq, cσ.eventually h] with z' h1 h2
    rw [h1]; exact h2

/-- **Small periods on a fixed disc.** -/
theorem per_lip (hF : Continuous F) {r : ℝ} (r0 : 0 < r) (H : NoExt F 0 r) (h : ¬ NoPer F r) : LipAt F 0 := by
  have ex : ∀ n : ℕ, ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < 1 / ((n : ℝ) + 1) ∧ ∀ x, ‖x‖ < r → F (x + w) = F x := fun n => by
    by_contra! hc
    exact h ⟨1 / ((n : ℝ) + 1), by positivity, fun w h1 h2 => hc w h1 h2⟩
  choose w w1 w2 w3 using ex
  have w0 : ∀ n, w n ≠ 0 := fun n => norm_pos_iff.1 (w1 n)
  have wl : Tendsto w atTop (𝓝 0) := squeeze_zero_norm (fun n => (w2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨e, he, φ, φm, hφ⟩ := dir_sub w0
  have up : ∀ G : ℂ → ℝ, Continuous G → (∀ n x, ‖x‖ < r → G (x + w n) = G x) → ∀ x ∈ ball (0 : ℂ) r, ∀ τ : ℝ, 0 ≤ τ → x + τ • e ∈ ball (0 : ℂ) r → G x ≤ G (x + τ • e) :=
    fun G hG h x hx τ t0 hy => glide_mono isOpen_ball (convex_ball _ _) (fun k => w0 (φ k)) (wl.comp φm.tendsto_atTop) hφ t0 hx hy hG
      (Eventually.of_forall fun k z hz _ => (h _ z (by simpa using hz)).ge)
  have eqp : ∀ x ∈ ball (0 : ℂ) r, ∀ τ : ℝ, 0 ≤ τ → x + τ • e ∈ ball (0 : ℂ) r → F (x + τ • e) = F x := fun x hx τ t0 hy =>
    le_antisymm (by simpa using up (-F) hF.neg (fun n x hx => by simp [w3 n x hx]) x hx τ t0 hy) (up F hF w3 x hx τ t0 hy)
  refine const_lip hF.continuousOn r0 he H fun x hx τ hy => ?_
  rcases le_total 0 τ with t | t
  · exact eqp x hx τ t hy
  · have e1 : x + τ • e + (-τ) • e = x := by rw [neg_smul]; abel
    have := eqp _ hy (-τ) (neg_nonneg.2 t) (by rwa [e1])
    rw [e1] at this; exact this.symm

lemma Df_cont (hF : Continuous F) (x : ℂ) : Continuous fun w => Df F w x := by unfold Df; fun_prop

/-- **Case A.** -/
theorem caseA {F₀ F₁ : ℂ → ℝ} (h0 : Continuous F₀) (h1 : Continuous F₁) {δ : ℝ} (δ0 : 0 < δ) (e0 : NoExt F₀ 0 δ) (e1 : NoExt F₁ 0 δ)
    (ch : Chords F₀ 0) (H : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → ¬ (Mixed (Df F₀ w) δ ∧ Mixed (Df F₁ w) δ)) : LipAt F₀ 0 ∨ LipAt F₁ 0 := by
  by_cases n0 : NoPer F₀ δ
  swap; · exact .inl (per_lip h0 δ0 e0 n0)
  by_cases n1 : NoPer F₁ (δ / 4)
  swap; · exact .inr (per_lip h1 (by positivity) (fun x hx => e1 x (ball_subset_ball (by linarith) hx)) n1)
  left
  obtain ⟨c, c0, e, he⟩ := lemma6 h1 δ0 n1
  obtain ⟨c', c0', e', he'⟩ := lemma6 h1.neg δ0 (NoPer.neg n1)
  obtain ⟨b, b0, hb⟩ := n0
  obtain ⟨d, d0, hd⟩ := n1
  obtain ⟨μ, μ0, m1, m2, m3, m4, m5⟩ : ∃ μ > 0, μ ≤ c ∧ μ ≤ c' ∧ μ ≤ b ∧ μ ≤ d ∧ μ ≤ δ :=
    ⟨min c (min c' (min b (min d δ))), by positivity, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨V, hV, C, Cc, CU, CV⟩ := ch (ball 0 (μ / 2)) (ball_mem_nhds _ (by positivity))
  have nw : ∀ c ∈ C, 0 < ‖c.2 - c.1‖ ∧ ‖c.2 - c.1‖ < μ := fun c hc => by
    obtain ⟨a1, a2, a3, -⟩ := CU c hc
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 a3.symm), (norm_sub_le _ _).trans_lt ?_⟩
    rw [mem_ball_zero_iff] at a1 a2; linarith
  -- `F₁` is not mixed for the chords of `F₀`
  have one : ∀ c ∈ C, ¬ Mixed (Df F₁ (c.2 - c.1)) δ := by
    rintro ⟨x, y⟩ hc ⟨p, q, hp, hq, gp, gq⟩
    obtain ⟨a1, a2, a3, a4⟩ := CU _ hc
    obtain ⟨b1, b2⟩ := nw _ hc
    simp only at a1 a2 a3 a4 b1 b2 gp gq
    have xδ : ‖x‖ < δ := by rw [mem_ball_zero_iff] at a1; linarith
    have ev : ∀ᶠ w in 𝓝 (y - x), ¬ Mixed (Df F₀ w) δ := by
      filter_upwards [(Df_cont h1 p).continuousAt.eventually (lt_mem_nhds gp), (Df_cont h1 q).continuousAt.eventually (gt_mem_nhds gq),
        continuous_norm.continuousAt.eventually (lt_mem_nhds b1), continuous_norm.continuousAt.eventually (gt_mem_nhds (b2.trans_le m5))] with w k1 k2 k3 k4 k5
      exact H w k3 k4 ⟨k5, p, q, hp, hq, k1, k2⟩
    have tr : Tendsto (fun y' => y' - x) (𝓝 y) (𝓝 (y - x)) := tendsto_id.sub_const x
    have ext : ¬ IsLocalMin F₀ y ∧ ¬ IsLocalMax F₀ y :=
      ⟨fun h => e0 y (ball_subset_ball (by linarith) a2) (.inl h), fun h => e0 y (ball_subset_ball (by linarith) a2) (.inr h)⟩
    have up : ∀ z, ‖z‖ < δ → 0 ≤ Df F₀ (y - x) z := fun z hz => by
      have fr : ∃ᶠ y' in 𝓝 y, F₀ y < F₀ y' := by
        have := ext.2; rw [IsLocalMax, IsMaxFilter, not_eventually] at this; simpa using this
      have : ∃ᶠ y' in 𝓝 y, Df F₀ (y' - x) z ∈ Ici (0 : ℝ) := (fr.and_eventually (tr.eventually ev)).mono fun y' hy' => by
        by_contra! hc
        exact hy'.2 ⟨x, z, xδ, hz, by simp only [Df, add_sub_cancel]; linarith [hy'.1], not_le.1 hc⟩
      exact isClosed_Ici.mem_of_frequently_of_tendsto this ((Df_cont h0 z).continuousAt.tendsto.comp tr)
    have dn : ∀ z, ‖z‖ < δ → Df F₀ (y - x) z ≤ 0 := fun z hz => by
      have fr : ∃ᶠ y' in 𝓝 y, F₀ y' < F₀ y := by
        have := ext.1; rw [IsLocalMin, IsMinFilter, not_eventually] at this; simpa using this
      have : ∃ᶠ y' in 𝓝 y, Df F₀ (y' - x) z ∈ Iic (0 : ℝ) := (fr.and_eventually (tr.eventually ev)).mono fun y' hy' => by
        by_contra! hc
        exact hy'.2 ⟨z, x, hz, xδ, not_le.1 hc, by simp only [Df, add_sub_cancel]; linarith [hy'.1]⟩
      exact isClosed_Iic.mem_of_frequently_of_tendsto this ((Df_cont h0 z).continuousAt.tendsto.comp tr)
    obtain ⟨z, hz, hz'⟩ := hb (y - x) b1 (b2.trans_le m3)
    exact hz' (sub_eq_zero.1 (le_antisymm (dn z hz) (up z hz)))
  let A : Set (ℂ × ℂ) := {c | ∀ z, ‖z‖ < δ → 0 ≤ Df F₁ (c.2 - c.1) z}
  let B : Set (ℂ × ℂ) := {c | ∀ z, ‖z‖ < δ → Df F₁ (c.2 - c.1) z ≤ 0}
  have cc : ∀ z, Continuous fun c : ℂ × ℂ => Df F₁ (c.2 - c.1) z := fun z => by unfold Df; fun_prop
  have cA : IsClosed A := by
    simp only [A, setOf_forall]; exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const (cc z)
  have cB : IsClosed B := by
    simp only [B, setOf_forall]; exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le (cc z) continuous_const
  have cov : C ⊆ A ∪ B := fun c hc => by
    by_contra! hn
    rw [mem_union, not_or] at hn
    simp only [A, B, mem_setOf_eq, not_forall, not_le] at hn
    obtain ⟨⟨q, hq, hq'⟩, p, hp, hp'⟩ := hn
    exact one c hc ⟨p, q, hp, hq, hp', hq'⟩
  have dj : ¬ (C ∩ (A ∩ B)).Nonempty := by
    rintro ⟨c, hc, hA, hB⟩
    obtain ⟨z, hz, hz'⟩ := hd (c.2 - c.1) (nw c hc).1 ((nw c hc).2.trans_le m4)
    exact hz' (sub_eq_zero.1 (le_antisymm (hB z (by linarith)) (hA z (by linarith))))
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hV
  -- one vector for all chords
  suffices ∃ f : ℂ, ∀ c ∈ C, ‖c.2 - c.1‖ ≤ |⟪c.2 - c.1, f⟫| by
    obtain ⟨f, hf⟩ := this
    refine ⟨f, r, r0, fun x hx y hy hxy => ?_⟩
    rcases eq_or_ne x y with rfl | ne
    · simp
    rcases CV x (hr hx) y (hr hy) ne hxy with h | h
    · exact hf _ h
    · have := hf _ h
      simp only at this
      rwa [← neg_sub y x, norm_neg, inner_neg_left, abs_neg] at this
  have key := isPreconnected_closed_iff.1 Cc A B cA cB cov
  by_cases hA : (C ∩ A).Nonempty
  · refine ⟨e, fun c hc => (he _ ((nw c hc).2.le.trans m1) ?_).trans (le_abs_self _)⟩
    rcases cov hc with h | h
    · exact fun z hz => sub_nonneg.1 (h z hz)
    · exact absurd (key hA ⟨c, hc, h⟩) dj
  · refine ⟨e', fun c hc => (he' _ ((nw c hc).2.le.trans m2) ?_).trans (le_abs_self _)⟩
    rcases cov hc with h | h
    · exact absurd ⟨c, hc, h⟩ hA
    · exact fun z hz => neg_le_neg (sub_nonpos.1 (h z hz))

#print axioms caseA

end Gap.ParW613
