import Mathlib
import Gap.ParW105
import Gap.ParW107
import Gap.ParW108

/-!
# ParW109: the sharper form of Theorem L (ParW105), with moving intervals

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Uses `Gap.ParW105` (`HypL1`, `faces`, `split_boundary`, `theoremL_exists`), `Gap.ParW107` (`HypL2`, cliff form) and `Gap.ParW108` (`robust_hyp`).

* Part A, the *fibre identity*: on the fibre `Y′ = Y″` one has `f b − f a = f(b + s) − f(a + s)`; averaging the two ends gives `d′ ≥ lo_B − hi_A − λ − s` (not `− 2λ`).
* Part B, *Theorem L⁺*: a square given `PoincareMiranda 3`, for two moving intervals `[α s, β s]`, `[γ s, δ s]` (continuous in `s`) at whose ends `q_s` has opposite signs with margin `λ`, `λ ≥ sup |L − Y|`, and signs on the fibre at `s₁, s₂`.
* Part C: (L2*) `Δ_A + Δ_B + (s₂ − s₁) > 2λ` is enough; the cliff form needs only `K_A, K_B > t₁`.
* Part D, tents `α|x|` against `2α − α|x − 2|`: (L1) and (L2*) hold for some bands iff `α > 1 + √2`; with (L2) in place of (L2*) iff `α > 2 + √5`.
* Part E: box form, an example, sharp at slope 2. Part F: tubes through an apex. Part G: a sawtooth with the slopes `−p, r, −p`.
-/

namespace Gap.ParW109

open Set Gap.ParW105

/-! ## Part A: the fibre identity and the `2λ` fibre bounds -/

section PartA

/-- **Fibre identity**: `Y′ = Y″` (the two last coordinates of `𝔊` agree) iff `f b − f a = f(b + s) − f(a + s)`. -/
theorem fibre_identity (f : ℝ → ℝ) (a b s : ℝ) :
    GG f a b s 1 = GG f a b s 2 ↔ f b - f a = f (b + s) - f (a + s) := by
  simp [GG]; constructor <;> intro h <;> linarith

/-- On the class fibre `Y′ = Y″ = Y`, with `|L − Y| ≤ λ`: `q_s(a) = q_s(b)` and `|q_s(a)| ≤ λ`. -/
theorem fibre_q_eq {f : ℝ → ℝ} {a b s Y lam : ℝ} (hLY : |(b - a) - Y| ≤ lam)
    (h1 : GG f a b s 1 = Y) (h2 : GG f a b s 2 = Y) :
    f (a + s) - f a = f (b + s) - f b ∧ |f (a + s) - f a| ≤ lam := by
  simp [GG] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [show f (a + s) - f a = -((b - a) - Y) by linarith, abs_neg]; exact hLY

/-- **The `2λ` bound, lower form** (algebra): if `q_s(a) = q_s(b) = q`, `|q| ≤ λ`, `min(f a, f(a+s)) ≤ hiA`,
`loB ≤ max(f b, f(b+s))`, then `loB − hiA − λ ≤ f b − f a`. (The old pinning gives only `loB − hiA − 2λ`.) -/
theorem avg_lo {fa fa' fb fb' lam hiA loB : ℝ} (hq : fa' - fa = fb' - fb) (hl : |fa' - fa| ≤ lam)
    (hA : min fa fa' ≤ hiA) (hB : loB ≤ max fb fb') : loB - hiA - lam ≤ fb - fa := by
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  rcases min_cases fa fa' with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases max_cases fb fb' with ⟨e', -⟩ | ⟨e', -⟩ <;>
    rw [e] at hA <;> rw [e'] at hB <;> linarith

/-- **The `2λ` bound, upper form**: `max(f a, f(a+s)) ≥ loA`, `min(f b, f(b+s)) ≤ hiB` give
`f b − f a ≤ hiB − loA + λ`. -/
theorem avg_hi {fa fa' fb fb' lam loA hiB : ℝ} (hq : fa' - fa = fb' - fb) (hl : |fa' - fa| ≤ lam)
    (hA : loA ≤ max fa fa') (hB : min fb fb' ≤ hiB) : fb - fa ≤ hiB - loA + lam := by
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  rcases max_cases fa fa' with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases min_cases fb fb' with ⟨e', -⟩ | ⟨e', -⟩ <;>
    rw [e] at hA <;> rw [e'] at hB <;> linarith

/-- **Negative case: the averaging is sharp.** `q = λ = 1`, `f a = 0`, `f(a+s) = 1`, `f b = 2`, `f(b+s) = 3`, `hiA = 0`,
`loB = 3`: the bound `loB − hiA − λ = 2 = f b − f a` is attained, so `− λ` cannot be dropped. -/
theorem avg_lo_sharp : (3 : ℝ) - 0 - 1 = 2 - 0 ∧ min (0 : ℝ) 1 ≤ 0 ∧ (3 : ℝ) ≤ max 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Negative case: without the fibre identity the `2λ` bound fails.** `f a = 1`, `f(a+s) = 0` (`q_a = −1`,
`hiA = 0`), `f b = 0`, `f(b+s) = 1` (`q_b = 1`, `loB = 1`), `λ = 1`: both `|q| ≤ λ`, but `q_a ≠ q_b` and
`loB − hiA − λ = 0 > −1 = f b − f a`. -/
theorem avg_needs_identity :
    ¬ ((1 : ℝ) - 0 - 1 ≤ 0 - 1) ∧ min (1 : ℝ) 0 ≤ 0 ∧ (1 : ℝ) ≤ max 0 1 ∧ |(0 : ℝ) - 1| ≤ 1 ∧
      |(1 : ℝ) - 0| ≤ 1 ∧ (0 : ℝ) - 1 ≠ 1 - 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [abs_of_nonneg], by norm_num, by norm_num⟩

end PartA

/-! ## Part B: Theorem L⁺ (tube form), existence given `PoincareMiranda 3` -/

section PartB

/-- **Theorem L⁺, abstract form** (given the named `PoincareMiranda 3`). Moving intervals `[α s, β s]` (for `a`) and
`[γ s, δ s]` (for `b`), `s ∈ [s₁, s₂]`, continuous in `s`; on the tube `|L − Y| ≤ λ`; end signs
`q_s(α s) < −λ < λ < q_s(β s)`, `q_s(δ s) < −λ < λ < q_s(γ s)`; fibre signs: on the class fibre `{Y′ = Y″ = Y}`,
`d′ > d` at `s₁` and `d′ < d` at `s₂`. Then there is an interior class square `𝔊 = (d, Y, Y)`.
Proof: as `ParW105.theoremL_exists` (Urysohn splitting on the box `(s, θ, θ′)`,
`a = α s + θ(β s − α s)`, `b = γ s + θ′(δ s − γ s)`). Existence only; the degree is not formalised. -/
theorem tube_exists (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {α β γ δ : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) (hδ : Continuous δ)
    {s₁ s₂ lam Y d : ℝ} (hs12 : s₁ < s₂)
    (hab : ∀ s ∈ Icc s₁ s₂, α s ≤ β s) (hcd : ∀ s ∈ Icc s₁ s₂, γ s ≤ δ s)
    (hLY : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc (α s) (β s), ∀ b ∈ Icc (γ s) (δ s), |(b - a) - Y| ≤ lam)
    (hA1 : ∀ s ∈ Icc s₁ s₂, f (α s + s) - f (α s) < -lam)
    (hA2 : ∀ s ∈ Icc s₁ s₂, lam < f (β s + s) - f (β s))
    (hB1 : ∀ s ∈ Icc s₁ s₂, lam < f (γ s + s) - f (γ s))
    (hB2 : ∀ s ∈ Icc s₁ s₂, f (δ s + s) - f (δ s) < -lam)
    (fib1 : ∀ a ∈ Icc (α s₁) (β s₁), ∀ b ∈ Icc (γ s₁) (δ s₁),
      GG f a b s₁ 1 = Y → GG f a b s₁ 2 = Y → d < GG f a b s₁ 0)
    (fib2 : ∀ a ∈ Icc (α s₂) (β s₂), ∀ b ∈ Icc (γ s₂) (δ s₂),
      GG f a b s₂ 1 = Y → GG f a b s₂ 2 = Y → GG f a b s₂ 0 < d) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo (α s) (β s) ∧ b ∈ Ioo (γ s) (δ s) ∧ GG f a b s = ![d, Y, Y] := by
  set aO : (Fin 3 → ℝ) → ℝ := fun x => α (x 0) + x 1 * (β (x 0) - α (x 0)) with haO
  set bO : (Fin 3 → ℝ) → ℝ := fun x => γ (x 0) + x 2 * (δ (x 0) - γ (x 0)) with hbO
  set g1 : (Fin 3 → ℝ) → ℝ := fun x => (bO x - aO x) + (f (aO x + x 0) - f (aO x)) - Y with hg1
  set g2 : (Fin 3 → ℝ) → ℝ := fun x => (bO x - aO x) + (f (bO x + x 0) - f (bO x)) - Y with hg2
  set φ : (Fin 3 → ℝ) → ℝ := fun x => f (bO x) - f (aO x) - x 0 - d with hφ
  have hcA : Continuous aO := by rw [haO]; fun_prop
  have hcB : Continuous bO := by rw [hbO]; fun_prop
  have hc1 : Continuous g1 := by rw [hg1]; fun_prop
  have hc2 : Continuous g2 := by rw [hg2]; fun_prop
  have hcφ : Continuous φ := by rw [hφ]; fun_prop
  set lo : Fin 3 → ℝ := ![s₁, 0, 0] with hlo
  set hi : Fin 3 → ℝ := ![s₂, 1, 1] with hhi
  have hle : lo ≤ hi := by intro i; fin_cases i <;> simp [hlo, hhi] <;> linarith
  have memK : ∀ x ∈ Icc lo hi, x 0 ∈ Icc s₁ s₂ ∧ aO x ∈ Icc (α (x 0)) (β (x 0)) ∧
      bO x ∈ Icc (γ (x 0)) (δ (x 0)) := by
    intro x hx
    have h0 : x 0 ∈ Icc s₁ s₂ := ⟨by simpa [hlo] using hx.1 0, by simpa [hhi] using hx.2 0⟩
    have h1 : x 1 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [hlo] using hx.1 1, by simpa [hhi] using hx.2 1⟩
    have h2 : x 2 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [hlo] using hx.1 2, by simpa [hhi] using hx.2 2⟩
    have wa : 0 ≤ β (x 0) - α (x 0) := by linarith [hab _ h0]
    have wb : 0 ≤ δ (x 0) - γ (x 0) := by linarith [hcd _ h0]
    refine ⟨h0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [haO]; nlinarith [h1.1]
    · simp only [haO]; nlinarith [h1.2]
    · simp only [hbO]; nlinarith [h2.1]
    · simp only [hbO]; nlinarith [h2.2]
  have hG : ∀ x, GG f (aO x) (bO x) (x 0) = ![φ x + d, g1 x + Y, g2 x + Y] := by
    intro x; funext i; fin_cases i <;> simp [GG, hg1, hg2, hφ]
  -- lateral face signs
  have faceA1 : ∀ x ∈ Icc lo hi, aO x = α (x 0) → g1 x < 0 := by
    intro x hx e
    obtain ⟨hs, ha, hb⟩ := memK x hx
    have := (abs_le.1 (hLY _ hs _ ha _ hb)).2; have := hA1 _ hs
    simp only [hg1]; rw [e] at *; linarith
  have faceA2 : ∀ x ∈ Icc lo hi, aO x = β (x 0) → 0 < g1 x := by
    intro x hx e
    obtain ⟨hs, ha, hb⟩ := memK x hx
    have := (abs_le.1 (hLY _ hs _ ha _ hb)).1; have := hA2 _ hs
    simp only [hg1]; rw [e] at *; linarith
  have faceB1 : ∀ x ∈ Icc lo hi, bO x = γ (x 0) → 0 < g2 x := by
    intro x hx e
    obtain ⟨hs, ha, hb⟩ := memK x hx
    have := (abs_le.1 (hLY _ hs _ ha _ hb)).1; have := hB1 _ hs
    simp only [hg2]; rw [e] at *; linarith
  have faceB2 : ∀ x ∈ Icc lo hi, bO x = δ (x 0) → g2 x < 0 := by
    intro x hx e
    obtain ⟨hs, ha, hb⟩ := memK x hx
    have := (abs_le.1 (hLY _ hs _ ha _ hb)).2; have := hB2 _ hs
    simp only [hg2]; rw [e] at *; linarith
  have fibA : ∀ x ∈ Icc lo hi, x 0 = s₁ → g1 x = 0 → g2 x = 0 → 0 < φ x := by
    intro x hx e e1 e2
    obtain ⟨-, ha, hb⟩ := memK x hx
    have k0 := congrFun (hG x) 0; have k1 := congrFun (hG x) 1; have k2 := congrFun (hG x) 2
    simp at k0 k1 k2
    rw [e] at ha hb k0 k1 k2
    have := fib1 _ ha _ hb (by rw [k1, e1]; ring) (by rw [k2, e2]; ring)
    rw [k0] at this; linarith
  have fibB : ∀ x ∈ Icc lo hi, x 0 = s₂ → g1 x = 0 → g2 x = 0 → φ x < 0 := by
    intro x hx e e1 e2
    obtain ⟨-, ha, hb⟩ := memK x hx
    have k0 := congrFun (hG x) 0; have k1 := congrFun (hG x) 1; have k2 := congrFun (hG x) 2
    simp at k0 k1 k2
    rw [e] at ha hb k0 k1 k2
    have := fib2 _ ha _ hb (by rw [k1, e1]; ring) (by rw [k2, e2]; ring)
    rw [k0] at this; linarith
  have hZ : ∃ x ∈ Icc lo hi, g1 x = 0 ∧ g2 x = 0 ∧ φ x = 0 := by
    by_contra H
    push Not at H
    set A := (Icc lo hi ∩ {x | g1 x = 0} ∩ {x | g2 x = 0} ∩ {x | 0 ≤ φ x}) ∪ (Icc lo hi ∩ {x | x 0 = s₁})
      with hA
    set B := (Icc lo hi ∩ {x | g1 x = 0} ∩ {x | g2 x = 0} ∩ {x | φ x ≤ 0}) ∪ (Icc lo hi ∩ {x | x 0 = s₂})
      with hB
    have hAc : IsClosed A :=
      (((isClosed_Icc.inter (isClosed_eq hc1 continuous_const)).inter (isClosed_eq hc2 continuous_const)).inter
        (isClosed_le continuous_const hcφ)).union (isClosed_Icc.inter (isClosed_eq (continuous_apply 0)
          continuous_const))
    have hBc : IsClosed B :=
      (((isClosed_Icc.inter (isClosed_eq hc1 continuous_const)).inter (isClosed_eq hc2 continuous_const)).inter
        (isClosed_le hcφ continuous_const)).union (isClosed_Icc.inter (isClosed_eq (continuous_apply 0)
          continuous_const))
    have hdisj : Disjoint B A := by
      rw [Set.disjoint_left]
      rintro x (⟨⟨⟨hK, e1⟩, e2⟩, hp⟩ | ⟨hK, es⟩) (⟨⟨⟨-, e1'⟩, e2'⟩, hq⟩ | ⟨-, es'⟩)
      · exact H x hK e1 e2 (le_antisymm hp hq)
      · have := fibA x hK es' e1 e2; simp only [mem_ofPred_eq] at hp; linarith
      · have := fibB x hK es e1' e2'; simp only [mem_ofPred_eq] at hq; linarith
      · simp only [mem_ofPred_eq] at es es'; linarith
    obtain ⟨ψ, hψB, hψA, -⟩ := exists_continuous_zero_one_of_isClosed hBc hAc hdisj
    obtain ⟨x, hx, hx0⟩ := hPM lo hi hle (fun x => ![1 - 2 * ψ x, g1 x, -g2 x])
      (by
        apply Continuous.continuousOn
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp
        · exact continuous_const.sub (continuous_const.mul ψ.continuous)
        · exact hc1
        · exact hc2.neg)
      (by
        intro x hx i hi'
        fin_cases i
        · have hxA : x ∈ A := Or.inr ⟨hx, by simpa [hlo] using hi'⟩
          have := hψA hxA; simp at this ⊢; rw [this]; norm_num
        · have e : x 1 = 0 := by simpa [hlo] using hi'
          have := faceA1 x hx (by simp only [haO, e]; ring)
          simp; linarith
        · have e : x 2 = 0 := by simpa [hlo] using hi'
          have := faceB1 x hx (by simp only [hbO, e]; ring)
          simp; linarith)
      (by
        intro x hx i hi'
        fin_cases i
        · have hxB : x ∈ B := Or.inr ⟨hx, by simpa [hhi] using hi'⟩
          have := hψB hxB; simp at this ⊢; rw [this]; norm_num
        · have e : x 1 = 1 := by simpa [hhi] using hi'
          have := faceA2 x hx (by simp only [haO, e]; ring)
          simp; linarith
        · have e : x 2 = 1 := by simpa [hhi] using hi'
          have := faceB2 x hx (by simp only [hbO, e]; ring)
          simp; linarith)
    have k0 := congrFun hx0 0; have k1 := congrFun hx0 1; have k2 := congrFun hx0 2
    simp at k0 k1 k2
    have hne := H x hx k1 k2
    rcases lt_or_gt_of_ne hne with hn | hp
    · have := hψB (Or.inl ⟨⟨⟨hx, k1⟩, k2⟩, hn.le⟩); simp at this; rw [this] at k0; norm_num at k0
    · have := hψA (Or.inl ⟨⟨⟨hx, k1⟩, k2⟩, hp.le⟩); simp at this; rw [this] at k0; norm_num at k0
  obtain ⟨x, hx, e1, e2, e0⟩ := hZ
  obtain ⟨hs, ha, hb⟩ := memK x hx
  have hs1 : x 0 ≠ s₁ := fun e => by have := fibA x hx e e1 e2; linarith
  have hs2 : x 0 ≠ s₂ := fun e => by have := fibB x hx e e1 e2; linarith
  have ha1 : aO x ≠ α (x 0) := fun e => by have := faceA1 x hx e; linarith
  have ha2 : aO x ≠ β (x 0) := fun e => by have := faceA2 x hx e; linarith
  have hb1 : bO x ≠ γ (x 0) := fun e => by have := faceB1 x hx e; linarith
  have hb2 : bO x ≠ δ (x 0) := fun e => by have := faceB2 x hx e; linarith
  refine ⟨aO x, bO x, x 0, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩,
    ⟨lt_of_le_of_ne ha.1 (Ne.symm ha1), lt_of_le_of_ne ha.2 ha2⟩,
    ⟨lt_of_le_of_ne hb.1 (Ne.symm hb1), lt_of_le_of_ne hb.2 hb2⟩, ?_⟩
  rw [hG x, e0, e1, e2]; simp

end PartB

/-! ## Part C: Theorem L⁺ with the `2λ` fibre bounds; the sharper Theorem L; the cliff form -/

section PartC

/-- **Theorem L⁺ (tube form)**, with the `2λ` fibre bounds (given `PoincareMiranda 3`): `hiA, loB` bound the chord
ends of length `s₁` over the tube at `s₁`, `loA, hiB` those of length `s₂` at `s₂`; every `d` with
`hi_B − lo_A + λ − s₂ < d < lo_B − hi_A − λ − s₁` is the `d` of an interior class square. -/
theorem tube_L2 (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {α β γ δ : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) (hδ : Continuous δ)
    {s₁ s₂ lam Y d loA hiA loB hiB : ℝ} (hs12 : s₁ < s₂)
    (hab : ∀ s ∈ Icc s₁ s₂, α s ≤ β s) (hcd : ∀ s ∈ Icc s₁ s₂, γ s ≤ δ s)
    (hLY : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc (α s) (β s), ∀ b ∈ Icc (γ s) (δ s), |(b - a) - Y| ≤ lam)
    (hA1 : ∀ s ∈ Icc s₁ s₂, f (α s + s) - f (α s) < -lam)
    (hA2 : ∀ s ∈ Icc s₁ s₂, lam < f (β s + s) - f (β s))
    (hB1 : ∀ s ∈ Icc s₁ s₂, lam < f (γ s + s) - f (γ s))
    (hB2 : ∀ s ∈ Icc s₁ s₂, f (δ s + s) - f (δ s) < -lam)
    (hhiA : ∀ x ∈ Icc (α s₁) (β s₁), min (f x) (f (x + s₁)) ≤ hiA)
    (hloB : ∀ x ∈ Icc (γ s₁) (δ s₁), loB ≤ max (f x) (f (x + s₁)))
    (hloA : ∀ x ∈ Icc (α s₂) (β s₂), loA ≤ max (f x) (f (x + s₂)))
    (hhiB : ∀ x ∈ Icc (γ s₂) (δ s₂), min (f x) (f (x + s₂)) ≤ hiB)
    (hd1 : hiB - loA + lam - s₂ < d) (hd2 : d < loB - hiA - lam - s₁) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo (α s) (β s) ∧ b ∈ Ioo (γ s) (δ s) ∧ GG f a b s = ![d, Y, Y] := by
  have hs1 : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, hs12.le⟩
  have hs2 : s₂ ∈ Icc s₁ s₂ := ⟨hs12.le, le_rfl⟩
  refine tube_exists hPM hf hα hβ hγ hδ hs12 hab hcd hLY hA1 hA2 hB1 hB2 ?_ ?_
  · intro a ha b hb h1 h2
    obtain ⟨hq, hl⟩ := fibre_q_eq (hLY _ hs1 _ ha _ hb) h1 h2
    have := avg_lo hq hl (hhiA a ha) (hloB b hb)
    simp only [GG, Matrix.cons_val_zero]; linarith
  · intro a ha b hb h1 h2
    obtain ⟨hq, hl⟩ := fibre_q_eq (hLY _ hs2 _ ha _ hb) h1 h2
    have := avg_hi hq hl (hloA a ha) (hhiB b hb)
    simp only [GG, Matrix.cons_val_zero]; linarith

/-- The `d`-window of the sharper theorem is non-empty iff **(L2*)** `Δ_A + Δ_B + (s₂ − s₁) > 2λ`. -/
theorem d_interval2_iff (loA hiA loB hiB lam s₁ s₂ : ℝ) :
    hiB - loA + lam - s₂ < loB - hiA - lam - s₁ ↔ 2 * lam < (loA - hiA) + (loB - hiB) + (s₂ - s₁) := by
  constructor <;> intro h <;> linarith

/-- **The sharper Theorem L** (given `PoincareMiranda 3`): the hypotheses of `ParW105.theoremL_exists` (the fixed
intervals `A = [a₁, a₁ + w_A]`, `B = [b₁, b₁ + w_B]`, (L1)), but the `d`-window
`hi_B − lo_A + λ − s₂ < d < lo_B − hi_A − λ − s₁` (each end `λ` wider than before). -/
theorem theoremL2_exists (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {a₁ wA b₁ wB s₁ s₂ lam loA hiA loB hiB d : ℝ}
    (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam) (hlam : lam = (wA + wB) / 2 - s₁) (hs12 : s₁ < s₂)
    (hsA : s₂ ≤ wA) (hsB : s₂ ≤ wB)
    (hhiA : ∀ x ∈ Icc a₁ (a₁ + wA - s₁), min (f x) (f (x + s₁)) ≤ hiA)
    (hloB : ∀ x ∈ Icc b₁ (b₁ + wB - s₁), loB ≤ max (f x) (f (x + s₁)))
    (hloA : ∀ x ∈ Icc a₁ (a₁ + wA - s₂), loA ≤ max (f x) (f (x + s₂)))
    (hhiB : ∀ x ∈ Icc b₁ (b₁ + wB - s₂), min (f x) (f (x + s₂)) ≤ hiB)
    (hd1 : hiB - loA + lam - s₂ < d) (hd2 : d < loB - hiA - lam - s₁) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ (a₁ + wA - s) ∧ b ∈ Ioo b₁ (b₁ + wB - s) ∧
      GG f a b s = ![d, b₁ - a₁ + (wB - wA) / 2, b₁ - a₁ + (wB - wA) / 2] := by
  have := tube_L2 (α := fun _ => a₁) (β := fun s => a₁ + wA - s) (γ := fun _ => b₁) (δ := fun s => b₁ + wB - s)
    (Y := b₁ - a₁ + (wB - wA) / 2) (lam := lam) (d := d) hPM hf continuous_const (by fun_prop) continuous_const
    (by fun_prop) hs12 (fun s hs => by linarith [hs.2]) (fun s hs => by linarith [hs.2])
    (fun s hs a ha b hb => (LY_bound ha hb).trans (by rw [hlam]; linarith [hs.1]))
    (fun s hs => by have := h.A1 (a₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith)
    (fun s hs => by
      have := h.A2 (a₁ + wA - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [show a₁ + wA - s + s = a₁ + wA by ring]; linarith)
    (fun s hs => by have := h.B1 (b₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith)
    (fun s hs => by
      have := h.B2 (b₁ + wB - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [show b₁ + wB - s + s = b₁ + wB by ring]; linarith)
    hhiA hloB hloA hhiB hd1 hd2
  simpa using this

/-- **(L2*)**: `Δ_A + Δ_B + (s₂ − s₁) > 2λ` with `lo_X`, `hi_X` (those of `ParW107`). -/
def HypL2s (f : ℝ → ℝ) (a₁ wA b₁ wB s₁ s₂ lam : ℝ) : Prop :=
  2 * lam < (Gap.ParW107.loX f a₁ (a₁ + wA) s₂ - Gap.ParW107.hiX f a₁ (a₁ + wA) s₁) +
    (Gap.ParW107.loX f b₁ (b₁ + wB) s₁ - Gap.ParW107.hiX f b₁ (b₁ + wB) s₂) + (s₂ - s₁)

/-- The old (L2) implies (L2*) (for `λ ≥ 0`): the sharper theorem is a strengthening. -/
theorem HypL2.toL2s {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam : ℝ} (hlam : 0 ≤ lam)
    (h : Gap.ParW107.HypL2 f a₁ wA b₁ wB s₁ s₂ lam) : HypL2s f a₁ wA b₁ wB s₁ s₂ lam := by
  unfold Gap.ParW107.HypL2 at h; unfold HypL2s; linarith

/-- **The sharper Theorem L with `lo_X`, `hi_X`** (given `PoincareMiranda 3`): (L1) and (L2*) give a class square;
the `d` is the midpoint of the window. -/
theorem theoremL2_exists_X (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam) (h2 : HypL2s f a₁ wA b₁ wB s₁ s₂ lam)
    (hlam : lam = (wA + wB) / 2 - s₁) (hs12 : s₁ < s₂) (hsA : s₂ ≤ wA) (hsB : s₂ ≤ wB) :
    ∃ d a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ (a₁ + wA - s) ∧ b ∈ Ioo b₁ (b₁ + wB - s) ∧
      GG f a b s = ![d, b₁ - a₁ + (wB - wA) / 2, b₁ - a₁ + (wB - wA) / 2] := by
  unfold HypL2s at h2
  set loA := Gap.ParW107.loX f a₁ (a₁ + wA) s₂
  set hiA := Gap.ParW107.hiX f a₁ (a₁ + wA) s₁
  set loB := Gap.ParW107.loX f b₁ (b₁ + wB) s₁
  set hiB := Gap.ParW107.hiX f b₁ (b₁ + wB) s₂
  refine ⟨((hiB - loA + lam - s₂) + (loB - hiA - lam - s₁)) / 2, ?_⟩
  exact theoremL2_exists hPM hf h hlam hs12 hsA hsB (fun _ hx => Gap.ParW108.le_hiX107 hf hx)
    (fun _ hx => Gap.ParW108.loX107_le hf hx) (fun _ hx => Gap.ParW108.loX107_le hf hx)
    (fun _ hx => Gap.ParW108.le_hiX107 hf hx) (by linarith) (by linarith)

/-- `ParW107.HypL1` and `ParW105.HypL1` have the same fields. -/
theorem L1_107_105 {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam : ℝ} (h : Gap.ParW107.HypL1 f a₁ wA b₁ wB s₁ s₂ lam) :
    HypL1 f a₁ wA b₁ wB s₁ s₂ lam := ⟨h.A1, h.A2, h.B1, h.B2⟩

/-- **Cliff form, sharper**: `K_A > t₁` and `K_B > t₁` alone give (L1) and (L2*) (the old form also needed
`K_A + K_B > 3t₁ + t₂`). The (L2*) margin is at least `K_A + K_B − (t₁ + t₂) > 0`. -/
theorem cliff_hyp2 {f : ℝ → ℝ} {a₁ b₁ w t₁ t₂ RA LA RB LB : ℝ}
    (ht2 : 0 ≤ t₂) (h2 : 2 * t₂ ≤ t₁)
    (hArim : ∀ τ ∈ Icc 0 (t₂ / 2), RA ≤ f (a₁ + τ) ∧ RA ≤ f (a₁ + w - τ))
    (hAlow : ∀ τ ∈ Icc t₂ t₁, f (a₁ + τ) ≤ LA ∧ f (a₁ + w - τ) ≤ LA)
    (hBrim : ∀ τ ∈ Icc 0 (t₂ / 2), f (b₁ + τ) ≤ RB ∧ f (b₁ + w - τ) ≤ RB)
    (hBlow : ∀ τ ∈ Icc t₂ t₁, LB ≤ f (b₁ + τ) ∧ LB ≤ f (b₁ + w - τ))
    (hKA : t₁ < RA - LA) (hKB : t₁ < LB - RB) :
    HypL1 f a₁ w b₁ w (w - t₁) (w - t₂) t₁ ∧ HypL2s f a₁ w b₁ w (w - t₁) (w - t₂) t₁ ∧
      (RA - LA) + (LB - RB) - (t₁ + t₂) ≤
        (Gap.ParW107.loX f a₁ (a₁ + w) (w - t₂) - Gap.ParW107.hiX f a₁ (a₁ + w) (w - t₁)) +
          (Gap.ParW107.loX f b₁ (b₁ + w) (w - t₁) - Gap.ParW107.hiX f b₁ (b₁ + w) (w - t₂)) +
            ((w - t₂) - (w - t₁)) - 2 * t₁ := by
  obtain ⟨h1, -, -, -, -, h5⟩ := Gap.ParW107.cliff_form ht2 h2 hArim hAlow hBrim hBlow
  refine ⟨L1_107_105 (h1.toHypL1 (by rcases min_cases (RA - LA) (LB - RB) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
    linarith)), ?_, by linarith⟩
  unfold HypL2s; linarith

end PartC

/-! ## Part D: tents — the threshold `1 + √2` (polynomial `k² − 2k − 1 > 0`; the old one `k² − 4k − 1 > 0`)

The leaf `fT k x = k|x|` for `x ≤ 1`, `2k − k|x − 2|` for `x ≥ 1`: valley `A = [−1, 1]` against hill `B = [1, 3]`
(`ParW105.fM` is `k = 10`). Configuration: `w_A = w_B = 2`, `s_i = 2 − t_i`, `λ = t₁`, `0 < t₂ < t₁ ≤ 1`. Exact values:
`lo_A(s) = hi_A(s) = ks/2`, `lo_B(s) = hi_B(s) = 2k − ks/2` (`1 ≤ s ≤ 2`), so `Δ_A = Δ_B = k(t₁ − t₂)/2`;
(L1) ⟺ `k t₂ > t₁`; (L2*) ⟺ `(k + 1)(t₁ − t₂) > 2t₁`; old (L2) ⟺ `(k + 1)(t₁ − t₂) > 4t₁`. Eliminating `t₂/t₁ > 1/k`:
`k − 1/k > 2` resp. `> 4`. Only the algebra of (L1)/(L2) on this model enters; no square geometry beyond the chart. -/

section PartD

noncomputable def fT (k x : ℝ) : ℝ := if x ≤ 1 then k * |x| else 2 * k - k * |x - 2|

theorem fT_continuous (k : ℝ) : Continuous (fT k) := by
  unfold fT
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx; have e : x = 1 := hx; subst e; norm_num; ring

theorem fT_neg {k x : ℝ} (h0 : x ≤ 0) : fT k x = -k * x := by
  unfold fT; split_ifs with h
  · rw [abs_of_nonpos h0]; ring
  · exfalso; linarith
theorem fT_pos {k x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2) : fT k x = k * x := by
  unfold fT; split_ifs with h
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos (by linarith)]; ring
theorem fT_hill {k x : ℝ} (h2 : 2 ≤ x) : fT k x = 4 * k - k * x := by
  unfold fT; split_ifs with h
  · exfalso; linarith
  · rw [abs_of_nonneg (by linarith)]; ring

/-- (L1) for the tent pair holds iff `k t₂ > t₁` (for `0 < t₂ < t₁ ≤ 1`). -/
theorem tent_L1_iff {k t₁ t₂ : ℝ} (ht2 : 0 < t₂) (h12 : t₂ < t₁) (ht1 : t₁ ≤ 1) :
    HypL1 (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ↔ t₁ < k * t₂ := by
  constructor
  · intro h
    have := h.A1 (1 - t₂) ⟨by linarith, by linarith⟩
    rw [fT_pos (by linarith) (by linarith), fT_neg (by norm_num)] at this; nlinarith
  · intro hk
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have hk0 : 0 < k := by nlinarith
      rw [fT_pos (by linarith [hx.1]) (by linarith [hx.2]), fT_neg (by norm_num)]; nlinarith [hx.2]
    · have hk0 : 0 < k := by nlinarith
      rw [fT_neg (by linarith [hx.2]), show (-1 : ℝ) + 2 = 1 by norm_num, fT_pos (by norm_num) (by norm_num)]
      nlinarith [hx.1]
    · have hk0 : 0 < k := by nlinarith
      rw [fT_hill (x := x) (by linarith [hx.1]), fT_pos (x := 1) (by norm_num) (by norm_num)]; nlinarith [hx.2]
    · have hk0 : 0 < k := by nlinarith
      rw [fT_pos (x := x) (by linarith [hx.1]) (by linarith [hx.2]), show (1 : ℝ) + 2 = 3 by norm_num,
        fT_hill (x := 3) (by norm_num)]
      nlinarith [hx.1]

private theorem bddB {g : ℝ → ℝ} (hg : Continuous g) (p q : ℝ) : BddBelow (g '' Icc p q) :=
  (isCompact_Icc.image hg).bddBelow
private theorem bddA {g : ℝ → ℝ} (hg : Continuous g) (p q : ℝ) : BddAbove (g '' Icc p q) :=
  (isCompact_Icc.image hg).bddAbove

/-- Exact `lo_A`: `lo_X(fT k, −1, 1, s) = ks/2` for `1 ≤ s ≤ 2`, `k ≥ 0`. -/
theorem tent_loA {k s : ℝ} (hk : 0 ≤ k) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    Gap.ParW107.loX (fT k) (-1) 1 s = k * s / 2 := by
  apply le_antisymm
  · refine (csInf_le (bddB (by have := fT_continuous k; fun_prop) _ _)
      (mem_image_of_mem _ (show -s / 2 ∈ Icc (-1 : ℝ) (1 - s) from ⟨by linarith, by linarith⟩))).trans ?_
    rw [fT_neg (by linarith), fT_pos (by linarith) (by linarith)]; apply max_le <;> nlinarith
  · apply Gap.ParW107.le_loX (by linarith)
    intro x hx
    rw [fT_neg (by linarith [hx.2]), fT_pos (by linarith [hx.1]) (by linarith [hx.2])]
    rcases le_total x (-s / 2) with e | e
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)

/-- Exact `hi_A`: `hi_X(fT k, −1, 1, s) = ks/2` for `1 ≤ s ≤ 2`, `k ≥ 0`. -/
theorem tent_hiA {k s : ℝ} (hk : 0 ≤ k) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    Gap.ParW107.hiX (fT k) (-1) 1 s = k * s / 2 := by
  apply le_antisymm
  · apply Gap.ParW107.hiX_le (by linarith)
    intro x hx
    rw [fT_neg (by linarith [hx.2]), fT_pos (by linarith [hx.1]) (by linarith [hx.2])]
    rcases le_total x (-s / 2) with e | e
    · exact min_le_of_right_le (by nlinarith)
    · exact min_le_of_left_le (by nlinarith)
  · refine le_trans ?_ (le_csSup (bddA (by have := fT_continuous k; fun_prop) _ _)
      (mem_image_of_mem _ (show -s / 2 ∈ Icc (-1 : ℝ) (1 - s) from ⟨by linarith, by linarith⟩)))
    rw [fT_neg (by linarith), fT_pos (by linarith) (by linarith)]; apply le_min <;> nlinarith

/-- Exact `lo_B`: `lo_X(fT k, 1, 3, s) = 2k − ks/2` for `1 ≤ s ≤ 2`, `k ≥ 0`. -/
theorem tent_loB {k s : ℝ} (hk : 0 ≤ k) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    Gap.ParW107.loX (fT k) 1 3 s = 2 * k - k * s / 2 := by
  apply le_antisymm
  · refine (csInf_le (bddB (by have := fT_continuous k; fun_prop) _ _)
      (mem_image_of_mem _ (show 2 - s / 2 ∈ Icc (1 : ℝ) (3 - s) from ⟨by linarith, by linarith⟩))).trans ?_
    rw [fT_pos (by linarith) (by linarith), fT_hill (by linarith)]; apply max_le <;> nlinarith
  · apply Gap.ParW107.le_loX (by linarith)
    intro x hx
    rw [fT_pos (by linarith [hx.1]) (by linarith [hx.2]), fT_hill (by linarith [hx.1])]
    rcases le_total x (2 - s / 2) with e | e
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-- Exact `hi_B`: `hi_X(fT k, 1, 3, s) = 2k − ks/2` for `1 ≤ s ≤ 2`, `k ≥ 0`. -/
theorem tent_hiB {k s : ℝ} (hk : 0 ≤ k) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    Gap.ParW107.hiX (fT k) 1 3 s = 2 * k - k * s / 2 := by
  apply le_antisymm
  · apply Gap.ParW107.hiX_le (by linarith)
    intro x hx
    rw [fT_pos (by linarith [hx.1]) (by linarith [hx.2]), fT_hill (by linarith [hx.1])]
    rcases le_total x (2 - s / 2) with e | e
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)
  · refine le_trans ?_ (le_csSup (bddA (by have := fT_continuous k; fun_prop) _ _)
      (mem_image_of_mem _ (show 2 - s / 2 ∈ Icc (1 : ℝ) (3 - s) from ⟨by linarith, by linarith⟩)))
    rw [fT_pos (by linarith) (by linarith), fT_hill (by linarith)]; apply le_min <;> nlinarith

end PartD

section PartD2

/-- (L2*) for the tent pair: `(k + 1)(t₁ − t₂) > 2t₁`. -/
theorem tent_L2s_iff {k t₁ t₂ : ℝ} (hk : 0 ≤ k) (ht2 : 0 < t₂) (h12 : t₂ < t₁) (ht1 : t₁ ≤ 1) :
    HypL2s (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ↔ 2 * t₁ < (k + 1) * (t₁ - t₂) := by
  unfold HypL2s
  norm_num only
  rw [tent_loA hk (by linarith) (by linarith), tent_hiA hk (by linarith) (by linarith),
    tent_loB hk (by linarith) (by linarith), tent_hiB hk (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The old (L2) (`4λ`) for the tent pair: `(k + 1)(t₁ − t₂) > 4t₁`. -/
theorem tent_L2_iff {k t₁ t₂ : ℝ} (hk : 0 ≤ k) (ht2 : 0 < t₂) (h12 : t₂ < t₁) (ht1 : t₁ ≤ 1) :
    Gap.ParW107.HypL2 (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ↔ 4 * t₁ < (k + 1) * (t₁ - t₂) := by
  unfold Gap.ParW107.HypL2
  norm_num only
  rw [tent_loA hk (by linarith) (by linarith), tent_hiA hk (by linarith) (by linarith),
    tent_loB hk (by linarith) (by linarith), tent_hiB hk (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The elimination of `t₂`, parametrised by `c` (`c = 2`: the sharper theorem; `c = 4`: the old one):
some `0 < t₂ < t₁ ≤ 1` has `k t₂ > t₁` and `(k + 1)(t₁ − t₂) > c t₁` iff `k² − ck − 1 > 0` (for `k ≥ 0`, `c ≥ 0`). -/
theorem elim_t2 {k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) :
    (∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ t₁ < k * t₂ ∧ c * t₁ < (k + 1) * (t₁ - t₂)) ↔
      0 < k ^ 2 - c * k - 1 := by
  constructor
  · rintro ⟨t₁, t₂, h0, h12, -, h1, h2⟩
    have ht1 : 0 < t₁ := by linarith
    -- k(k+1)(t₁ − t₂) > c k t₁ and (k+1) k t₂ > (k+1) t₁; add.
    have e1 : c * k * t₁ ≤ k * ((k + 1) * (t₁ - t₂)) := by nlinarith
    have e2 : (k + 1) * t₁ < (k + 1) * (k * t₂) := by nlinarith
    have : 0 < t₁ * (k ^ 2 - c * k - 1) := by nlinarith
    exact pos_of_mul_pos_right this ht1.le
  · intro hP
    have hk1 : 1 < k := by nlinarith
    -- homogeneous witness `t₁ = c k (k+1) + (k+1)·…`: take `t₂/t₁ = (k² + 1 + (c−2)k)/(c k + 2k (k+1)) …`;
    -- simpler: t₁ = 1, t₂ the midpoint of (1/k, 1 − c/(k+1)).
    refine ⟨1, (1 / k + (1 - c / (k + 1))) / 2, ?_, ?_, le_rfl, ?_, ?_⟩
    · have : 0 < 1 / k := by positivity
      have : c / (k + 1) < 1 := by rw [div_lt_one (by linarith)]; nlinarith
      linarith
    · have : 1 / k < 1 := by rw [div_lt_one (by linarith)]; linarith
      have : 0 ≤ c / (k + 1) := by positivity
      linarith
    · have key : 1 / k < 1 - c / (k + 1) := by
        rw [div_lt_iff₀ (by linarith), sub_mul, div_mul_eq_mul_div, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
          div_lt_iff₀ (by linarith)]
        nlinarith
      have hk0 : 0 < k := by linarith
      have e : k * (1 / k) = 1 := by field_simp
      nlinarith
    · have key : 1 / k < 1 - c / (k + 1) := by
        rw [div_lt_iff₀ (by linarith), sub_mul, div_mul_eq_mul_div, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
          div_lt_iff₀ (by linarith)]
        nlinarith
      have e : (k + 1) * (c / (k + 1)) = c := by field_simp
      nlinarith

/-- **Tent threshold of the sharper Theorem L**: some band choice `0 < t₂ < t₁ ≤ 1` gives (L1) and (L2*) for the tent
pair iff `k² − 2k − 1 > 0`, i.e. `k > 1 + √2`. -/
theorem tent_threshold {k : ℝ} (hk : 0 ≤ k) :
    (∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ HypL1 (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ∧
      HypL2s (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁) ↔ 0 < k ^ 2 - 2 * k - 1 := by
  rw [← elim_t2 hk (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rintro ⟨t₁, t₂, h0, h12, h1, hL1, hL2⟩
    exact ⟨t₁, t₂, h0, h12, h1, (tent_L1_iff h0 h12 h1).1 hL1, (tent_L2s_iff hk h0 h12 h1).1 hL2⟩
  · rintro ⟨t₁, t₂, h0, h12, h1, hL1, hL2⟩
    exact ⟨t₁, t₂, h0, h12, h1, (tent_L1_iff h0 h12 h1).2 hL1, (tent_L2s_iff hk h0 h12 h1).2 hL2⟩

/-- **The old tent threshold**: (L1) and the old (L2) iff `k² − 4k − 1 > 0`, i.e. `k > 2 + √5`. -/
theorem tent_threshold_old {k : ℝ} (hk : 0 ≤ k) :
    (∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ HypL1 (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ∧
      Gap.ParW107.HypL2 (fT k) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁) ↔ 0 < k ^ 2 - 4 * k - 1 := by
  rw [← elim_t2 hk (by norm_num : (0 : ℝ) ≤ 4)]
  constructor
  · rintro ⟨t₁, t₂, h0, h12, h1, hL1, hL2⟩
    exact ⟨t₁, t₂, h0, h12, h1, (tent_L1_iff h0 h12 h1).1 hL1, (tent_L2_iff hk h0 h12 h1).1 hL2⟩
  · rintro ⟨t₁, t₂, h0, h12, h1, hL1, hL2⟩
    exact ⟨t₁, t₂, h0, h12, h1, (tent_L1_iff h0 h12 h1).2 hL1, (tent_L2_iff hk h0 h12 h1).2 hL2⟩

/-- The polynomial forms are the stated surds: `k² − 2k − 1 > 0 ⟺ k > 1 + √2`, `k² − 4k − 1 > 0 ⟺ k > 2 + √5`
(for `k ≥ 0`). -/
theorem surd_forms {k : ℝ} (hk : 0 ≤ k) :
    (0 < k ^ 2 - 2 * k - 1 ↔ 1 + Real.sqrt 2 < k) ∧ (0 < k ^ 2 - 4 * k - 1 ↔ 2 + Real.sqrt 5 < k) := by
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have p2 := Real.sqrt_nonneg 2
  have p5 := Real.sqrt_nonneg 5
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h'; push Not at h'
    have : 1 ≤ Real.sqrt 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h') (show 0 ≤ k - 1 + Real.sqrt 2 by linarith)]
  · nlinarith
  · by_contra h'; push Not at h'
    have : 2 ≤ Real.sqrt 5 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h') (show 0 ≤ k - 2 + Real.sqrt 5 by linarith)]
  · nlinarith

end PartD2

section PartD3

/-- **Known answer `k = 3`** (between `1 + √2` and `2 + √5`): with `t₁ = 1/2`, `t₂ = 1/5` (`s₁ = 3/2`, `s₂ = 9/5`, `λ = 1/2`)
(L1) and (L2*) hold, and given `PoincareMiranda 3` the tent pair `fT 3` has an interior class square
(`Y = 2`) by the sharper theorem. -/
theorem tent3_square (hPM : Gap.Round40.PoincareMiranda 3) :
    ∃ d a b s, s ∈ Ioo (3 / 2 : ℝ) (9 / 5) ∧ a ∈ Ioo (-1 : ℝ) (-1 + 2 - s) ∧ b ∈ Ioo (1 : ℝ) (1 + 2 - s) ∧
      GG (fT 3) a b s = ![d, 1 - -1 + (2 - 2) / 2, 1 - -1 + (2 - 2) / 2] := by
  have h1 : HypL1 (fT 3) (-1) 2 1 2 (2 - 1 / 2) (2 - 1 / 5) (1 / 2) :=
    (tent_L1_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have h2 : HypL2s (fT 3) (-1) 2 1 2 (2 - 1 / 2) (2 - 1 / 5) (1 / 2) :=
    (tent_L2s_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have := theoremL2_exists_X hPM (fT_continuous 3) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **Negative case: at `k = 3` the old Theorem L applies to no band choice** (`9 − 12 − 1 < 0`): the sharpening is
needed for this leaf. -/
theorem tent3_old_fails :
    ¬ ∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ HypL1 (fT 3) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ∧
      Gap.ParW107.HypL2 (fT 3) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ := by
  rw [tent_threshold_old (by norm_num)]; norm_num

/-- **Negative case: below `1 + √2` the sharper theorem fails too**, e.g. `k = 2` (`4 − 4 − 1 < 0`) and at the
gentle slope `k = 1`. -/
theorem tent2_fails :
    (¬ ∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ HypL1 (fT 2) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ∧
      HypL2s (fT 2) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁) ∧
    (¬ ∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ HypL1 (fT 1) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ∧
      HypL2s (fT 1) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁) := by
  refine ⟨?_, ?_⟩ <;> rw [tent_threshold (by norm_num)] <;> norm_num

/-- **Consistency with ParW105**: `fT 10 = fM`, and `k = 10` passes both thresholds (`100 − 40 − 1 > 0`). -/
theorem tent10_fM : fT 10 = fM ∧ 0 < (10 : ℝ) ^ 2 - 4 * 10 - 1 := by
  refine ⟨funext fun x => ?_, by norm_num⟩
  unfold fT fM; split_ifs <;> ring

/-- The threshold is exact at the root: at `k = 1 + √2` (where `k² − 2k − 1 = 0`) no band choice works. -/
theorem tent_root_fails :
    ¬ ∃ t₁ t₂ : ℝ, 0 < t₂ ∧ t₂ < t₁ ∧ t₁ ≤ 1 ∧ HypL1 (fT (1 + Real.sqrt 2)) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ ∧
      HypL2s (fT (1 + Real.sqrt 2)) (-1) 2 1 2 (2 - t₁) (2 - t₂) t₁ := by
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [tent_threshold (by positivity)]
  nlinarith

end PartD3

/-! ## Part E: Theorem L′ (box form, note Cor 2.3), the wiggle model, sharp at slope 2 -/

section PartE

/-- **Theorem L′ (box form)**, given `PoincareMiranda 3`, sign pattern `(−, +)` on `I_A = [a₁, a₁′]`, `(+, −)` on
`I_B = [b₁, b₁′]` (as in Theorem L), `λ = (η_A + η_B)/2`, `Y` the difference of the midpoints. (F′) in abstract form:
`f ≤ MA1` on `I_A + s₁`, `f ≥ mB1` on `I_B + s₁`, `f ≥ mA2` on `I_A + s₂`, `f ≤ MB2` on `I_B + s₂`; every `d` with
`MB2 − mA2 − s₂ < d < mB1 − MA1 − s₁` (non-empty iff `(mB1 − MA1) + (mA2 − MB2) + (s₂ − s₁) > 0`) is the `d` of an
interior class square. No `λ` enters the fibre condition (Lemma 2.1 (iii), via the fibre identity). -/
theorem box_exists (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {a₁ a₁' b₁ b₁' s₁ s₂ d MA1 mB1 mA2 MB2 : ℝ} (hA : a₁ ≤ a₁') (hB : b₁ ≤ b₁') (hs12 : s₁ < s₂)
    (hA1 : ∀ s ∈ Icc s₁ s₂, f (a₁ + s) - f a₁ < -((a₁' - a₁ + (b₁' - b₁)) / 2))
    (hA2 : ∀ s ∈ Icc s₁ s₂, (a₁' - a₁ + (b₁' - b₁)) / 2 < f (a₁' + s) - f a₁')
    (hB1 : ∀ s ∈ Icc s₁ s₂, (a₁' - a₁ + (b₁' - b₁)) / 2 < f (b₁ + s) - f b₁)
    (hB2 : ∀ s ∈ Icc s₁ s₂, f (b₁' + s) - f b₁' < -((a₁' - a₁ + (b₁' - b₁)) / 2))
    (hMA1 : ∀ x ∈ Icc a₁ a₁', f (x + s₁) ≤ MA1) (hmB1 : ∀ x ∈ Icc b₁ b₁', mB1 ≤ f (x + s₁))
    (hmA2 : ∀ x ∈ Icc a₁ a₁', mA2 ≤ f (x + s₂)) (hMB2 : ∀ x ∈ Icc b₁ b₁', f (x + s₂) ≤ MB2)
    (hd1 : MB2 - mA2 - s₂ < d) (hd2 : d < mB1 - MA1 - s₁) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ a₁' ∧ b ∈ Ioo b₁ b₁' ∧
      GG f a b s = ![d, (b₁ + b₁') / 2 - (a₁ + a₁') / 2, (b₁ + b₁') / 2 - (a₁ + a₁') / 2] := by
  have hLY : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc a₁ a₁', ∀ b ∈ Icc b₁ b₁',
      |(b - a) - ((b₁ + b₁') / 2 - (a₁ + a₁') / 2)| ≤ (a₁' - a₁ + (b₁' - b₁)) / 2 := by
    intro s _ a ha b hb
    exact abs_le.2 ⟨by linarith [ha.1, ha.2, hb.1, hb.2], by linarith [ha.1, ha.2, hb.1, hb.2]⟩
  refine tube_exists (α := fun _ => a₁) (β := fun _ => a₁') (γ := fun _ => b₁) (δ := fun _ => b₁') hPM hf
    continuous_const continuous_const continuous_const continuous_const hs12 (fun _ _ => hA) (fun _ _ => hB)
    hLY hA1 hA2 hB1 hB2 ?_ ?_
  · intro a ha b hb h1 h2
    have hq := (fibre_identity f a b s₁).1 (h1.trans h2.symm)
    have := hMA1 a ha; have := hmB1 b hb
    simp only [GG, Matrix.cons_val_zero]; linarith
  · intro a ha b hb h1 h2
    have hq := (fibre_identity f a b s₂).1 (h1.trans h2.symm)
    have := hmA2 a ha; have := hMB2 b hb
    simp only [GG, Matrix.cons_val_zero]; linarith

/-- The (F′) window is non-empty iff `(mB1 − MA1) + (mA2 − MB2) + (s₂ − s₁) > 0`. -/
theorem box_window_iff (MA1 mB1 mA2 MB2 s₁ s₂ : ℝ) :
    MB2 - mA2 - s₂ < mB1 - MA1 - s₁ ↔ 0 < (mB1 - MA1) + (mA2 - MB2) + (s₂ - s₁) := by
  constructor <;> intro h <;> linarith

/-- **The wiggle model** (far band `[3, ∞)`, tilts `[3, 4]`):
`wig σ x = σ|x − 1|` for `x ≤ 2`, then down linearly to `σ/2` at `3`, then `σ/2`. -/
noncomputable def wig (σ x : ℝ) : ℝ := if x ≤ 2 then σ * |x - 1| else max (σ / 2) (σ - σ / 2 * (x - 2))

theorem wig_continuous (σ : ℝ) (hσ : 0 ≤ σ) : Continuous (wig σ) := by
  unfold wig
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx; have e : x = 2 := hx; subst e; norm_num
  exact hσ

theorem wig_left {σ x : ℝ} (h0 : x ≤ 1) : wig σ x = σ * (1 - x) := by
  unfold wig; split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · exfalso; linarith
theorem wig_mid {σ x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : wig σ x = σ * (x - 1) := by
  unfold wig; split_ifs with h
  · rw [abs_of_nonneg (by linarith)]
  · exfalso; linarith
theorem wig_far {σ x : ℝ} (hσ : 0 ≤ σ) (h3 : 3 ≤ x) : wig σ x = σ / 2 := by
  unfold wig; split_ifs with h
  · exfalso; linarith
  · exact max_eq_left (by nlinarith)

/-- **Known answer (box form on the wiggle, `σ > 2`)**: `I_A = [0, 1]`, `I_B = [1, 2]`, `λ = 1`, `Y = 1`, tilts
`(3, 4)`, `d = −7/2`: given `PoincareMiranda 3`, `wig σ` has an interior class square. -/
theorem wig_square (hPM : Gap.Round40.PoincareMiranda 3) {σ : ℝ} (hσ : 2 < σ) :
    ∃ a b s, s ∈ Ioo (3 : ℝ) 4 ∧ a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (1 : ℝ) 2 ∧
      GG (wig σ) a b s = ![-7 / 2, (1 + 2) / 2 - (0 + 1) / 2, (1 + 2) / 2 - (0 + 1) / 2] := by
  have h0 : (0 : ℝ) ≤ σ := by linarith
  have far : ∀ x, 3 ≤ x → wig σ x = σ / 2 := fun x hx => wig_far h0 hx
  have w0 : wig σ 0 = σ := by rw [wig_left (by norm_num)]; ring
  have w1 : wig σ 1 = 0 := by rw [wig_left le_rfl]; ring
  have w2 : wig σ 2 = σ := by rw [wig_mid (by norm_num) le_rfl]; ring
  refine box_exists (MA1 := σ / 2) (mB1 := σ / 2) (mA2 := σ / 2) (MB2 := σ / 2) hPM (wig_continuous σ h0)
    (by norm_num) (by norm_num) (by norm_num) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by norm_num) (by norm_num)
  · rw [far _ (by linarith [hs.1]), w0]; linarith
  · rw [far _ (by linarith [hs.1]), w1]; linarith
  · rw [far _ (by linarith [hs.1]), w1]; linarith
  · rw [far _ (by linarith [hs.1]), w2]; linarith
  · rw [far _ (by linarith [hx.1])]
  · rw [far _ (by linarith [hx.1])]
  · rw [far _ (by linarith [hx.1])]
  · rw [far _ (by linarith [hx.1])]

/-- **Negative case (slope `≤ 2`)**: for `0 ≤ σ ≤ 2` the sign hypothesis (S′) of the box form fails on the wiggle at
every tilt `s ≥ 3` (`q_s(0) = σ/2 − σ ≥ −1 = −λ`). -/
theorem wig_S_fails {σ s : ℝ} (h0 : 0 ≤ σ) (h2 : σ ≤ 2) (hs : 3 ≤ s) :
    ¬ (wig σ (0 + s) - wig σ 0 < -((1 - 0 + (2 - 1)) / 2)) := by
  rw [wig_far h0 (by linarith), wig_left (by norm_num)]; norm_num; linarith

/-- The Jacobian of `𝔊 = (f b − f a − s, L + q_s(a), L + q_s(b))` in `(a, b, s)` at slopes `f′(a) = α₀`,
`f′(a + s) = α₁`, `f′(b) = β₀`, `f′(b + s) = β₁` (rows: the three components). -/
def jacGG (α₀ α₁ β₀ β₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-α₀, β₀, -1; -1 + α₁ - α₀, 1, α₁; -1, 1 + β₁ - β₀, β₁]

/-- **The wiggle Jacobian**: at slopes `(−σ, 0, σ, 0)` (falling flank at `a`, rising flank at `b`, flat far band)
`det = σ² − 2σ = −σ(2 − σ)`: in the chart `(a, b, s)` the value `4σ(2 − σ)` of the chart `(p, u, v)` up to
the constant `−4` of the chart change. It vanishes exactly at `σ = 0, 2` and changes sign at `σ = 2`. -/
theorem jac_wiggle (σ : ℝ) : (jacGG (-σ) 0 σ 0).det = σ ^ 2 - 2 * σ := by
  simp [jacGG, Matrix.det_fin_three]; ring

theorem jac_wiggle_sign {σ : ℝ} (h0 : 0 < σ) : (0 < (jacGG (-σ) 0 σ 0).det ↔ 2 < σ) ∧
    ((jacGG (-σ) 0 σ 0).det < 0 ↔ σ < 2) := by
  rw [jac_wiggle]; constructor <;> constructor <;> intro h <;> nlinarith

/-- `E(a, b, c, d)` of `ParW95` at the slopes `(σ, 0, 0, −σ)` is `2σ − σ²`. -/
theorem E_wiggle (σ : ℝ) :
    let a := σ; let b := (0 : ℝ); let c := (0 : ℝ); let d := -σ
    a * b * (c + d) - c * d * (a + b) + (a + b) - (c + d) + (b - a) * (c - d) = 2 * σ - σ ^ 2 := by
  simp only; ring

end PartE

/-! ## Part F: through-apex tubes -/

section PartF

/-- **Prop 2.4 (through-apex tubes)**, given `PoincareMiranda 3`. Clean V-chord `[a₁, a₁ + w_A]` with data `(h, τ, m, μ)`:
`f ≤ h − μ` on `[a₁ + τ, a₁ + w_A − τ]`, `f ≥ h` on the outer bands `[a₁ − m, a₁]`, `[a₁ + w_A, a₁ + w_A + m]`; clean
H-chord `[b₁, b₁ + w_B]` with `(h′, τ′, m′, μ′)` (reversed inequalities). If `τ, τ′ ≤ s₁ ≤ w_A − 2τ, w_B − 2τ′`,
`w_A, w_B ≤ s₂ ≤ w_A − τ + m, w_B − τ′ + m′`, `s₁ < s₂` and `μ, μ′ > λ := (s₂ − s₁) + (τ + τ′)/2`, there is an interior
class square with tilt in `(s₁, s₂)` (tubes `α = min(a₁, a₂ − τ − s)`, `β = max(a₂ − s, a₁ + τ)`, the same for `B`).
The widths `w_A, w_B` need not agree: only `|w_A − w_B| ≤ s₂ − s₁` enters, through `λ`. -/
theorem apex_exists (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {a₁ wA h τ m μ b₁ wB h' τ' m' μ' s₁ s₂ : ℝ} (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ')
    (hVin : ∀ x ∈ Icc (a₁ + τ) (a₁ + wA - τ), f x ≤ h - μ)
    (hVl : ∀ x ∈ Icc (a₁ - m) a₁, h ≤ f x) (hVr : ∀ x ∈ Icc (a₁ + wA) (a₁ + wA + m), h ≤ f x)
    (hHin : ∀ x ∈ Icc (b₁ + τ') (b₁ + wB - τ'), h' + μ' ≤ f x)
    (hHl : ∀ x ∈ Icc (b₁ - m') b₁, f x ≤ h') (hHr : ∀ x ∈ Icc (b₁ + wB) (b₁ + wB + m'), f x ≤ h')
    (hs12 : s₁ < s₂) (h1A : τ ≤ s₁) (h1B : τ' ≤ s₁) (h2A : s₁ ≤ wA - 2 * τ) (h2B : s₁ ≤ wB - 2 * τ')
    (h3A : wA ≤ s₂) (h3B : wB ≤ s₂) (h4A : s₂ ≤ wA - τ + m) (h4B : s₂ ≤ wB - τ' + m')
    (hμ : (s₂ - s₁) + (τ + τ') / 2 < μ) (hμ' : (s₂ - s₁) + (τ + τ') / 2 < μ') :
    ∃ d a b s, s ∈ Ioo s₁ s₂ ∧ GG f a b s = ![d, (b₁ + wB - a₁ - wA) - (τ' - τ) / 2,
      (b₁ + wB - a₁ - wA) - (τ' - τ) / 2] := by
  set lam := (s₂ - s₁) + (τ + τ') / 2 with hlam
  set Y := (b₁ + wB - a₁ - wA) - (τ' - τ) / 2 with hY
  have hm : τ ≤ m := by linarith
  have hm' : τ' ≤ m' := by linarith
  -- tube bounds
  have αlo : ∀ s ∈ Icc s₁ s₂, a₁ + wA - τ - s₂ ≤ min a₁ (a₁ + wA - τ - s) :=
    fun s hs => le_min (by linarith) (by linarith [hs.2])
  have βhi : ∀ s ∈ Icc s₁ s₂, max (a₁ + wA - s) (a₁ + τ) ≤ a₁ + wA - s₁ :=
    fun s hs => max_le (by linarith [hs.1]) (by linarith)
  have γlo : ∀ s ∈ Icc s₁ s₂, b₁ + wB - τ' - s₂ ≤ min b₁ (b₁ + wB - τ' - s) :=
    fun s hs => le_min (by linarith) (by linarith [hs.2])
  have δhi : ∀ s ∈ Icc s₁ s₂, max (b₁ + wB - s) (b₁ + τ') ≤ b₁ + wB - s₁ :=
    fun s hs => max_le (by linarith [hs.1]) (by linarith)
  obtain ⟨d, hd1, hd2⟩ : ∃ d, h' - h + lam - s₂ < d ∧ d < (h' + μ') - (h - μ) - lam - s₁ :=
    ⟨((h' - h + lam - s₂) + ((h' + μ') - (h - μ) - lam - s₁)) / 2, by linarith, by linarith⟩
  obtain ⟨a, b, s, hs, -, -, hG⟩ := tube_L2 (α := fun s => min a₁ (a₁ + wA - τ - s))
    (β := fun s => max (a₁ + wA - s) (a₁ + τ)) (γ := fun s => min b₁ (b₁ + wB - τ' - s))
    (δ := fun s => max (b₁ + wB - s) (b₁ + τ')) (Y := Y) (lam := lam) (d := d)
    (hiA := h - μ) (loB := h' + μ') (loA := h) (hiB := h') hPM hf (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) hs12
    (fun s _ => (min_le_left _ _).trans ((by linarith : a₁ ≤ a₁ + τ).trans (le_max_right _ _)))
    (fun s _ => (min_le_left _ _).trans ((by linarith : b₁ ≤ b₁ + τ').trans (le_max_right _ _)))
    (fun s hs a ha b hb => by
      have := αlo s hs; have := βhi s hs; have := γlo s hs; have := δhi s hs
      exact abs_le.2 ⟨by linarith [ha.1, ha.2, hb.1, hb.2], by linarith [ha.1, ha.2, hb.1, hb.2]⟩)
    (fun s hs => by
      rcases le_total s (wA - τ) with c | c
      · rw [min_eq_left (by linarith)]
        have := hVin (a₁ + s) ⟨by linarith [hs.1], by linarith⟩
        have := hVl a₁ ⟨by linarith, le_rfl⟩; linarith
      · rw [min_eq_right (by linarith)]
        have := hVin (a₁ + wA - τ - s + s) ⟨by linarith, by linarith⟩
        have := hVl (a₁ + wA - τ - s) ⟨by linarith [hs.2], by linarith⟩; linarith)
    (fun s hs => by
      rcases le_total s (wA - τ) with c | c
      · rw [max_eq_left (by linarith)]
        have := hVin (a₁ + wA - s) ⟨by linarith, by linarith [hs.1]⟩
        have := hVr (a₁ + wA - s + s) ⟨by linarith, by linarith⟩; linarith
      · rw [max_eq_right (by linarith)]
        have := hVin (a₁ + τ) ⟨le_rfl, by linarith⟩
        have := hVr (a₁ + τ + s) ⟨by linarith, by linarith [hs.2]⟩; linarith)
    (fun s hs => by
      rcases le_total s (wB - τ') with c | c
      · rw [min_eq_left (by linarith)]
        have := hHin (b₁ + s) ⟨by linarith [hs.1], by linarith⟩
        have := hHl b₁ ⟨by linarith, le_rfl⟩; linarith
      · rw [min_eq_right (by linarith)]
        have := hHin (b₁ + wB - τ' - s + s) ⟨by linarith, by linarith⟩
        have := hHl (b₁ + wB - τ' - s) ⟨by linarith [hs.2], by linarith⟩; linarith)
    (fun s hs => by
      rcases le_total s (wB - τ') with c | c
      · rw [max_eq_left (by linarith)]
        have := hHin (b₁ + wB - s) ⟨by linarith, by linarith [hs.1]⟩
        have := hHr (b₁ + wB - s + s) ⟨by linarith, by linarith⟩; linarith
      · rw [max_eq_right (by linarith)]
        have := hHin (b₁ + τ') ⟨le_rfl, by linarith⟩
        have := hHr (b₁ + τ' + s) ⟨by linarith, by linarith [hs.2]⟩; linarith)
    (fun x hx => by
      have e1 : a₁ ≤ x := (le_min le_rfl (by linarith)).trans hx.1
      have e2 : x ≤ a₁ + wA - s₁ := hx.2.trans (max_le le_rfl (by linarith))
      rcases le_total (a₁ + τ) x with c | c
      · exact min_le_of_left_le (hVin x ⟨c, by linarith⟩)
      · exact min_le_of_right_le (hVin (x + s₁) ⟨by linarith, by linarith⟩))
    (fun x hx => by
      have e1 : b₁ ≤ x := (le_min le_rfl (by linarith)).trans hx.1
      have e2 : x ≤ b₁ + wB - s₁ := hx.2.trans (max_le le_rfl (by linarith))
      rcases le_total (b₁ + τ') x with c | c
      · exact le_max_of_le_left (hHin x ⟨c, by linarith⟩)
      · exact le_max_of_le_right (hHin (x + s₁) ⟨by linarith, by linarith⟩))
    (fun x hx => by
      have e1 : a₁ + wA - τ - s₂ ≤ x := (le_min (by linarith) le_rfl).trans hx.1
      have e2 : x ≤ a₁ + τ := hx.2.trans (max_le (by linarith) le_rfl)
      rcases le_total x a₁ with c | c
      · exact le_max_of_le_left (hVl x ⟨by linarith, c⟩)
      · exact le_max_of_le_right (hVr (x + s₂) ⟨by linarith, by linarith⟩))
    (fun x hx => by
      have e1 : b₁ + wB - τ' - s₂ ≤ x := (le_min (by linarith) le_rfl).trans hx.1
      have e2 : x ≤ b₁ + τ' := hx.2.trans (max_le (by linarith) le_rfl)
      rcases le_total x b₁ with c | c
      · exact min_le_of_left_le (hHl x ⟨by linarith, c⟩)
      · exact min_le_of_right_le (hHr (x + s₂) ⟨by linarith, by linarith⟩))
    hd1 hd2
  exact ⟨d, a, b, s, hs, hG⟩

end PartF

section PartF2

/-- **Width tolerance of Prop 2.4** (necessary arithmetic): its hypotheses force
`w_B − w_A ≤ (s₂ − s₁) − 2τ < μ − 2τ − (τ + τ′)/2` and symmetrically: the widths may differ by less than the drop. -/
theorem apex_width_tol {wA wB τ τ' s₁ s₂ μ μ' : ℝ} (h2A : s₁ ≤ wA - 2 * τ) (h2B : s₁ ≤ wB - 2 * τ')
    (h3A : wA ≤ s₂) (h3B : wB ≤ s₂)
    (hμ : (s₂ - s₁) + (τ + τ') / 2 < μ) (hμ' : (s₂ - s₁) + (τ + τ') / 2 < μ') :
    wB - wA + 2 * τ + (τ + τ') / 2 < μ ∧ wA - wB + 2 * τ' + (τ + τ') / 2 < μ' := by
  constructor <;> linarith

/-- The apex model: a flat-bottomed valley on `[−1, 1]` (`0` on `[−3/4, 3/4]`, `10` for `|x| ≥ 1`) plus a flat-topped
hump of width `5/2` about `5` (`+10` on `[4, 6]`, `0` for `|x − 5| ≥ 5/4`). -/
noncomputable def fAp (x : ℝ) : ℝ :=
  max 0 (min 10 (40 * (|x| - 3 / 4))) + max 0 (min 10 (40 * (5 / 4 - |x - 5|)))

theorem fAp_continuous : Continuous fAp := by unfold fAp; fun_prop

/-- **Known answer (widths `2` and `5/2`)**: Prop 2.4 applies to `fAp` with `τ = τ′ = 1/4`, `m = 1`, `m′ = 1/4`,
`s₁ = 3/2`, `s₂ = 5/2`, `λ = 5/4 < μ = μ′ = 10`; given `PoincareMiranda 3` there is a class square
(`Y = 25/4 − 1 − (0)/2 = 21/4`). -/
theorem fAp_square (hPM : Gap.Round40.PoincareMiranda 3) :
    ∃ d a b s, s ∈ Ioo (3 / 2 : ℝ) (5 / 2) ∧ GG fAp a b s = ![d, (15 / 4 + 5 / 2 - -1 - 2) - (1 / 4 - 1 / 4) / 2,
      (15 / 4 + 5 / 2 - -1 - 2) - (1 / 4 - 1 / 4) / 2] := by
  have V0 : ∀ x, |x| ≤ 3 / 4 → max 0 (min 10 (40 * (|x| - 3 / 4))) = (0 : ℝ) := fun x hx =>
    max_eq_left (min_le_of_right_le (by linarith))
  have V10 : ∀ x, 1 ≤ |x| → max 0 (min 10 (40 * (|x| - 3 / 4))) = (10 : ℝ) := fun x hx => by
    rw [min_eq_left (by linarith)]; norm_num
  have H0 : ∀ x, 5 / 4 ≤ |x - 5| → max 0 (min 10 (40 * (5 / 4 - |x - 5|))) = (0 : ℝ) := fun x hx =>
    max_eq_left (min_le_of_right_le (by linarith))
  have H10 : ∀ x, |x - 5| ≤ 1 → max 0 (min 10 (40 * (5 / 4 - |x - 5|))) = (10 : ℝ) := fun x hx => by
    rw [min_eq_left (by linarith)]; norm_num
  refine apex_exists (h := 10) (μ := 10) (m := 1) (h' := 10) (μ' := 10) (m' := 1 / 4) hPM fAp_continuous
    (by norm_num) (by norm_num) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨h1, h2⟩ := hx
    unfold fAp; rw [V0 x (abs_le.2 ⟨by linarith, by linarith⟩),
      H0 x (by rw [abs_of_nonpos (by linarith)]; linarith)]; norm_num
  · obtain ⟨h1, h2⟩ := hx
    unfold fAp; rw [V10 x (by rw [abs_of_nonpos (by linarith)]; linarith),
      H0 x (by rw [abs_of_nonpos (by linarith)]; linarith)]; norm_num
  · obtain ⟨h1, h2⟩ := hx
    unfold fAp; rw [V10 x (by rw [abs_of_nonneg (by linarith)]; linarith),
      H0 x (by rw [abs_of_nonpos (by linarith)]; linarith)]; norm_num
  · obtain ⟨h1, h2⟩ := hx
    unfold fAp; rw [V10 x (by rw [abs_of_nonneg (by linarith)]; linarith),
      H10 x (abs_le.2 ⟨by linarith, by linarith⟩)]
  · obtain ⟨h1, h2⟩ := hx
    unfold fAp; rw [V10 x (by rw [abs_of_nonneg (by linarith)]; linarith),
      H0 x (by rw [abs_of_nonpos (by linarith)]; linarith)]; norm_num
  · obtain ⟨h1, h2⟩ := hx
    unfold fAp; rw [V10 x (by rw [abs_of_nonneg (by linarith)]; linarith),
      H0 x (by rw [abs_of_nonneg (by linarith)]; linarith)]; norm_num

/-- **Negative case**: the same shape with drops `1` (`fAp/10`) and `τ = τ′ = 1/4`: the width difference `1/2` forces
`μ > 1/2 + 1/2 + 1/4 = 5/4 > 1`, so Prop 2.4 applies for no `(s₁, s₂)`. -/
theorem apex_small_drop_fails {s₁ s₂ : ℝ} (h2A : s₁ ≤ 2 - 2 * (1 / 4)) (h3B : (5 / 2 : ℝ) ≤ s₂) :
    ¬ ((s₂ - s₁) + (1 / 4 + 1 / 4) / 2 < (1 : ℝ)) := by
  intro h; linarith

end PartF2

/-! ## Part G: the sawtooth tents

The rescaled leaf is `C⁰`-close to `G = φ + κξ` (`φ` the 1/−2 sawtooth), which on `[2, 6]` has slopes `−p, r, −p`
(`p = 2 − κ`, `r = 1 + κ`, `p + r = 3`) on `[2, 3]`, `[3, 5]`, `[5, 6]`. Valley `A = [3 − 1/p, 3 + 1/r]`, hill
`B = [5 − 1/r, 5 + 1/p]` (width `w = 1/p + 1/r`), `t₁ = 2/5`, `t₂ = 1/5`. Step (1) (the series rescaling
`f(b⁻ⁿξ) = aⁿ(G + O(ν))`) and step (4) (nowhere BV) are not formalised here. -/

section PartG

/-- `G = φ + κξ` has the three-slope shape on `[2, 6]` (`φ = 6 − 2ξ`, `ξ − 3`, `12 − 2ξ` there). -/
theorem saw_shape (κ ξ : ℝ) :
    (6 - 2 * ξ + κ * ξ = 3 * κ + (2 - κ) * (3 - ξ)) ∧ (ξ - 3 + κ * ξ = 3 * κ + (3 - (2 - κ)) * (ξ - 3)) ∧
      (12 - 2 * ξ + κ * ξ = 3 * κ + 2 * (3 - (2 - κ)) - (2 - κ) * (ξ - 5)) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Weighted average bounds: for weights `c, c′ ≥ 0`, `c g + c′ g′ ≤ (c + c′) max g g′` and `(c + c′) min ≤ c g + c′ g′`. -/
theorem wavg {c c' g g' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    c * g + c' * g' ≤ (c + c') * max g g' ∧ (c + c') * min g g' ≤ c * g + c' * g' := by
  have := le_max_left g g'; have := le_max_right g g'; have := min_le_left g g'; have := min_le_right g g'
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (le_max_left g g') hc,
    mul_le_mul_of_nonneg_left (le_max_right g g') hc', mul_le_mul_of_nonneg_left (min_le_left g g') hc,
    mul_le_mul_of_nonneg_left (min_le_right g g') hc']

set_option maxHeartbeats 1600000 in
/-- **Theorem 3.1, steps (2)–(3), in the scale-free variable** (given `PoincareMiranda 3`). `G` with slopes `−p`,
`r = 3 − p`, `−p` on `[2, 3]`, `[3, 5]`, `[5, 6]`, `1 ≤ p ≤ 2`, `u = 1/p`, `v = 1/r`; `F` continuous with
`|F − K·G| ≤ K·τ` on `[2, 6]` (`K = (ab)ⁿ`, the steepness; `F(ξ) = f(b⁻ⁿξ)/b⁻ⁿ`), `K ≥ 6`, `τ ≤ 1/99`. Then `F` has
an interior class square of the sharper Theorem L on `A = [3 − u, 3 + v]`, `B = [5 − v, 5 + u]`, `t₁ = 2/5`, `t₂ = 1/5`. -/
theorem saw_square (hPM : Gap.Round40.PoincareMiranda 3) {F G : ℝ → ℝ} (hF : Continuous F)
    {p u v G3 K τ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hu : p * u = 1) (hv : (3 - p) * v = 1)
    (hG1 : ∀ ξ ∈ Icc (2 : ℝ) 3, G ξ = G3 + p * (3 - ξ))
    (hG2 : ∀ ξ ∈ Icc (3 : ℝ) 5, G ξ = G3 + (3 - p) * (ξ - 3))
    (hG3 : ∀ ξ ∈ Icc (5 : ℝ) 6, G ξ = G3 + 2 * (3 - p) - p * (ξ - 5))
    (hK : 6 ≤ K) (_hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 99)
    (hFG : ∀ ξ ∈ Icc (2 : ℝ) 6, |F ξ - K * G ξ| ≤ K * τ) :
    ∃ d a b s, s ∈ Ioo (u + v - 2 / 5) (u + v - 1 / 5) ∧ a ∈ Ioo (3 - u) (3 - u + (u + v) - s) ∧
      b ∈ Ioo (5 - v) (5 - v + (u + v) - s) ∧
      GG F a b s = ![d, 5 - v - (3 - u) + ((u + v) - (u + v)) / 2, 5 - v - (3 - u) + ((u + v) - (u + v)) / 2] := by
  have hK0 : 0 < K := by linarith
  have hu1 : u ≤ 1 := by nlinarith
  have hu2 : 1 / 2 ≤ u := by nlinarith
  have hv1 : v ≤ 1 := by nlinarith
  have hv2 : 1 / 2 ≤ v := by nlinarith
  have hpr : 2 ≤ p * (3 - p) := by nlinarith
  have hr0 : 0 ≤ 3 - p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have lo : ∀ ξ ∈ Icc (2 : ℝ) 6, K * G ξ - K * τ ≤ F ξ := fun ξ hξ => by linarith [(abs_le.1 (hFG ξ hξ)).1]
  have hi : ∀ ξ ∈ Icc (2 : ℝ) 6, F ξ ≤ K * G ξ + K * τ := fun ξ hξ => by linarith [(abs_le.1 (hFG ξ hξ)).2]
  -- chord heights: weighted averages with weights `(r, p)` in the valley, `(p, r)` in the hill
  have valley : ∀ s, u + v - 2 / 5 ≤ s → s ≤ u + v - 1 / 5 → ∀ x ∈ Icc (3 - u) (3 - u + (u + v) - s),
      (3 - p) * G x + p * G (x + s) = 3 * G3 + p * (3 - p) * s ∧ x ∈ Icc (2 : ℝ) 6 ∧ x + s ∈ Icc (2 : ℝ) 6 := by
    intro s h1 h2 x hx
    obtain ⟨x1, x2⟩ := hx
    rw [hG1 x ⟨by linarith, by linarith⟩, hG2 (x + s) ⟨by linarith, by linarith⟩]
    refine ⟨by ring, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hill : ∀ s, u + v - 2 / 5 ≤ s → s ≤ u + v - 1 / 5 → ∀ x ∈ Icc (5 - v) (5 - v + (u + v) - s),
      p * G x + (3 - p) * G (x + s) = 3 * (G3 + 2 * (3 - p)) - p * (3 - p) * s ∧ x ∈ Icc (2 : ℝ) 6 ∧
        x + s ∈ Icc (2 : ℝ) 6 := by
    intro s h1 h2 x hx
    obtain ⟨x1, x2⟩ := hx
    rw [hG2 x ⟨by linarith, by linarith⟩, hG3 (x + s) ⟨by linarith, by linarith⟩]
    refine ⟨by ring, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- the perturbed weighted sums
  have pert_lo : ∀ c c' x y, 0 ≤ c → 0 ≤ c' → x ∈ Icc (2 : ℝ) 6 → y ∈ Icc (2 : ℝ) 6 →
      K * (c * G x + c' * G y) - (c + c') * K * τ ≤ c * F x + c' * F y := by
    intro c c' x y hc hc' hx hy
    nlinarith [mul_le_mul_of_nonneg_left (lo x hx) hc, mul_le_mul_of_nonneg_left (lo y hy) hc']
  have pert_hi : ∀ c c' x y, 0 ≤ c → 0 ≤ c' → x ∈ Icc (2 : ℝ) 6 → y ∈ Icc (2 : ℝ) 6 →
      c * F x + c' * F y ≤ K * (c * G x + c' * G y) + (c + c') * K * τ := by
    intro c c' x y hc hc' hx hy
    nlinarith [mul_le_mul_of_nonneg_left (hi x hx) hc, mul_le_mul_of_nonneg_left (hi y hy) hc']
  set s₁ := u + v - 2 / 5 with hs₁
  set s₂ := u + v - 1 / 5 with hs₂
  set hiA := K * (G3 + p * (3 - p) * s₁ / 3) + K * τ
  set loA := K * (G3 + p * (3 - p) * s₂ / 3) - K * τ
  set loB := K * (G3 + 2 * (3 - p) - p * (3 - p) * s₁ / 3) - K * τ
  set hiB := K * (G3 + 2 * (3 - p) - p * (3 - p) * s₂ / 3) + K * τ
  have HhiA : ∀ x ∈ Icc (3 - u) (3 - u + (u + v) - s₁), min (F x) (F (x + s₁)) ≤ hiA := by
    intro x hx
    obtain ⟨e, h1, h2⟩ := valley s₁ le_rfl (by linarith) x hx
    have w := (wavg (g := F x) (g' := F (x + s₁)) hr0 hp0).2
    have := pert_hi (3 - p) p x (x + s₁) hr0 hp0 h1 h2
    rw [e] at this
    have : 3 * min (F x) (F (x + s₁)) ≤ 3 * hiA := by simp only [hiA]; nlinarith
    linarith
  have HloA : ∀ x ∈ Icc (3 - u) (3 - u + (u + v) - s₂), loA ≤ max (F x) (F (x + s₂)) := by
    intro x hx
    obtain ⟨e, h1, h2⟩ := valley s₂ (by linarith) le_rfl x hx
    have w := (wavg (g := F x) (g' := F (x + s₂)) hr0 hp0).1
    have := pert_lo (3 - p) p x (x + s₂) hr0 hp0 h1 h2
    rw [e] at this
    have : 3 * loA ≤ 3 * max (F x) (F (x + s₂)) := by simp only [loA]; nlinarith
    linarith
  have HloB : ∀ x ∈ Icc (5 - v) (5 - v + (u + v) - s₁), loB ≤ max (F x) (F (x + s₁)) := by
    intro x hx
    obtain ⟨e, h1, h2⟩ := hill s₁ le_rfl (by linarith) x hx
    have w := (wavg (g := F x) (g' := F (x + s₁)) hp0 hr0).1
    have := pert_lo p (3 - p) x (x + s₁) hp0 hr0 h1 h2
    rw [e] at this
    have : 3 * loB ≤ 3 * max (F x) (F (x + s₁)) := by simp only [loB]; nlinarith
    linarith
  have HhiB : ∀ x ∈ Icc (5 - v) (5 - v + (u + v) - s₂), min (F x) (F (x + s₂)) ≤ hiB := by
    intro x hx
    obtain ⟨e, h1, h2⟩ := hill s₂ (by linarith) le_rfl x hx
    have w := (wavg (g := F x) (g' := F (x + s₂)) hp0 hr0).2
    have := pert_hi p (3 - p) x (x + s₂) hp0 hr0 h1 h2
    rw [e] at this
    have : 3 * min (F x) (F (x + s₂)) ≤ 3 * hiB := by simp only [hiB]; nlinarith
    linarith
  -- (L1) with `λ = t₁ = 2/5`: each margin is `≥ K(t₂ · slope − 2τ) ≥ 6(1/5 − 2/99) > 2/5`
  have ga1 : G (3 - u) = G3 + 1 := by rw [hG1 _ ⟨by linarith, by linarith⟩]; linarith
  have ga2 : G (3 - u + (u + v)) = G3 + 1 := by rw [hG2 _ ⟨by linarith, by linarith⟩]; linarith
  have gb1 : G (5 - v) = G3 + 2 * (3 - p) - 1 := by rw [hG2 _ ⟨by linarith, by linarith⟩]; linarith
  have gb2 : G (5 - v + (u + v)) = G3 + 2 * (3 - p) - 1 := by rw [hG3 _ ⟨by linarith, by linarith⟩]; linarith
  have big : ∀ c : ℝ, 1 ≤ c → 2 / 5 < K * (c / 5 - 2 * τ) := fun c hc => by
    have := mul_le_mul hK (show 1 / 5 - 2 * (1 / 99) ≤ c / 5 - 2 * τ by linarith) (by norm_num) hK0.le
    linarith
  have hL1 : HypL1 F (3 - u) (u + v) (5 - v) (u + v) s₁ s₂ (2 / 5) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨x1, x2⟩ := hx
      have e1 := lo (3 - u) ⟨by linarith, by linarith⟩; rw [ga1] at e1
      have e2 := hi x ⟨by linarith, by linarith⟩; rw [hG2 x ⟨by linarith, by linarith⟩] at e2
      have e3 : (3 - p) * (x - 3) ≤ 1 - (3 - p) / 5 := by
        nlinarith [mul_le_mul_of_nonneg_left (show x - 3 ≤ v - 1 / 5 by linarith) hr0]
      have e4 := mul_le_mul_of_nonneg_left e3 hK0.le
      have := big (3 - p) (by linarith)
      linear_combination e1 + e2 + e4 + this
    · obtain ⟨x1, x2⟩ := hx
      have e1 := lo (3 - u + (u + v)) ⟨by linarith, by linarith⟩; rw [ga2] at e1
      have e2 := hi x ⟨by linarith, by linarith⟩; rw [hG1 x ⟨by linarith, by linarith⟩] at e2
      have e3 : p * (3 - x) ≤ 1 - p / 5 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 3 - x ≤ u - 1 / 5 by linarith) hp0]
      have e4 := mul_le_mul_of_nonneg_left e3 hK0.le
      have := big p hp1
      linear_combination e1 + e2 + e4 + this
    · obtain ⟨x1, x2⟩ := hx
      have e1 := hi (5 - v) ⟨by linarith, by linarith⟩; rw [gb1] at e1
      have e2 := lo x ⟨by linarith, by linarith⟩; rw [hG3 x ⟨by linarith, by linarith⟩] at e2
      have e3 : p * (x - 5) ≤ 1 - p / 5 := by
        nlinarith [mul_le_mul_of_nonneg_left (show x - 5 ≤ u - 1 / 5 by linarith) hp0]
      have e4 := mul_le_mul_of_nonneg_left e3 hK0.le
      have := big p hp1
      linear_combination e1 + e2 + e4 + this
    · obtain ⟨x1, x2⟩ := hx
      have e1 := hi (5 - v + (u + v)) ⟨by linarith, by linarith⟩; rw [gb2] at e1
      have e2 := lo x ⟨by linarith, by linarith⟩; rw [hG2 x ⟨by linarith, by linarith⟩] at e2
      have e3 : (3 - p) * (5 - x) ≤ 1 - (3 - p) / 5 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 5 - x ≤ v - 1 / 5 by linarith) hr0]
      have e4 := mul_le_mul_of_nonneg_left e3 hK0.le
      have := big (3 - p) (by linarith)
      linear_combination e1 + e2 + e4 + this
  -- the window: `loB − hiA − hiB + loA = K(2pr/15 − 4τ) > 3/5`
  have eq : loB - hiA - hiB + loA = K * (2 * (p * (3 - p)) / 15 - 4 * τ) := by
    simp only [loB, hiA, hiB, loA, hs₁, hs₂]; ring
  have big2 : 3 / 5 < K * (2 * (p * (3 - p)) / 15 - 4 * τ) := by
    have := mul_le_mul hK (show 4 / 15 - 4 * (1 / 99) ≤ 2 * (p * (3 - p)) / 15 - 4 * τ by linarith)
      (by norm_num) hK0.le
    linarith
  have hwin : hiB - loA + 2 / 5 - s₂ < loB - hiA - 2 / 5 - s₁ := by
    have : s₂ - s₁ = 1 / 5 := by simp only [hs₁, hs₂]; ring
    linarith
  obtain ⟨a, b, s, hs, ha, hb, hG⟩ := theoremL2_exists
    (d := ((hiB - loA + 2 / 5 - s₂) + (loB - hiA - 2 / 5 - s₁)) / 2)
    hPM hF hL1 (by simp only [hs₁]; ring) (by simp only [hs₁, hs₂]; linarith) (by simp only [hs₂]; linarith)
    (by simp only [hs₂]; linarith) HhiA HloB HloA HhiB (by linarith) (by linarith)
  exact ⟨_, a, b, s, hs, ha, hb, hG⟩

end PartG

section PartG2

/-- The sawtooth limit at `κ = 0`, `φ` on `[2, 6]` (extended continuously by its end pieces). -/
noncomputable def phi26 (ξ : ℝ) : ℝ := max (6 - 2 * ξ) (min (ξ - 3) (12 - 2 * ξ))

theorem phi26_continuous : Continuous phi26 := by unfold phi26; fun_prop

/-- **Known answer for `saw_square`** (`κ = 0`: `p = 2`, `r = 1`, `u = 1/2`, `v = 1`, `τ = 0`, `K = 6`): `F = 6φ` on
`[2, 6]` has an interior class square on `A = [5/2, 4]`, `B = [4, 11/2]`, given `PoincareMiranda 3`. -/
theorem saw_known (hPM : Gap.Round40.PoincareMiranda 3) :
    ∃ d a b s, s ∈ Ioo ((1 : ℝ) / 2 + 1 - 2 / 5) (1 / 2 + 1 - 1 / 5) ∧
      GG (fun ξ => 6 * phi26 ξ) a b s = ![d, 5 - 1 - (3 - 1 / 2) + ((1 / 2 + 1) - (1 / 2 + 1)) / 2,
        5 - 1 - (3 - 1 / 2) + ((1 / 2 + 1) - (1 / 2 + 1)) / 2] := by
  have h1 : ∀ ξ ∈ Icc (2 : ℝ) 3, phi26 ξ = 0 + 2 * (3 - ξ) := fun ξ hξ => by
    unfold phi26; rw [max_eq_left (min_le_of_left_le (by linarith [hξ.1, hξ.2]))]; ring
  have h2 : ∀ ξ ∈ Icc (3 : ℝ) 5, phi26 ξ = 0 + (3 - 2) * (ξ - 3) := fun ξ hξ => by
    unfold phi26; rw [min_eq_left (by linarith [hξ.2]), max_eq_right (by linarith [hξ.1])]; ring
  have h3 : ∀ ξ ∈ Icc (5 : ℝ) 6, phi26 ξ = 0 + 2 * (3 - 2) - 2 * (ξ - 5) := fun ξ hξ => by
    unfold phi26; rw [min_eq_right (by linarith [hξ.1]), max_eq_right (by linarith [hξ.1])]; ring
  obtain ⟨d, a, b, s, hs, -, -, hG⟩ := saw_square (F := fun ξ => 6 * phi26 ξ) (G := phi26) (p := 2) (u := 1 / 2) (v := 1) (G3 := 0) (K := 6) (τ := 0)
    hPM (continuous_const.mul phi26_continuous) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    (by norm_num) le_rfl (by norm_num) (fun ξ _ => by simp)
  exact ⟨d, a, b, s, hs, hG⟩

/-- **Negative case: the sign condition (S′) can hold for `I_A = I_B` (opposite
signs in either order).** `I_A = I_B = [0, 1]` (`λ = 1`), `f 0 = 10`, `f 1 = −10`, far band flat at `0`: both
`q_s(0) = −10`, `q_s(1) = 10` have modulus `> λ` and opposite signs. What fails is only the fixed pattern of
`box_exists` (`(−, +)` on `I_A` and `(+, −)` on `I_B`), which needs `q_s(a₁) < −λ < λ < q_s(b₁)` and is impossible
when `a₁ = b₁`. -/
theorem S'_equal_boxes :
    let q0 : ℝ := 0 - 10; let q1 : ℝ := 0 - (-10)
    (1 < |q0| ∧ 1 < |q1| ∧ q0 * q1 < 0) ∧
      ∀ (f : ℝ → ℝ) (a₁ s lam : ℝ), 0 ≤ lam →
        ¬ (f (a₁ + s) - f a₁ < -lam ∧ lam < f (a₁ + s) - f a₁) := by
  refine ⟨by norm_num [abs_of_neg, abs_of_pos], fun f a₁ s lam hl ⟨h1, h2⟩ => by linarith⟩

end PartG2

/-! ## Axioms -/

#print axioms Gap.ParW109.fibre_identity
#print axioms Gap.ParW109.fibre_q_eq
#print axioms Gap.ParW109.avg_lo
#print axioms Gap.ParW109.avg_hi
#print axioms Gap.ParW109.avg_lo_sharp
#print axioms Gap.ParW109.avg_needs_identity
#print axioms Gap.ParW109.tube_exists
#print axioms Gap.ParW109.tube_L2
#print axioms Gap.ParW109.d_interval2_iff
#print axioms Gap.ParW109.theoremL2_exists
#print axioms Gap.ParW109.HypL2.toL2s
#print axioms Gap.ParW109.theoremL2_exists_X
#print axioms Gap.ParW109.L1_107_105
#print axioms Gap.ParW109.cliff_hyp2
#print axioms Gap.ParW109.fT_continuous
#print axioms Gap.ParW109.fT_neg
#print axioms Gap.ParW109.fT_pos
#print axioms Gap.ParW109.fT_hill
#print axioms Gap.ParW109.tent_L1_iff
#print axioms Gap.ParW109.tent_loA
#print axioms Gap.ParW109.tent_hiA
#print axioms Gap.ParW109.tent_loB
#print axioms Gap.ParW109.tent_hiB
#print axioms Gap.ParW109.tent_L2s_iff
#print axioms Gap.ParW109.tent_L2_iff
#print axioms Gap.ParW109.elim_t2
#print axioms Gap.ParW109.tent_threshold
#print axioms Gap.ParW109.tent_threshold_old
#print axioms Gap.ParW109.surd_forms
#print axioms Gap.ParW109.tent3_square
#print axioms Gap.ParW109.tent3_old_fails
#print axioms Gap.ParW109.tent2_fails
#print axioms Gap.ParW109.tent10_fM
#print axioms Gap.ParW109.tent_root_fails
#print axioms Gap.ParW109.box_exists
#print axioms Gap.ParW109.box_window_iff
#print axioms Gap.ParW109.wig_continuous
#print axioms Gap.ParW109.wig_left
#print axioms Gap.ParW109.wig_mid
#print axioms Gap.ParW109.wig_far
#print axioms Gap.ParW109.wig_square
#print axioms Gap.ParW109.wig_S_fails
#print axioms Gap.ParW109.jac_wiggle
#print axioms Gap.ParW109.jac_wiggle_sign
#print axioms Gap.ParW109.E_wiggle
#print axioms Gap.ParW109.apex_exists
#print axioms Gap.ParW109.apex_width_tol
#print axioms Gap.ParW109.fAp_continuous
#print axioms Gap.ParW109.fAp_square
#print axioms Gap.ParW109.apex_small_drop_fails
#print axioms Gap.ParW109.saw_shape
#print axioms Gap.ParW109.wavg
#print axioms Gap.ParW109.saw_square
#print axioms Gap.ParW109.phi26_continuous
#print axioms Gap.ParW109.saw_known
#print axioms Gap.ParW109.S'_equal_boxes

end Gap.ParW109
