import Mathlib
import Gap.ParW561


/-!
# ParW562: the mirror lemma

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Compare Lemma 3.5.

**In words.** Two diagonal corners of a square lie on members that are nearly horizontal over the windows used (strips of height `≤ e`). Then corner 3 is the mirror image of corner 1 up to `e`. If corner 1 goes along a member from `A` to `B` and falls by more than `2 e`, corner 3 rises; a member through the midpoint is above its first and below its last position, unless `B - A` is steep. So `B₁ - A₁ ≤ K (A₂ - B₂) + 2 (K + 1) e`.

**Proved.**
* **`Sys.cell`**: corner 1 along a member, corners 0 and 2 on two others, corner 3 changes its side of a fourth one: impossible without a robust square. Four unknowns `(s₀, s₂, across, along)`, a triangular cell; no degree is counted. The same cell serves in ParW566.
* **`Sys.mirror`**.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473 Gap.ParW520 Gap.ParW550 Gap.ParW561
namespace Gap.ParW562

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)}

/-- **The cell.** Corner 1 runs along `σ₁` from `A` to `B`; corners 0 and 2 (diagonal) lie on `σ₀`, `σ₂`, which cross horizontal strips over the windows used; corner 3 changes its side of `σ₃`. Impossible without a robust square. -/
theorem _root_.Gap.ParW561.Sys.cell (H : Sys K 𝒮) {σ₀ σ₁ σ₂ σ₃ : ℝ × ℝ → ℝ} (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (h₃ : σ₃ ∈ 𝒮) {A B : ℝ × ℝ} (hA : σ₁ A = 0) (hB : σ₁ B = 0) (AB : uu K A ≤ uu K B)
    {l₀ r₀ l₂ r₂ μ τ : ℝ} (lr₀ : l₀ ≤ r₀) (lr₂ : l₂ ≤ r₂) (μ0 : 0 < μ) (hτ : τ = 1 ∨ τ = -1)
    (W₀ : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → ∀ s₂ ∈ Icc l₂ r₂, ∀ x, |x| ≤ μ → σ₀ (p.1 + p.2 - s₂ + x, l₀) < 0 ∧ 0 < σ₀ (p.1 + p.2 - s₂ + x, r₀))
    (W₂ : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → ∀ s₀ ∈ Icc l₀ r₀, ∀ x, |x| ≤ μ → σ₂ (p.1 - p.2 + s₀ + x, l₂) < 0 ∧ 0 < σ₂ (p.1 - p.2 + s₀ + x, r₂))
    (ne : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → ∀ s₀ ∈ Icc l₀ r₀, ∀ s₂ ∈ Icc l₂ r₂, ∀ y, |y| ≤ μ → ¬ (s₀ = p.2 + y ∧ s₂ = p.2 + y))
    (EA : ∀ s₀ ∈ Icc l₀ r₀, ∀ s₂ ∈ Icc l₂ r₂, σ₀ (A.1 + A.2 - s₂, s₀) = 0 → σ₂ (A.1 - A.2 + s₀, s₂) = 0 → τ * σ₃ (A.1 - s₂ + s₀, s₀ + s₂ - A.2) < 0)
    (EB : ∀ s₀ ∈ Icc l₀ r₀, ∀ s₂ ∈ Icc l₂ r₂, σ₀ (B.1 + B.2 - s₂, s₀) = 0 → σ₂ (B.1 - B.2 + s₀, s₂) = 0 → 0 < τ * σ₃ (B.1 - s₂ + s₀, s₀ + s₂ - B.2)) : False := by
  have K0 := H.K0
  obtain ⟨P, cP, PA, PB, hP⟩ := H.curve h₁ hA hB AB
  set δ := μ / (K + 2) with hδ
  have δ0 : 0 < δ := by positivity
  have δμ : δ * (K + 2) = μ := div_mul_cancel₀ _ (by positivity)
  let u : (Fin 4 → ℝ) → ℝ := fun x => uu K A + x 3 * (uu K B - uu K A)
  let w : (Fin 4 → ℝ) → ℝ := fun x => (2 * x 2 - 1) * δ
  let a : (Fin 4 → ℝ) → ℝ := fun x => l₀ + x 0 * (r₀ - l₀)
  let b : (Fin 4 → ℝ) → ℝ := fun x => l₂ + x 1 * (r₂ - l₂)
  let t : (Fin 4 → ℝ) → ℝ := fun x => (P (u x)).1 + w x * (K + 1)
  let s : (Fin 4 → ℝ) → ℝ := fun x => (P (u x)).2 + w x
  let h : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![t x - b x + s x, a x, b x - s x, s x - a x]
  have cu : Continuous u := by fun_prop
  have cw : Continuous w := by fun_prop
  have ca : Continuous a := by fun_prop
  have cb : Continuous b := by fun_prop
  have ct : Continuous t := (continuous_fst.comp (cP.comp cu)).add (cw.mul continuous_const)
  have cs : Continuous s := (continuous_snd.comp (cP.comp cu)).add cw
  have ch : Continuous h := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun x => t x - b x + s x; fun_prop
    · exact ca
    · show Continuous fun x => b x - s x; fun_prop
    · show Continuous fun x => s x - a x; fun_prop
  have m : ∀ x ∈ Q 4, ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun x hx i => ⟨hx.1 i, hx.2 i⟩
  have um : ∀ x ∈ Q 4, u x ∈ Icc (uu K A) (uu K B) := fun x hx => by
    have := m x hx 3; constructor
    · show uu K A ≤ uu K A + x 3 * (uu K B - uu K A); nlinarith [this.1]
    · show uu K A + x 3 * (uu K B - uu K A) ≤ uu K B; nlinarith [this.2]
  have am : ∀ x ∈ Q 4, a x ∈ Icc l₀ r₀ := fun x hx => by
    have := m x hx 0; constructor
    · show l₀ ≤ l₀ + x 0 * (r₀ - l₀); nlinarith [this.1]
    · show l₀ + x 0 * (r₀ - l₀) ≤ r₀; nlinarith [this.2]
  have bm : ∀ x ∈ Q 4, b x ∈ Icc l₂ r₂ := fun x hx => by
    have := m x hx 1; constructor
    · show l₂ ≤ l₂ + x 1 * (r₂ - l₂); nlinarith [this.1]
    · show l₂ + x 1 * (r₂ - l₂) ≤ r₂; nlinarith [this.2]
  have wm : ∀ x ∈ Q 4, |w x| ≤ δ := fun x hx => by
    have := m x hx 2
    show |(2 * x 2 - 1) * δ| ≤ δ
    rw [abs_le]; constructor <;> nlinarith [this.1, this.2]
  have w1 : ∀ x ∈ Q 4, |w x * (K + 2)| ≤ μ := fun x hx => by rw [abs_mul, abs_of_pos (show 0 < K + 2 by linarith), ← δμ]; exact mul_le_mul_of_nonneg_right (wm x hx) (by linarith)
  have w2 : ∀ x ∈ Q 4, |w x * K| ≤ μ := fun x hx => by
    rw [abs_mul, abs_of_nonneg K0, ← δμ]; nlinarith [wm x hx, abs_nonneg (w x)]
  have w3 : ∀ x ∈ Q 4, |w x| ≤ μ := fun x hx => (wm x hx).trans (by rw [← δμ]; nlinarith)
  let S : Fin 4 → ℝ × ℝ → ℝ := ![σ₀, σ₁, σ₂, σ₃]
  let T : Fin 4 → ℝ := ![1, 1, 1, τ]
  have hS : ∀ j, S j ∈ 𝒮 := fun j => by fin_cases j <;> assumption
  -- the four corners
  have k0 : ∀ x, S 0 (Sq (h x) 0) = σ₀ ((P (u x)).1 + (P (u x)).2 - b x + w x * (K + 2), a x) := fun x => by
    show σ₀ (t x - b x + s x, a x) = _
    congr 2; show (P (u x)).1 + w x * (K + 1) - b x + ((P (u x)).2 + w x) = _; ring
  have k1 : ∀ x, S 1 (Sq (h x) 1) = σ₁ (P (u x) + w x • ((K + 1, 1) : ℝ × ℝ)) := fun x => by
    show σ₁ (t x - b x + s x + (b x - s x), a x + (s x - a x)) = _
    congr 1; ext
    · show t x - b x + s x + (b x - s x) = (P (u x)).1 + w x * (K + 1); show (P (u x)).1 + w x * (K + 1) - b x + s x + (b x - s x) = _; ring
    · show a x + (s x - a x) = (P (u x)).2 + w x * 1; show a x + ((P (u x)).2 + w x - a x) = _; ring
  have k2 : ∀ x, S 2 (Sq (h x) 2) = σ₂ ((P (u x)).1 - (P (u x)).2 + a x + w x * K, b x) := fun x => by
    show σ₂ (t x - b x + s x + (b x - s x) - (s x - a x), a x + (s x - a x) + (b x - s x)) = _
    congr 2
    · show (P (u x)).1 + w x * (K + 1) - b x + ((P (u x)).2 + w x) + (b x - ((P (u x)).2 + w x)) - ((P (u x)).2 + w x - a x) = _; ring
    · ring
  have k3 : ∀ x, S 3 (Sq (h x) 3) = σ₃ ((P (u x)).1 + w x * (K + 1) - b x + a x, a x + b x - ((P (u x)).2 + w x)) := fun x => by
    show σ₃ (t x - b x + s x - (s x - a x), a x + (b x - s x)) = _
    congr 2
    · show (P (u x)).1 + w x * (K + 1) - b x + s x - (s x - a x) = _; ring
    · show a x + (b x - ((P (u x)).2 + w x)) = _; ring
  have pos : ∀ x ∈ Q 4, 0 < w x → 0 < S 1 (Sq (h x) 1) := fun x hx j => by
    rw [k1]; exact H.up σ₁ h₁ _ _ (hP _ (um x hx)).1.ge (by simpa using j) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith)
  have neg : ∀ x ∈ Q 4, w x < 0 → S 1 (Sq (h x) 1) < 0 := fun x hx j => by
    rw [k1]; exact H.dn h₁ (hP _ (um x hx)).1.le (by simpa using j) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith)
  have one : ∀ {a : ℝ}, 1 * a = 0 → a = 0 := fun h => by linarith
  -- on the last two faces
  have last : ∀ x ∈ Q 4, (∀ j < (3 : Fin 4), T j * S (Equiv.swap 1 2 j) (Sq (h x) (Equiv.swap 1 2 j)) = 0) → w x = 0 ∧ σ₀ ((P (u x)).1 + (P (u x)).2 - b x, a x) = 0 ∧ σ₂ ((P (u x)).1 - (P (u x)).2 + a x, b x) = 0 := fun x hx E => by
    have e0 : S 0 (Sq (h x) 0) = 0 := one (E 0 (by decide))
    have e2 : S 2 (Sq (h x) 2) = 0 := one (E 1 (by decide))
    have e1 : S 1 (Sq (h x) 1) = 0 := one (E 2 (by decide))
    have w0 : w x = 0 := by
      rcases lt_trichotomy (w x) 0 with j | j | j
      · linarith [neg x hx j]
      · exact j
      · linarith [pos x hx j]
    rw [k0, w0, zero_mul, add_zero] at e0
    rw [k2, w0, zero_mul, add_zero] at e2
    exact ⟨w0, e0, e2⟩
  refine H.nosq S hS h ch T (fun i => by fin_cases i <;> simp [T, hτ]) (Equiv.swap 1 2) ⟨?_, fun i x hx E e0 => ?_, fun i x hx E e0 => ?_⟩ fun x hx => ?_
  · exact (continuous_pi fun i => continuous_const.mul ((H.cont _ (hS _)).comp ((Sq_cont _).comp ch))).continuousOn
  · fin_cases i
    · show 1 * S 0 (Sq (h x) 0) < 0
      rw [one_mul, k0, show a x = l₀ by show l₀ + x 0 * _ = l₀; rw [show x 0 = 0 from e0]; ring]
      exact (W₀ _ (hP _ (um x hx)).1 (by rw [(hP _ (um x hx)).2]; exact (um x hx).1) (by rw [(hP _ (um x hx)).2]; exact (um x hx).2) _ (bm x hx) _ (w1 x hx)).1
    · show 1 * S 2 (Sq (h x) 2) < 0
      rw [one_mul, k2, show b x = l₂ by show l₂ + x 1 * _ = l₂; rw [show x 1 = 0 from e0]; ring]
      exact (W₂ _ (hP _ (um x hx)).1 (by rw [(hP _ (um x hx)).2]; exact (um x hx).1) (by rw [(hP _ (um x hx)).2]; exact (um x hx).2) _ (am x hx) _ (w2 x hx)).1
    · show 1 * S 1 (Sq (h x) 1) < 0
      rw [one_mul]; refine neg x hx ?_
      show (2 * x 2 - 1) * δ < 0
      rw [show x 2 = 0 from e0]; linarith
    · obtain ⟨w0, e1, e2⟩ := last x hx E
      show τ * S 3 (Sq (h x) 3) < 0
      have eu : u x = uu K A := by show uu K A + x 3 * _ = _; rw [show x 3 = 0 from e0]; ring
      rw [eu, PA] at e1 e2
      rw [k3, w0, eu, PA, zero_mul, add_zero, add_zero]
      exact EA _ (am x hx) _ (bm x hx) e1 e2
  · fin_cases i
    · show 0 < 1 * S 0 (Sq (h x) 0)
      rw [one_mul, k0, show a x = r₀ by show l₀ + x 0 * _ = r₀; rw [show x 0 = 1 from e0]; ring]
      exact (W₀ _ (hP _ (um x hx)).1 (by rw [(hP _ (um x hx)).2]; exact (um x hx).1) (by rw [(hP _ (um x hx)).2]; exact (um x hx).2) _ (bm x hx) _ (w1 x hx)).2
    · show 0 < 1 * S 2 (Sq (h x) 2)
      rw [one_mul, k2, show b x = r₂ by show l₂ + x 1 * _ = r₂; rw [show x 1 = 1 from e0]; ring]
      exact (W₂ _ (hP _ (um x hx)).1 (by rw [(hP _ (um x hx)).2]; exact (um x hx).1) (by rw [(hP _ (um x hx)).2]; exact (um x hx).2) _ (am x hx) _ (w2 x hx)).2
    · show 0 < 1 * S 1 (Sq (h x) 1)
      rw [one_mul]; refine pos x hx ?_
      show 0 < (2 * x 2 - 1) * δ
      rw [show x 2 = 1 from e0]; linarith
    · obtain ⟨w0, e1, e2⟩ := last x hx E
      show 0 < τ * S 3 (Sq (h x) 3)
      have eu : u x = uu K B := by show uu K A + x 3 * _ = _; rw [show x 3 = 1 from e0]; ring
      rw [eu, PB] at e1 e2
      rw [k3, w0, eu, PB, zero_mul, add_zero, add_zero]
      exact EB _ (am x hx) _ (bm x hx) e1 e2
  · rintro ⟨e2, e3⟩
    have e2 : b x - ((P (u x)).2 + w x) = 0 := e2
    have e3 : (P (u x)).2 + w x - a x = 0 := e3
    exact ne _ (hP _ (um x hx)).1 (by rw [(hP _ (um x hx)).2]; exact (um x hx).1) (by rw [(hP _ (um x hx)).2]; exact (um x hx).2) _ (am x hx) _ (bm x hx) _ (w3 x hx) ⟨by linarith, by linarith⟩

/-- **Mirror lemma.** Corners 0 and 2 on members that stay in horizontal strips of height `≤ e` over the windows used. If corner 1 goes from `A` to `B` along a member and falls by more than `2 e`, it moves to the right by at most `K` times the fall `+ 2 (K + 1) e`. -/
theorem _root_.Gap.ParW561.Sys.mirror (H : Sys K 𝒮) {σ₀ σ₁ σ₂ : ℝ × ℝ → ℝ} (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) {A B : ℝ × ℝ} (hA : σ₁ A = 0) (hB : σ₁ B = 0) (AB : uu K A ≤ uu K B)
    {l₀ r₀ l₂ r₂ μ e : ℝ} (lr₀ : l₀ ≤ r₀) (lr₂ : l₂ ≤ r₂) (e₀ : r₀ - l₀ ≤ e) (e₂ : r₂ - l₂ ≤ e) (μ0 : 0 < μ)
    (W₀ : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → ∀ s₂ ∈ Icc l₂ r₂, ∀ x, |x| ≤ μ → σ₀ (p.1 + p.2 - s₂ + x, l₀) < 0 ∧ 0 < σ₀ (p.1 + p.2 - s₂ + x, r₀))
    (W₂ : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → ∀ s₀ ∈ Icc l₀ r₀, ∀ x, |x| ≤ μ → σ₂ (p.1 - p.2 + s₀ + x, l₂) < 0 ∧ 0 < σ₂ (p.1 - p.2 + s₀ + x, r₂))
    (ne : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → ∀ s₀ ∈ Icc l₀ r₀, ∀ s₂ ∈ Icc l₂ r₂, ∀ y, |y| ≤ μ → ¬ (s₀ = p.2 + y ∧ s₂ = p.2 + y))
    (fall : 2 * e < A.2 - B.2) : B.1 - A.1 ≤ K * (A.2 - B.2) + 2 * (K + 1) * e := by
  have K0 := H.K0
  by_contra k
  push Not at k
  obtain ⟨σ₃, h₃, z⟩ := H.cov ((A.1 + B.1) / 2 + (l₀ + r₀) / 2 - (l₂ + r₂) / 2, (l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2)
  have hK : ∀ y ≤ (A.2 - B.2) / 2 + e, K * y ≤ K * ((A.2 - B.2) / 2 + e) := fun y hy => mul_le_mul_of_nonneg_left hy K0
  refine H.cell h₀ h₁ h₂ h₃ hA hB AB lr₀ lr₂ μ0 (Or.inl rfl) W₀ W₂ ne (fun s₀ i₀ s₂ i₂ _ _ => ?_) fun s₀ i₀ s₂ i₂ _ _ => ?_
  · rw [one_mul]
    refine H.dn' h₃ z.le ?_ ?_
    · show s₀ + s₂ - A.2 < (l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2; linarith [i₀.2, i₂.2]
    · show K * ((l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2 - (s₀ + s₂ - A.2)) < (A.1 + B.1) / 2 + (l₀ + r₀) / 2 - (l₂ + r₂) / 2 - (A.1 - s₂ + s₀)
      have := hK _ (show (l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2 - (s₀ + s₂ - A.2) ≤ (A.2 - B.2) / 2 + e by linarith [i₀.1, i₂.1])
      linarith [i₀.1, i₀.2, i₂.1, i₂.2]
  · rw [one_mul]
    refine H.up' h₃ z.ge ?_ ?_
    · show (l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2 < s₀ + s₂ - B.2; linarith [i₀.1, i₂.1]
    · show K * (s₀ + s₂ - B.2 - ((l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2)) < B.1 - s₂ + s₀ - ((A.1 + B.1) / 2 + (l₀ + r₀) / 2 - (l₂ + r₂) / 2)
      have := hK _ (show s₀ + s₂ - B.2 - ((l₀ + r₀) / 2 + (l₂ + r₂) / 2 - (A.2 + B.2) / 2) ≤ (A.2 - B.2) / 2 + e by linarith [i₀.2, i₂.2])
      linarith [i₀.1, i₀.2, i₂.1, i₂.2]

#print axioms Sys.cell
#print axioms Sys.mirror
end Gap.ParW562
