import Mathlib
import Gap.ParW560
import Gap.ParW566


/-!
# ParW567: slopes of members and the algebra of one step

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

**`Gra 𝒮 c R η w`**: every member through a point of the disc `(c, R)` is an `η`-Lipschitz graph in the box of radius `w` about it. **`Val σ p ρ a`**: `a` is the slope of `σ` from `p` over the length `ρ`. **`Osc 𝒮 c R w m ω`**: all slopes over lengths `≤ w` from points of the disc lie in `[m, m + ω]`.
**`first`**, **`second`**: four corners move along members, corner 1 by `ρ`; the alternating sum of the slopes over the length `ρ` is `≤ 32 ω²`, and with the product term `(a₀ - a₂)(a₁ - a₃)` it is `≤ 100 η³`.
**`Gr.quot`**, **`Gr.step`**: the hypotheses of `first`, `second` from `Osc`.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW561 Gap.ParW562 Gap.ParW563 Gap.ParW566
namespace Gap.ParW567

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ₀ σ₁ σ₂ : ℝ × ℝ → ℝ} {c z z₀ z₁ z₂ z₃ : ℝ × ℝ} {η R w m ω ρ : ℝ} {f : ℝ → ℝ}

/-! ## Algebra of one step -/

/-- First order. `x_j`, `y_j`: steps of the four corners; `a_j`: slopes over the length `ρ`. -/
lemma first {ρ m ω y₀ y₁ y₂ a₀ a₁ a₂ a₃ : ℝ} (ρ0 : 0 < ρ) (m0 : -(1 / 16) ≤ m) (m1 : m ≤ 0) (ω0 : 0 ≤ ω)
    (h0 : |y₀| ≤ ρ / 8) (h1 : |y₁| ≤ ρ / 8) (h2 : |y₂| ≤ ρ / 8)
    (q0 : m * (ρ + y₁ - y₂) ≤ y₀ ∧ y₀ ≤ (m + ω) * (ρ + y₁ - y₂)) (q1 : m * ρ ≤ y₁ ∧ y₁ ≤ (m + ω) * ρ) (q2 : m * (ρ - y₁ + y₀) ≤ y₂ ∧ y₂ ≤ (m + ω) * (ρ - y₁ + y₀))
    (b0 : |a₀ * ρ - y₀ - m * (y₂ - y₁)| ≤ ω * |y₂ - y₁|) (b1 : a₁ * ρ = y₁) (b2 : |a₂ * ρ - y₂ - m * (y₁ - y₀)| ≤ ω * |y₁ - y₀|) (b3 : |a₃ * ρ - (y₀ + y₂ - y₁) - m * (y₂ - y₀)| ≤ ω * |y₂ - y₀|) :
    |a₀ - a₁ + a₂ - a₃| ≤ 32 * ω ^ 2 := by
  rw [abs_le] at h0 h1 h2
  have ωρ : 0 ≤ ω * ρ := by positivity
  have p1 : |y₀ - y₁| ≤ 1 / 16 * |y₂ - y₁| + 5 / 4 * (ω * ρ) := by
    have e : |m * (y₁ - y₂)| ≤ 1 / 16 * |y₂ - y₁| := by rw [abs_mul, abs_sub_comm y₁]; exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    rw [abs_le] at e
    rw [abs_le]; constructor <;> nlinarith [q0.1, q0.2, q1.1, q1.2]
  have p2 : |y₂ - y₁| ≤ 1 / 16 * |y₀ - y₁| + 5 / 4 * (ω * ρ) := by
    have e : |m * (y₀ - y₁)| ≤ 1 / 16 * |y₀ - y₁| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    rw [abs_le] at e
    rw [abs_le]; constructor <;> nlinarith [q2.1, q2.2, q1.1, q1.2]
  have r1 : |y₁ - y₀| ≤ 2 * (ω * ρ) := by rw [abs_sub_comm]; linarith
  have r2 : |y₂ - y₁| ≤ 2 * (ω * ρ) := by rw [abs_sub_comm y₁] at r1; linarith
  have r3 : |y₂ - y₀| ≤ 4 * (ω * ρ) := by
    have := abs_add_le (y₂ - y₁) (y₁ - y₀); rw [sub_add_sub_cancel] at this; linarith
  have b0 := abs_le.1 (b0.trans (mul_le_mul_of_nonneg_left r2 ω0))
  have b2 := abs_le.1 (b2.trans (mul_le_mul_of_nonneg_left r1 ω0))
  have b3 := abs_le.1 (b3.trans (mul_le_mul_of_nonneg_left r3 ω0))
  have key : |(a₀ - a₁ + a₂ - a₃) * ρ| ≤ 32 * ω ^ 2 * ρ := by
    have : 0 ≤ ω * (ω * ρ) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos ρ0] at key
  exact le_of_mul_le_mul_right key ρ0

/-- Second order. -/
lemma second {ρ η y₀ y₁ y₂ a₀ a₁ a₂ a₃ : ℝ} (ρ0 : 0 < ρ) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 16) (A0 : |a₀| ≤ η) (A1 : |a₁| ≤ η) (A2 : |a₂| ≤ η) (A3 : |a₃| ≤ η)
    (h0 : |y₀| ≤ 2 * (η * ρ)) (h1 : |y₁| ≤ 2 * (η * ρ)) (h2 : |y₂| ≤ 2 * (η * ρ))
    (b0 : |y₀ - a₀ * (ρ + y₁ - y₂)| ≤ η ^ 2 * |y₂ - y₁|) (b1 : a₁ * ρ = y₁) (b2 : |y₂ - a₂ * (ρ - y₁ + y₀)| ≤ η ^ 2 * |y₁ - y₀|) (b3 : |y₀ + y₂ - y₁ - a₃ * (ρ - y₂ + y₀)| ≤ η ^ 2 * |y₂ - y₀|) :
    |a₀ - a₁ + a₂ - a₃ + (a₀ - a₂) * (a₁ - a₃)| ≤ 100 * η ^ 3 := by
  have dif : ∀ {x y : ℝ}, |x| ≤ 2 * (η * ρ) → |y| ≤ 2 * (η * ρ) → |x - y| ≤ 4 * (η * ρ) := fun {x y} hx hy => (abs_sub _ _).trans (by linarith)
  have sq0 : 0 ≤ η ^ 2 := by positivity
  have T : 0 ≤ η ^ 3 * ρ := by positivity
  have T2 : 0 ≤ η ^ 2 * ρ := by positivity
  have T3 : η ^ 3 * ρ ≤ 1 / 16 * (η ^ 2 * ρ) := by nlinarith
  -- `y_j = a_j ρ + g_j`
  have b0' := b0.trans (mul_le_mul_of_nonneg_left (dif h2 h1) sq0)
  have b2' := b2.trans (mul_le_mul_of_nonneg_left (dif h1 h0) sq0)
  have b3' := b3.trans (mul_le_mul_of_nonneg_left (dif h2 h0) sq0)
  have mu : ∀ {a x C : ℝ}, |a| ≤ η → |x| ≤ C → |a * x| ≤ η * C := fun {a x C} ha hx => by rw [abs_mul]; exact mul_le_mul ha hx (abs_nonneg _) η0
  have g0 : |y₀ - a₀ * ρ| ≤ 5 * (η ^ 2 * ρ) := by
    have u := abs_le.1 (mu A0 (dif h1 h2)); have v := abs_le.1 b0'
    rw [abs_le]; constructor <;> nlinarith
  have g2 : |y₂ - a₂ * ρ| ≤ 5 * (η ^ 2 * ρ) := by
    have u := abs_le.1 (mu A2 (dif h0 h1)); have v := abs_le.1 b2'
    rw [abs_le]; constructor <;> nlinarith
  have k0 : |a₀ * (y₂ - a₂ * ρ)| ≤ η * (5 * (η ^ 2 * ρ)) := mu A0 g2
  have k2 : |a₂ * (y₀ - a₀ * ρ)| ≤ η * (5 * (η ^ 2 * ρ)) := mu A2 g0
  have k3 : |a₃ * (y₀ - a₀ * ρ)| ≤ η * (5 * (η ^ 2 * ρ)) := mu A3 g0
  have k4 : |a₃ * (y₂ - a₂ * ρ)| ≤ η * (5 * (η ^ 2 * ρ)) := mu A3 g2
  have key : |(a₀ - a₁ + a₂ - a₃ + (a₀ - a₂) * (a₁ - a₃)) * ρ| ≤ 100 * η ^ 3 * ρ := by
    have e : (a₀ - a₁ + a₂ - a₃ + (a₀ - a₂) * (a₁ - a₃)) * ρ = -(y₀ - a₀ * (ρ + y₁ - y₂)) - (y₂ - a₂ * (ρ - y₁ + y₀)) + (y₀ + y₂ - y₁ - a₃ * (ρ - y₂ + y₀)) + a₀ * (y₂ - a₂ * ρ) - a₂ * (y₀ - a₀ * ρ) + a₃ * (y₀ - a₀ * ρ) - a₃ * (y₂ - a₂ * ρ) := by
      rw [← b1]; ring
    rw [e]
    rw [abs_le] at b0' b2' b3' k0 k2 k3 k4 ⊢
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos ρ0] at key
  exact le_of_mul_le_mul_right key ρ0

/-! ## Slopes of members in a disc -/

/-- `p` lies in the disc with centre `c` and radius `R`. -/
def InD (c : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) : Prop := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2

lemma InD.near {p q : ℝ × ℝ} {R' u : ℝ} (h : InD c R' p) (R0 : 0 ≤ R') (h1 : |q.1 - p.1| ≤ u) (h2 : |q.2 - p.2| ≤ u) (hR : R' + 2 * u ≤ R) : InD c R q := by
  have u0 : 0 ≤ u := (abs_nonneg _).trans h1
  unfold InD at *
  have a1 : |p.1 - c.1| ≤ R' := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.2 - c.2)]) R0
  have a2 : |p.2 - c.2| ≤ R' := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 - c.1)]) R0
  have b1 : (p.1 - c.1) * (q.1 - p.1) ≤ R' * u := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul a1 h1 (abs_nonneg _) R0)
  have b2 : (p.2 - c.2) * (q.2 - p.2) ≤ R' * u := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul a2 h2 (abs_nonneg _) R0)
  have c1 : (q.1 - p.1) ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  have c2 : (q.2 - p.2) ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
  have : (R' + 2 * u) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hR 2
  nlinarith

/-- Every member through a point of the disc is a graph in the box of radius `w` about the point. -/
def Gra (𝒮 : Set (ℝ × ℝ → ℝ)) (c : ℝ × ℝ) (R η w : ℝ) : Prop := ∀ p, InD c R p → ∀ σ ∈ 𝒮, σ p = 0 → ∃ f, Gr σ p f η w

/-- `a` is the slope of `σ` from `p` over the length `ρ`. -/
def Val (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (ρ a : ℝ) : Prop := σ p = 0 ∧ |a| ≤ 1 ∧ σ (p.1 + ρ, p.2 + a * ρ) = 0

/-- All slopes over lengths `≤ w` from points of the disc lie in `[m, m + ω]`. -/
def Osc (𝒮 : Set (ℝ × ℝ → ℝ)) (c : ℝ × ℝ) (R w m ω : ℝ) : Prop := ∀ p, InD c R p → ∀ σ ∈ 𝒮, ∀ ρ a, 0 < ρ → ρ ≤ w → Val σ p ρ a → m ≤ a ∧ a ≤ m + ω

lemma _root_.Gap.ParW566.Gr.on (g : Gr σ z f η w) (w0 : 0 ≤ w) : σ z = 0 := by have := g.zero z.1 (by simp [w0]); rwa [g.val] at this

/-- A graph has a slope over every small length. -/
lemma _root_.Gap.ParW566.Gr.ex (g : Gr σ z f η w) (η1 : η ≤ 1) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w) : Val σ z ρ ((f (z.1 + ρ) - z.2) / ρ) := by
  refine ⟨g.on (by linarith), ?_, ?_⟩
  · have := g.lip (z.1 + ρ) z.1
    rw [g.val, add_sub_cancel_left] at this
    rw [abs_div, div_le_one (abs_pos.2 ρ0.ne')]
    exact this.trans (mul_le_of_le_one_left (abs_nonneg _) η1)
  · rw [div_mul_cancel₀ _ ρ0.ne', add_sub_cancel]
    exact g.zero _ (by rwa [add_sub_cancel_left, abs_of_pos ρ0])

/-- The slope is read off the graph. -/
lemma _root_.Gap.ParW566.Gr.eq (g : Gr σ z f η w) {a : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w) (h : Val σ z ρ a) : f (z.1 + ρ) = z.2 + a * ρ := by
  have h1 : |z.1 + ρ - z.1| ≤ w := by rwa [add_sub_cancel_left, abs_of_pos ρ0]
  have h2 : |z.2 + a * ρ - z.2| ≤ w := by rw [add_sub_cancel_left, abs_mul, abs_of_pos ρ0]; nlinarith [h.2.1]
  rcases lt_trichotomy (f (z.1 + ρ)) (z.2 + a * ρ) with j | j | j
  · linarith [g.pos _ _ h1 h2 j, h.2.2]
  · exact j
  · linarith [g.neg _ _ h1 h2 j, h.2.2]

/-- Difference quotients of the graph near `z` lie in `[m, m + ω]`. -/
lemma _root_.Gap.ParW566.Gr.quot (g : Gr σ z f η w) (hσ : σ ∈ 𝒮) (O : Osc 𝒮 c R w m ω) {R' u : ℝ} (hz : InD c R' z) (R0 : 0 ≤ R') (η0 : 0 ≤ η) (η1 : η ≤ 1) (u1 : 2 * u ≤ w) (hR : R' + 2 * u ≤ R) {t t' : ℝ} (ht : |t - z.1| ≤ u) (ht' : |t' - z.1| ≤ u) (tt : t ≤ t') :
    m * (t' - t) ≤ f t' - f t ∧ f t' - f t ≤ (m + ω) * (t' - t) := by
  rcases tt.eq_or_lt with e | lt
  · rw [e]; simp
  have u0 := (abs_nonneg _).trans ht
  have l := g.lip t z.1
  rw [g.val] at l
  have l' : |f t - z.2| ≤ u := l.trans ((mul_le_of_le_one_left (abs_nonneg _) η1).trans ht)
  have d0 : 0 < t' - t := by linarith
  have a1 := abs_le.1 ht
  have a2 := abs_le.1 ht'
  have v : Val σ (t, f t) (t' - t) ((f t' - f t) / (t' - t)) := by
    refine ⟨g.zero t (by linarith), ?_, ?_⟩
    · rw [abs_div, div_le_one (abs_pos.2 d0.ne')]
      exact (g.lip _ _).trans (mul_le_of_le_one_left (abs_nonneg _) η1)
    · simp only []
      rw [div_mul_cancel₀ _ d0.ne', add_sub_cancel, add_sub_cancel]
      exact g.zero t' (by linarith)
  have := O _ (hz.near R0 (q := (t, f t)) ht l' hR) σ hσ _ _ d0 (by linarith) v
  rw [le_div_iff₀ d0, div_le_iff₀ d0] at this
  exact this

/-- The same, written for the steps `x`, `ρ` of one corner. -/
lemma _root_.Gap.ParW566.Gr.step (g : Gr σ z f η w) (hσ : σ ∈ 𝒮) (O : Osc 𝒮 c R w m ω) {R' x y a : ℝ} (hz : InD c R' z) (R0 : 0 ≤ R') (η0 : 0 ≤ η) (η1 : η ≤ 1) (ω0 : 0 ≤ ω) (u1 : 4 * ρ ≤ w) (hR : R' + 4 * ρ ≤ R) (ρ0 : 0 < ρ) (x0 : 0 < x) (x1 : x ≤ 2 * ρ)
    (hy : f (z.1 + x) = z.2 + y) (ha : Val σ z ρ a) : (m * x ≤ y ∧ y ≤ (m + ω) * x) ∧ |a * ρ - y - m * (ρ - x)| ≤ ω * |ρ - x| := by
  have e := g.eq ρ0 (by linarith) ha
  have Q := fun t t' => g.quot hσ O hz R0 η0 η1 (u := 2 * ρ) (t := t) (t' := t') (by linarith) (by linarith)
  constructor
  · have := Q z.1 (z.1 + x) (by simp [ρ0.le]) (by rwa [add_sub_cancel_left, abs_of_pos x0]) (by linarith)
    rw [hy, g.val, add_sub_cancel_left, add_sub_cancel_left] at this; exact this
  · rcases le_total x ρ with j | j
    · have := Q (z.1 + x) (z.1 + ρ) (by rwa [add_sub_cancel_left, abs_of_pos x0]) (by rw [add_sub_cancel_left, abs_of_pos ρ0]; linarith) (by linarith)
      rw [hy, e] at this
      rw [abs_of_nonneg (sub_nonneg.2 j), abs_le]
      constructor <;> nlinarith [this.1, this.2, mul_nonneg ω0 (sub_nonneg.2 j)]
    · have := Q (z.1 + ρ) (z.1 + x) (by rw [add_sub_cancel_left, abs_of_pos ρ0]; linarith) (by rwa [add_sub_cancel_left, abs_of_pos x0]) (by linarith)
      rw [hy, e] at this
      rw [abs_of_nonpos (sub_nonpos.2 j), abs_le]
      constructor <;> nlinarith [this.1, this.2, mul_nonneg ω0 (sub_nonneg.2 j)]

end Gap.ParW567
