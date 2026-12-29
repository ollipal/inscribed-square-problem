import Mathlib
import Gap.ParW567


/-!
# ParW568: the equation of slopes at the corners of every square

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Compare Lemma 4.2.

**`eq_all`**: `z₀ … z₃` a square in a disc where all members are graphs with small slopes, all slopes over lengths `≤ w` in `[m, m + ω]`. For slopes `a_k` over one length `ρ ≤ w / 4` of ANY members through `z_k`: `|a₀ - a₁ + a₂ - a₃| ≤ 96 ω²`. The size of the square does not enter.
**`eq_two`**: if moreover the slopes near each point vary by at most `η³`, then `|a₀ - a₁ + a₂ - a₃ + (a₀ - a₂)(a₁ - a₃)| ≤ 102 η³`.
`eq_one` gives the equation for one member through the fourth corner; two members there would, by going round the square, give slopes at corner 0 that differ by more than `ω`.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW561 Gap.ParW562 Gap.ParW563 Gap.ParW566 Gap.ParW567 Gap.ParW560
namespace Gap.ParW568

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ₀ σ₁ σ₂ : ℝ × ℝ → ℝ} {c z z₀ z₁ z₂ z₃ : ℝ × ℝ} {η R w m ω ρ : ℝ} {f : ℝ → ℝ}

/-- The four corners of a square, counterclockwise, larger than `w`. -/
def Squ (w : ℝ) (z₀ z₁ z₂ z₃ : ℝ × ℝ) : Prop := Cor z₀ z₁ z₂ ∧ z₃.1 = z₁.1 - z₂.2 + z₀.2 ∧ z₃.2 = z₀.2 + z₂.2 - z₁.2 ∧ (w < |z₁.2 - z₀.2| ∨ w < |z₁.2 - z₂.2|)

lemma Squ.cyc (h : Squ w z₀ z₁ z₂ z₃) : Squ w z₁ z₂ z₃ z₀ := by
  obtain ⟨⟨a, b⟩, c, d, e⟩ := h
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, ?_⟩
  rcases e with e | e
  · right; rwa [show z₂.2 - z₃.2 = z₁.2 - z₀.2 by linarith]
  · left; rwa [abs_sub_comm]

lemma _root_.Gap.ParW566.Gr.mono {w' : ℝ} (g : Gr σ z f η w) (h : w' ≤ w) : Gr σ z f η w' := ⟨g.lip, g.val, fun t a => g.zero t (a.trans h), fun t s a b => g.pos t s (a.trans h) (b.trans h), fun t s a b => g.neg t s (a.trans h) (b.trans h)⟩

/-- The data of one step, all four corners on graphs. -/
theorem step (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (sq : Squ w z₀ z₁ z₂ z₃)
    (d₀ : InD c R z₀) (d₁ : InD c R z₁) (d₂ : InD c R z₂) (d₃ : InD c R z₃) (e₀ : σ₀ z₀ = 0) (e₁ : σ₁ z₁ = 0) (e₂ : σ₂ z₂ = 0) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4) :
    ∃ f₀ f₁ f₂ f₃ : ℝ → ℝ, ∃ σ₃ ∈ 𝒮, ∃ y₀ y₁ y₂ : ℝ, Gr σ₀ z₀ f₀ η w ∧ Gr σ₁ z₁ f₁ η w ∧ Gr σ₂ z₂ f₂ η w ∧ Gr σ₃ z₃ f₃ η w ∧
      f₀ (z₀.1 + (ρ + y₁ - y₂)) = z₀.2 + y₀ ∧ f₁ (z₁.1 + ρ) = z₁.2 + y₁ ∧ f₂ (z₂.1 + (ρ - y₁ + y₀)) = z₂.2 + y₂ ∧ f₃ (z₃.1 + (ρ - y₂ + y₀)) = z₃.2 + (y₀ + y₂ - y₁) ∧
      |y₀| ≤ 2 * (η * ρ) ∧ |y₁| ≤ 2 * (η * ρ) ∧ |y₂| ≤ 2 * (η * ρ) := by
  have K0 := H.K0
  have η2 : η ≤ 1 / 16 := by nlinarith
  obtain ⟨f₀, g₀⟩ := G z₀ d₀ σ₀ h₀ e₀
  obtain ⟨f₁, g₁⟩ := G z₁ d₁ σ₁ h₁ e₁
  obtain ⟨f₂, g₂⟩ := G z₂ d₂ σ₂ h₂ e₂
  obtain ⟨co, c1, c2, big⟩ := sq
  obtain ⟨y₀, y₁, y₂, a0, a1, a2, σ₃, h₃, k1, k2⟩ := path H h₀ h₁ h₂ g₀ g₁ g₂ η0 η1 w0 co big ρ0 ρ1
  rw [← c1, ← c2] at k1 k2
  obtain ⟨f₃, g₃⟩ := G z₃ d₃ σ₃ h₃ k1
  have n0 := abs_nonneg y₀
  have n1 := abs_nonneg y₁
  have n2 := abs_nonneg y₂
  have ηρ : 0 < η * ρ := by positivity
  have B1 : |y₁| ≤ η * ρ := by
    have := g₁.lip (z₁.1 + ρ) z₁.1; rwa [a1, g₁.val, add_sub_cancel_left, add_sub_cancel_left, abs_of_pos ρ0] at this
  have B0 : |y₀| ≤ η * (ρ + |y₁| + |y₂|) := by
    have := g₀.lip (z₀.1 + (ρ + y₁ - y₂)) z₀.1
    rw [g₀.val, a0, add_sub_cancel_left, add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)) η0.le)
    rw [abs_of_pos ρ0]
  have B2 : |y₂| ≤ η * (ρ + |y₁| + |y₀|) := by
    have := g₂.lip (z₂.1 + (ρ - y₁ + y₀)) z₂.1
    rw [g₂.val, a2, add_sub_cancel_left, add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)) η0.le)
    rw [abs_of_pos ρ0]
  have x1 : η * |y₁| ≤ 1 / 16 * |y₁| := mul_le_mul_of_nonneg_right η2 n1
  have x2 : η * |y₂| ≤ 1 / 16 * |y₂| := mul_le_mul_of_nonneg_right η2 n2
  have x0 : η * |y₀| ≤ 1 / 16 * |y₀| := mul_le_mul_of_nonneg_right η2 n0
  have S0 : |y₀| ≤ 2 * (η * ρ) := by linarith
  have S2 : |y₂| ≤ 2 * (η * ρ) := by linarith
  refine ⟨f₀, f₁, f₂, f₃, σ₃, h₃, y₀, y₁, y₂, g₀, g₁, g₂, g₃, a0, a1, a2, ?_, S0, by linarith, S2⟩
  -- the graph at corner 3
  have ηρ' : η * ρ ≤ ρ / 16 := by nlinarith
  have S1 : |y₁| ≤ 2 * (η * ρ) := by linarith
  rw [abs_le] at S0 S1 S2
  have i1 : |z₃.1 + (ρ - y₂ + y₀) - z₃.1| ≤ w := by rw [add_sub_cancel_left, abs_le]; constructor <;> linarith
  have i2 : |z₃.2 + (y₀ + y₂ - y₁) - z₃.2| ≤ w := by rw [add_sub_cancel_left, abs_le]; constructor <;> linarith
  rcases lt_trichotomy (f₃ (z₃.1 + (ρ - y₂ + y₀))) (z₃.2 + (y₀ + y₂ - y₁)) with j | j | j
  · linarith [g₃.pos _ _ i1 i2 j]
  · exact j
  · linarith [g₃.neg _ _ i1 i2 j]

/-- **First order equation**, with some member at corner 3. -/
theorem eq_one (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (O : Osc 𝒮 c R w m ω) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (m0 : -(1 / 16) ≤ m) (m1 : m ≤ 0) (ω0 : 0 ≤ ω) (sq : Squ w z₀ z₁ z₂ z₃) {R' : ℝ} (R0 : 0 ≤ R') (hR : R' + w ≤ R)
    (d₀ : InD c R' z₀) (d₁ : InD c R' z₁) (d₂ : InD c R' z₂) (d₃ : InD c R' z₃) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4) {a₀ a₁ a₂ : ℝ}
    (v₀ : ∃ σ ∈ 𝒮, Val σ z₀ ρ a₀) (v₁ : ∃ σ ∈ 𝒮, Val σ z₁ ρ a₁) (v₂ : ∃ σ ∈ 𝒮, Val σ z₂ ρ a₂) : ∃ a₃, (∃ σ ∈ 𝒮, Val σ z₃ ρ a₃) ∧ |a₀ - a₁ + a₂ - a₃| ≤ 32 * ω ^ 2 := by
  have K0 := H.K0
  have η2 : η ≤ 1 / 16 := by nlinarith
  obtain ⟨σ₀, h₀, v₀⟩ := v₀
  obtain ⟨σ₁, h₁, v₁⟩ := v₁
  obtain ⟨σ₂, h₂, v₂⟩ := v₂
  have up : ∀ {p}, InD c R' p → InD c R p := fun h => h.near R0 (u := 0) (by simp) (by simp) (by linarith)
  obtain ⟨f₀, f₁, f₂, f₃, σ₃, h₃, y₀, y₁, y₂, g₀, g₁, g₂, g₃, a0, a1, a2, a3, S0, S1, S2⟩ := step H G η0 η1 w0 h₀ h₁ h₂ sq (up d₀) (up d₁) (up d₂) (up d₃) v₀.1 v₁.1 v₂.1 ρ0 ρ1
  have v₃ := Gr.ex g₃ (by linarith) ρ0 (by linarith)
  have ηρ' : η * ρ ≤ ρ / 16 := by nlinarith
  have T0 := abs_le.1 S0
  have T1 := abs_le.1 S1
  have T2 := abs_le.1 S2
  refine ⟨_, ⟨σ₃, h₃, v₃⟩, ?_⟩
  have s0 := Gr.step g₀ h₀ O d₀ R0 η0.le (by linarith) ω0 (by linarith) (by linarith) ρ0 (by linarith) (by linarith) a0 v₀
  have s2 := Gr.step g₂ h₂ O d₂ R0 η0.le (by linarith) ω0 (by linarith) (by linarith) ρ0 (by linarith) (by linarith) a2 v₂
  have s3 := Gr.step g₃ h₃ O d₃ R0 η0.le (by linarith) ω0 (by linarith) (by linarith) ρ0 (by linarith) (by linarith) a3 v₃
  have s1 := Gr.step g₁ h₁ O d₁ R0 η0.le (by linarith) ω0 (by linarith) (by linarith) ρ0 ρ0 (by linarith) a1 v₁
  have e1 := Gr.eq g₁ ρ0 (by linarith) v₁
  rw [show ρ - (ρ + y₁ - y₂) = y₂ - y₁ by ring] at s0
  rw [show ρ - (ρ - y₁ + y₀) = y₁ - y₀ by ring] at s2
  rw [show ρ - (ρ - y₂ + y₀) = y₂ - y₀ by ring] at s3
  exact first ρ0 m0 m1 ω0 (S0.trans (by linarith)) (S1.trans (by linarith)) (S2.trans (by linarith)) s0.1 s1.1 s2.1 s0.2 (by linarith) s2.2 s3.2

/-- **First order equation for all choices of members.** -/
theorem eq_all (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (O : Osc 𝒮 c R w m ω) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (m0 : -(1 / 16) ≤ m) (m1 : m ≤ 0) (ω0 : 0 ≤ ω) (sq : Squ w z₀ z₁ z₂ z₃) {R' : ℝ} (R0 : 0 ≤ R') (hR : R' + w ≤ R)
    (d₀ : InD c R' z₀) (d₁ : InD c R' z₁) (d₂ : InD c R' z₂) (d₃ : InD c R' z₃) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4) {a₀ a₁ a₂ a₃ : ℝ}
    (v₀ : ∃ σ ∈ 𝒮, Val σ z₀ ρ a₀) (v₁ : ∃ σ ∈ 𝒮, Val σ z₁ ρ a₁) (v₂ : ∃ σ ∈ 𝒮, Val σ z₂ ρ a₂) (v₃ : ∃ σ ∈ 𝒮, Val σ z₃ ρ a₃) : |a₀ - a₁ + a₂ - a₃| ≤ 96 * ω ^ 2 := by
  have up : ∀ {p}, InD c R' p → InD c R p := fun h => h.near R0 (u := 0) (by simp) (by simp) (by linarith)
  set e := 32 * ω ^ 2 with he
  -- two members through corner 3
  have wid : ∀ a a', (∃ σ ∈ 𝒮, Val σ z₃ ρ a) → (∃ σ ∈ 𝒮, Val σ z₃ ρ a') → a - a' ≤ 2 * e := fun a a' va va' => by
    by_contra k; push Not at k
    have it : ∀ n : ℕ, ∃ b b', (∃ σ ∈ 𝒮, Val σ z₀ ρ b) ∧ (∃ σ ∈ 𝒮, Val σ z₀ ρ b') ∧ n * (2 * (a - a' - 2 * e)) ≤ b - b' := fun n => by
      induction n with
      | zero => exact ⟨a₀, a₀, v₀, v₀, by simp⟩
      | succ n ih =>
        obtain ⟨b, b', vb, vb', ib⟩ := ih
        obtain ⟨x, vx, hx⟩ := eq_one H G O η0 η1 w0 m0 m1 ω0 sq.cyc.cyc R0 hR d₂ d₃ d₀ d₁ ρ0 ρ1 v₂ va' vb
        obtain ⟨x', vx', hx'⟩ := eq_one H G O η0 η1 w0 m0 m1 ω0 sq.cyc.cyc R0 hR d₂ d₃ d₀ d₁ ρ0 ρ1 v₂ va vb'
        obtain ⟨y, vy, hy⟩ := eq_one H G O η0 η1 w0 m0 m1 ω0 sq.cyc R0 hR d₁ d₂ d₃ d₀ ρ0 ρ1 vx v₂ va
        obtain ⟨y', vy', hy'⟩ := eq_one H G O η0 η1 w0 m0 m1 ω0 sq.cyc R0 hR d₁ d₂ d₃ d₀ ρ0 ρ1 vx' v₂ va'
        rw [abs_le] at hx hx' hy hy'
        refine ⟨y, y', vy, vy', ?_⟩
        push_cast; linarith [hx.1, hx.2, hx'.1, hx'.2, hy.1, hy.2, hy'.1, hy'.2]
    obtain ⟨n, hn⟩ := exists_nat_gt (ω / (2 * (a - a' - 2 * e)))
    rw [div_lt_iff₀ (by linarith)] at hn
    obtain ⟨b, b', ⟨τ, hτ, vb⟩, ⟨τ', hτ', vb'⟩, ib⟩ := it n
    have o := O z₀ (up d₀) τ hτ ρ b ρ0 (by linarith) vb
    have o' := O z₀ (up d₀) τ' hτ' ρ b' ρ0 (by linarith) vb'
    linarith [o.2, o'.1]
  obtain ⟨x, vx, hx⟩ := eq_one H G O η0 η1 w0 m0 m1 ω0 sq R0 hR d₀ d₁ d₂ d₃ ρ0 ρ1 v₀ v₁ v₂
  have w1 := wid _ _ vx v₃
  have w2 := wid _ _ v₃ vx
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

/-- Slopes of a graph are bounded by its Lipschitz constant. -/
lemma _root_.Gap.ParW566.Gr.sl (g : Gr σ z f η w) {a : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w) (h : Val σ z ρ a) : |a| ≤ η := by
  have e := g.eq ρ0 ρ1 h
  have := g.lip (z.1 + ρ) z.1
  rw [e, g.val, add_sub_cancel_left, add_sub_cancel_left, abs_mul] at this
  exact le_of_mul_le_mul_right this (abs_pos.2 ρ0.ne')

/-- **Second order equation**: if the slopes near each corner vary by at most `η³`. -/
theorem eq_two (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (sq : Squ w z₀ z₁ z₂ z₃)
    (d₀ : InD c R z₀) (d₁ : InD c R z₁) (d₂ : InD c R z₂) (d₃ : InD c R z₃) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4)
    (O : ∀ z, InD c R z → ∃ m, Osc 𝒮 z (4 * ρ) (4 * ρ) m (η ^ 3)) {a₀ a₁ a₂ a₃ : ℝ}
    (v₀ : ∃ σ ∈ 𝒮, Val σ z₀ ρ a₀) (v₁ : ∃ σ ∈ 𝒮, Val σ z₁ ρ a₁) (v₂ : ∃ σ ∈ 𝒮, Val σ z₂ ρ a₂) (v₃ : ∃ σ ∈ 𝒮, Val σ z₃ ρ a₃) : |a₀ - a₁ + a₂ - a₃ + (a₀ - a₂) * (a₁ - a₃)| ≤ 102 * η ^ 3 := by
  have K0 := H.K0
  have η2 : η ≤ 1 / 16 := by nlinarith
  obtain ⟨σ₀, h₀, v₀⟩ := v₀
  obtain ⟨σ₁, h₁, v₁⟩ := v₁
  obtain ⟨σ₂, h₂, v₂⟩ := v₂
  obtain ⟨σ₄, h₄, v₄⟩ := v₃
  obtain ⟨m₀, O₀⟩ := O z₀ d₀
  obtain ⟨m₂, O₂⟩ := O z₂ d₂
  obtain ⟨m₃, O₃⟩ := O z₃ d₃
  obtain ⟨f₀, f₁, f₂, f₃, σ₃, h₃, y₀, y₁, y₂, g₀, g₁, g₂, g₃, a0, a1, a2, a3, S0, S1, S2⟩ := step H G η0 η1 w0 h₀ h₁ h₂ sq d₀ d₁ d₂ d₃ v₀.1 v₁.1 v₂.1 ρ0 ρ1
  have v₃ := Gr.ex g₃ (by linarith) ρ0 (by linarith)
  set b := (f₃ (z₃.1 + ρ) - z₃.2) / ρ
  have ηρ' : η * ρ ≤ ρ / 16 := by nlinarith
  have T0 := abs_le.1 S0
  have T1 := abs_le.1 S1
  have T2 := abs_le.1 S2
  have η3 : 0 ≤ η ^ 3 := by positivity
  have η4 : 2 * η ^ 3 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
  have self : ∀ p : ℝ × ℝ, InD p 0 p := fun p => by simp [InD]
  have B : ∀ {σ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {f : ℝ → ℝ} {m a x y : ℝ}, σ ∈ 𝒮 → Gr σ z f η w → Osc 𝒮 z (4 * ρ) (4 * ρ) m (η ^ 3) → Val σ z ρ a → 0 < x → x ≤ 2 * ρ → f (z.1 + x) = z.2 + y → |y - a * x| ≤ η ^ 2 * |ρ - x| := fun {σ z f m a x y} hσ g O v x0 x1 hy => by
    have s := (Gr.step (g.mono (show 4 * ρ ≤ w by linarith)) hσ O (self z) le_rfl η0.le (by linarith) η3 le_rfl (by linarith) ρ0 x0 x1 hy v).2
    have o := O z ((self z).near le_rfl (u := 0) (by simp) (by simp) (by linarith)) σ hσ ρ a ρ0 (by linarith) v
    have t : |(a - m) * (ρ - x)| ≤ η ^ 3 * |ρ - x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith [o.1, o.2]) (abs_nonneg _)
    have e : y - a * x = -(a * ρ - y - m * (ρ - x)) + (a - m) * (ρ - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have := mul_le_mul_of_nonneg_right η4 (abs_nonneg (ρ - x))
    linarith
  have b0 := B h₀ g₀ O₀ v₀ (by linarith) (by linarith) a0
  have b2 := B h₂ g₂ O₂ v₂ (by linarith) (by linarith) a2
  have b3 := B h₃ g₃ O₃ v₃ (by linarith) (by linarith) a3
  rw [show ρ - (ρ + y₁ - y₂) = y₂ - y₁ by ring] at b0
  rw [show ρ - (ρ - y₁ + y₀) = y₁ - y₀ by ring] at b2
  rw [show ρ - (ρ - y₂ + y₀) = y₂ - y₀ by ring] at b3
  have A0 := Gr.sl g₀ ρ0 (by linarith) v₀
  have A1 := Gr.sl g₁ ρ0 (by linarith) v₁
  have A2 := Gr.sl g₂ ρ0 (by linarith) v₂
  have A3 := Gr.sl g₃ ρ0 (by linarith) v₃
  have M := second ρ0 η0.le η2 A0 A1 A2 A3 S0 S1 S2 b0 (by linarith [Gr.eq g₁ ρ0 (by linarith) v₁]) b2 b3
  have o3 := O₃ z₃ ((self z₃).near le_rfl (u := 0) (by simp) (by simp) (by linarith)) σ₃ h₃ ρ b ρ0 (by linarith) v₃
  have o4 := O₃ z₃ ((self z₃).near le_rfl (u := 0) (by simp) (by simp) (by linarith)) σ₄ h₄ ρ a₃ ρ0 (by linarith) v₄
  have k : |(b - a₃) * (1 + (a₀ - a₂))| ≤ η ^ 3 * 2 := by
    rw [abs_mul]
    rw [abs_le] at A0 A2
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith [o3.1, o3.2, o4.1, o4.2]) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) η3
  have e : a₀ - a₁ + a₂ - a₃ + (a₀ - a₂) * (a₁ - a₃) = (a₀ - a₁ + a₂ - b + (a₀ - a₂) * (a₁ - b)) + (b - a₃) * (1 + (a₀ - a₂)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

#print axioms eq_all
#print axioms eq_two
end Gap.ParW568
