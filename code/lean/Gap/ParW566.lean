import Mathlib
import Gap.ParW563


/-!
# ParW566: members as graphs, and the fourth corner on one member

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). The slopes are small here, so the square is unique.

**`Gr σ z f η w`**: in the box of radius `w` about `z` the member `σ` is the graph of `f`, `f` has Lipschitz constant `η` on the whole line. `graph`: this holds where all nearby points of the member are calm.
**`path`**: corners 0, 1, 2 of a square lie on three such graphs, corner 1 moves by `ρ` along its member, corners 0 and 2 follow. Then the fourth corner before and after lies on ONE member. `y₀`, `y₁`, `y₂` are the changes of height.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW561 Gap.ParW562 Gap.ParW563
namespace Gap.ParW566

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ₀ σ₁ σ₂ : ℝ × ℝ → ℝ} {z z₀ z₁ z₂ : ℝ × ℝ} {η r w : ℝ} {f f₀ f₁ f₂ : ℝ → ℝ}

/-- Above a calm point, outside the thin cone, everything is above the member. -/
lemma wedge_up (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) (h : Calm σ z η r) (η0 : 0 < η) {x y : ℝ} (xr : |x| ≤ r / 2) (yr : (K + 1) * y ≤ r / 2) (y0 : 0 < y) (xy : η * |x| ≤ y) : 0 < σ (z.1 + x, z.2 + y) := by
  have K0 := H.K0
  rcases le_or_gt y (η * r) with j | j
  · have := (h.2 (y / η) (by positivity) (by rw [div_le_iff₀ η0]; linarith) x (by rw [le_div_iff₀ η0]; linarith)).1
    rwa [mul_div_cancel₀ _ η0.ne'] at this
  · have r0 : 0 < r := by nlinarith [abs_nonneg x]
    have Ky : (K + 1) * (y - η * r) ≤ (K + 1) * y := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have Ky0 : 0 ≤ (K + 1) * (y - η * r) := mul_nonneg (by linarith) (by linarith)
    rw [abs_le] at xr
    have := (h.2 r r0 le_rfl (x - (K + 1) * (y - η * r)) (by rw [abs_le]; constructor <;> linarith)).1
    exact H.up' hσ this.le (by simp only []; linarith) (by simp only []; nlinarith)

lemma wedge_dn (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) (h : Calm σ z η r) (η0 : 0 < η) {x y : ℝ} (xr : |x| ≤ r / 2) (yr : (K + 1) * y ≤ r / 2) (y0 : 0 < y) (xy : η * |x| ≤ y) : σ (z.1 + x, z.2 - y) < 0 := by
  have := wedge_up H.rev ⟨σ, hσ, rfl⟩ h.rev η0 (x := -x) (y := y) (by rwa [abs_neg]) yr y0 (by rwa [abs_neg])
  simp only [rev] at this
  rw [show -((-z).1 + -x, (-z).2 + y) = (z.1 + x, z.2 - y) by ext <;> simp <;> ring] at this
  linarith

/-- **The normal form**: in the box of radius `w` about `z` the member `σ` is the graph of `f`, with Lipschitz constant `η`. -/
structure Gr (σ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (f : ℝ → ℝ) (η w : ℝ) : Prop where
  lip : ∀ t t', |f t - f t'| ≤ η * |t - t'|
  val : f z.1 = z.2
  zero : ∀ t, |t - z.1| ≤ w → σ (t, f t) = 0
  pos : ∀ t s, |t - z.1| ≤ w → |s - z.2| ≤ w → f t < s → 0 < σ (t, s)
  neg : ∀ t s, |t - z.1| ≤ w → |s - z.2| ≤ w → s < f t → σ (t, s) < 0

/-- Where all nearby points of a member are calm, it is a graph. -/
theorem graph (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) (hz : σ z = 0) (η0 : 0 < η) (η1 : η ≤ 1) (r0 : 0 < r) (h : ∀ q, σ q = 0 → |q.1 - z.1| ≤ r → |q.2 - z.2| ≤ r → Calm σ q η r) (hw : 4 * (K + 1) * w ≤ r) (w0 : 0 < w) :
    ∃ f, Gr σ z f η w := by
  have K0 := H.K0
  have wr : 4 * w ≤ r := by nlinarith
  have cz := h z hz (by simp [r0.le]) (by simp [r0.le])
  have ex : ∀ t, ∃ s, |t - z.1| ≤ w → |s - z.2| ≤ η * w ∧ σ (t, s) = 0 := fun t => by
    by_cases ht : |t - z.1| ≤ w
    · have a := wedge_up H hσ cz η0 (x := t - z.1) (y := η * w) (by linarith) (by nlinarith [mul_pos (show 0 < K + 1 by linarith) w0]) (by positivity) (mul_le_mul_of_nonneg_left ht η0.le)
      have b := wedge_dn H hσ cz η0 (x := t - z.1) (y := η * w) (by linarith) (by nlinarith [mul_pos (show 0 < K + 1 by linarith) w0]) (by positivity) (mul_le_mul_of_nonneg_left ht η0.le)
      rw [add_sub_cancel] at a b
      obtain ⟨s, hs, e⟩ := H.zero_vert hσ (by nlinarith [mul_pos η0 w0]) b.le a.le
      exact ⟨s, fun _ => ⟨by rw [abs_le]; constructor <;> linarith [hs.1, hs.2], e⟩⟩
    · exact ⟨0, fun j => absurd j ht⟩
  choose g hg using ex
  have ηw : η * w ≤ w := by nlinarith
  have cq : ∀ t, |t - z.1| ≤ w → Calm σ (t, g t) η r := fun t ht => h _ (hg t ht).2 (by simp only []; linarith) (by simp only []; linarith [(hg t ht).1])
  -- two zeros near `z`
  have two : ∀ q q' : ℝ × ℝ, Calm σ q η r → σ q' = 0 → |q'.1 - q.1| ≤ 2 * w → |q'.2 - q.2| ≤ 2 * w → |q'.2 - q.2| ≤ η * |q'.1 - q.1| := fun q q' cq hq' h1 h2 => by
    by_contra k; push Not at k
    have n := abs_nonneg (q'.1 - q.1)
    have ky : (K + 1) * |q'.2 - q.2| ≤ r / 2 := (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (by linarith)
    have y0 : 0 < |q'.2 - q.2| := lt_of_le_of_lt (by positivity) k
    rcases abs_cases (q'.2 - q.2) with ⟨e, -⟩ | ⟨e, -⟩
    · have := wedge_up H hσ cq η0 (x := q'.1 - q.1) (y := |q'.2 - q.2|) (by linarith) ky y0 k.le
      rw [e, add_sub_cancel, add_sub_cancel, Prod.mk.eta] at this; linarith
    · have := wedge_dn H hσ cq η0 (x := q'.1 - q.1) (y := |q'.2 - q.2|) (by linarith) ky y0 k.le
      rw [e, add_sub_cancel, show q.2 - -(q'.2 - q.2) = q'.2 by ring, Prod.mk.eta] at this; linarith
  have lip : LipschitzOnWith η.toNNReal g {t | |t - z.1| ≤ w} := LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ η0.le]
    have a := abs_le.1 (hg t ht).1
    have b := abs_le.1 (hg t' ht').1
    have c := abs_le.1 (show |t - z.1| ≤ w from ht)
    have d := abs_le.1 (show |t' - z.1| ≤ w from ht')
    exact two (t', g t') (t, g t) (cq t' ht') (hg t ht).2 (by simp only []; rw [abs_le]; constructor <;> linarith) (by simp only []; rw [abs_le]; constructor <;> linarith)
  obtain ⟨f, lf, ef⟩ := lip.extend_real
  have m0 : |z.1 - z.1| ≤ w := by simp [w0.le]
  refine ⟨f, fun t t' => ?_, ?_, fun t ht => ?_, fun t s ht hs k => ?_, fun t s ht hs k => ?_⟩
  · have := lf.dist_le_mul t t'
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ η0.le] at this
  · rw [← ef m0]
    have := two z (z.1, g z.1) cz (hg _ m0).2 (by simp; positivity) (by simp only []; linarith [(hg _ m0).1])
    simp only [sub_self, abs_zero, mul_zero] at this
    linarith [abs_nonpos_iff.1 this]
  · rw [← ef ht]; exact (hg t ht).2
  · rw [← ef ht] at k
    have a := abs_le.1 (hg t ht).1
    rw [abs_le] at hs
    have := wedge_up H hσ (cq t ht) η0 (x := 0) (y := s - g t) (by simp; positivity) ((mul_le_mul_of_nonneg_left (show s - g t ≤ 2 * w by linarith) (by linarith)).trans (by linarith)) (by linarith) (by simp; linarith)
    simpa using this
  · rw [← ef ht] at k
    have a := abs_le.1 (hg t ht).1
    rw [abs_le] at hs
    have := wedge_dn H hσ (cq t ht) η0 (x := 0) (y := g t - s) (by simp; positivity) ((mul_le_mul_of_nonneg_left (show g t - s ≤ 2 * w by linarith) (by linarith)).trans (by linarith)) (by linarith) (by simp; linarith)
    simpa using this

/-- **The fourth corner stays on one member.** Corners 0, 1, 2 on three graphs, corner 1 moved by `ρ` along its member: `y₀`, `y₁`, `y₂` are the changes of height of the three corners, and corner 3 before and after lies on one member. -/
theorem path (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (g₀ : Gr σ₀ z₀ f₀ η w) (g₁ : Gr σ₁ z₁ f₁ η w) (g₂ : Gr σ₂ z₂ f₂ η w) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w)
    (co : Cor z₀ z₁ z₂) (big : w < |z₁.2 - z₀.2| ∨ w < |z₁.2 - z₂.2|) {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4) :
    ∃ y₀ y₁ y₂ : ℝ, f₀ (z₀.1 + (ρ + y₁ - y₂)) = z₀.2 + y₀ ∧ f₁ (z₁.1 + ρ) = z₁.2 + y₁ ∧ f₂ (z₂.1 + (ρ - y₁ + y₀)) = z₂.2 + y₂ ∧
      ∃ σ₃ ∈ 𝒮, σ₃ (z₁.1 - z₂.2 + z₀.2, z₀.2 + z₂.2 - z₁.2) = 0 ∧ σ₃ (z₁.1 - z₂.2 + z₀.2 + (ρ - y₂ + y₀), z₀.2 + z₂.2 - z₁.2 + (y₀ + y₂ - y₁)) = 0 := by
  have K0 := H.K0
  have η2 : η ≤ 1 / 16 := by nlinarith
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = f₁ (z₁.1 + ρ) - z₁.2 := ⟨_, rfl⟩
  have Y1 : |y₁| ≤ η * ρ := by have := g₁.lip (z₁.1 + ρ) z₁.1; rwa [g₁.val, ← hy₁, add_sub_cancel_left, abs_of_pos ρ0] at this
  -- the solution by contraction
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = f₀ (z₀.1 + (ρ + y₁ - (f₂ (z₂.1 + (ρ - y₁ + y₀)) - z₂.2))) - z₀.2 := by
    have c : ContractingWith (1 / 2) fun y => f₀ (z₀.1 + (ρ + y₁ - (f₂ (z₂.1 + (ρ - y₁ + y)) - z₂.2))) - z₀.2 := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a a' => ?_⟩
      rw [Real.dist_eq, Real.dist_eq]
      have e1 := g₀.lip (z₀.1 + (ρ + y₁ - (f₂ (z₂.1 + (ρ - y₁ + a)) - z₂.2))) (z₀.1 + (ρ + y₁ - (f₂ (z₂.1 + (ρ - y₁ + a')) - z₂.2)))
      have e2 := g₂.lip (z₂.1 + (ρ - y₁ + a)) (z₂.1 + (ρ - y₁ + a'))
      rw [show z₀.1 + (ρ + y₁ - (f₂ (z₂.1 + (ρ - y₁ + a)) - z₂.2)) - (z₀.1 + (ρ + y₁ - (f₂ (z₂.1 + (ρ - y₁ + a')) - z₂.2))) = -(f₂ (z₂.1 + (ρ - y₁ + a)) - f₂ (z₂.1 + (ρ - y₁ + a'))) by ring, abs_neg] at e1
      rw [show z₂.1 + (ρ - y₁ + a) - (z₂.1 + (ρ - y₁ + a')) = a - a' by ring] at e2
      rw [sub_sub_sub_cancel_right]
      push_cast
      have := abs_nonneg (a - a')
      have := abs_nonneg (f₂ (z₂.1 + (ρ - y₁ + a)) - f₂ (z₂.1 + (ρ - y₁ + a')))
      nlinarith
    exact ⟨_, c.fixedPoint_isFixedPt.symm⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = f₂ (z₂.1 + (ρ - y₁ + y₀)) - z₂.2 := ⟨_, rfl⟩
  rw [← hy₂] at hy₀
  -- sizes
  have B0 : |y₀| ≤ η * (ρ + |y₁| + |y₂|) := by
    have := g₀.lip (z₀.1 + (ρ + y₁ - y₂)) z₀.1
    rw [g₀.val, ← hy₀, add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)) η0.le)
    rw [abs_of_pos ρ0]
  have B2 : |y₂| ≤ η * (ρ + |y₁| + |y₀|) := by
    have := g₂.lip (z₂.1 + (ρ - y₁ + y₀)) z₂.1
    rw [g₂.val, ← hy₂, add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)) η0.le)
    rw [abs_of_pos ρ0]
  have n0 := abs_nonneg y₀
  have n1 := abs_nonneg y₁
  have n2 := abs_nonneg y₂
  have ηρ : η * ρ ≤ ρ / 16 := by nlinarith
  have S : |y₀| ≤ ρ / 8 ∧ |y₂| ≤ ρ / 8 := by
    have x1 : η * (ρ + |y₁| + |y₂|) ≤ 1 / 16 * (ρ + |y₁| + |y₂|) := mul_le_mul_of_nonneg_right η2 (by linarith)
    have x2 : η * (ρ + |y₁| + |y₀|) ≤ 1 / 16 * (ρ + |y₁| + |y₀|) := mul_le_mul_of_nonneg_right η2 (by linarith)
    constructor <;> linarith
  obtain ⟨S0, S2⟩ := S
  refine ⟨y₀, y₁, y₂, by linarith, by linarith, by linarith, ?_⟩
  -- uniqueness of the square for a given corner 1
  have uniq : ∀ x₁ e₁ a b a' b' : ℝ, f₀ (x₁ - b) = a → f₂ (e₁ + a) = b → f₀ (x₁ - b') = a' → f₂ (e₁ + a') = b' → a = a' ∧ b = b' := fun x₁ e₁ a b a' b' h1 h2 h3 h4 => by
    have i := g₀.lip (x₁ - b) (x₁ - b')
    have j := g₂.lip (e₁ + a) (e₁ + a')
    rw [h1, h3, show x₁ - b - (x₁ - b') = -(b - b') by ring, abs_neg] at i
    rw [h2, h4, show e₁ + a - (e₁ + a') = a - a' by ring] at j
    have p := abs_nonneg (a - a')
    have q := abs_nonneg (b - b')
    have i' : |a - a'| ≤ 1 / 16 * |b - b'| := i.trans (mul_le_mul_of_nonneg_right η2 q)
    have j' : |b - b'| ≤ 1 / 16 * |a - a'| := j.trans (mul_le_mul_of_nonneg_right η2 p)
    exact ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)), sub_eq_zero.1 (abs_eq_zero.1 (by linarith))⟩
  obtain ⟨co1, co2⟩ := co
  rcases H.sep (z₁.1 - z₂.2 + z₀.2, z₀.2 + z₂.2 - z₁.2) (z₁.1 - z₂.2 + z₀.2 + (ρ - y₂ + y₀), z₀.2 + z₂.2 - z₁.2 + (y₀ + y₂ - y₁)) with k | k
  · exact k
  exfalso
  obtain ⟨σ₃, h₃, τ, hτ, k1, k2⟩ : ∃ σ₃ ∈ 𝒮, ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ τ * σ₃ (z₁.1 - z₂.2 + z₀.2, z₀.2 + z₂.2 - z₁.2) < 0 ∧ 0 < τ * σ₃ (z₁.1 - z₂.2 + z₀.2 + (ρ - y₂ + y₀), z₀.2 + z₂.2 - z₁.2 + (y₀ + y₂ - y₁)) := by
    rcases k with ⟨σ₃, h₃, a, b⟩ | ⟨σ₃, h₃, a, b⟩
    · exact ⟨σ₃, h₃, 1, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨σ₃, h₃, -1, Or.inr rfl, by linarith, by linarith⟩
  have ηw : η * w ≤ w / 16 := by nlinarith
  have ηw0 : 0 < η * w := by positivity
  have hB : σ₁ (z₁.1 + ρ, z₁.2 + y₁) = 0 := by
    have := g₁.zero (z₁.1 + ρ) (by rw [add_sub_cancel_left, abs_of_pos ρ0]; linarith)
    rwa [show f₁ (z₁.1 + ρ) = z₁.2 + y₁ by linarith] at this
  have hA : σ₁ z₁ = 0 := by have := g₁.zero z₁.1 (by simp [w0.le]); rwa [g₁.val] at this
  have Y1' := abs_le.1 Y1
  have uAB : uu K z₁ ≤ uu K (z₁.1 + ρ, z₁.2 + y₁) := by
    have : (K + 1) * y₁ ≤ (K + 1) * (η * ρ) := mul_le_mul_of_nonneg_left Y1'.2 (by linarith)
    have : 16 * (K + 1) * η * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right η1 ρ0.le
    simp only [uu]; nlinarith
  -- the arc of corner 1
  have arc : ∀ p, σ₁ p = 0 → uu K z₁ ≤ uu K p → uu K p ≤ uu K (z₁.1 + ρ, z₁.2 + y₁) → |p.1 - z₁.1| ≤ ρ + ρ / 8 ∧ |p.2 - z₁.2| ≤ ρ / 16 := fun p hp a b => by
    have c := H.chain h₁ hA hp a
    have d := H.chain h₁ hp hB b
    simp only [] at d
    have k1 : K * (z₁.2 - p.2) ≤ K * (η * ρ) := mul_le_mul_of_nonneg_left (by linarith [d.1]) K0
    have k2 : K * (p.2 - (z₁.2 + y₁)) ≤ K * (η * ρ) := mul_le_mul_of_nonneg_left (by linarith [c.1]) K0
    have k3 : 16 * (K + 1) * η * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right η1 ρ0.le
    have k4 : K * (η * ρ) ≤ ρ / 16 := by nlinarith [mul_pos η0 ρ0]
    exact ⟨abs_le.2 ⟨by linarith [c.2], by linarith [d.2]⟩, abs_le.2 ⟨by linarith [d.1], by linarith [c.1]⟩⟩
  have strip : ∀ {σ z f}, Gr σ z f η w → ∀ t, |t - z.1| ≤ w → σ (t, z.2 - 2 * (η * w)) < 0 ∧ 0 < σ (t, z.2 + 2 * (η * w)) := fun {σ z f} g t ht => by
    have l := g.lip t z.1
    rw [g.val] at l
    have l := abs_le.1 (l.trans (mul_le_mul_of_nonneg_left ht η0.le))
    exact ⟨g.neg t _ ht (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith) (by linarith), g.pos t _ ht (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith) (by linarith)⟩
  have on : ∀ {σ z f}, Gr σ z f η w → ∀ t s, |t - z.1| ≤ w → s ∈ Icc (z.2 - 2 * (η * w)) (z.2 + 2 * (η * w)) → σ (t, s) = 0 → f t = s := fun {σ z f} g t s ht hs e => by
    have hs : |s - z.2| ≤ w := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    rcases lt_trichotomy (f t) s with j | j | j
    · linarith [g.pos t s ht hs j]
    · exact j
    · linarith [g.neg t s ht hs j]
  refine H.cell h₀ h₁ h₂ h₃ hA hB uAB (l₀ := z₀.2 - 2 * (η * w)) (r₀ := z₀.2 + 2 * (η * w)) (l₂ := z₂.2 - 2 * (η * w)) (r₂ := z₂.2 + 2 * (η * w)) (μ := w / 8) (τ := τ) (by linarith) (by linarith) (by positivity) hτ
    (fun p hp a b s₂ i₂ x hx => ?_) (fun p hp a b s₀ i₀ x hx => ?_) (fun p hp a b s₀ i₀ s₂ i₂ y hy k => ?_) (fun s₀ i₀ s₂ i₂ e0 e2 => ?_) fun s₀ i₀ s₂ i₂ e0 e2 => ?_
  · obtain ⟨p1, p2⟩ := arc p hp a b
    rw [abs_le] at p1 p2 hx
    exact strip g₀ _ (by rw [co1, abs_le]; constructor <;> linarith [i₂.1, i₂.2])
  · obtain ⟨p1, p2⟩ := arc p hp a b
    rw [abs_le] at p1 p2 hx
    exact strip g₂ _ (by rw [co2, abs_le]; constructor <;> linarith [i₀.1, i₀.2])
  · obtain ⟨p1, p2⟩ := arc p hp a b
    rw [abs_le] at p2 hy
    have b0 : |z₁.2 - z₀.2| ≤ w := by rw [abs_le]; constructor <;> linarith [i₀.1, i₀.2, k.1]
    have b2 : |z₁.2 - z₂.2| ≤ w := by rw [abs_le]; constructor <;> linarith [i₂.1, i₂.2, k.2]
    rcases big with j | j <;> linarith
  · have a0 := on g₀ _ _ (by rw [co1, abs_le]; constructor <;> linarith [i₂.1, i₂.2]) i₀ e0
    have a2 := on g₂ _ _ (by rw [co2, abs_le]; constructor <;> linarith [i₀.1, i₀.2]) i₂ e2
    obtain ⟨u0, u2⟩ := uniq (z₁.1 + z₁.2) (z₁.1 - z₁.2) s₀ s₂ z₀.2 z₂.2 a0 a2 (by rw [← co1, g₀.val]) (by rw [← co2, g₂.val])
    rw [u0, u2]; exact k1
  · simp only [] at e0 e2 ⊢
    have a0 := on g₀ _ _ (by rw [co1, abs_le]; constructor <;> linarith [i₂.1, i₂.2]) i₀ e0
    have a2 := on g₂ _ _ (by rw [co2, abs_le]; constructor <;> linarith [i₀.1, i₀.2]) i₂ e2
    obtain ⟨u0, u2⟩ := uniq (z₁.1 + ρ + (z₁.2 + y₁)) (z₁.1 + ρ - (z₁.2 + y₁)) s₀ s₂ (z₀.2 + y₀) (z₂.2 + y₂) a0 a2 (by rw [show z₁.1 + ρ + (z₁.2 + y₁) - (z₂.2 + y₂) = z₀.1 + (ρ + y₁ - y₂) by rw [co1]; ring]; linarith) (by rw [show z₁.1 + ρ - (z₁.2 + y₁) + (z₀.2 + y₀) = z₂.1 + (ρ - y₁ + y₀) by rw [co2]; ring]; linarith)
    rw [u0, u2]
    convert k2 using 3 <;> ring_nf

#print axioms graph
#print axioms path
end Gap.ParW566
