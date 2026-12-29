import Mathlib

/-!
# Round84: chains of rectangles over a Lipschitz graph

Paper: "Inscribed squares of curves with sharp hull corners", for Lemma 23. The files are used in `Round85`.

A **standing rectangle** has its feet `0 ≤ x₂ < x₁` on the graph of `f` and ratio `0 < μ ≤ 1` of the sides; `w₃` is its near top corner, `w₄` its far top corner. `gap` is the height over the graph. A set `C` is **self-supporting** if every `z ∈ C` is the far top corner of a standing rectangle whose near top corner lies in `C`.

* `fact1`, `fact2`, `delta_le`, `w4_x_pos`, `gap_w4_le`, `gap_w4_ge`: elementary facts about standing rectangles.
* `potential_mono`, `potential_chain`: for an `m`-Lipschitz function, `m < 1`, the function `gap(z) − 2m²·x(z)` does not decrease along a chain.
* **`no_nu_b`**: so every self-supporting set lies in `{gap ≤ 2m²x}`. `chain_steps_b`: a bound for the number of steps.
-/

namespace Gap.Round84

open Set Real Filter Topology

noncomputable section

/-! ## Standing rectangles -/

/-- A standing rectangle over the floor graph of `f`: feet `0 ≤ x₂ < x₁`, aspect `0 < μ ≤ 1`. -/
structure Standing (f : ℝ → ℝ) where
  x₂ : ℝ
  x₁ : ℝ
  μ : ℝ
  h0 : 0 ≤ x₂
  hlt : x₂ < x₁
  hμ : 0 < μ
  hμ1 : μ ≤ 1

/-- The gap of a point above the floor: `g(z) = y(z) − f(x(z))`. -/
def gap (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := z.2 - f z.1

namespace Standing

variable {f : ℝ → ℝ} (ρ : Standing f)

/-- `a = x₁ − x₂` (the side along the floor, projected). -/
def a : ℝ := ρ.x₁ - ρ.x₂
/-- `b = f(x₁) − f(x₂)` (the rise of the floor chord). -/
def b : ℝ := f ρ.x₁ - f ρ.x₂
/-- `δ = μ b`. -/
def δ : ℝ := ρ.μ * ρ.b
/-- Near top corner `w₃ = w₂ + μ R v`. -/
def w₃ : ℝ × ℝ := (ρ.x₂ - ρ.δ, f ρ.x₂ + ρ.μ * ρ.a)
/-- Far top corner `w₄ = w₁ + μ R v`. -/
def w₄ : ℝ × ℝ := (ρ.x₁ - ρ.δ, f ρ.x₁ + ρ.μ * ρ.a)

lemma a_pos : 0 < ρ.a := sub_pos.mpr ρ.hlt

/-- Fact 1: `x(w₄) − x(w₃) = a`. -/
theorem fact1 : ρ.w₄.1 - ρ.w₃.1 = ρ.a := by simp [w₄, w₃, a]

/-- Fact 2: `g(w₄) − g(w₃)` is the second difference of `f`. -/
theorem fact2 : gap f ρ.w₄ - gap f ρ.w₃ =
    (f ρ.x₁ - f (ρ.x₁ - ρ.δ)) - (f ρ.x₂ - f (ρ.x₂ - ρ.δ)) := by
  simp [gap, w₄, w₃]; ring

theorem gap_w4 : gap f ρ.w₄ = ρ.μ * ρ.a + (f ρ.x₁ - f (ρ.x₁ - ρ.δ)) := by
  simp [gap, w₄]; ring

variable {m : ℝ}

/-- `|b| ≤ m a` for an `m`-Lipschitz floor. -/
theorem b_le (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) : |ρ.b| ≤ m * ρ.a := by
  have h := hf ρ.x₁ ρ.x₂
  rwa [abs_of_pos (sub_pos.mpr ρ.hlt)] at h

/-- Fact 3 (sharp form): `|δ| ≤ μ m a`. -/
theorem delta_le (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) : |ρ.δ| ≤ ρ.μ * (m * ρ.a) := by
  unfold δ
  rw [abs_mul, abs_of_pos ρ.hμ]
  exact mul_le_mul_of_nonneg_left (ρ.b_le hf) ρ.hμ.le

theorem delta_le' (hm : 0 ≤ m) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) : |ρ.δ| ≤ m * ρ.a := by
  have h1 := ρ.delta_le hf
  have h2 : ρ.μ * (m * ρ.a) ≤ 1 * (m * ρ.a) :=
    mul_le_mul_of_nonneg_right ρ.hμ1 (mul_nonneg hm ρ.a_pos.le)
  linarith

/-- Fact 4: the far corner lies strictly right of `o` (needs `m < 1`). -/
theorem w4_x_pos (hm : 0 ≤ m) (hm1 : m < 1) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) :
    0 < ρ.w₄.1 := by
  have hd := ρ.delta_le' hm hf
  have ha := ρ.a_pos
  have h1 : m * ρ.a < ρ.a := by nlinarith
  have h2 : ρ.δ ≤ |ρ.δ| := le_abs_self _
  simp only [w₄]
  have := ρ.h0
  unfold a at ha h1 hd
  linarith

/-- Second differences of an `m`-Lipschitz floor: `|g(w₄) − g(w₃)| ≤ 2 m |δ| ≤ 2 m² a`. -/
theorem gap_diff_le (hm : 0 ≤ m) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) :
    |gap f ρ.w₄ - gap f ρ.w₃| ≤ 2 * m ^ 2 * ρ.a := by
  rw [ρ.fact2]
  have h1 := hf ρ.x₁ (ρ.x₁ - ρ.δ)
  have h2 := hf ρ.x₂ (ρ.x₂ - ρ.δ)
  simp only [sub_sub_cancel] at h1 h2
  have hd := ρ.delta_le' hm hf
  have h3 : m * |ρ.δ| ≤ m * (m * ρ.a) := mul_le_mul_of_nonneg_left hd hm
  calc |(f ρ.x₁ - f (ρ.x₁ - ρ.δ)) - (f ρ.x₂ - f (ρ.x₂ - ρ.δ))|
      ≤ |f ρ.x₁ - f (ρ.x₁ - ρ.δ)| + |f ρ.x₂ - f (ρ.x₂ - ρ.δ)| := abs_sub _ _
    _ ≤ 2 * m ^ 2 * ρ.a := by nlinarith

/-- Fact 5 (sharp form): `g(w₄) ≤ μ a (1 + m²) ≤ (1 + m²) a`. -/
theorem gap_w4_le (hm : 0 ≤ m) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) :
    gap f ρ.w₄ ≤ (1 + m ^ 2) * ρ.a := by
  rw [ρ.gap_w4]
  have h1 := hf ρ.x₁ (ρ.x₁ - ρ.δ)
  simp only [sub_sub_cancel] at h1
  have hd := ρ.delta_le hf
  have ha := ρ.a_pos
  have hμ1 := ρ.hμ1
  have hμ := ρ.hμ
  have e1 : f ρ.x₁ - f (ρ.x₁ - ρ.δ) ≤ m * |ρ.δ| := (le_abs_self _).trans h1
  have e2 : m * |ρ.δ| ≤ m * (ρ.μ * (m * ρ.a)) := mul_le_mul_of_nonneg_left hd hm
  have e3 : ρ.μ * ρ.a ≤ ρ.a := by nlinarith
  have e4 : m * (ρ.μ * (m * ρ.a)) ≤ m ^ 2 * ρ.a := by
    have : ρ.μ * (m ^ 2 * ρ.a) ≤ 1 * (m ^ 2 * ρ.a) :=
      mul_le_mul_of_nonneg_right hμ1 (by positivity)
    nlinarith
  nlinarith

/-- `g(w₄) ≥ μ a (1 − m²)`. -/
theorem gap_w4_ge (hm : 0 ≤ m) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) :
    ρ.μ * ρ.a * (1 - m ^ 2) ≤ gap f ρ.w₄ := by
  rw [ρ.gap_w4]
  have h1 := hf ρ.x₁ (ρ.x₁ - ρ.δ)
  simp only [sub_sub_cancel] at h1
  have hd := ρ.delta_le hf
  have e1 : -(m * |ρ.δ|) ≤ f ρ.x₁ - f (ρ.x₁ - ρ.δ) := by
    have := neg_abs_le (f ρ.x₁ - f (ρ.x₁ - ρ.δ)); linarith
  have e2 : m * |ρ.δ| ≤ m * (ρ.μ * (m * ρ.a)) := mul_le_mul_of_nonneg_left hd hm
  nlinarith

theorem gap_w4_pos (hm : 0 ≤ m) (hm1 : m < 1) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) :
    0 < gap f ρ.w₄ := by
  have := ρ.gap_w4_ge hm hf
  have : 0 < ρ.μ * ρ.a * (1 - m ^ 2) := by
    have := ρ.hμ; have := ρ.a_pos
    have : 0 < 1 - m ^ 2 := by nlinarith
    positivity
  linarith

end Standing

/-- A set `C` is **self-supporting** for the floor `f`: every `z ∈ C` is the far top corner of a standing
rectangle whose near top corner lies in `C`. -/
def SelfSupporting (f : ℝ → ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∀ z ∈ C, ∃ ρ : Standing f, ρ.w₄ = z ∧ ρ.w₃ ∈ C

/-- Every point of a self-supporting set starts an infinite **chain** inside the set. -/
theorem chain_of_selfSupporting {f : ℝ → ℝ} {C : Set (ℝ × ℝ)} (hC : SelfSupporting f C)
    {z : ℝ × ℝ} (hz : z ∈ C) :
    ∃ ρ : ℕ → Standing f, (ρ 0).w₄ = z ∧ ∀ k, (ρ (k + 1)).w₄ = (ρ k).w₃ := by
  choose F hF1 hF2 using hC
  let s : ℕ → C := fun n => Nat.rec ⟨z, hz⟩ (fun _ p => ⟨(F p.1 p.2).w₃, hF2 _ _⟩) n
  refine ⟨fun k => F (s k).1 (s k).2, hF1 _ _, fun k => ?_⟩
  rw [hF1]

/-! ### Lipschitz graphs, the potential `g − 2m²x` -/

/-- The chain potential `P(z) = g(z) − 2m²·x(z)`. -/
def potential (f : ℝ → ℝ) (m : ℝ) (z : ℝ × ℝ) : ℝ := gap f z - 2 * m ^ 2 * z.1

/-- **The potential does not decrease from far corner to near corner**, for every `m`-Lipschitz floor. -/
theorem potential_mono {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|)
    (ρ : Standing f) : potential f m ρ.w₄ ≤ potential f m ρ.w₃ := by
  have h1 := ρ.gap_diff_le hm hf
  have h2 := ρ.fact1
  have h3 := le_abs_self (gap f ρ.w₄ - gap f ρ.w₃)
  unfold potential
  nlinarith

/-- Along a finite chain `ρ 0, …, ρ n` (linked: far corner of `ρ (k+1)` = near corner of `ρ k`),
the potential at `z_k = w₄(ρ k)` is at least the potential at `z_0`. -/
theorem potential_chain {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hf : ∀ x y, |f x - f y| ≤ m * |x - y|)
    (ρ : ℕ → Standing f) (n : ℕ) (hlink : ∀ k < n, (ρ (k + 1)).w₄ = (ρ k).w₃) :
    ∀ k ≤ n, potential f m (ρ 0).w₄ ≤ potential f m (ρ k).w₄ := by
  intro k hk
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := ih (Nat.le_of_succ_le hk)
    rw [hlink k (Nat.lt_of_succ_le hk)]
    exact this.trans (potential_mono hm hf (ρ k))

/-- **The number of steps.** For `m < 1`, a chain `ρ 0, …, ρ n` from `z₀ = w₄(ρ 0)` satisfies
`n · (g(z₀) − 2m²x(z₀)) < (1 + m²) · x(z₀)`: in the thick region `g > 2m²x` it has fewer than
`(1+m²)x₀/(g₀ − 2m²x₀)` steps. -/
theorem chain_steps_b {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hf : ∀ x y, |f x - f y| ≤ m * |x - y|)
    (ρ : ℕ → Standing f) (n : ℕ) (hlink : ∀ k < n, (ρ (k + 1)).w₄ = (ρ k).w₃) :
    (n : ℝ) * potential f m (ρ 0).w₄ < (1 + m ^ 2) * (ρ 0).w₄.1 := by
  set P₀ := potential f m (ρ 0).w₄
  have hs : 0 < 1 + m ^ 2 := by positivity
  -- each step: (1 + m²)(x_k − x_{k+1}) ≥ g_k ≥ P₀
  have hstep : ∀ k < n, P₀ ≤ (1 + m ^ 2) * ((ρ k).w₄.1 - (ρ (k + 1)).w₄.1) := by
    intro k hk
    have hP := potential_chain hm hf ρ n hlink k hk.le
    have hx := (ρ k).w4_x_pos hm hm1 hf
    have hg := (ρ k).gap_w4_le hm hf
    have e1 := (ρ k).fact1
    rw [hlink k hk]
    unfold potential at hP
    have : 0 ≤ 2 * m ^ 2 * (ρ k).w₄.1 := by positivity
    have e2 : (1 + m ^ 2) * ((ρ k).w₄.1 - (ρ k).w₃.1) = (1 + m ^ 2) * (ρ k).a := by rw [e1]
    have hP0 : P₀ = gap f (ρ 0).w₄ - 2 * m ^ 2 * (ρ 0).w₄.1 := rfl
    linarith
  have hsum : ∀ j ≤ n, (j : ℝ) * P₀ ≤ (1 + m ^ 2) * ((ρ 0).w₄.1 - (ρ j).w₄.1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih (Nat.le_of_succ_le hj)
      have := hstep j (Nat.lt_of_succ_le hj)
      push_cast; nlinarith
  have := hsum n le_rfl
  have hxn := (ρ n).w4_x_pos hm hm1 hf
  nlinarith

/-- **Self-supporting sets.** For an `m`-Lipschitz floor with `0 ≤ m < 1`, every point of a
self-supporting set lies in the cusp `0 < g ≤ 2m²x`. -/
theorem no_nu_b {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hf : ∀ x y, |f x - f y| ≤ m * |x - y|) {C : Set (ℝ × ℝ)} (hC : SelfSupporting f C)
    {z : ℝ × ℝ} (hz : z ∈ C) : 0 < gap f z ∧ gap f z ≤ 2 * m ^ 2 * z.1 := by
  obtain ⟨ρ, h0, hlink⟩ := chain_of_selfSupporting hC hz
  refine ⟨h0 ▸ (ρ 0).gap_w4_pos hm hm1 hf, ?_⟩
  by_contra hcon
  push Not at hcon
  have hP : 0 < potential f m z := by unfold potential; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + m ^ 2) * z.1 / potential f m z)
  have := chain_steps_b hm hm1 hf ρ n (fun k _ => hlink k)
  rw [h0] at this
  rw [div_lt_iff₀ hP] at hn
  linarith

end

end Gap.Round84
