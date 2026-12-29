import Mathlib

/-!
# ParW468: a continuous function with two small periods up to constants is affine

Paper: "Homothets and translates of a Hölder curve without stable squares", used for Theorem 3.1 and Theorem B.

* `affine_of_periods`: a continuous function whose translates, for arbitrarily small steps, differ from it by constants is affine.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW468

/-! ## Small periods -/

/-- A continuous function whose increments `p (z + h) - p z` do not depend on `z`, for arbitrarily small `h`, is affine. -/
theorem affine_of_periods {p : ℝ → ℝ} (cp : Continuous p) {A B : ℝ} (hAB : A < B) (H : ∀ h₀ > 0, ∃ h, 0 < h ∧ h < h₀ ∧ ∃ c, ∀ z ∈ Icc A B, p (z + h) - p z = c) :
    ∃ m, ∀ z ∈ Icc A B, p z = p A + m * (z - A) := by
  choose h h0 h1 c hc using fun k : ℕ => H (1 / ((k : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) := squeeze_zero (fun k => (h0 k).le) (fun k => (h1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let n : ℝ → ℕ → ℕ := fun x k => ⌊x / h k⌋₊
  have n1 : ∀ x, 0 ≤ x → ∀ k, n x k * h k ≤ x := fun x hx k => (le_div_iff₀ (h0 k)).1 (Nat.floor_le (div_nonneg hx (h0 k).le))
  have n2 : ∀ x, ∀ k, x - h k ≤ n x k * h k := fun x k => by
    have := (div_lt_iff₀ (h0 k)).1 (Nat.lt_floor_add_one (x / h k))
    have e : (n x k : ℝ) = ⌊x / h k⌋₊ := rfl
    rw [e]; linarith
  have nl : ∀ x, 0 ≤ x → Tendsto (fun k => (n x k : ℝ) * h k) atTop (𝓝 x) := fun x hx =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hl) tendsto_const_nhds (n2 x) (n1 x hx)
  have st : ∀ k (j : ℕ), A + j * h k ≤ B + h k → p (A + j * h k) = p A + j * c k := fun k j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have a1 : A + j * h k ≤ B := by linarith
      have := hc k (A + j * h k) ⟨by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (h0 k).le; linarith, a1⟩
      rw [ih (by linarith [h0 k])] at this
      rw [show A + (j + 1) * h k = A + j * h k + h k by ring]; linarith
  refine ⟨(p B - p A) / (B - A), fun z hz => ?_⟩
  have z0 : 0 ≤ z - A := by linarith [hz.1]
  have b0 : 0 ≤ B - A := by linarith
  have key : ∀ k, (n (B - A) k * h k) * (p (A + n (z - A) k * h k) - p A) = (n (z - A) k * h k) * (p (A + n (B - A) k * h k) - p A) := fun k => by
    rw [st k _ (by linarith [n1 _ z0 k, h0 k, hz.2]), st k _ (by linarith [n1 _ b0 k, h0 k])]; ring
  have lim : ∀ x, 0 ≤ x → Tendsto (fun k => p (A + n x k * h k) - p A) atTop (𝓝 (p (A + x) - p A)) := fun x hx => ((cp.tendsto _).comp (tendsto_const_nhds.add (nl x hx))).sub_const _
  have := tendsto_nhds_unique (((nl _ b0).mul (lim _ z0)).congr key) ((nl _ z0).mul (lim _ b0))
  rw [add_sub_cancel, add_sub_cancel] at this
  have d : B - A ≠ 0 := by linarith
  field_simp; linarith

end Gap.ParW468
