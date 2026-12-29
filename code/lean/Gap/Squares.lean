import Mathlib
import Gap.Basic
import Gap.Defs

/-!
# Limits of inscribed squares

Paper: "The midpoint gap and the size of inscribed squares", Section 2.

`inscribedSquare_of_approx` (compare Lemma 2.6(3)): if curves close to `φ` have inscribed squares whose size is bounded from below, `φ` has an inscribed square of at least this size.
The strategy, squares on nearby curves that do not shrink to a point, is that of F. Devigili's `toeplitz_of_neck_bound` (https://github.com/fededevi/bottleneck-square-peg, CC BY 4.0); the statement and the proof here were written independently.
-/

open Set Metric

namespace Gap

/-- Parameters `(a, b, c, d)` in `[0, 1]⁴` whose images are within `δ` of the corners of a square
with half-diagonal of length at least `s - δ`: with `z = (φ a + φ c) / 2`, `w = (φ a - φ c) / 2`,
the points `φ b`, `φ d` are within `δ` of `z + i w`, `z - i w`. -/
def nearSq (φ : ℝ → ℂ) (s δ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧ 0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 ∧
    0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 ∧
    ‖φ x.2.1 - ((φ x.1 + φ x.2.2.1) / 2 + Complex.I * ((φ x.1 - φ x.2.2.1) / 2))‖ ≤ δ ∧
    ‖φ x.2.2.2 - ((φ x.1 + φ x.2.2.1) / 2 - Complex.I * ((φ x.1 - φ x.2.2.1) / 2))‖ ≤ δ ∧
    s - δ ≤ ‖(φ x.1 - φ x.2.2.1) / 2‖}

lemma isClosed_nearSq {φ : ℝ → ℂ} (hc : Continuous φ) (s δ : ℝ) : IsClosed (nearSq φ s δ) := by
  unfold nearSq
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

lemma isCompact_nearSq {φ : ℝ → ℂ} (hc : Continuous φ) (s δ : ℝ) :
    IsCompact (nearSq φ s δ) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ)) (b := (1, 1, 1, 1)))
    (isClosed_nearSq hc s δ) ?_
  rintro ⟨a, b, c, d⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩
  exact ⟨⟨h1, h3, h5, h7⟩, ⟨h2, h4, h6, h8⟩⟩

private lemma norm_half_add_le {e₁ e₂ : ℂ} {η : ℝ} (h₁ : ‖e₁‖ ≤ η) (h₂ : ‖e₂‖ ≤ η) :
    ‖(e₁ + e₂) / 2‖ ≤ η := by
  have : ‖(e₁ + e₂) / 2‖ = ‖e₁ + e₂‖ / 2 := by simp
  rw [this]
  linarith [norm_add_le e₁ e₂]

private lemma norm_half_sub_le {e₁ e₂ : ℂ} {η : ℝ} (h₁ : ‖e₁‖ ≤ η) (h₂ : ‖e₂‖ ≤ η) :
    ‖(e₁ - e₂) / 2‖ ≤ η := by
  have : ‖(e₁ - e₂) / 2‖ = ‖e₁ - e₂‖ / 2 := by simp
  rw [this]
  linarith [norm_sub_le e₁ e₂]

/-- **Limits of inscribed squares.**  Let `φ` be a continuous
closed curve.  If for every `η > 0` some map of period 1 that is `η`-close to `φ` has an inscribed
square with half-diagonal at least `s - η`, then `φ` has an inscribed square with half-diagonal at
least `s`.  (For `s > 0` the square is not degenerate.) -/
theorem inscribedSquare_of_approx {φ : ℝ → ℂ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    (s : ℝ)
    (h : ∀ η > 0, ∃ γ : ℝ → ℂ, Function.Periodic γ 1 ∧ (∀ t, ‖γ t - φ t‖ ≤ η) ∧
      ∃ z w, s - η ≤ ‖w‖ ∧ IsInscribedSquare γ z w) :
    ∃ z w, s ≤ ‖w‖ ∧ IsInscribedSquare φ z w := by
  have hfr : ∀ x, φ (Int.fract x) = φ x := fun x => by
    rw [← Int.self_sub_floor, periodic_sub_int hp]
  set C : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n => nearSq φ s (3 / ((n : ℝ) + 1)) with hC
  have hmono : ∀ n, C (n + 1) ⊆ C n := by
    intro n x hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx
    have hle : (3 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 3 / ((n : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast
      linarith
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.trans hle, h10.trans hle, by linarith⟩
  have hne : ∀ n, (C n).Nonempty := by
    intro n
    set η : ℝ := 1 / ((n : ℝ) + 1) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨γ, -, hγ, z, w, hw, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩, ⟨d, hd⟩⟩ := h η hηpos
    have e1 : ‖φ a - (z + w)‖ ≤ η := by rw [← ha, norm_sub_rev]; exact hγ a
    have e2 : ‖φ b - (z + Complex.I * w)‖ ≤ η := by rw [← hb, norm_sub_rev]; exact hγ b
    have e3 : ‖φ c - (z - w)‖ ≤ η := by rw [← hc', norm_sub_rev]; exact hγ c
    have e4 : ‖φ d - (z - Complex.I * w)‖ ≤ η := by rw [← hd, norm_sub_rev]; exact hγ d
    have hz : ‖(φ a + φ c) / 2 - z‖ ≤ η := by
      have : (φ a + φ c) / 2 - z = ((φ a - (z + w)) + (φ c - (z - w))) / 2 := by ring
      rw [this]
      exact norm_half_add_le e1 e3
    have hw' : ‖(φ a - φ c) / 2 - w‖ ≤ η := by
      have : (φ a - φ c) / 2 - w = ((φ a - (z + w)) - (φ c - (z - w))) / 2 := by ring
      rw [this]
      exact norm_half_sub_le e1 e3
    have hIw : ‖Complex.I * ((φ a - φ c) / 2 - w)‖ ≤ η := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hw'
    have h3η : 3 / ((n : ℝ) + 1) = 3 * η := by rw [hη]; ring
    refine ⟨(Int.fract a, Int.fract b, Int.fract c, Int.fract d),
      Int.fract_nonneg _, (Int.fract_lt_one _).le, Int.fract_nonneg _, (Int.fract_lt_one _).le,
      Int.fract_nonneg _, (Int.fract_lt_one _).le, Int.fract_nonneg _, (Int.fract_lt_one _).le,
      ?_, ?_, ?_⟩
    · simp only [hfr]
      rw [h3η]
      have : φ b - ((φ a + φ c) / 2 + Complex.I * ((φ a - φ c) / 2)) =
          (φ b - (z + Complex.I * w)) - ((φ a + φ c) / 2 - z) -
            Complex.I * ((φ a - φ c) / 2 - w) := by ring
      rw [this]
      calc ‖(φ b - (z + Complex.I * w)) - ((φ a + φ c) / 2 - z) -
              Complex.I * ((φ a - φ c) / 2 - w)‖
          ≤ ‖(φ b - (z + Complex.I * w)) - ((φ a + φ c) / 2 - z)‖ +
              ‖Complex.I * ((φ a - φ c) / 2 - w)‖ := norm_sub_le _ _
        _ ≤ ‖φ b - (z + Complex.I * w)‖ + ‖(φ a + φ c) / 2 - z‖ +
              ‖Complex.I * ((φ a - φ c) / 2 - w)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 3 * η := by linarith
    · simp only [hfr]
      rw [h3η]
      have : φ d - ((φ a + φ c) / 2 - Complex.I * ((φ a - φ c) / 2)) =
          (φ d - (z - Complex.I * w)) - ((φ a + φ c) / 2 - z) +
            Complex.I * ((φ a - φ c) / 2 - w) := by ring
      rw [this]
      calc ‖(φ d - (z - Complex.I * w)) - ((φ a + φ c) / 2 - z) +
              Complex.I * ((φ a - φ c) / 2 - w)‖
          ≤ ‖(φ d - (z - Complex.I * w)) - ((φ a + φ c) / 2 - z)‖ +
              ‖Complex.I * ((φ a - φ c) / 2 - w)‖ := norm_add_le _ _
        _ ≤ ‖φ d - (z - Complex.I * w)‖ + ‖(φ a + φ c) / 2 - z‖ +
              ‖Complex.I * ((φ a - φ c) / 2 - w)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 3 * η := by linarith
    · simp only [hfr]
      rw [h3η]
      have : ‖w‖ ≤ ‖(φ a - φ c) / 2‖ + η := by
        calc ‖w‖ = ‖(φ a - φ c) / 2 - ((φ a - φ c) / 2 - w)‖ := by congr 1; ring
          _ ≤ ‖(φ a - φ c) / 2‖ + ‖(φ a - φ c) / 2 - w‖ := norm_sub_le _ _
          _ ≤ ‖(φ a - φ c) / 2‖ + η := by linarith
      linarith
  obtain ⟨⟨a, b, c, d⟩, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hmono hne
      (isCompact_nearSq hc _ _) (fun n => isClosed_nearSq hc _ _)
  rw [mem_iInter] at hx
  -- a nonnegative number below `3 / (n + 1)` for every `n` is zero
  have hzero : ∀ x : ℝ, 0 ≤ x → (∀ n : ℕ, x ≤ 3 / ((n : ℝ) + 1)) → x = 0 := by
    intro x hx0 hxn
    by_contra hne0
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne0)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < x / 3)
    have h1 := hxn n
    have h2 : 3 / ((n : ℝ) + 1) = 3 * (1 / ((n : ℝ) + 1)) := by ring
    rw [h2] at h1
    linarith
  have hb := hzero _ (norm_nonneg _) (fun n => (hx n).2.2.2.2.2.2.2.2.1)
  have hd := hzero _ (norm_nonneg _) (fun n => (hx n).2.2.2.2.2.2.2.2.2.1)
  have hs : s ≤ ‖(φ a - φ c) / 2‖ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < (s - ‖(φ a - φ c) / 2‖) / 3)
    have h1 := (hx n).2.2.2.2.2.2.2.2.2.2
    simp only at h1
    have h2 : 3 / ((n : ℝ) + 1) = 3 * (1 / ((n : ℝ) + 1)) := by ring
    rw [h2] at h1
    linarith
  simp only at hb hd
  refine ⟨(φ a + φ c) / 2, (φ a - φ c) / 2, hs, ⟨a, by ring⟩, ⟨b, ?_⟩, ⟨c, by ring⟩, ⟨d, ?_⟩⟩
  · exact sub_eq_zero.1 (norm_eq_zero.1 hb)
  · exact sub_eq_zero.1 (norm_eq_zero.1 hd)

end Gap
