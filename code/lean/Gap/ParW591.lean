import Gap.ParW590

/-!
# ParW591: the solutions of `Σ_j p_j(α + βz_j) = 0` for the corners of a square

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

**In plain words.** Four continuous functions add up to zero on the corners of all squares. Then they are constants with sum 0, plus a linear part with four real parameters, plus a quadratic part with three real parameters. In the linear part at least three of the four functions are of the full size; in the quadratic part no function vanishes unless all do.

* **`solutions`**: `p` is a continuous solution **if and only if** (4.3) `p_j(ζ) = c_j + Re(λ̄_jζ) + (-1)^j a|ζ|² + Re(b i^j ζ²)` with `Σc_j = 0`, `Σλ_j = 0`, `Σλ̄_jz_j = 0`. The square is `z_j = m + u i^j`, `u ≠ 0`, with any centre `m`.
* `lin_param`: the linear part is given by `λ₀, λ₁` (free), so it has 4 real dimensions.
* **`three_corners`**: for two different corners `a, b` all `|λ_c| ≤ 2√2 · max(|λ_a|, |λ_b|)`. So at most one corner has `|λ_j| < max|λ|/(2√2)`.
* `quad_vanish`: if one quadratic part vanishes, then `a = 0` and `b = 0`.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSimpArgs false

namespace Gap.ParW591

open Complex Gap.ParW590
open scoped ComplexConjugate

/-- The square with centre `m` and first corner `m + u`. -/
noncomputable def sq (m u : ℂ) (j : Fin 4) : ℂ := m + u * I ^ (j : ℕ)

lemma sq_inj {m u : ℂ} (hu : u ≠ 0) : Function.Injective (sq m u) := by
  intro i j h
  have h' : I ^ (i : ℕ) = I ^ (j : ℕ) := mul_left_cancel₀ hu (add_left_cancel h)
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Complex.ext_iff] at h' ⊢ <;> norm_num at h'

/-- The quadratic part of (4.3). -/
noncomputable def quad (a : ℝ) (b : ℂ) (j : Fin 4) (ζ : ℂ) : ℝ := (-1) ^ (j : ℕ) * a * normSq ζ + (b * I ^ (j : ℕ) * ζ ^ 2).re

lemma quad_sol (m u : ℂ) (a : ℝ) (b : ℂ) : Sol (sq m u) (quad a b) := by
  intro α β
  have h : ∀ j, α + β * sq m u j = (α + β * m) + (β * u) * I ^ (j : ℕ) := fun j => by simp only [sq]; ring
  simp only [h]
  generalize α + β * m = A
  generalize β * u = B
  simp only [quad, Fin.sum_univ_four, normSq_apply, pow_succ, pow_zero, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  simp only [one_mul, mul_one, mul_re, mul_im, add_re, add_im, I_re, I_im, one_re, one_im]
  ring

/-- The linear part solves (4.2) if and only if the two linear equations hold. -/
lemma lin_sol (z l : Fin 4 → ℂ) : (∀ α β : ℂ, ∑ j, (conj (l j) * (α + β * z j)).re = 0) ↔ ∑ j, l j = 0 ∧ ∑ j, conj (l j) * z j = 0 := by
  have e : ∀ α β : ℂ, ∑ j, (conj (l j) * (α + β * z j)).re = (conj (∑ j, l j) * α + (∑ j, conj (l j) * z j) * β).re := fun α β => by
    rw [← re_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro h
    have k : ∀ w : ℂ, (∀ α : ℂ, (w * α).re = 0) → w = 0 := fun w hw => by
      have := hw (conj w)
      rw [mul_conj, ofReal_re] at this
      exact normSq_eq_zero.1 this
    refine ⟨?_, k _ fun β => ?_⟩
    · have := k (conj (∑ j, l j)) fun α => by
        have := h α 0
        rwa [e, mul_zero, add_zero] at this
      exact (map_eq_zero _).1 this
    · have := h 0 β
      rwa [e, mul_zero, zero_add] at this
  · rintro ⟨h1, h2⟩ α β
    rw [e, h1, h2]
    simp

/-- The quadratic part: nine evaluations. -/
lemma quad_only {m u : ℂ} (hu : u ≠ 0) {a : Fin 4 → ℝ} {b : Fin 4 → ℂ}
    (H : ∀ α β : ℂ, ∑ j, (a j * normSq (α + β * sq m u j) + (b j * (α + β * sq m u j) ^ 2).re) = 0) :
    ∀ j ζ, a j * normSq ζ + (b j * ζ ^ 2).re = quad (a 0) (b 0) j ζ := by
  have H' : ∀ A B : ℂ, ∑ j : Fin 4, (a j * normSq (A + B * I ^ (j : ℕ)) + (b j * (A + B * I ^ (j : ℕ)) ^ 2).re) = 0 := fun A B => by
    have := H (A - B / u * m) (B / u)
    have h : ∀ j, A - B / u * m + B / u * sq m u j = A + B * I ^ (j : ℕ) := fun j => by simp only [sq]; field_simp; ring
    simpa only [h] using this
  have e1 := H' 1 0
  have e2 := H' I 0
  have e3 := H' (1 + I) 0
  have e4 := H' 0 1
  have e5 := H' 0 (1 + I)
  have e6 := H' 1 1
  have e7 := H' 1 I
  have e8 := H' I 1
  have e9 := H' I I
  simp only [Fin.sum_univ_four, normSq_apply, pow_succ, pow_zero, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    one_mul, mul_one, mul_re, mul_im, add_re, add_im, I_re, I_im, one_re, one_im, zero_re, zero_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
    mul_neg, neg_mul, neg_neg, neg_zero, sub_neg_eq_add] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  have a1 : a 1 = -a 0 := by linarith
  have a2 : a 2 = a 0 := by linarith
  have a3 : a 3 = -a 0 := by linarith
  have b1 : b 1 = b 0 * I := by apply Complex.ext <;> simp <;> linarith
  have b2 : b 2 = -b 0 := by apply Complex.ext <;> simp <;> linarith
  have b3 : b 3 = -b 0 * I := by apply Complex.ext <;> simp <;> linarith
  intro j ζ
  fin_cases j <;> simp [quad, a1, a2, a3, b1, b2, b3, pow_succ]

/-- **All continuous solutions of (4.2).** -/
theorem solutions {m u : ℂ} (hu : u ≠ 0) (p : Fin 4 → ℂ → ℝ) :
    ((∀ j, Continuous (p j)) ∧ Sol (sq m u) p) ↔
      ∃ (c : Fin 4 → ℝ) (l : Fin 4 → ℂ) (a : ℝ) (b : ℂ), ∑ j, c j = 0 ∧ ∑ j, l j = 0 ∧ ∑ j, conj (l j) * sq m u j = 0 ∧
        ∀ j ζ, p j ζ = c j + (conj (l j) * ζ).re + quad a b j ζ := by
  constructor
  · rintro ⟨hc, H⟩
    obtain ⟨l, a, b, h⟩ := degree_le_two (sq_inj hu) hc H
    have T : ∀ (t : ℝ) (α β : ℂ), ∑ j, p j 0 + t * ∑ j, (conj (l j) * (α + β * sq m u j)).re
        + t ^ 2 * ∑ j, (a j * normSq (α + β * sq m u j) + (b j * (α + β * sq m u j) ^ 2).re) = 0 := fun t α β => by
      rw [← H (t * α) (t * β), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h j (t * α + t * β * sq m u j), show (t : ℂ) * α + t * β * sq m u j = t * (α + β * sq m u j) by ring]
      generalize α + β * sq m u j = w
      rw [normSq_mul, normSq_ofReal, show conj (l j) * (t * w) = t * (conj (l j) * w) by ring, show b j * (t * w) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * (b j * w ^ 2) by push_cast; ring,
        re_ofReal_mul, re_ofReal_mul]
      ring
    have t0 := T 0 0 0
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at t0
    have t1 : ∀ α β : ℂ, _ := fun α β => T 1 α β
    have t2 : ∀ α β : ℂ, _ := fun α β => T (-1) α β
    obtain ⟨l1, l2⟩ := (lin_sol (sq m u) l).1 fun α β => by linarith [t1 α β, t2 α β]
    have q := quad_only hu (a := a) (b := b) fun α β => by linarith [t1 α β, t2 α β]
    exact ⟨fun j => p j 0, l, a 0, b 0, t0, l1, l2, fun j ζ => by rw [h j ζ, q]⟩
  · rintro ⟨c, l, a, b, hc, h1, h2, h⟩
    have e : p = fun j ζ => c j + (conj (l j) * ζ).re + quad a b j ζ := by ext j ζ; exact h j ζ
    refine ⟨fun j => ?_, fun α β => ?_⟩
    · rw [e]
      unfold quad
      have : Continuous (normSq : ℂ → ℝ) := continuous_normSq
      fun_prop
    · simp only [h, Finset.sum_add_distrib, hc, zero_add]
      rw [(lin_sol _ _).2 ⟨h1, h2⟩, zero_add]
      exact quad_sol m u a b α β

/-- The two linear equations without the square: `μ_j = λ̄_j`, `Σμ_j = 0`, `Σμ_j i^j = 0`. -/
lemma lin_norm {m u : ℂ} (hu : u ≠ 0) (l : Fin 4 → ℂ) :
    (∑ j, l j = 0 ∧ ∑ j, conj (l j) * sq m u j = 0) ↔ ∑ j, conj (l j) = 0 ∧ ∑ j : Fin 4, conj (l j) * I ^ (j : ℕ) = 0 := by
  have e : ∑ j, conj (l j) * sq m u j = (∑ j, conj (l j)) * m + (∑ j : Fin 4, conj (l j) * I ^ (j : ℕ)) * u := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [sq]; ring
  have e0 : ∑ j, conj (l j) = 0 ↔ ∑ j, l j = 0 := by rw [← map_sum]; exact map_eq_zero _
  rw [e, ← e0]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, zero_mul, zero_add] at h2
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hu⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1, h2]; ring⟩

/-- **The linear part has the free parameters `λ₀, λ₁`** (4 real dimensions). -/
theorem lin_param {m u : ℂ} (hu : u ≠ 0) (l : Fin 4 → ℂ) :
    (∑ j, l j = 0 ∧ ∑ j, conj (l j) * sq m u j = 0) ↔ l 2 = -I * l 0 - (1 + I) * l 1 ∧ l 3 = (I - 1) * l 0 + I * l 1 := by
  rw [lin_norm hu]
  simp only [Fin.sum_univ_four, pow_succ, pow_zero, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, Complex.ext_iff,
    one_mul, mul_one, mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, conj_re, conj_im, I_re, I_im, one_re, one_im, zero_re, zero_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma sq_dist {i j : Fin 4} (h : i ≠ j) : √2 ≤ ‖I ^ (i : ℕ) - I ^ (j : ℕ)‖ ∧ ‖I ^ (i : ℕ) - I ^ (j : ℕ)‖ ≤ 2 := by
  constructor
  · refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [← normSq_eq_norm_sq]
    fin_cases i <;> fin_cases j <;> simp [pow_succ, normSq_apply] at h ⊢ <;> norm_num
  · refine (norm_sub_le _ _).trans ?_
    simp only [norm_pow, norm_I, one_pow]
    norm_num

/-- **At least three corners carry the linear part**: if it is small at two different corners, it is small at all. -/
theorem three_corners {m u : ℂ} (hu : u ≠ 0) {l : Fin 4 → ℂ} (h1 : ∑ j, l j = 0) (h2 : ∑ j, conj (l j) * sq m u j = 0) {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) :
    ‖l c‖ ≤ 2 * √2 * max ‖l a‖ ‖l b‖ := by
  have s2 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have M0 : 0 ≤ max ‖l a‖ ‖l b‖ := (norm_nonneg _).trans (le_max_left _ _)
  have one : max ‖l a‖ ‖l b‖ ≤ 2 * √2 * max ‖l a‖ ‖l b‖ := le_mul_of_one_le_left M0 (by linarith)
  by_cases ca : c = a
  · rw [ca]; exact (le_max_left _ _).trans one
  by_cases cb : c = b
  · rw [cb]; exact (le_max_right _ _).trans one
  obtain ⟨d, da, db, dc, hs⟩ : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ F : Fin 4 → ℂ, ∑ i, F i = F a + F b + F c + F d := by
    have : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b → ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ Finset.univ = {a, b, c, d} := by decide
    obtain ⟨d, da, db, dc, hd⟩ := this a b c hab ca cb
    refine ⟨d, da, db, dc, fun F => ?_⟩
    rw [hd, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simpa using dc.symm
    · simp [Ne.symm cb, db.symm]
    · simp [hab, Ne.symm ca, da.symm]
  obtain ⟨k1, k2⟩ := (lin_norm hu l).1 ⟨h1, h2⟩
  rw [hs] at k1 k2
  have key : conj (l c) * (I ^ (c : ℕ) - I ^ (d : ℕ)) = -(conj (l a) * (I ^ (a : ℕ) - I ^ (d : ℕ))) - conj (l b) * (I ^ (b : ℕ) - I ^ (d : ℕ)) := by
    linear_combination k2 - I ^ (d : ℕ) * k1
  have n := congrArg norm key
  rw [norm_mul, norm_conj] at n
  have n1 : ‖l c‖ * ‖I ^ (c : ℕ) - I ^ (d : ℕ)‖ ≤ ‖l a‖ * 2 + ‖l b‖ * 2 := by
    rw [n]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_conj, norm_conj]
    exact add_le_add (mul_le_mul_of_nonneg_left (sq_dist da.symm).2 (norm_nonneg _)) (mul_le_mul_of_nonneg_left (sq_dist db.symm).2 (norm_nonneg _))
  have n2 : ‖l c‖ * √2 ≤ 4 * max ‖l a‖ ‖l b‖ := by
    linarith [mul_le_mul_of_nonneg_left (sq_dist dc.symm).1 (norm_nonneg (l c)), le_max_left ‖l a‖ ‖l b‖, le_max_right ‖l a‖ ‖l b‖]
  nlinarith

/-- **In the quadratic part no function vanishes unless all do.** -/
theorem quad_vanish {a : ℝ} {b : ℂ} {j : Fin 4} (h : ∀ ζ, quad a b j ζ = 0) : a = 0 ∧ b = 0 := by
  have e1 := h 1
  have e2 := h I
  have e3 := h (1 + I)
  suffices a = 0 ∧ b.re = 0 ∧ b.im = 0 from ⟨this.1, Complex.ext this.2.1 this.2.2⟩
  fin_cases j <;> simp [quad, pow_succ, normSq_apply] at e1 e2 e3 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

end Gap.ParW591

#print axioms Gap.ParW591.solutions
#print axioms Gap.ParW591.lin_param
#print axioms Gap.ParW591.three_corners
#print axioms Gap.ParW591.quad_vanish
