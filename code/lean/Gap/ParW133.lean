import Mathlib

/-!
# ParW133: elementary facts on squares

`IsSq` (four points are the corners of a square, in cyclic order) is used by `ParW641` to `ParW643`. The other facts of this file are not used by a paper; each comes with a known answer or a negative case.

* L1: three corners of a square and the fourth one, its ghost (`ghost_*`).
* L2, Lemma E: the square at a corner where a strand turns back (`lemmaE_*`), when it exists, its uniqueness, and a count for nested turns.
* L3, Lemma P: parallel and concentric strands carry squares (`lemmaP_*`).
* L4, Lemma F: four lines through one point carry no square with one corner on each, if a determinant is not zero (`lemmaF_*`).
* L5: functions with `F(c + w) + F(c + iw) = F(c) + F(c + (1 + i)w)` among the quadratic forms (`flag_*`).
* L6: an alternating sum (`altsum_*`).
* L7: numerical margins for a logarithmic spiral (`margin_*`).
* L9: an intermediate-value step by connectedness (`handover_ivt`).
-/

namespace Gap.ParW133

open Complex Set

noncomputable section

/-! ## L1. Ghost algebra -/

/-- A triple `(a, b, c)` of one sense: `b − c = i (a − c)`; its ghost (fourth corner) is `y = a + b − c`. -/
def Triple (a b c : ℂ) : Prop := b - c = I * (a - c)

theorem ghost_a {a b c : ℂ} (h : Triple a b c) : a = (1 + I) * c - I * b := by
  unfold Triple at h
  linear_combination I * h + (a - c) * I_sq

theorem ghost_y {a b c : ℂ} (h : Triple a b c) : a + b - c = (1 - I) * b + I * c := by
  rw [ghost_a h]; ring

theorem ghost_c {a b c : ℂ} (h : Triple a b c) : c = ((1 - I) * a + (1 + I) * b) / 2 := by
  rw [ghost_a h]
  linear_combination (-(b - c) / 2) * I_sq

theorem ghost_c0 {a b : ℂ} (h : Triple a b 0) : b = I * a := by
  unfold Triple at h; simpa using h

theorem ghost_a0 {b c : ℂ} (h : Triple 0 b c) : b = (1 - I) * c := by
  unfold Triple at h; linear_combination h

theorem ghost_b0 {a c : ℂ} (h : Triple a 0 c) : a = (1 + I) * c := by
  have := ghost_a h; simpa using this

theorem ghost_y0 {a b c : ℂ} (h : Triple a b c) (hy : a + b - c = 0) : b = -I * a := by
  unfold Triple at h
  have hc : c = a + b := by linear_combination -hy
  subst hc
  linear_combination (-I) * h + (b) * I_sq

/-- Known answer: `(1, i, 0)` is a triple with ghost `1 + i`; negative case: `(1, 1, 0)` is not. -/
theorem ghost_known : Triple 1 I 0 ∧ (1 : ℂ) + I - 0 = 1 + I ∧ ¬ Triple 1 1 0 := by
  refine ⟨by simp [Triple], by ring, ?_⟩
  intro h; unfold Triple at h
  have := congrArg Complex.im h; simp at this

/-! ## L2. Lemma E: the square at a corner U-turn -/

/-- The four points of Lemma E, for heights `ha < hc < hb` and abscissa `X`;
`g = hc − ha` is the gap, `t = hb − hc` the height of the turn, `H = hb − ha`. -/
def Ec (X ha hb hc : ℝ) : ℂ := ⟨X - (hb - ha), hc⟩
def Ea (X ha hc : ℝ) : ℂ := ⟨X - (hc - ha), ha⟩
def Eb (X hb hc : ℝ) : ℂ := ⟨X - (hb - hc), hb⟩
def Ey (X ha hb hc : ℝ) : ℂ := ⟨X, hb - (hc - ha)⟩

/-- Lemma E, algebra: `b − c = i (a − c)` and `y = a + b − c`, and `y` has abscissa `X`. -/
theorem lemmaE_square (X ha hb hc : ℝ) :
    Triple (Ea X ha hc) (Eb X hb hc) (Ec X ha hb hc) ∧
    Ea X ha hc + Eb X hb hc - Ec X ha hb hc = Ey X ha hb hc ∧ (Ey X ha hb hc).re = X := by
  refine ⟨?_, ?_, rfl⟩
  · apply Complex.ext <;> simp [Triple, Ea, Eb, Ec]
  · apply Complex.ext <;> simp [Ea, Eb, Ec, Ey] <;> ring

/-- Lemma E, position of `y` on the turn `S = {X} × [hc, hb]`: strictly inside iff `g < t` (for `g > 0`). -/
theorem lemmaE_y_inside {X ha hb hc : ℝ} (hac : ha < hc) :
    (hc < (Ey X ha hb hc).im ∧ (Ey X ha hb hc).im < hb) ↔ hc - ha < hb - hc := by
  simp only [Ey]; constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h; constructor <;> linarith

/-- Closed form: `y ∈ S` iff `g ≤ t`, for `g > 0`. -/
theorem lemmaE_y_mem {X ha hb hc : ℝ} (hac : ha < hc) :
    (hc ≤ (Ey X ha hb hc).im ∧ (Ey X ha hb hc).im ≤ hb) ↔ hc - ha ≤ hb - hc := by
  simp only [Ey]; constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h; constructor <;> linarith

/-- The corners `c, b` lie on their strands `[X − H, X] × {hc}`, `[X − t, X] × {hb}`, `a` at `(X − g, ha)`;
and the square is non-degenerate (`a ≠ c`) when `ha < hc`. -/
theorem lemmaE_on_strands {X ha hb hc : ℝ} (hac : ha < hc) (hcb : hc < hb) :
    (Ec X ha hb hc).im = hc ∧ X - (hb - ha) ≤ (Ec X ha hb hc).re ∧ (Ec X ha hb hc).re ≤ X ∧
    (Eb X hb hc).im = hb ∧ X - (hb - hc) ≤ (Eb X hb hc).re ∧ (Eb X hb hc).re ≤ X ∧
    (Ea X ha hc).im = ha ∧ Ea X ha hc ≠ Ec X ha hb hc := by
  refine ⟨rfl, le_rfl, ?_, rfl, le_rfl, ?_, rfl, ?_⟩
  · simp only [Ec]; linarith
  · simp only [Eb]; linarith
  · intro h; have := congrArg Complex.im h; simp [Ea, Ec] at this; linarith

/-- Uniqueness (the linear system is non-singular at the parallel configuration): any triple with `a, c, b`
on the lines `Im = ha, hc, hb` and ghost on the line `Re = X` is the square of Lemma E. -/
theorem lemmaE_unique {X ha hb hc : ℝ} {a b c : ℂ} (h : Triple a b c)
    (ha' : a.im = ha) (hb' : b.im = hb) (hc' : c.im = hc) (hy : (a + b - c).re = X) :
    a = Ea X ha hc ∧ b = Eb X hb hc ∧ c = Ec X ha hb hc := by
  unfold Triple at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him hy
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp [Ea, Eb, Ec] <;> linarith

/-- Known answer: `X = 10, ha = 0, hc = 1, hb = 5` gives
`c = (5,1), a = (9,0), b = (6,5), y = (10,4)`, with `y` strictly inside the turn. -/
theorem lemmaE_known :
    Ec 10 0 5 1 = ⟨5, 1⟩ ∧ Ea 10 0 1 = ⟨9, 0⟩ ∧ Eb 10 5 1 = ⟨6, 5⟩ ∧ Ey 10 0 5 1 = ⟨10, 4⟩ ∧
    Triple ⟨9, 0⟩ ⟨6, 5⟩ ⟨5, 1⟩ ∧ (1 : ℝ) < 4 ∧ (4 : ℝ) < 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;>
    (try apply Complex.ext) <;> simp [Ec, Ea, Eb, Ey, Triple] <;> norm_num

/-- Negative case: `g > t` (`ha = 0, hc = 3, hb = 4`, `g = 3 > t = 1`): the ghost `(10, 1)` lies below the turn. -/
theorem lemmaE_neg : (Ey 10 0 4 3).im < 3 := by simp [Ey]; norm_num

/-- Boundary case `g = t` (`ha = 0, hc = 2, hb = 4`): `y = (X, hc)` is the lower end of the turn. -/
theorem lemmaE_boundary : (Ey 10 0 4 2).im = 2 := by simp [Ey]; norm_num

/-! ### L2, the geometric count: nested turns without the square of Lemma E -/

/-- Avoiding Lemma E at a turn of height `H` means both outer gaps are `≥ H`; then the enclosing loop has
height `g₁ + H + g₂ ≥ 3H`. -/
theorem avoid_ratio {g₁ g₂ H : ℝ} (h₁ : H ≤ g₁) (h₂ : H ≤ g₂) : 3 * H ≤ g₁ + H + g₂ := by linarith

/-- Heights falling with ratio `≥ 3` sum to at most `(3/2)` times the first (invariant form). -/
theorem ratio3_sum_aux (Hs : ℕ → ℝ) (hrat : ∀ j, 3 * Hs (j + 1) ≤ Hs j) (n : ℕ) :
    ∑ j ∈ Finset.range n, Hs j + (3 / 2) * Hs n ≤ (3 / 2) * Hs 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith [hrat n]

theorem ratio3_sum (Hs : ℕ → ℝ) (hnn : ∀ j, 0 ≤ Hs j) (hrat : ∀ j, 3 * Hs (j + 1) ≤ Hs j) (n : ℕ) :
    ∑ j ∈ Finset.range n, Hs j ≤ (3 / 2) * Hs 0 := by
  linarith [ratio3_sum_aux Hs hrat n, hnn n]

/-- The count from the gaps: if each loop `j + 1` sits inside loop `j` with both gaps `≥` its own height
(Lemma E avoided at every turn), then the loop heights sum to at most `(3/2) H₀`. -/
theorem avoid_light (Hs g₁ g₂ : ℕ → ℝ) (hnn : ∀ j, 0 ≤ Hs j)
    (hnest : ∀ j, Hs j = g₁ j + Hs (j + 1) + g₂ j)
    (hav₁ : ∀ j, Hs (j + 1) ≤ g₁ j) (hav₂ : ∀ j, Hs (j + 1) ≤ g₂ j) (n : ℕ) :
    ∑ j ∈ Finset.range n, Hs j ≤ (3 / 2) * Hs 0 :=
  ratio3_sum Hs hnn (fun j => by rw [hnest j]; exact avoid_ratio (hav₁ j) (hav₂ j)) n

/-- Known answer: `H_j = 3^{-j}` attains the bound in the limit; the first three sum to `13/9 ≤ 3/2`. -/
theorem ratio3_known : ∑ j ∈ Finset.range 3, ((1 : ℝ) / 3) ^ j = 13 / 9 := by
  simp [Finset.sum_range_succ]; norm_num

/-- Negative case: ratio `2` is not enough; `H_j = 2^{-j}` gives `1 + 1/2 + 1/4 = 7/4 > 3/2`. -/
theorem ratio2_neg : (3 / 2 : ℝ) < ∑ j ∈ Finset.range 3, ((1 : ℝ) / 2) ^ j := by
  simp [Finset.sum_range_succ]; norm_num

/-! ## L3. Lemma P: parallel and concentric strands carry squares -/

/-- A square with corners `p₀ p₁ p₂ p₃` in cyclic order: `p₂ − p₁ = i (p₁ − p₀)`, `p₃ = p₀ + p₂ − p₁`,
non-degenerate. -/
def IsSq (p₀ p₁ p₂ p₃ : ℂ) : Prop := p₂ - p₁ = I * (p₁ - p₀) ∧ p₃ = p₀ + p₂ - p₁ ∧ p₀ ≠ p₁

/-- Lemma P (a): two parallel strands `[x₀, x₁] × {h}` and `[x₀, x₁] × {h + d}`, `0 < d ≤ x₁ − x₀`, carry the
square `(x₀, h), (x₀ + d, h), (x₀ + d, h + d), (x₀, h + d)`. -/
theorem lemmaP_a {x₀ x₁ h d : ℝ} (hd : 0 < d) (hdx : d ≤ x₁ - x₀) :
    IsSq ⟨x₀, h⟩ ⟨x₀ + d, h⟩ ⟨x₀ + d, h + d⟩ ⟨x₀, h + d⟩ ∧
    (x₀ ≤ x₀ ∧ x₀ ≤ x₁) ∧ (x₀ ≤ x₀ + d ∧ x₀ + d ≤ x₁) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · intro hh; have := congrArg Complex.re hh; simp at this; linarith

/-- The function of Lemma P (b): `f(s) = √(R₁² − s²/4) − √(R₂² − s²/4) − s`. -/
def fP (R₁ R₂ s : ℝ) : ℝ := Real.sqrt (R₁ ^ 2 - s ^ 2 / 4) - Real.sqrt (R₂ ^ 2 - s ^ 2 / 4) - s

theorem fP_zero {R₁ R₂ : ℝ} (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) : fP R₁ R₂ 0 = R₁ - R₂ := by
  simp [fP, Real.sqrt_sq h₁, Real.sqrt_sq h₂]

theorem fP_end {R₁ R₂ : ℝ} (h₂ : 0 ≤ R₂) : fP R₁ R₂ (2 * R₂) = Real.sqrt (R₁ ^ 2 - R₂ ^ 2) - 2 * R₂ := by
  simp only [fP]
  have : R₂ ^ 2 - (2 * R₂) ^ 2 / 4 = 0 := by ring
  rw [this, Real.sqrt_zero]
  have : R₁ ^ 2 - (2 * R₂) ^ 2 / 4 = R₁ ^ 2 - R₂ ^ 2 := by ring
  rw [this]; ring

/-- The end value is negative exactly when `R₁ < √5 R₂` (for `R₂ < R₁`, `R₂ > 0`). -/
theorem fP_end_neg {R₁ R₂ : ℝ} (h₂ : 0 < R₂) (h12 : R₂ < R₁) (h5 : R₁ < Real.sqrt 5 * R₂) :
    fP R₁ R₂ (2 * R₂) < 0 := by
  rw [fP_end h₂.le]
  have h5' : R₁ ^ 2 < 5 * R₂ ^ 2 := by
    have h0 : 0 ≤ R₁ := by linarith
    have := mul_self_lt_mul_self h0 h5
    have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hs]
  have : Real.sqrt (R₁ ^ 2 - R₂ ^ 2) < 2 * R₂ := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

theorem fP_cont (R₁ R₂ : ℝ) : Continuous (fP R₁ R₂) := by
  unfold fP; fun_prop

/-- Lemma P (b), the root: for `0 < R₂ < R₁ < √5 R₂` there is `s* ∈ (0, 2R₂)` with `f(s*) = 0`. -/
theorem lemmaP_root {R₁ R₂ : ℝ} (h₂ : 0 < R₂) (h12 : R₂ < R₁) (h5 : R₁ < Real.sqrt 5 * R₂) :
    ∃ s ∈ Ioo 0 (2 * R₂), fP R₁ R₂ s = 0 := by
  have hpos : 0 < fP R₁ R₂ 0 := by rw [fP_zero (by linarith) h₂.le]; linarith
  have hneg := fP_end_neg h₂ h12 h5
  obtain ⟨s, hs, hf⟩ := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ 2 * R₂)
    (fP_cont R₁ R₂).continuousOn ⟨hneg, hpos⟩
  exact ⟨s, hs, hf⟩

/-- Lemma P (b), the square: at a root `s` with `0 < s ≤ 2R₂ ≤ 2R₁`, the points `(∓s/2, k₂)`, `(±s/2, k₁)` with
`kᵢ = √(Rᵢ² − s²/4)` form a square with two corners on each circle about `0`. -/
theorem lemmaP_b_square {R₁ R₂ s : ℝ} (h₂ : 0 < R₂) (h12 : R₂ ≤ R₁) (hs : 0 < s) (hs2 : s ≤ 2 * R₂)
    (hf : fP R₁ R₂ s = 0) :
    let k₁ := Real.sqrt (R₁ ^ 2 - s ^ 2 / 4); let k₂ := Real.sqrt (R₂ ^ 2 - s ^ 2 / 4)
    IsSq ⟨-(s / 2), k₂⟩ ⟨s / 2, k₂⟩ ⟨s / 2, k₁⟩ ⟨-(s / 2), k₁⟩ ∧
    Complex.normSq ⟨s / 2, k₂⟩ = R₂ ^ 2 ∧ Complex.normSq ⟨-(s / 2), k₂⟩ = R₂ ^ 2 ∧
    Complex.normSq ⟨s / 2, k₁⟩ = R₁ ^ 2 ∧ Complex.normSq ⟨-(s / 2), k₁⟩ = R₁ ^ 2 := by
  intro k₁ k₂
  have hk : k₁ - k₂ = s := by simp only [fP] at hf; simp only [k₁, k₂]; linarith
  have e2 : 0 ≤ R₂ ^ 2 - s ^ 2 / 4 := by nlinarith
  have e1 : 0 ≤ R₁ ^ 2 - s ^ 2 / 4 := by nlinarith
  have q2 : k₂ * k₂ = R₂ ^ 2 - s ^ 2 / 4 := Real.mul_self_sqrt e2
  have q1 : k₁ * k₁ = R₁ ^ 2 - s ^ 2 / 4 := Real.mul_self_sqrt e1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp <;> linarith
  · apply Complex.ext <;> simp
  · intro hh; have := congrArg Complex.re hh; simp at this; linarith
  all_goals simp [Complex.normSq_apply]; nlinarith

/-- Negative case: equal radii (one circle) leave no root in `(0, 2R]`: `f(s) = −s`. -/
theorem lemmaP_neg {R s : ℝ} (hs : 0 < s) : fP R R s ≠ 0 := by
  simp only [fP]; intro h; linarith

/-! ## L4. Lemma F: a pencil of lines in general position carries no square -/

/-- `z` lies on the line through `0` with unit (or any non-zero) normal `n`: `Re(n̄ z) = 0`. -/
def OnLine (n z : ℂ) : Prop := (starRingEnd ℂ n * z).re = 0

theorem onLine_iff (n z : ℂ) : OnLine n z ↔ n.re * z.re + n.im * z.im = 0 := by
  simp [OnLine]

/-- Elementary 2 × 2 elimination. -/
theorem elim2 {a b c d x y : ℝ} (h₁ : a * x + b * y = 0) (h₂ : c * x + d * y = 0) (hdet : a * d - b * c ≠ 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by linear_combination d * h₁ - b * h₂
  have hy : (a * d - b * c) * y = 0 := by linear_combination a * h₂ - c * h₁
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

/-- Lemma F, two-line case `n₀ = n₂ = n`, `n₁ = n₃ = n'`: the corners `z_k = m + i^k w` lie on `ℓ_k`; if the two lines
are distinct (`Im(n̄ n') ≠ 0`) and not perpendicular (`Re(n̄ n') ≠ 0`), then `m = w = 0`. -/
theorem lemmaF_two {n n' m w : ℂ} (hdist : (starRingEnd ℂ n * n').im ≠ 0)
    (hperp : (starRingEnd ℂ n * n').re ≠ 0)
    (h₀ : OnLine n (m + w)) (h₁ : OnLine n' (m + I * w)) (h₂ : OnLine n (m - w))
    (h₃ : OnLine n' (m - I * w)) : m = 0 ∧ w = 0 := by
  rw [onLine_iff] at h₀ h₁ h₂ h₃
  simp at h₀ h₁ h₂ h₃ hdist hperp
  have hm := elim2 (a := n.re) (b := n.im) (c := n'.re) (d := n'.im) (x := m.re) (y := m.im)
    (by linarith) (by linarith) (by intro h; apply hdist; linarith)
  have hw := elim2 (a := n.re) (b := n.im) (c := n'.im) (d := -n'.re) (x := w.re) (y := w.im)
    (by linarith) (by linarith) (by intro h; apply hperp; linarith)
  exact ⟨Complex.ext (by simp [hm.1]) (by simp [hm.2]), Complex.ext (by simp [hw.1]) (by simp [hw.2])⟩

/-- Negative case: perpendicular lines (`n = 1`, `n' = i`, the cross `Re z = 0`, `Im z = 0`) carry the squares
`m = 0`, `w = i r`, corners `i r, −r, −i r, r`. -/
theorem lemmaF_perp_neg (r : ℝ) :
    OnLine 1 (0 + I * r) ∧ OnLine I (0 + I * (I * r)) ∧ OnLine 1 (0 - I * r) ∧ OnLine I (0 - I * (I * r)) := by
  simp [OnLine]

/-- Negative case: one line twice (`n = n'`) has the degenerate solutions `m` on the line, `w = 0`. -/
theorem lemmaF_same_neg : OnLine 1 (I + 0) ∧ OnLine 1 (I + I * 0) ∧ OnLine 1 (I - 0) ∧ OnLine 1 (I - I * 0) := by
  simp [OnLine]

/-- Lemma F, adjacent case: `n₀ = n₁ = 1`, `n₂ = n₃ = (cos θ, sin θ)`, `sin θ ≠ 0` ⟹ `m = w = 0`. -/
theorem lemmaF_adjacent {cθ sθ : ℝ} {m w : ℂ} (hs : sθ ≠ 0)
    (h₀ : OnLine 1 (m + w)) (h₁ : OnLine 1 (m + I * w)) (h₂ : OnLine ⟨cθ, sθ⟩ (m - w))
    (h₃ : OnLine ⟨cθ, sθ⟩ (m - I * w)) : m = 0 ∧ w = 0 := by
  rw [onLine_iff] at h₀ h₁ h₂ h₃
  simp at h₀ h₁ h₂ h₃
  have hm1 : sθ * (2 * m.re) = 0 := by
    linear_combination h₃ - h₂ - cθ * h₀ + cθ * h₁ + sθ * h₀ + sθ * h₁
  have hm1' : m.re = 0 := by
    rcases mul_eq_zero.mp hm1 with h | h
    · exact absurd h hs
    · linarith
  have hm2 : sθ * m.im = 0 := by
    linear_combination h₂ + cθ * h₀ - sθ * h₁ + (sθ - 2 * cθ) * hm1'
  have hm2' : m.im = 0 := (mul_eq_zero.mp hm2).resolve_left hs
  refine ⟨Complex.ext (by simp [hm1']) (by simp [hm2']), Complex.ext ?_ ?_⟩
  · simp; linarith
  · simp; linarith


/-! ### L4, the general pencil: the 4 × 4 determinant -/

/-- The real matrix of Lemma F in the unknowns `(m.re, m.im, w.re, w.im)`, normals `n_k = (p k, q k)`;
row `k` is the equation `Re(n̄_k (m + i^k w)) = 0`. -/
def MF (p q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0, q 0, p 0, q 0;
     p 1, q 1, q 1, -p 1;
     p 2, q 2, -p 2, -q 2;
     p 3, q 3, -q 3, p 3]

/-- The four incidences `z_k = m + i^k w ∈ ℓ_k` are the linear system `MF *ᵥ (m, w) = 0`. -/
theorem lemmaF_system (n : Fin 4 → ℂ) (m w : ℂ)
    (h : ∀ k : Fin 4, OnLine (n k) (m + I ^ (k : ℕ) * w)) :
    Matrix.mulVec (MF (fun k => (n k).re) (fun k => (n k).im)) ![m.re, m.im, w.re, w.im] = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [onLine_iff] at h0 h1 h2 h3
  simp [pow_succ] at h0 h1 h2 h3
  ext k; fin_cases k <;>
    simp [MF, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- Lemma F, general form: if `Δ(n) := det MF ≠ 0`, the only square-like solution is `m = w = 0`. -/
theorem lemmaF_det (n : Fin 4 → ℂ) (m w : ℂ)
    (hdet : (MF (fun k => (n k).re) (fun k => (n k).im)).det ≠ 0)
    (h : ∀ k : Fin 4, OnLine (n k) (m + I ^ (k : ℕ) * w)) : m = 0 ∧ w = 0 := by
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet (lemmaF_system n m w h)
  have e0 := congrFun hv 0; have e1 := congrFun hv 1; have e2 := congrFun hv 2; have e3 := congrFun hv 3
  simp at e0 e1 e2 e3
  exact ⟨Complex.ext (by simp [e0]) (by simp [e1]), Complex.ext (by simp [e2]) (by simp [e3])⟩

/-- `Δ` is not identically zero (known answer): at `n₀ = n₂ = 1`, `n₁ = n₃ = 1 + i` (two lines at `45°`), `Δ = −4`. -/
theorem lemmaF_det_known : (MF ![1, 1, 1, 1] ![0, 1, 0, 1]).det = -4 := by
  simp [MF, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num

/-- Negative case: at the perpendicular cross `n₀ = n₂ = 1`, `n₁ = n₃ = i`, `Δ = 0` (it carries squares). -/
theorem lemmaF_det_perp : (MF ![1, 0, 1, 0] ![0, 1, 0, 1]).det = 0 := by
  simp [MF, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]


/-! ## L5. The flag identity and quadratic forms -/

/-- A symmetric form `H = [[a, b], [b, d]]` with `H(w, Jw) = 0` for all `w` (`J` the rotation by `π/2`) is
`a · I`: `b = 0` and `a = d`. -/
theorem flag_hessian {a b d : ℝ}
    (h : ∀ w₁ w₂ : ℝ, w₁ * (a * (-w₂) + b * w₁) + w₂ * (b * (-w₂) + d * w₁) = 0) : b = 0 ∧ a = d := by
  have h1 := h 1 0; have h2 := h 1 1
  constructor <;> nlinarith

/-- The flag identity `F(c + w) + F(c + iw) = F(c) + F(c + (1 + i)w)`. -/
def FlagId (F : ℂ → ℝ) : Prop := ∀ c w : ℂ, F (c + w) + F (c + I * w) = F c + F (c + (1 + I) * w)

/-- `α|z|² + affine` satisfies the flag identity. -/
theorem flag_affine_ok (α β₁ β₂ γ : ℝ) :
    FlagId (fun z => α * Complex.normSq z + β₁ * z.re + β₂ * z.im + γ) := by
  intro c w; simp [Complex.normSq_apply]; ring

/-- A quadratic form `A x² + 2B xy + D y²` satisfies the flag identity iff `B = 0` and `A = D`. -/
theorem flag_quadratic (A B D : ℝ) :
    FlagId (fun z => A * z.re ^ 2 + 2 * B * z.re * z.im + D * z.im ^ 2) ↔ B = 0 ∧ A = D := by
  constructor
  · intro h
    have h1 := h 0 1; have h2 := h 0 (1 + I)
    simp at h1 h2; norm_num at h1 h2
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩ c w; simp; ring

/-- Negative case: `F = x²` violates it at `c = 0`, `w = 1 + i` (`2 ≠ 0`). -/
theorem flag_neg_re2 : ¬ FlagId (fun z => z.re ^ 2) := by
  intro h; have := h 0 (1 + I); simp at this

/-! ## L6. An alternating sum -/

theorem altsum_odd (N : ℕ) : ∑ k ∈ Finset.range (2 * N + 1), (-1 : ℤ) ^ k = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h2 : (-1 : ℤ) ^ (2 * N) = 1 := by rw [pow_mul]; simp
    simp only [pow_succ, h2]; ring

/-- `Σ_{j = j₀}^{4T − j₀} (−1)^j = (−1)^{j₀}` for `j₀ ≤ 2T`. -/
theorem altsum (T j₀ : ℕ) (h : j₀ ≤ 2 * T) :
    ∑ j ∈ Finset.Icc j₀ (4 * T - j₀), (-1 : ℤ) ^ j = (-1) ^ j₀ := by
  have hI : Finset.Icc j₀ (4 * T - j₀) = Finset.Ico j₀ (4 * T - j₀ + 1) := rfl
  rw [hI, Finset.sum_Ico_eq_sum_range]
  have hn : 4 * T - j₀ + 1 - j₀ = 2 * (2 * T - j₀) + 1 := by omega
  rw [hn]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, altsum_odd, mul_one]

/-- Known answer: `T = 1, j₀ = 1`: `−1 + 1 − 1 = −1`. -/
theorem altsum_known : ∑ j ∈ Finset.Icc 1 3, (-1 : ℤ) ^ j = -1 := by decide

/-- Negative case: `j₀ > 2T` (`T = 1, j₀ = 3`): the range is empty and the sum is `0 ≠ (−1)³`. -/
theorem altsum_neg : ∑ j ∈ Finset.Icc 3 (4 * 1 - 3), (-1 : ℤ) ^ j ≠ (-1) ^ 3 := by decide

/-! ## L9. An intermediate-value step by connectedness -/

/-- On a preconnected set `S` (no path needed): `d₁` continuous on `S`, `d₁ ≥ C/2` somewhere, `d₁ ≤ C/2`
somewhere, `d₁ + d₂ ≥ C` on `S` ⟹ some `x ∈ S` has `d₁ x = C/2` and `d₂ x ≥ C/2`. -/
theorem handover_ivt {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {d₁ d₂ : X → ℝ} (hc : ContinuousOn d₁ S) {C : ℝ} {p q : X} (hp : p ∈ S) (hq : q ∈ S)
    (hp1 : C / 2 ≤ d₁ p) (hq1 : d₁ q ≤ C / 2) (hsum : ∀ x ∈ S, C ≤ d₁ x + d₂ x) :
    ∃ x ∈ S, d₁ x = C / 2 ∧ C / 2 ≤ d₂ x := by
  obtain ⟨x, hx, hfx⟩ := hS.intermediate_value hq hp hc ⟨hq1, hp1⟩
  exact ⟨x, hx, hfx, by linarith [hsum x hx]⟩

/-- The same on `[0, 1]`: `d₁(0) ≥ C ≥ 0`, `d₁(1) = 0`. -/
theorem handover_unit {d₁ d₂ : ℝ → ℝ} (hc : ContinuousOn d₁ (Icc 0 1)) {C : ℝ} (hC : 0 ≤ C)
    (h0 : C ≤ d₁ 0) (h1 : d₁ 1 = 0) (hsum : ∀ x ∈ Icc (0 : ℝ) 1, C ≤ d₁ x + d₂ x) :
    ∃ x ∈ Icc (0 : ℝ) 1, d₁ x = C / 2 ∧ C / 2 ≤ d₂ x :=
  handover_ivt (p := 0) (q := 1) isPreconnected_Icc hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (by linarith) (by rw [h1]; linarith) hsum

/-- Negative case: on the disconnected `S = {0, 1}`, `d₁ x = 1 − x` (continuous) never equals `1/2`. -/
theorem handover_neg : ¬ ∃ x ∈ ({0, 1} : Set ℝ), (1 - x) = 1 / 2 := by
  rintro ⟨x, hx, h⟩
  rcases hx with rfl | rfl <;> norm_num at h


/-! ## L7. Numerical margins for the logarithmic spiral with `ϰ₀ = 0.204`, `φ₀ = π + 1/10` -/

/-- `x` is at least `δ` from every point of `2πℤ` when it lies in `[2πk₀ + δ, 2π(k₀ + 1) − δ]`. -/
theorem gap_mod (k₀ : ℤ) {δ x : ℝ} (hδ : 0 ≤ δ) (h₁ : 2 * Real.pi * k₀ + δ ≤ x) (h₂ : x ≤ 2 * Real.pi * (k₀ + 1) - δ) :
    ∀ k : ℤ, δ ≤ |x - 2 * Real.pi * k| := by
  intro k
  have hp := Real.pi_pos
  rcases le_or_gt k k₀ with hk | hk
  · have hk' : (k : ℝ) ≤ k₀ := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤ 2 * Real.pi)
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hk' : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hk
    have := mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤ 2 * Real.pi)
    rw [abs_of_nonpos (by linarith)]; linarith

/-- `|t| = ln √2 / ϰ₀`. -/
def Lt : ℝ := Real.log (Real.sqrt 2) / (204 / 1000)

theorem Lt_eq : Lt = Real.log 2 * (1000 / 408) := by
  unfold Lt; rw [Real.log_sqrt (by norm_num)]; ring

/-- Known answer: `|t| ∈ (1.6987, 1.6991)`; sharper, `(1.698889, 1.698891)`. -/
theorem Lt_bounds : 1.698889 < Lt ∧ Lt < 1.698891 := by
  rw [Lt_eq]; constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The margin for `λ = 1 ± i` and `(1 ± i)/2`: for `t = ∓ ln√2/ϰ₀`, none of `t, t + φ₀, t − φ₀` is within
`0.557` of `±π/4` modulo `2π`. -/
theorem margin_sqrt2 : ∀ t ∈ ({-Lt, Lt} : Set ℝ),
    ∀ v ∈ ({t, t + (Real.pi + 1 / 10), t - (Real.pi + 1 / 10)} : Set ℝ),
    ∀ u ∈ ({Real.pi / 4, -(Real.pi / 4)} : Set ℝ),
    ∀ k : ℤ, 557 / 1000 ≤ |v - u - 2 * Real.pi * k| := by
  have hL := Lt_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  intro t ht v hv u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hv hu
  rcases ht with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl <;>
    first
    | exact gap_mod (-1) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    | exact gap_mod 0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

/-- The margin for `λ = ±i`: `t = 0`, and none of `0, ±φ₀` is within `1.4` of `±π/2` modulo `2π`. -/
theorem margin_i : ∀ v ∈ ({0, Real.pi + 1 / 10, -(Real.pi + 1 / 10)} : Set ℝ),
    ∀ u ∈ ({Real.pi / 2, -(Real.pi / 2)} : Set ℝ),
    ∀ k : ℤ, 14 / 10 ≤ |v - u - 2 * Real.pi * k| := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  intro v hv u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hu
  rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl <;>
    first
    | exact gap_mod (-1) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    | exact gap_mod 0 (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

/-- Negative case (sharpness): the gap `0.557` cannot be raised to `0.558`; for `t = −|t|`, `v = t − φ₀`,
`u = π/4`, `k = −1`: `|v − u + 2π| < 0.558`. -/
theorem margin_sharp :
    |(-Lt - (Real.pi + 1 / 10)) - Real.pi / 4 - 2 * Real.pi * ((-1 : ℤ) : ℝ)| < 558 / 1000 := by
  have hL := Lt_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  push_cast
  rw [abs_lt]; constructor <;> linarith

end

/-! ## Axioms (all theorems of this file) -/

#print axioms Gap.ParW133.ghost_a
#print axioms Gap.ParW133.ghost_y
#print axioms Gap.ParW133.ghost_c
#print axioms Gap.ParW133.ghost_c0
#print axioms Gap.ParW133.ghost_a0
#print axioms Gap.ParW133.ghost_b0
#print axioms Gap.ParW133.ghost_y0
#print axioms Gap.ParW133.ghost_known
#print axioms Gap.ParW133.lemmaE_square
#print axioms Gap.ParW133.lemmaE_y_inside
#print axioms Gap.ParW133.lemmaE_y_mem
#print axioms Gap.ParW133.lemmaE_on_strands
#print axioms Gap.ParW133.lemmaE_unique
#print axioms Gap.ParW133.lemmaE_known
#print axioms Gap.ParW133.lemmaE_neg
#print axioms Gap.ParW133.lemmaE_boundary
#print axioms Gap.ParW133.avoid_ratio
#print axioms Gap.ParW133.ratio3_sum_aux
#print axioms Gap.ParW133.ratio3_sum
#print axioms Gap.ParW133.avoid_light
#print axioms Gap.ParW133.ratio3_known
#print axioms Gap.ParW133.ratio2_neg
#print axioms Gap.ParW133.lemmaP_a
#print axioms Gap.ParW133.fP_zero
#print axioms Gap.ParW133.fP_end
#print axioms Gap.ParW133.fP_end_neg
#print axioms Gap.ParW133.fP_cont
#print axioms Gap.ParW133.lemmaP_root
#print axioms Gap.ParW133.lemmaP_b_square
#print axioms Gap.ParW133.lemmaP_neg
#print axioms Gap.ParW133.onLine_iff
#print axioms Gap.ParW133.elim2
#print axioms Gap.ParW133.lemmaF_two
#print axioms Gap.ParW133.lemmaF_perp_neg
#print axioms Gap.ParW133.lemmaF_same_neg
#print axioms Gap.ParW133.lemmaF_adjacent
#print axioms Gap.ParW133.lemmaF_system
#print axioms Gap.ParW133.lemmaF_det
#print axioms Gap.ParW133.lemmaF_det_known
#print axioms Gap.ParW133.lemmaF_det_perp
#print axioms Gap.ParW133.flag_hessian
#print axioms Gap.ParW133.flag_affine_ok
#print axioms Gap.ParW133.flag_quadratic
#print axioms Gap.ParW133.flag_neg_re2
#print axioms Gap.ParW133.altsum_odd
#print axioms Gap.ParW133.altsum
#print axioms Gap.ParW133.altsum_known
#print axioms Gap.ParW133.altsum_neg
#print axioms Gap.ParW133.handover_ivt
#print axioms Gap.ParW133.handover_unit
#print axioms Gap.ParW133.handover_neg
#print axioms Gap.ParW133.gap_mod
#print axioms Gap.ParW133.Lt_eq
#print axioms Gap.ParW133.Lt_bounds
#print axioms Gap.ParW133.margin_sqrt2
#print axioms Gap.ParW133.margin_i
#print axioms Gap.ParW133.margin_sharp

end Gap.ParW133
