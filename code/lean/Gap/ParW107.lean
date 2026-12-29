import Mathlib
import Gap.ParW99

/-!
# ParW107: the hypotheses of Theorem L (ParW105) for `f_a = Σ aⁿ tri₄(3ⁿx)` at `a = 1/3`

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Uses `Gap.ParW99.tri4` and `Gap.ParW99.fA` (`f_a x = ∑' n, aⁿ tri₄(3ⁿ x)`).

* Part A: `f_a` is continuous; `|f_a| ≤ 1/(1−a)`; the symmetries `f(2−τ) = f(τ)`, `f(2+τ) = f(4−τ) = −f(τ)`, `f(0) = f(2) = f(4) = 0`; `f_a(τ) = k_n τ + aⁿ f_a(3ⁿτ)` on `|τ| ≤ 3^{1−n}` and `|f_a(τ) − k_n τ| ≤ aⁿ/(1−a)`.
* Part B: the hypotheses `(L1)`, `(L2)` and the *cliff form*: bounds on zones near the ends of the windows imply them.
* Part C: `a = 1/3`, hill `[0, 2]`, valley `[2, 4]`, bands of length `t₁ = 3^{1−n}`, `t₂ = t₁/2`: `K_A, K_B ≥ t₁(n/4 − 1)`, hence `(L1)` with margin `≥ t₁(n/4 − 2)` and `(L2)` with margin `≥ t₁(n/2 − 11/2)`, for every `n ≥ 12`; an explicit `d`; the case `n = 12`.
* Part D: examples and cases in which the hypotheses fail. Part E: the same bands for some `a > 1/3`.
* Part F: elementary inequalities for differences of potentials, and the linear algebra of the triples `b − c = i(a − c)`.
-/

namespace Gap.ParW107

open Set Gap.ParW99

/-! ## Part A: `tri₄`, `f_a`, continuity, symmetries, the band estimate -/

section PartA

theorem tri4_abs_le (t : ℝ) : |tri4 t| ≤ 1 := by
  unfold tri4
  have h0 := Int.fract_nonneg ((t - 1) / 4); have h1 := Int.fract_lt_one ((t - 1) / 4)
  have : |4 * Int.fract ((t - 1) / 4) - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_le]; constructor
  · have := abs_nonneg (4 * Int.fract ((t - 1) / 4) - 2); linarith
  · linarith

theorem tri4_add_four (t : ℝ) : tri4 (t + 4) = tri4 t := by
  have := tri4_periodic t 1; norm_num at this; exact this

/-- `tri₄(t) = t` on `[−1, 1]`. -/
theorem tri4_id {t : ℝ} (h : |t| ≤ 1) : tri4 t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 t with h0 | h0
  · exact tri4_piece1 h0 h2
  · rw [← tri4_add_four, tri4_piece3 (by linarith) (by linarith)]; ring

/-- `tri₄` is odd. -/
theorem tri4_neg (t : ℝ) : tri4 (-t) = -tri4 t := by
  set k := ⌊(t + 1) / 4⌋ with hk
  have hk1 : (k : ℝ) ≤ (t + 1) / 4 := Int.floor_le _
  have hk2 : (t + 1) / 4 < k + 1 := Int.lt_floor_add_one _
  have ht : tri4 t = tri4 (t - 4 * k) := by
    rw [← tri4_periodic (t - 4 * k) k]; congr 1; ring
  rcases le_total (t - 4 * k) 1 with h | h
  · have hm : tri4 (-t) = tri4 (-(t - 4 * k)) := by
      rw [← tri4_periodic (-(t - 4 * k)) (-k)]; congr 1; push_cast; ring
    rw [hm, ht, tri4_id (abs_le.2 ⟨by linarith, h⟩), tri4_id (abs_le.2 ⟨by linarith, by linarith⟩)]
  · have hm : tri4 (-t) = tri4 (4 - (t - 4 * k)) := by
      rw [← tri4_periodic (4 - (t - 4 * k)) (-k - 1)]; congr 1; push_cast; ring
    rw [hm, ht, tri4_piece2 (by linarith) (by linarith), tri4_piece2 h (by linarith)]; ring

/-- `tri₄(y + 2) = −tri₄(y)`. -/
theorem tri4_add_two (y : ℝ) : tri4 (y + 2) = -tri4 y := by
  have := tri4_even_one (1 + y)
  rw [show 1 + (1 + y) = y + 2 by ring, show 1 - (1 + y) = -y by ring] at this
  rw [this, tri4_neg]

theorem three_pow_odd (j : ℕ) : ∃ m : ℤ, (3 : ℝ) ^ j = 2 * m + 1 := by
  obtain ⟨m, hm⟩ := (by decide : Odd (3 : ℤ)).pow (n := j)
  exact ⟨m, by exact_mod_cast hm⟩

/-- `tri₄(y + 2·3ʲ) = −tri₄(y)`. -/
theorem tri4_add_two_pow (y : ℝ) (j : ℕ) : tri4 (y + 2 * 3 ^ j) = -tri4 y := by
  obtain ⟨m, hm⟩ := three_pow_odd j
  rw [hm, ← tri4_add_two, ← tri4_periodic (y + 2) m]; congr 1; ring

/-- `tri₄` is continuous (`u ↦ |4u − 2| − 1` agrees at `0` and `1`, composed with `Int.fract`). -/
theorem tri4_continuous : Continuous tri4 := by
  have h : Continuous ((fun u : ℝ => |4 * u - 2| - 1) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have : tri4 = ((fun u : ℝ => |4 * u - 2| - 1) ∘ Int.fract) ∘ (fun t : ℝ => (t - 1) / 4) := by
    funext t; rfl
  rw [this]; exact h.comp (by fun_prop)

theorem fA_summable {a : ℝ} (ha : |a| < 1) (x : ℝ) : Summable (fun n : ℕ => a ^ n * tri4 (3 ^ n * x)) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg a) ha) (fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (tri4_abs_le _))

/-- `f_a` is continuous for `|a| < 1` (uniform limit, Weierstrass M-test). Theorem L needs a continuous leaf. -/
theorem fA_continuous {a : ℝ} (ha : |a| < 1) : Continuous (fA a) := by
  unfold fA
  refine continuous_tsum (f := fun (n : ℕ) (x : ℝ) => a ^ n * tri4 (3 ^ n * x))
    (fun n => by have := tri4_continuous; fun_prop)
    (summable_geometric_of_lt_one (abs_nonneg a) ha) (fun n x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (tri4_abs_le _)

/-- `|f_a| ≤ 1/(1 − a)` for `0 ≤ a < 1`; at `a = 1/3` this is `|f_{1/3}| ≤ 3/2`. -/
theorem fA_abs_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (x : ℝ) : |fA a x| ≤ 1 / (1 - a) := by
  unfold fA
  have hs := hasSum_geometric_of_lt_one h0 h1
  rw [← one_div] at hs
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (by positivity) (tri4_abs_le _)

theorem fA_neg (a x : ℝ) : fA a (-x) = -fA a x := by
  unfold fA; rw [← tsum_neg]; congr 1; funext n; rw [mul_neg, tri4_neg, mul_neg]

theorem fA_add_two (a x : ℝ) : fA a (x + 2) = -fA a x := by
  unfold fA; rw [← tsum_neg]; congr 1; funext n
  rw [mul_add, show (3 : ℝ) ^ n * 2 = 2 * 3 ^ n by ring, tri4_add_two_pow, mul_neg]

theorem fA_zero (a : ℝ) : fA a 0 = 0 := by
  have := fA_neg a 0; rw [neg_zero] at this; linarith

/-- **(F1)** the band symmetries (every `a`). -/
theorem fA_two_sub (a τ : ℝ) : fA a (2 - τ) = fA a τ := by
  have := fA_mirror a (k := 1) (by decide) τ; push_cast at this; simpa using this

theorem fA_two_add (a τ : ℝ) : fA a (2 + τ) = -fA a τ := by rw [add_comm, fA_add_two]

theorem fA_four_sub (a τ : ℝ) : fA a (4 - τ) = -fA a τ := by
  rw [show (4 : ℝ) - τ = (2 - τ) + 2 by ring, fA_add_two, fA_two_sub]

theorem fA_two (a : ℝ) : fA a 2 = 0 := by
  have := fA_two_sub a 0; rw [sub_zero, fA_zero] at this; exact this

theorem fA_four (a : ℝ) : fA a 4 = 0 := by
  have := fA_four_sub a 0; rw [sub_zero, fA_zero, neg_zero] at this; exact this

/-- The split `f_a(x) = Σ_{k<n} aᵏ tri₄(3ᵏx) + aⁿ f_a(3ⁿx)`. -/
theorem fA_split {a : ℝ} (ha : |a| < 1) (n : ℕ) (x : ℝ) :
    fA a x = ∑ k ∈ Finset.range n, a ^ k * tri4 (3 ^ k * x) + a ^ n * fA a (3 ^ n * x) := by
  unfold fA
  rw [← (fA_summable ha x).sum_add_tsum_nat_add n]
  congr 1
  rw [← tsum_mul_left]; congr 1; funext i
  rw [pow_add, pow_add, mul_assoc ((3 : ℝ) ^ i)]; ring

/-- `k_n = Σ_{k<n} (3a)ᵏ`. -/
def kn (a : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, (3 * a) ^ k

theorem kn_third (n : ℕ) : kn (1 / 3) n = n := by
  unfold kn; norm_num

theorem kn_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ kn a n :=
  Finset.sum_nonneg fun k _ => by positivity

/-- **(F2)** `f_a(x) = k_n x + aⁿ f_a(3ⁿx)` for `3ⁿ|x| ≤ 3`. -/
theorem fA_rescale {a : ℝ} (ha : |a| < 1) (n : ℕ) {x : ℝ} (hx : 3 ^ n * |x| ≤ 3) :
    fA a x = kn a n * x + a ^ n * fA a (3 ^ n * x) := by
  rw [fA_split ha n x]; congr 1
  unfold kn; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k + 1 ≤ n := Finset.mem_range.1 hk
  have hp : (3 : ℝ) ^ (k + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hkn
  have hlin : |(3 : ℝ) ^ k * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have : (3 : ℝ) ^ (k + 1) * |x| ≤ 3 ^ n * |x| := mul_le_mul_of_nonneg_right hp (abs_nonneg x)
    rw [pow_succ] at this; nlinarith [abs_nonneg x]
  rw [tri4_id hlin, mul_pow]; ring

/-- **The band (tail) estimate**: `|f_a(τ) − k_n τ| ≤ aⁿ/(1 − a)` on `3ⁿ|τ| ≤ 3`, `0 ≤ a < 1`. -/
theorem fA_band {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (n : ℕ) {τ : ℝ} (hτ : 3 ^ n * |τ| ≤ 3) :
    |fA a τ - kn a n * τ| ≤ a ^ n / (1 - a) := by
  rw [fA_rescale (by rw [abs_of_nonneg h0]; exact h1) n hτ, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (pow_nonneg h0 n), div_eq_mul_one_div (a ^ n)]
  exact mul_le_mul_of_nonneg_left (fA_abs_le h0 h1 _) (pow_nonneg h0 n)

/-- At `a = 1/3`: `|f_{1/3}(τ) − nτ| ≤ (3/2)·3⁻ⁿ = t₁/2` with `t₁ = 3/3ⁿ = 3^{1−n}`, for `0 ≤ τ ≤ t₁`. -/
theorem f3_band (n : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 3 / 3 ^ n) :
    |fA (1 / 3) τ - n * τ| ≤ (3 / 3 ^ n) / 2 := by
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  have hτ : 3 ^ n * |τ| ≤ 3 := by
    rw [abs_of_nonneg h0]; rw [le_div_iff₀ hp] at h1; linarith
  have := fA_band (a := 1 / 3) (by norm_num) (by norm_num) n hτ
  rw [kn_third] at this
  convert this using 1
  rw [div_pow, one_pow]; field_simp; ring

end PartA

/-! ## Part B: Theorem L's hypotheses (L1), (L2) and the cliff form

Theorem L is in `ParW105`. Its steps (1)–(3) and the boundary of the
splitting homotopy are formalised in `Gap.ParW105` (`HypL1`, `faces`, `fibre_s1`, `fibre_s2`, `split_boundary`,
`planar_exists`), which consume exactly the hypotheses below: `HypL1` here has the same fields as `ParW105.HypL1`, and
the four pointwise `lo`/`hi` bounds of `CliffOut` are the hypotheses `hhiA hloB hloA hhiB` of `ParW105.split_boundary`.
Conventions: `A = [a₁, a₁ + w_A]` (valley), `B = [b₁, b₁ + w_B]` (hill), `0 < s₁ < s₂`, `λ = (w_A + w_B)/2 − s₁`. -/

section PartB

/-- `lo_X(s) = min over x ∈ [x₁, x₂ − s] of max(f x, f(x + s))` (as in `ParW105.loX`). -/
noncomputable def loX (f : ℝ → ℝ) (x₁ x₂ s : ℝ) : ℝ :=
  sInf ((fun x => max (f x) (f (x + s))) '' Icc x₁ (x₂ - s))

/-- `hi_X(s) = max over x ∈ [x₁, x₂ − s] of min(f x, f(x + s))` (as in `ParW105.hiX`). -/
noncomputable def hiX (f : ℝ → ℝ) (x₁ x₂ s : ℝ) : ℝ :=
  sSup ((fun x => min (f x) (f (x + s))) '' Icc x₁ (x₂ - s))

/-- **(L1)**, pointwise strict form (same fields as `ParW105.HypL1`). -/
structure HypL1 (f : ℝ → ℝ) (a₁ wA b₁ wB s₁ s₂ lam : ℝ) : Prop where
  A1 : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), f x < f a₁ - lam
  A2 : ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x < f (a₁ + wA) - lam
  B1 : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), f b₁ + lam < f x
  B2 : ∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), f (b₁ + wB) + lam < f x

/-- **(L1) with margin `m`**: every one of the four differences exceeds `λ` by at least `m`. -/
structure HypL1m (f : ℝ → ℝ) (a₁ wA b₁ wB s₁ s₂ lam m : ℝ) : Prop where
  A1 : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), f x ≤ f a₁ - lam - m
  A2 : ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x ≤ f (a₁ + wA) - lam - m
  B1 : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), f b₁ + lam + m ≤ f x
  B2 : ∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), f (b₁ + wB) + lam + m ≤ f x

theorem HypL1m.toHypL1 {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam m : ℝ} (h : HypL1m f a₁ wA b₁ wB s₁ s₂ lam m)
    (hm : 0 < m) : HypL1 f a₁ wA b₁ wB s₁ s₂ lam :=
  ⟨fun x hx => by linarith [h.A1 x hx], fun x hx => by linarith [h.A2 x hx],
    fun x hx => by linarith [h.B1 x hx], fun x hx => by linarith [h.B2 x hx]⟩

/-- **(L1) with maxima and minima**, with margin: `f(a₁) − max_{[a₁+s₁, a₁+s₂]} f ≥ λ + m`, etc. (`sSup`/`sInf` of
the image; no continuity needed for this direction). -/
theorem HypL1m.maxForm {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam m : ℝ} (h : HypL1m f a₁ wA b₁ wB s₁ s₂ lam m)
    (hs : s₁ ≤ s₂) :
    lam + m ≤ f a₁ - sSup (f '' Icc (a₁ + s₁) (a₁ + s₂)) ∧
      lam + m ≤ f (a₁ + wA) - sSup (f '' Icc (a₁ + wA - s₂) (a₁ + wA - s₁)) ∧
      lam + m ≤ sInf (f '' Icc (b₁ + s₁) (b₁ + s₂)) - f b₁ ∧
      lam + m ≤ sInf (f '' Icc (b₁ + wB - s₂) (b₁ + wB - s₁)) - f (b₁ + wB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := csSup_le ((Set.nonempty_Icc.2 (show a₁ + s₁ ≤ a₁ + s₂ by linarith)).image f)
      (by rintro _ ⟨x, hx, rfl⟩; exact h.A1 x hx); linarith
  · have := csSup_le ((Set.nonempty_Icc.2 (show a₁ + wA - s₂ ≤ a₁ + wA - s₁ by linarith)).image f)
      (by rintro _ ⟨x, hx, rfl⟩; exact h.A2 x hx); linarith
  · have := le_csInf ((Set.nonempty_Icc.2 (show b₁ + s₁ ≤ b₁ + s₂ by linarith)).image f)
      (by rintro _ ⟨x, hx, rfl⟩; exact h.B1 x hx); linarith
  · have := le_csInf ((Set.nonempty_Icc.2 (show b₁ + wB - s₂ ≤ b₁ + wB - s₁ by linarith)).image f)
      (by rintro _ ⟨x, hx, rfl⟩; exact h.B2 x hx); linarith

/-- `lo_X(s) ≥ R` from a pointwise bound (nonempty window `s ≤ x₂ − x₁`). -/
theorem le_loX {f : ℝ → ℝ} {x₁ x₂ s R : ℝ} (hs : s ≤ x₂ - x₁)
    (h : ∀ x ∈ Icc x₁ (x₂ - s), R ≤ max (f x) (f (x + s))) : R ≤ loX f x₁ x₂ s :=
  le_csInf ((nonempty_Icc.2 (by linarith)).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- `hi_X(s) ≤ H` from a pointwise bound. -/
theorem hiX_le {f : ℝ → ℝ} {x₁ x₂ s H : ℝ} (hs : s ≤ x₂ - x₁)
    (h : ∀ x ∈ Icc x₁ (x₂ - s), min (f x) (f (x + s)) ≤ H) : hiX f x₁ x₂ s ≤ H :=
  csSup_le ((nonempty_Icc.2 (by linarith)).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- **(L2)** of Theorem L: `Δ_A + Δ_B + (s₂ − s₁) > 4λ`, `Δ_A = lo_A(s₂) − hi_A(s₁)`, `Δ_B = lo_B(s₁) − hi_B(s₂)`. -/
def HypL2 (f : ℝ → ℝ) (a₁ wA b₁ wB s₁ s₂ lam : ℝ) : Prop :=
  4 * lam < (loX f a₁ (a₁ + wA) s₂ - hiX f a₁ (a₁ + wA) s₁) +
    (loX f b₁ (b₁ + wB) s₁ - hiX f b₁ (b₁ + wB) s₂) + (s₂ - s₁)

/-! ### The four zone lemmas of the cliff form -/

/-- Valley, long chords: rim zone `≥ R` ⟹ every chord of length `w − t₂` has an end `≥ R`. -/
theorem valley_lo {f : ℝ → ℝ} {x₁ w t₂ R : ℝ}
    (hrim : ∀ τ ∈ Icc 0 (t₂ / 2), R ≤ f (x₁ + τ) ∧ R ≤ f (x₁ + w - τ)) :
    ∀ x ∈ Icc x₁ (x₁ + w - (w - t₂)), R ≤ max (f x) (f (x + (w - t₂))) := by
  intro x hx
  rcases le_total (x - x₁) (t₂ / 2) with h | h
  · have := (hrim (x - x₁) ⟨by linarith [hx.1], h⟩).1
    rw [show x₁ + (x - x₁) = x by ring] at this; exact le_max_of_le_left this
  · have := (hrim (t₂ - (x - x₁)) ⟨by linarith [hx.2], by linarith⟩).2
    rw [show x₁ + w - (t₂ - (x - x₁)) = x + (w - t₂) by ring] at this; exact le_max_of_le_right this

/-- Valley, short chords: low zone `≤ Lo`, `2t₂ ≤ t₁` ⟹ every chord of length `w − t₁` has an end `≤ Lo`. -/
theorem valley_hi {f : ℝ → ℝ} {x₁ w t₁ t₂ Lo : ℝ} (h2 : 2 * t₂ ≤ t₁)
    (hlow : ∀ τ ∈ Icc t₂ t₁, f (x₁ + τ) ≤ Lo ∧ f (x₁ + w - τ) ≤ Lo) :
    ∀ x ∈ Icc x₁ (x₁ + w - (w - t₁)), min (f x) (f (x + (w - t₁))) ≤ Lo := by
  intro x hx
  rcases le_total (t₁ / 2) (x - x₁) with h | h
  · have := (hlow (x - x₁) ⟨by linarith, by linarith [hx.2]⟩).1
    rw [show x₁ + (x - x₁) = x by ring] at this; exact min_le_of_left_le this
  · have := (hlow (t₁ - (x - x₁)) ⟨by linarith, by linarith [hx.1]⟩).2
    rw [show x₁ + w - (t₁ - (x - x₁)) = x + (w - t₁) by ring] at this; exact min_le_of_right_le this

/-- Hill, long chords: rim zone `≤ R` ⟹ every chord of length `w − t₂` has an end `≤ R`. -/
theorem hill_hi {f : ℝ → ℝ} {x₁ w t₂ R : ℝ}
    (hrim : ∀ τ ∈ Icc 0 (t₂ / 2), f (x₁ + τ) ≤ R ∧ f (x₁ + w - τ) ≤ R) :
    ∀ x ∈ Icc x₁ (x₁ + w - (w - t₂)), min (f x) (f (x + (w - t₂))) ≤ R := by
  intro x hx
  rcases le_total (x - x₁) (t₂ / 2) with h | h
  · have := (hrim (x - x₁) ⟨by linarith [hx.1], h⟩).1
    rw [show x₁ + (x - x₁) = x by ring] at this; exact min_le_of_left_le this
  · have := (hrim (t₂ - (x - x₁)) ⟨by linarith [hx.2], by linarith⟩).2
    rw [show x₁ + w - (t₂ - (x - x₁)) = x + (w - t₂) by ring] at this; exact min_le_of_right_le this

/-- Hill, short chords: low zone `≥ Lo` ⟹ every chord of length `w − t₁` has an end `≥ Lo`. -/
theorem hill_lo {f : ℝ → ℝ} {x₁ w t₁ t₂ Lo : ℝ} (h2 : 2 * t₂ ≤ t₁)
    (hlow : ∀ τ ∈ Icc t₂ t₁, Lo ≤ f (x₁ + τ) ∧ Lo ≤ f (x₁ + w - τ)) :
    ∀ x ∈ Icc x₁ (x₁ + w - (w - t₁)), Lo ≤ max (f x) (f (x + (w - t₁))) := by
  intro x hx
  rcases le_total (t₁ / 2) (x - x₁) with h | h
  · have := (hlow (x - x₁) ⟨by linarith, by linarith [hx.2]⟩).1
    rw [show x₁ + (x - x₁) = x by ring] at this; exact le_max_of_le_left this
  · have := (hlow (t₁ - (x - x₁)) ⟨by linarith, by linarith [hx.1]⟩).2
    rw [show x₁ + w - (t₁ - (x - x₁)) = x + (w - t₁) by ring] at this; exact le_max_of_le_right this


/-- **Cliff form**, with margins. `A = [a₁, a₁ + w]`, `B = [b₁, b₁ + w]`,
`s_i = w − t_i`, `λ = t₁`. Rim zones (within `t₂/2` of an end): `f ≥ R_A` on `A`, `f ≤ R_B` on `B`; low zones (distance
in `[t₂, t₁]` from an end): `f ≤ L_A` on `A`, `f ≥ L_B` on `B`. `K_A = R_A − L_A`, `K_B = L_B − R_B`. Conclusions: (L1) with
margin `min(K_A, K_B) − t₁`; the four pointwise `lo`/`hi` bounds; and
`Δ_A + Δ_B + (s₂ − s₁) − 4λ ≥ K_A + K_B − (3t₁ + t₂)`. -/
theorem cliff_form {f : ℝ → ℝ} {a₁ b₁ w t₁ t₂ RA LA RB LB : ℝ}
    (ht2 : 0 ≤ t₂) (h2 : 2 * t₂ ≤ t₁)
    (hArim : ∀ τ ∈ Icc 0 (t₂ / 2), RA ≤ f (a₁ + τ) ∧ RA ≤ f (a₁ + w - τ))
    (hAlow : ∀ τ ∈ Icc t₂ t₁, f (a₁ + τ) ≤ LA ∧ f (a₁ + w - τ) ≤ LA)
    (hBrim : ∀ τ ∈ Icc 0 (t₂ / 2), f (b₁ + τ) ≤ RB ∧ f (b₁ + w - τ) ≤ RB)
    (hBlow : ∀ τ ∈ Icc t₂ t₁, LB ≤ f (b₁ + τ) ∧ LB ≤ f (b₁ + w - τ)) :
    HypL1m f a₁ w b₁ w (w - t₁) (w - t₂) t₁ (min (RA - LA) (LB - RB) - t₁) ∧
      (∀ x ∈ Icc a₁ (a₁ + w - (w - t₁)), min (f x) (f (x + (w - t₁))) ≤ LA) ∧
      (∀ x ∈ Icc b₁ (b₁ + w - (w - t₁)), LB ≤ max (f x) (f (x + (w - t₁)))) ∧
      (∀ x ∈ Icc a₁ (a₁ + w - (w - t₂)), RA ≤ max (f x) (f (x + (w - t₂)))) ∧
      (∀ x ∈ Icc b₁ (b₁ + w - (w - t₂)), min (f x) (f (x + (w - t₂))) ≤ RB) ∧
      (RA - LA) + (LB - RB) - (3 * t₁ + t₂) ≤
        (loX f a₁ (a₁ + w) (w - t₂) - hiX f a₁ (a₁ + w) (w - t₁)) +
          (loX f b₁ (b₁ + w) (w - t₁) - hiX f b₁ (b₁ + w) (w - t₂)) + ((w - t₂) - (w - t₁)) - 4 * t₁ := by
  have rimA0 := hArim 0 ⟨le_rfl, by linarith⟩
  have rimB0 := hBrim 0 ⟨le_rfl, by linarith⟩
  simp only [add_zero, sub_zero] at rimA0 rimB0
  have hmA := min_le_left (RA - LA) (LB - RB)
  have hmB := min_le_right (RA - LA) (LB - RB)
  have hiA := valley_hi (x₁ := a₁) (w := w) h2 hAlow
  have loB := hill_lo (x₁ := b₁) (w := w) h2 hBlow
  have loA := valley_lo (x₁ := a₁) (w := w) hArim
  have hiB := hill_hi (x₁ := b₁) (w := w) hBrim
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, hiA, loB, loA, hiB, ?_⟩
  · have := (hAlow (a₁ + w - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).2
    rw [show a₁ + w - (a₁ + w - x) = x by ring] at this; linarith
  · have := (hAlow (x - a₁) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    rw [show a₁ + (x - a₁) = x by ring] at this; linarith
  · have := (hBlow (b₁ + w - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).2
    rw [show b₁ + w - (b₁ + w - x) = x by ring] at this; linarith
  · have := (hBlow (x - b₁) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    rw [show b₁ + (x - b₁) = x by ring] at this; linarith
  · have e1 := le_loX (x₁ := a₁) (x₂ := a₁ + w) (s := w - t₂) (by linarith) (by simpa using loA)
    have e2 := hiX_le (x₁ := a₁) (x₂ := a₁ + w) (s := w - t₁) (by linarith) (by simpa using hiA)
    have e3 := le_loX (x₁ := b₁) (x₂ := b₁ + w) (s := w - t₁) (by linarith) (by simpa using loB)
    have e4 := hiX_le (x₁ := b₁) (x₂ := b₁ + w) (s := w - t₂) (by linarith) (by simpa using hiB)
    linarith

/-- **Cliff form, conclusion**: `K_A > t₁`, `K_B > t₁`, `K_A + K_B > 3t₁ + t₂` give (L1) and (L2) of Theorem L. -/
theorem cliff_hyp {f : ℝ → ℝ} {a₁ b₁ w t₁ t₂ RA LA RB LB : ℝ}
    (ht2 : 0 ≤ t₂) (h2 : 2 * t₂ ≤ t₁)
    (hArim : ∀ τ ∈ Icc 0 (t₂ / 2), RA ≤ f (a₁ + τ) ∧ RA ≤ f (a₁ + w - τ))
    (hAlow : ∀ τ ∈ Icc t₂ t₁, f (a₁ + τ) ≤ LA ∧ f (a₁ + w - τ) ≤ LA)
    (hBrim : ∀ τ ∈ Icc 0 (t₂ / 2), f (b₁ + τ) ≤ RB ∧ f (b₁ + w - τ) ≤ RB)
    (hBlow : ∀ τ ∈ Icc t₂ t₁, LB ≤ f (b₁ + τ) ∧ LB ≤ f (b₁ + w - τ))
    (hKA : t₁ < RA - LA) (hKB : t₁ < LB - RB) (hK : 3 * t₁ + t₂ < (RA - LA) + (LB - RB)) :
    HypL1 f a₁ w b₁ w (w - t₁) (w - t₂) t₁ ∧ HypL2 f a₁ w b₁ w (w - t₁) (w - t₂) t₁ := by
  obtain ⟨h1, -, -, -, -, h5⟩ := cliff_form ht2 h2 hArim hAlow hBrim hBlow
  refine ⟨h1.toHypL1 (by rcases min_cases (RA - LA) (LB - RB) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith), ?_⟩
  unfold HypL2; linarith

end PartB

/-! ## Part C: `a = 1/3`

`f = f_{1/3}`, hill `B = [0, 2]` (`b₁ = 0`), valley `A = [2, 4]` (`a₁ = 2`), `w = 2`, `t₁ = 3/3ⁿ = 3^{1−n}`, `t₂ = t₁/2`,
`s_i = 2 − t_i`, `λ = t₁`, `Y = b₁ − a₁ = −2`. Zone values (from `|f(τ) − nτ| ≤ t₁/2` and the symmetries):
`R_A = −(n t₁/4 + t₁/2)`, `L_A = −(n t₁/2 − t₁/2)`, `R_B = n t₁/4 + t₁/2`, `L_B = n t₁/2 − t₁/2`, so
`K_A = K_B = t₁(n/4 − 1)`. -/

section PartC

/-- `f_{1/3}`. -/
noncomputable abbrev f3 : ℝ → ℝ := fA (1 / 3)

/-- `t₁ = 3/3ⁿ = 3^{1−n}`. -/
noncomputable abbrev t1 (n : ℕ) : ℝ := 3 / 3 ^ n

theorem t1_pos (n : ℕ) : 0 < t1 n := by unfold t1; positivity

theorem f3_lo (n : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ t1 n) : n * τ - t1 n / 2 ≤ f3 τ := by
  have := (abs_le.1 (f3_band n h0 h1)).1; linarith

theorem f3_hi (n : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ t1 n) : f3 τ ≤ n * τ + t1 n / 2 := by
  have := (abs_le.1 (f3_band n h0 h1)).2; linarith

/-- The four zone bounds (every `n`). -/
theorem f3_zones (n : ℕ) :
    (∀ τ ∈ Icc 0 (t1 n / 2 / 2), -(n * t1 n / 4 + t1 n / 2) ≤ f3 (2 + τ) ∧
        -(n * t1 n / 4 + t1 n / 2) ≤ f3 (2 + 2 - τ)) ∧
      (∀ τ ∈ Icc (t1 n / 2) (t1 n), f3 (2 + τ) ≤ -(n * t1 n / 2 - t1 n / 2) ∧
        f3 (2 + 2 - τ) ≤ -(n * t1 n / 2 - t1 n / 2)) ∧
      (∀ τ ∈ Icc 0 (t1 n / 2 / 2), f3 (0 + τ) ≤ n * t1 n / 4 + t1 n / 2 ∧
        f3 (0 + 2 - τ) ≤ n * t1 n / 4 + t1 n / 2) ∧
      (∀ τ ∈ Icc (t1 n / 2) (t1 n), n * t1 n / 2 - t1 n / 2 ≤ f3 (0 + τ) ∧
        n * t1 n / 2 - t1 n / 2 ≤ f3 (0 + 2 - τ)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht := t1_pos n
  have e1 : ∀ τ, f3 (2 + τ) = -f3 τ := fun τ => fA_two_add _ τ
  have e2 : ∀ τ, f3 (2 + 2 - τ) = -f3 τ := fun τ => by rw [show (2 : ℝ) + 2 - τ = 4 - τ by ring]; exact fA_four_sub _ τ
  have e3 : ∀ τ, f3 (0 + τ) = f3 τ := fun τ => by rw [zero_add]
  have e4 : ∀ τ, f3 (0 + 2 - τ) = f3 τ := fun τ => by rw [zero_add]; exact fA_two_sub _ τ
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := f3_hi n hτ.1 (by linarith [hτ.2])
    have : (n : ℝ) * τ ≤ n * (t1 n / 4) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hn
    rw [e1, e2]; constructor <;> linarith
  · have := f3_lo n (by linarith [hτ.1]) hτ.2
    have : (n : ℝ) * (t1 n / 2) ≤ n * τ := mul_le_mul_of_nonneg_left hτ.1 hn
    rw [e1, e2]; constructor <;> linarith
  · have := f3_hi n hτ.1 (by linarith [hτ.2])
    have : (n : ℝ) * τ ≤ n * (t1 n / 4) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hn
    rw [e3, e4]; constructor <;> linarith
  · have := f3_lo n (by linarith [hτ.1]) hτ.2
    have : (n : ℝ) * (t1 n / 2) ≤ n * τ := mul_le_mul_of_nonneg_left hτ.1 hn
    rw [e3, e4]; constructor <;> linarith


theorem HypL1m.mono {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam m m' : ℝ} (h : HypL1m f a₁ wA b₁ wB s₁ s₂ lam m)
    (hm : m' ≤ m) : HypL1m f a₁ wA b₁ wB s₁ s₂ lam m' :=
  ⟨fun x hx => by linarith [h.A1 x hx], fun x hx => by linarith [h.A2 x hx],
    fun x hx => by linarith [h.B1 x hx], fun x hx => by linarith [h.B2 x hx]⟩

/-- **All `n`** (the inequalities with symbolic `n`): with `t₁ = 3^{1−n}`, `s₁ = 2 − t₁`, `s₂ = 2 − t₁/2`,
`λ = t₁`, `A = [2, 4]`, `B = [0, 2]`: (L1) with margin `t₁(n/4 − 2)`, and
`Δ_A + Δ_B + (s₂ − s₁) − 4λ ≥ t₁(n/2 − 11/2)`; also the four pointwise `lo`/`hi` bounds
`hi_A(s₁) ≤ −(n t₁/2 − t₁/2)`, `lo_B(s₁) ≥ n t₁/2 − t₁/2`, `lo_A(s₂) ≥ −(n t₁/4 + t₁/2)`, `hi_B(s₂) ≤ n t₁/4 + t₁/2`. -/
theorem third_cliff (n : ℕ) :
    HypL1m f3 2 2 0 2 (2 - t1 n) (2 - t1 n / 2) (t1 n) (t1 n * (n / 4 - 2)) ∧
      (∀ x ∈ Icc 2 (2 + 2 - (2 - t1 n)), min (f3 x) (f3 (x + (2 - t1 n))) ≤ -(n * t1 n / 2 - t1 n / 2)) ∧
      (∀ x ∈ Icc 0 (0 + 2 - (2 - t1 n)), n * t1 n / 2 - t1 n / 2 ≤ max (f3 x) (f3 (x + (2 - t1 n)))) ∧
      (∀ x ∈ Icc 2 (2 + 2 - (2 - t1 n / 2)), -(n * t1 n / 4 + t1 n / 2) ≤ max (f3 x) (f3 (x + (2 - t1 n / 2)))) ∧
      (∀ x ∈ Icc 0 (0 + 2 - (2 - t1 n / 2)), min (f3 x) (f3 (x + (2 - t1 n / 2))) ≤ n * t1 n / 4 + t1 n / 2) ∧
      t1 n * (n / 2 - 11 / 2) ≤
        (loX f3 2 (2 + 2) (2 - t1 n / 2) - hiX f3 2 (2 + 2) (2 - t1 n)) +
          (loX f3 0 (0 + 2) (2 - t1 n) - hiX f3 0 (0 + 2) (2 - t1 n / 2)) +
          ((2 - t1 n / 2) - (2 - t1 n)) - 4 * t1 n := by
  have ht := t1_pos n
  obtain ⟨z1, z2, z3, z4⟩ := f3_zones n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cliff_form (a₁ := 2) (b₁ := 0) (w := 2) (t₁ := t1 n) (t₂ := t1 n / 2)
    (by linarith) (by linarith) z1 z2 z3 z4
  refine ⟨h1.mono ?_, h2, h3, h4, h5, by linarith⟩
  rw [show -(n * t1 n / 4 + t1 n / 2) - -(n * t1 n / 2 - t1 n / 2) = n * t1 n / 4 - t1 n by ring,
    show n * t1 n / 2 - t1 n / 2 - (n * t1 n / 4 + t1 n / 2) = n * t1 n / 4 - t1 n by ring, min_self]
  linarith

/-- **Every `n ≥ 12`**: `K_A, K_B ≥ 2t₁`; (L1) holds with margin `≥ t₁`, (L2) with margin
`≥ t₁/2`, in the pointwise and in the (`sSup`/`sInf`, `lo_X`/`hi_X`) forms. -/
theorem third_L1_L2 {n : ℕ} (hn : 12 ≤ n) :
    HypL1m f3 2 2 0 2 (2 - t1 n) (2 - t1 n / 2) (t1 n) (t1 n) ∧
      HypL1 f3 2 2 0 2 (2 - t1 n) (2 - t1 n / 2) (t1 n) ∧
      HypL2 f3 2 2 0 2 (2 - t1 n) (2 - t1 n / 2) (t1 n) ∧
      t1 n / 2 ≤ (loX f3 2 (2 + 2) (2 - t1 n / 2) - hiX f3 2 (2 + 2) (2 - t1 n)) +
          (loX f3 0 (0 + 2) (2 - t1 n) - hiX f3 0 (0 + 2) (2 - t1 n / 2)) +
          ((2 - t1 n / 2) - (2 - t1 n)) - 4 * t1 n := by
  have ht := t1_pos n
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, -, -, -, -, h6⟩ := third_cliff n
  have m1 : t1 n ≤ t1 n * (n / 4 - 2) := by nlinarith
  have m2 : t1 n / 2 ≤ t1 n * (n / 2 - 11 / 2) := by nlinarith
  have hL1 := h1.mono m1
  exact ⟨hL1, hL1.toHypL1 ht, by unfold HypL2; linarith, by linarith⟩

/-- (L1) with the maxima at `a = 1/3`, `n ≥ 12`: each of the four differences is `≥ λ + t₁ = 2t₁`. -/
theorem third_L1_maxForm {n : ℕ} (hn : 12 ≤ n) :
    2 * t1 n ≤ f3 2 - sSup (f3 '' Icc (2 + (2 - t1 n)) (2 + (2 - t1 n / 2))) ∧
      2 * t1 n ≤ f3 (2 + 2) - sSup (f3 '' Icc (2 + 2 - (2 - t1 n / 2)) (2 + 2 - (2 - t1 n))) ∧
      2 * t1 n ≤ sInf (f3 '' Icc (0 + (2 - t1 n)) (0 + (2 - t1 n / 2))) - f3 0 ∧
      2 * t1 n ≤ sInf (f3 '' Icc (0 + 2 - (2 - t1 n / 2)) (0 + 2 - (2 - t1 n))) - f3 (0 + 2) := by
  have ht := t1_pos n
  have := (third_L1_L2 hn).1.maxForm (by linarith)
  rw [two_mul]; exact this

/-- **The `d`-window** of Theorem L at `a = 1/3`, `n ≥ 12`, class `Y = −2`: `d := −2 + (3n/4 + 3/4)t₁` lies strictly
inside `(hi_B(s₂) − lo_A(s₂) + 2λ − s₂, lo_B(s₁) − hi_A(s₁) − 2λ − s₁)`; the window contains
`(−2 + (n/2 + 7/2)t₁, −2 + (n − 2)t₁)`. -/
theorem third_d_window {n : ℕ} (hn : 12 ≤ n) :
    hiX f3 0 (0 + 2) (2 - t1 n / 2) - loX f3 2 (2 + 2) (2 - t1 n / 2) + 2 * t1 n - (2 - t1 n / 2) ≤
        -2 + (n / 2 + 7 / 2) * t1 n ∧
      -2 + (n / 2 + 7 / 2) * t1 n < -2 + (3 * n / 4 + 3 / 4) * t1 n ∧
      -2 + (3 * n / 4 + 3 / 4) * t1 n < -2 + (n - 2) * t1 n ∧
      -2 + (n - 2) * t1 n ≤ loX f3 0 (0 + 2) (2 - t1 n) - hiX f3 2 (2 + 2) (2 - t1 n) - 2 * t1 n - (2 - t1 n) := by
  have ht := t1_pos n
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨-, h2, h3, h4, h5, -⟩ := third_cliff n
  have e1 := le_loX (x₁ := 2) (x₂ := 2 + 2) (s := 2 - t1 n / 2) (by linarith) h4
  have e2 := hiX_le (x₁ := 2) (x₂ := 2 + 2) (s := 2 - t1 n) (by linarith) h2
  have e3 := le_loX (x₁ := 0) (x₂ := 0 + 2) (s := 2 - t1 n) (by linarith) h3
  have e4 := hiX_le (x₁ := 0) (x₂ := 0 + 2) (s := 2 - t1 n / 2) (by linarith) h5
  have hm : ((n : ℝ) - 2) * t1 n = n * t1 n - 2 * t1 n := by ring
  refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
  rw [hm]; have k := sub_le_sub e3 e2
  calc -2 + (↑n * t1 n - 2 * t1 n) = (↑n * t1 n / 2 - t1 n / 2 - -(↑n * t1 n / 2 - t1 n / 2)) - 2 * t1 n - (2 - t1 n) := by ring
    _ ≤ _ := by gcongr

/-- **Known answer, `n = 12`**: `t₁ = 3⁻¹¹ = 1/177147`; bands `[0, 3⁻¹¹]`, `[2 − 3⁻¹¹, 2]`, `[2, 2 + 3⁻¹¹]`, `[4 − 3⁻¹¹, 4]`;
`s₁ = 2 − 3⁻¹¹`, `s₂ = 2 − 3⁻¹¹/2`; `K_A, K_B ≥ 2·3⁻¹¹`; `d = −2 + (39/4)·3⁻¹¹`. -/
theorem third_n12 :
    t1 12 = 1 / 177147 ∧ (3 : ℝ) ^ 11 = 177147 ∧
      HypL1 f3 2 2 0 2 (2 - 1 / 177147) (2 - 1 / 177147 / 2) (1 / 177147) ∧
      HypL2 f3 2 2 0 2 (2 - 1 / 177147) (2 - 1 / 177147 / 2) (1 / 177147) ∧
      (12 / 4 - 1) * t1 12 = 2 * t1 12 ∧ (3 * (12 : ℝ) / 4 + 3 / 4) = 39 / 4 := by
  have ht : t1 12 = 1 / 177147 := by unfold t1; norm_num
  obtain ⟨-, h2, h3, -⟩ := third_L1_L2 (n := 12) le_rfl
  rw [ht] at h2 h3
  exact ⟨ht, by norm_num, h2, h3, by ring, by norm_num⟩

/-- The threshold `n ≥ 12` is exactly where these bounds start to work: the guaranteed (L2) margin
`t₁(n/2 − 11/2)` is `> 0` iff `n ≥ 12` (it is `−t₁/2 < 0` at `n = 11`); the (L1) margin `t₁(n/4 − 2)` is `> 0` iff `n ≥ 9`. -/
theorem third_threshold (n : ℕ) : (0 < (n : ℝ) / 2 - 11 / 2 ↔ 12 ≤ n) ∧ (0 < (n : ℝ) / 4 - 2 ↔ 9 ≤ n) := by
  constructor
  · constructor
    · intro h; by_contra h'; replace h' := not_le.1 h'
      have : (n : ℝ) ≤ 11 := by exact_mod_cast Nat.lt_succ_iff.1 h'
      linarith
    · intro h; have : (12 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · constructor
    · intro h; by_contra h'; replace h' := not_le.1 h'
      have : (n : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.1 h'
      linarith
    · intro h; have : (9 : ℝ) ≤ n := by exact_mod_cast h
      linarith

end PartC

/-! ## Part D: known answers and negative cases -/

section PartD

/-- The steep zigzag through `(−1, 10), (0, 0), (2, 20), (3, 10)` (slopes `∓10`), on `[−1, 3]`. -/
noncomputable def zig (x : ℝ) : ℝ := min (10 * |x|) (40 - 10 * x)

/-- The gentle zigzag through `(−1, 1), (0, 0), (2, 2), (3, 1)` (slopes `∓1`). -/
noncomputable def gzig (x : ℝ) : ℝ := min |x| (4 - x)

theorem zig_left {x : ℝ} (h1 : x ≤ 0) : zig x = -10 * x := by
  unfold zig; rw [abs_of_nonpos h1, min_eq_left (by linarith)]; ring
theorem zig_mid {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : zig x = 10 * x := by
  unfold zig; rw [abs_of_nonneg h0, min_eq_left (by linarith)]
theorem zig_right {x : ℝ} (h2 : 2 ≤ x) : zig x = 40 - 10 * x := by
  unfold zig; rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]

/-- **Known answer (positive)**: the steep zigzag, `A = [−1, 1]`, `B = [1, 3]`, `s₁ = 8/5`, `s₂ = 19/10`, `λ = 2/5`:
the four (L1) differences are `≥ 1 = λ + 3/5`; `lo_A(s₂) ≥ 19/2`, `hi_A(s₁) ≤ 8`, `lo_B(s₁) ≥ 12`, `hi_B(s₂) ≤ 21/2`
so `Δ_A + Δ_B + (s₂ − s₁) ≥ 33/10 > 8/5 = 4λ`: (L2) holds. -/
theorem zig_certifies :
    HypL1m zig (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) (3 / 5) ∧ HypL1 zig (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) ∧
      19 / 2 ≤ loX zig (-1) (-1 + 2) (19 / 10) ∧ hiX zig (-1) (-1 + 2) (8 / 5) ≤ 8 ∧
      12 ≤ loX zig 1 (1 + 2) (8 / 5) ∧ hiX zig 1 (1 + 2) (19 / 10) ≤ 21 / 2 ∧
      HypL2 zig (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) := by
  have h1 : HypL1m zig (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) (3 / 5) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨hx1, hx2⟩ := hx
    · rw [zig_mid (x := x) (by linarith) (by linarith), zig_left (x := -1) (by norm_num)]; linarith
    · rw [zig_left (x := x) (by linarith), show (-1 : ℝ) + 2 = 1 by norm_num, zig_mid (x := 1) (by norm_num) (by norm_num)]; linarith
    · rw [zig_right (x := x) (by linarith), zig_mid (x := 1) (by norm_num) (by norm_num)]; linarith
    · rw [zig_mid (x := x) (by linarith) (by linarith), show (1 : ℝ) + 2 = 3 by norm_num, zig_right (x := 3) (by norm_num)]; linarith
  have e1 : 19 / 2 ≤ loX zig (-1) (-1 + 2) (19 / 10) := le_loX (by norm_num) (fun x hx => by
    obtain ⟨hx1, hx2⟩ := hx
    rw [zig_left (by linarith), zig_mid (by linarith) (by linarith)]
    rcases le_total (-10 * x) (10 * (x + 19 / 10)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith)
  have e2 : hiX zig (-1) (-1 + 2) (8 / 5) ≤ 8 := hiX_le (by norm_num) (fun x hx => by
    obtain ⟨hx1, hx2⟩ := hx
    rw [zig_left (by linarith), zig_mid (by linarith) (by linarith)]
    rcases le_total (-10 * x) (10 * (x + 8 / 5)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith)
  have e3 : 12 ≤ loX zig 1 (1 + 2) (8 / 5) := le_loX (by norm_num) (fun x hx => by
    obtain ⟨hx1, hx2⟩ := hx
    rw [zig_mid (by linarith) (by linarith), zig_right (by linarith)]
    rcases le_total (10 * x) (40 - 10 * (x + 8 / 5)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith)
  have e4 : hiX zig 1 (1 + 2) (19 / 10) ≤ 21 / 2 := hiX_le (by norm_num) (fun x hx => by
    obtain ⟨hx1, hx2⟩ := hx
    rw [zig_mid (by linarith) (by linarith), zig_right (by linarith)]
    rcases le_total (10 * x) (40 - 10 * (x + 19 / 10)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith)
  exact ⟨h1, h1.toHypL1 (by norm_num), e1, e2, e3, e4, by unfold HypL2; linarith⟩

/-- **Negative case (the cliff form is strictly weaker than Theorem L)**: on the same zigzag with `t₁ = 2/5`,
`t₂ = 1/10` (the same `s₁, s₂`), EVERY admissible choice of zone values has `K_A + K_B ≤ 1 < 13/10 = 3t₁ + t₂`, so the
cliff form does not apply, although (L1), (L2) hold (`zig_certifies`). -/
theorem zig_cliff_fails {RA LA RB LB : ℝ}
    (hArim : ∀ τ ∈ Icc (0 : ℝ) (1 / 10 / 2), RA ≤ zig (-1 + τ) ∧ RA ≤ zig (-1 + 2 - τ))
    (hAlow : ∀ τ ∈ Icc (1 / 10 : ℝ) (2 / 5), zig (-1 + τ) ≤ LA ∧ zig (-1 + 2 - τ) ≤ LA)
    (hBrim : ∀ τ ∈ Icc (0 : ℝ) (1 / 10 / 2), zig (1 + τ) ≤ RB ∧ zig (1 + 2 - τ) ≤ RB)
    (hBlow : ∀ τ ∈ Icc (1 / 10 : ℝ) (2 / 5), LB ≤ zig (1 + τ) ∧ LB ≤ zig (1 + 2 - τ)) :
    (RA - LA) + (LB - RB) ≤ 1 ∧ (1 : ℝ) < 3 * (2 / 5) + 1 / 10 := by
  have a1 := (hArim (1 / 20) ⟨by norm_num, by norm_num⟩).1
  have a2 := (hAlow (1 / 10) ⟨le_rfl, by norm_num⟩).2
  have b1 := (hBrim (1 / 20) ⟨by norm_num, by norm_num⟩).1
  have b2 := (hBlow (1 / 10) ⟨le_rfl, by norm_num⟩).1
  rw [zig_left (by norm_num)] at a1
  rw [zig_mid (by norm_num) (by norm_num)] at a2 b1 b2
  norm_num at a1 a2 b1 b2
  constructor <;> linarith

/-- **Negative case (the gentle zigzag)**: same intervals and tilts; (L1) FAILS (`g(−1) − g(9/10) = 1/10 < 2/5`). The
leaf has essential squares; Theorem L just does not certify it. -/
theorem gzig_fails : ¬ HypL1 gzig (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) := by
  intro h
  have := h.A1 (9 / 10) ⟨by norm_num, by norm_num⟩
  unfold gzig at this
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10), abs_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at this
  rw [min_eq_left (by norm_num), min_eq_left (by norm_num)] at this
  norm_num at this

/-- **Negative case (affine leaves, the exception class)**: no affine `f` satisfies (L1) for any intervals with
`0 ≤ λ`, `0 < s₁ ≤ s₂`. -/
theorem affine_fails (c e : ℝ) {a₁ wA b₁ wB s₁ s₂ lam : ℝ} (hlam : 0 ≤ lam) (hs1 : 0 < s₁) (hs : s₁ ≤ s₂) :
    ¬ HypL1 (fun x => c * x + e) a₁ wA b₁ wB s₁ s₂ lam := by
  intro h
  have hA := h.A1 (a₁ + s₁) ⟨le_rfl, by linarith⟩
  have hB := h.B1 (b₁ + s₁) ⟨le_rfl, by linarith⟩
  rcases le_total 0 c with hc | hc
  · have := mul_nonneg hc hs1.le; nlinarith
  · have := mul_nonpos_of_nonpos_of_nonneg hc hs1.le; nlinarith

/-- **Negative case (wrong roles)**: for `f_{1/3}`, the hill `[0, 2]` used as a VALLEY fails (L1) for every `n ≥ 1`
(at `x = 2 − t₁`: `f = f(t₁) ≥ (n − 1)t₁/2 ≥ 0 > f(0) − λ = −t₁`). -/
theorem third_roles_fail {n : ℕ} (hn : 1 ≤ n) (B₁ wB : ℝ) :
    ¬ HypL1 f3 0 2 B₁ wB (2 - t1 n) (2 - t1 n / 2) (t1 n) := by
  intro h
  have ht := t1_pos n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA := h.A1 (0 + (2 - t1 n)) ⟨le_rfl, by linarith⟩
  rw [zero_add] at hA
  change fA (1 / 3) (2 - t1 n) < fA (1 / 3) 0 - t1 n at hA
  rw [fA_two_sub, fA_zero] at hA
  have := f3_lo n ht.le le_rfl
  nlinarith

end PartD

/-! ## Part E: the same bands at `a > 1/3`

The band symmetries (F1) hold for every `a`,
and `f_a(τ) = k_nτ + aⁿf_a(3ⁿτ)` gives the zone values with `k = k_n`, `ε = aⁿ/(1 − a)`:
`K_A = K_B ≥ k t₁/4 − 2ε`. For `a` slightly above `1/3` the slope `k_n ≈ (3a)ⁿ/(3a − 1)` beats `ε·3ⁿ ≈ (3a)ⁿ/(1 − a)` by
the factor `(1 − a)/(4(3a − 1))`, so the same configuration certifies (asymptotically for `a < 11/27`). Checked
exactly at `a = 2/5`, `n = 20`. -/

section PartE

theorem fa_zones {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (n : ℕ) :
    (∀ τ ∈ Icc 0 (t1 n / 2 / 2), -(kn a n * t1 n / 4 + a ^ n / (1 - a)) ≤ fA a (2 + τ) ∧
        -(kn a n * t1 n / 4 + a ^ n / (1 - a)) ≤ fA a (2 + 2 - τ)) ∧
      (∀ τ ∈ Icc (t1 n / 2) (t1 n), fA a (2 + τ) ≤ -(kn a n * t1 n / 2 - a ^ n / (1 - a)) ∧
        fA a (2 + 2 - τ) ≤ -(kn a n * t1 n / 2 - a ^ n / (1 - a))) ∧
      (∀ τ ∈ Icc 0 (t1 n / 2 / 2), fA a (0 + τ) ≤ kn a n * t1 n / 4 + a ^ n / (1 - a) ∧
        fA a (0 + 2 - τ) ≤ kn a n * t1 n / 4 + a ^ n / (1 - a)) ∧
      (∀ τ ∈ Icc (t1 n / 2) (t1 n), kn a n * t1 n / 2 - a ^ n / (1 - a) ≤ fA a (0 + τ) ∧
        kn a n * t1 n / 2 - a ^ n / (1 - a) ≤ fA a (0 + 2 - τ)) := by
  have hk := kn_nonneg h0 n
  have ht := t1_pos n
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  have band : ∀ τ, 0 ≤ τ → τ ≤ t1 n → |fA a τ - kn a n * τ| ≤ a ^ n / (1 - a) := fun τ h0' h1' => by
    refine fA_band h0 h1 n ?_
    rw [abs_of_nonneg h0']; unfold t1 at h1'; rw [le_div_iff₀ hp] at h1'; linarith
  have e1 : ∀ τ, fA a (2 + τ) = -fA a τ := fun τ => fA_two_add _ τ
  have e2 : ∀ τ, fA a (2 + 2 - τ) = -fA a τ := fun τ => by
    rw [show (2 : ℝ) + 2 - τ = 4 - τ by ring]; exact fA_four_sub _ τ
  have e3 : ∀ τ, fA a (0 + τ) = fA a τ := fun τ => by rw [zero_add]
  have e4 : ∀ τ, fA a (0 + 2 - τ) = fA a τ := fun τ => by rw [zero_add]; exact fA_two_sub _ τ
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := (abs_le.1 (band τ hτ.1 (by linarith [hτ.2]))).2
    have : kn a n * τ ≤ kn a n * (t1 n / 4) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hk
    rw [e1, e2]; constructor <;> linarith
  · have := (abs_le.1 (band τ (by linarith [hτ.1]) hτ.2)).1
    have : kn a n * (t1 n / 2) ≤ kn a n * τ := mul_le_mul_of_nonneg_left hτ.1 hk
    rw [e1, e2]; constructor <;> linarith
  · have := (abs_le.1 (band τ hτ.1 (by linarith [hτ.2]))).2
    have : kn a n * τ ≤ kn a n * (t1 n / 4) := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hk
    rw [e3, e4]; constructor <;> linarith
  · have := (abs_le.1 (band τ (by linarith [hτ.1]) hτ.2)).1
    have : kn a n * (t1 n / 2) ≤ kn a n * τ := mul_le_mul_of_nonneg_left hτ.1 hk
    rw [e3, e4]; constructor <;> linarith

/-- The same configuration for general `a ∈ [0, 1)`: if `7t₁/2 < k t₁/2 − 4ε` (it implies `K > t₁`)
(`k = k_n`, `ε = aⁿ/(1 − a)`, `t₁ = 3^{1−n}`), then (L1) and (L2) hold for `f_a` on `A = [2, 4]`, `B = [0, 2]`. -/
theorem fa_L1_L2 {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (n : ℕ)
    (hK2 : 7 * t1 n / 2 < kn a n * t1 n / 2 - 4 * (a ^ n / (1 - a))) :
    HypL1 (fA a) 2 2 0 2 (2 - t1 n) (2 - t1 n / 2) (t1 n) ∧
      HypL2 (fA a) 2 2 0 2 (2 - t1 n) (2 - t1 n / 2) (t1 n) := by
  have ht := t1_pos n
  obtain ⟨z1, z2, z3, z4⟩ := fa_zones h0 h1 n
  exact cliff_hyp (a₁ := 2) (b₁ := 0) (w := 2) (t₁ := t1 n) (t₂ := t1 n / 2) (by linarith) (by linarith)
    z1 z2 z3 z4 (by linarith) (by linarith) (by linarith)

/-- **`a = 2/5 > 1/3`, `n = 20`: (L1) and (L2) hold for the same bands** (bands of length `3⁻¹⁹`): the cliff
form is not restricted to `a ≤ 1/3`. -/
theorem twofifths_L1_L2 :
    HypL1 (fA (2 / 5)) 2 2 0 2 (2 - t1 20) (2 - t1 20 / 2) (t1 20) ∧
      HypL2 (fA (2 / 5)) 2 2 0 2 (2 - t1 20) (2 - t1 20 / 2) (t1 20) := by
  refine fa_L1_L2 (by norm_num) (by norm_num) 20 ?_
  · simp only [kn, t1, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

end PartE

/-! ## Part F: differences of potentials; triples `b − c = i(a − c)`

A triple is `(a, b, c)` with `b − c = i(a − c)`, its *ghost* is the point
`y = (1 + i)a − ic`; `P = πr²`; potentials `𝔭(·)` are real numbers `pa, pb, pc, pp, pq, pp'`. -/

section PartF

/-- **Lemma 2.4, case `a = p`**: if `𝔭(b), 𝔭(c)` are each within `a*` of `𝔭(p)` or `𝔭(q)`, `|𝔭(p) − 𝔭(q)| ≤ a* + P` and
`|𝔭(p) − 𝔭(p′)| ≤ a*/8`, then `|L(T; p′)| = |𝔭(p) + 𝔭(b) − 𝔭(c) − 𝔭(p′)| ≤ 3a* + P + a*/8`. -/
theorem lem24_a {as P pb pc pp pq pp' : ℝ}
    (hb : |pb - pp| ≤ as ∨ |pb - pq| ≤ as) (hc : |pc - pp| ≤ as ∨ |pc - pq| ≤ as)
    (hpq : |pp - pq| ≤ as + P) (hp' : |pp - pp'| ≤ as / 8) (has : 0 ≤ as) (hP : 0 ≤ P) :
    |pp + pb - pc - pp'| ≤ 3 * as + P + as / 8 := by
  obtain ⟨q1, q2⟩ := abs_le.1 hpq; obtain ⟨r1, r2⟩ := abs_le.1 hp'
  rw [abs_le]
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> obtain ⟨b1, b2⟩ := abs_le.1 hb <;>
    obtain ⟨c1, c2⟩ := abs_le.1 hc <;> constructor <;> linarith

/-- **Lemma 2.4, case `c = p`**: `|L(T; p′)| = |𝔭(a) + 𝔭(b) − 𝔭(p) − 𝔭(p′)| ≤ 4a* + 2P + a*/8`. -/
theorem lem24_c {as P pa pb pp pq pp' : ℝ}
    (ha : |pa - pp| ≤ as ∨ |pa - pq| ≤ as) (hb : |pb - pp| ≤ as ∨ |pb - pq| ≤ as)
    (hpq : |pp - pq| ≤ as + P) (hp' : |pp - pp'| ≤ as / 8) (has : 0 ≤ as) (hP : 0 ≤ P) :
    |pa + pb - pp - pp'| ≤ 4 * as + 2 * P + as / 8 := by
  obtain ⟨q1, q2⟩ := abs_le.1 hpq; obtain ⟨r1, r2⟩ := abs_le.1 hp'
  rw [abs_le]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> obtain ⟨b1, b2⟩ := abs_le.1 ha <;>
    obtain ⟨c1, c2⟩ := abs_le.1 hb <;> constructor <;> linarith

/-- **Lemma 2.4 with the corrected proviso**: with `c′ > 6a* − 2P` (from `κ_W < c − 8a*`) and `P ≤ a*/4`, both
cases give `|L| < c′` (`3.625a* ≤ 4.625a* < 5.5a* < c′`): `T` is not `c′`-heavy. -/
theorem lem24_not_heavy {as P c' L : ℝ} (has : 0 < as) (hP : P ≤ as / 4)
    (hc' : 6 * as - 2 * P < c') (hL : |L| ≤ 3 * as + P + as / 8 ∨ |L| ≤ 4 * as + 2 * P + as / 8) : |L| < c' := by
  rcases hL with h | h <;> linarith

/-- **Negative case (`P ≤ a*/2` is not enough for `c = p`)**: `a* = 8`, `P = 4 = a*/2`,
`c′ = 41 > 6a* − 2P = 40`; potentials `𝔭(p) = 0`, `𝔭(q) = 12`, `𝔭(a) = 𝔭(b) = 20`, `𝔭(p′) = −1` satisfy every
hypothesis of the case `c = p`, and `|L| = 41 ≥ c′`. -/
theorem lem24_half_fails :
    let as : ℝ := 8; let P : ℝ := 4; let c' : ℝ := 41
    let pa : ℝ := 20; let pb : ℝ := 20; let pp : ℝ := 0; let pq : ℝ := 12; let pp' : ℝ := -1
    P ≤ as / 2 ∧ 6 * as - 2 * P < c' ∧ |pa - pq| ≤ as ∧ |pb - pq| ≤ as ∧ |pp - pq| ≤ as + P ∧
      |pp - pp'| ≤ as / 8 ∧ c' ≤ |pa + pb - pp - pp'| := by
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- The exact threshold of the two-bound argument in the case `c = p`: `4a* + 2P + a*/8 < 6a* − 2P ⟺ P < 15a*/32`. -/
theorem lem24_threshold (as P : ℝ) : 4 * as + 2 * P + as / 8 < 6 * as - 2 * P ↔ P < 15 * as / 32 := by
  constructor <;> intro h <;> linarith

open Complex ComplexConjugate

/-- `ω = e^{iπ/4} = (1 + i)/√2`. -/
noncomputable def om : ℂ := (1 + I) / ((Real.sqrt 2 : ℝ) : ℂ)

theorem sq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sq2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

/-- `ω(1 − i)·(−1) = (−1 + i)ω = −√2`. -/
theorem om_mul : (-1 + I) * om = -((Real.sqrt 2 : ℝ) : ℂ) := by
  unfold om; rw [mul_div_assoc', div_eq_iff sq2_ne]; linear_combination I_sq + sq2

/-- `−iω = (1 − i)/√2`. -/
theorem om_rot : -I * om * ((Real.sqrt 2 : ℝ) : ℂ) = 1 - I := by
  unfold om; field_simp; linear_combination -I_sq

end PartF

/-! ### Prop 3.5 (e) (Model C dust) and (f) (first-order rigidity) -/

section PartF2

open Complex ComplexConjugate

local notation "r2" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- **Prop 3.5 (e), the reduction**: with `τ_a = −iε_a v`, `τ_c = ε_c ω v`, `a = a₀ + sτ_a + f_a iτ_a`,
`c = c₀ + tτ_c + f_c iτ_c`, `b = b₀ + uv` and a base triple `b₀ − c₀ = i(a₀ − c₀)`:
`b − c − i(a − c) = v·[(u − ε_a s − √2 ε_c t) − i(ε_a f_a + √2 ε_c f_c)]`. -/
theorem dust_eq (v a₀ b₀ c₀ : ℂ) (εa εc s t u fa fc : ℝ) (hbase : b₀ - c₀ - I * (a₀ - c₀) = 0) :
    (b₀ + u * v) - (c₀ + t * (εc * om * v) + fc * I * (εc * om * v)) -
        I * ((a₀ + s * (-I * εa * v) + fa * I * (-I * εa * v)) - (c₀ + t * (εc * om * v) + fc * I * (εc * om * v))) =
      v * ((u - εa * s - Real.sqrt 2 * εc * t : ℝ) - I * (εa * fa + Real.sqrt 2 * εc * fc : ℝ)) := by
  push_cast
  linear_combination hbase + (εc * v * (t + I * fc)) * om_mul + (s * εa * v + I * fa * εa * v) * I_sq

/-- The real and imaginary parts: for `v ≠ 0` the triple equation holds iff `u = ε_a s + √2 ε_c t` and
`ε_a f_a + √2 ε_c f_c = 0`. -/
theorem dust_iff {v a₀ b₀ c₀ : ℂ} (hv : v ≠ 0) {εa εc s t u fa fc : ℝ} (hbase : b₀ - c₀ - I * (a₀ - c₀) = 0) :
    (b₀ + u * v) - (c₀ + t * (εc * om * v) + fc * I * (εc * om * v)) -
        I * ((a₀ + s * (-I * εa * v) + fa * I * (-I * εa * v)) - (c₀ + t * (εc * om * v) + fc * I * (εc * om * v)))
        = 0 ↔ u = εa * s + Real.sqrt 2 * εc * t ∧ εa * fa + Real.sqrt 2 * εc * fc = 0 := by
  rw [dust_eq v a₀ b₀ c₀ εa εc s t u fa fc hbase, mul_eq_zero, or_iff_right hv]
  constructor
  · intro h
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp at hre him
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have e1 : u - εa * s - Real.sqrt 2 * εc * t = 0 := by linarith
    rw [e1, h2]; simp

/-- With `ε_a = ε_c = ε ≠ 0` and `f_a, f_c ≥ 0` the imaginary equation forces `f_a = f_c = 0`: the triples near the base
triple are exactly `C_a × C_c` (the contact sets). -/
theorem dust_contact {ε fa fc : ℝ} (hε : ε ≠ 0) (ha : 0 ≤ fa) (hc : 0 ≤ fc)
    (h : ε * fa + Real.sqrt 2 * ε * fc = 0) : fa = 0 ∧ fc = 0 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h' : ε * (fa + Real.sqrt 2 * fc) = 0 := by linarith
  rcases mul_eq_zero.1 h' with e | e
  · exact absurd e hε
  · have := mul_nonneg hs.le hc; constructor <;> nlinarith

/-- **Negative case**: with `ε_c = −ε_a` the contacts are NOT forced (`f_a = √2`, `f_c = 1` solve the imaginary
equation), so Prop 3.5 (e) needs `ε_a = ε_c`. -/
theorem dust_contact_needs_sign : (1 : ℝ) * Real.sqrt 2 + Real.sqrt 2 * (-1) * 1 = 0 ∧ Real.sqrt 2 ≠ 0 :=
  ⟨by ring, (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'⟩

/-- **Prop 3.5 (e), the ghost**: on the contact set (`f_a = f_c = 0`) the ghost `y = (1 + i)a − ic` is
`y₀ + v(1 − i)(ε_a s + ε_c t/√2)`, `y₀ = (1 + i)a₀ − ic₀`: the ghosts lie on one straight line. -/
theorem dust_ghost (v a₀ c₀ : ℂ) (εa εc s t : ℝ) :
    (1 + I) * (a₀ + s * (-I * εa * v)) - I * (c₀ + t * (εc * om * v)) =
      ((1 + I) * a₀ - I * c₀) + v * (1 - I) * (εa * s + εc * t / r2) := by
  have h := om_rot
  field_simp
  linear_combination (t * εc * v) * h - (s * εa * v * r2) * I_sq

/-- The ghost of a triple: `b − c = i(a − c)` and `y = (1 + i)a − ic` give the shape of Prop 3.5 (a):
`a = y + w`, `b = y − iw`, `c = y + (1 − i)w` with `w = a − y`. -/
theorem ghost_shape (a b c : ℂ) (h : b - c - I * (a - c) = 0) :
    let y := (1 + I) * a - I * c
    b = y - I * (a - y) ∧ c = y + (1 - I) * (a - y) := by
  intro y
  constructor
  · simp only [y]; linear_combination h + (c - a) * I_sq
  · simp only [y]; linear_combination (-(a - c)) * I_sq

/-- **Prop 3.5 (f), the linearised triple equation**: tangents `da = ατ_a`, `db = βv`, `dc = γτ_c` (`v ≠ 0`) satisfy
`db − dc = i(da − dc)` iff `β = ε_a α + √2 ε_c γ`. -/
theorem rigid_lin {v : ℂ} (hv : v ≠ 0) (εa εc α β γ : ℝ) :
    β * v - γ * (εc * om * v) - I * (α * (-I * εa * v) - γ * (εc * om * v)) = 0 ↔
      β = εa * α + Real.sqrt 2 * εc * γ := by
  have e : β * v - γ * (εc * om * v) - I * (α * (-I * εa * v) - γ * (εc * om * v)) =
      v * ((β - εa * α - Real.sqrt 2 * εc * γ : ℝ) : ℂ) := by
    push_cast; linear_combination (γ * εc * v) * om_mul + (α * εa * v) * I_sq
  rw [e, mul_eq_zero, or_iff_right hv, ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- **Prop 3.5 (f), the ghost differential**: `dy = (1 + i)da − i dc = v(1 − i)(ε_a α + ε_c γ/√2)`. -/
theorem rigid_dy (v : ℂ) (εa εc α γ : ℝ) :
    (1 + I) * (α * (-I * εa * v)) - I * (γ * (εc * om * v)) = v * (1 - I) * (εa * α + εc * γ / r2) := by
  have h := om_rot
  field_simp
  linear_combination (γ * εc * v) * h - (α * εa * v * r2) * I_sq

/-- `dy ⊥ τ_c`: `Re(dy · conj τ_c) = 0` (`(1 − i)` is perpendicular to `(1 + i)`). -/
theorem rigid_perp (v : ℂ) (k εc : ℝ) : (v * (1 - I) * k * conj (εc * om * v)).re = 0 := by
  have hc : conj om = (1 - I) / r2 := by
    unfold om; rw [map_div₀, map_add, map_one, conj_I, conj_ofReal]; ring
  have hv := mul_conj v
  rw [map_mul, map_mul, conj_ofReal, hc]
  have : v * (1 - I) * k * (εc * ((1 - I) / r2) * conj v) =
      I * ((-2 * k * εc / Real.sqrt 2 * normSq v : ℝ) : ℂ) := by
    push_cast; rw [← hv]; field_simp; linear_combination (k * εc * v * conj v) * I_sq
  rw [this]; simp

/-- **Prop 3.5 (f), the kernel** (the standing direction of (a)): for `ε_a² = 1`, `dy = 0` iff `α = −ε_aε_c γ/√2`. -/
theorem rigid_kernel {v : ℂ} (hv : v ≠ 0) {εa εc α γ : ℝ} (hε : εa ^ 2 = 1) :
    v * (1 - I) * (εa * α + εc * γ / r2) = 0 ↔ α = -(εa * εc * γ / Real.sqrt 2) := by
  have h1 : (1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have e : (εa : ℂ) * α + εc * γ / r2 = ((εa * α + εc * γ / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, mul_eq_zero, mul_eq_zero, or_iff_right hv, or_iff_right h1, ofReal_eq_zero]
  constructor
  · intro h
    have : εa * (εa * α + εc * γ / Real.sqrt 2) = 0 := by rw [h, mul_zero]
    have h2 : εa ^ 2 * α + εa * εc * γ / Real.sqrt 2 = 0 := by rw [← this]; ring
    rw [hε, one_mul] at h2; linarith
  · intro h; rw [h]; field_simp; linear_combination (-(εc * γ)) * hε

end PartF2

/-! ## Axioms -/

#print axioms Gap.ParW107.tri4_abs_le
#print axioms Gap.ParW107.tri4_add_four
#print axioms Gap.ParW107.tri4_id
#print axioms Gap.ParW107.tri4_neg
#print axioms Gap.ParW107.tri4_add_two
#print axioms Gap.ParW107.three_pow_odd
#print axioms Gap.ParW107.tri4_add_two_pow
#print axioms Gap.ParW107.tri4_continuous
#print axioms Gap.ParW107.fA_summable
#print axioms Gap.ParW107.fA_continuous
#print axioms Gap.ParW107.fA_abs_le
#print axioms Gap.ParW107.fA_neg
#print axioms Gap.ParW107.fA_add_two
#print axioms Gap.ParW107.fA_zero
#print axioms Gap.ParW107.fA_two_sub
#print axioms Gap.ParW107.fA_two_add
#print axioms Gap.ParW107.fA_four_sub
#print axioms Gap.ParW107.fA_two
#print axioms Gap.ParW107.fA_four
#print axioms Gap.ParW107.fA_split
#print axioms Gap.ParW107.kn_third
#print axioms Gap.ParW107.kn_nonneg
#print axioms Gap.ParW107.fA_rescale
#print axioms Gap.ParW107.fA_band
#print axioms Gap.ParW107.f3_band
#print axioms Gap.ParW107.HypL1m.toHypL1
#print axioms Gap.ParW107.HypL1m.maxForm
#print axioms Gap.ParW107.le_loX
#print axioms Gap.ParW107.hiX_le
#print axioms Gap.ParW107.valley_lo
#print axioms Gap.ParW107.valley_hi
#print axioms Gap.ParW107.hill_hi
#print axioms Gap.ParW107.hill_lo
#print axioms Gap.ParW107.cliff_form
#print axioms Gap.ParW107.cliff_hyp
#print axioms Gap.ParW107.t1_pos
#print axioms Gap.ParW107.f3_lo
#print axioms Gap.ParW107.f3_hi
#print axioms Gap.ParW107.f3_zones
#print axioms Gap.ParW107.HypL1m.mono
#print axioms Gap.ParW107.third_cliff
#print axioms Gap.ParW107.third_L1_L2
#print axioms Gap.ParW107.third_L1_maxForm
#print axioms Gap.ParW107.third_d_window
#print axioms Gap.ParW107.third_n12
#print axioms Gap.ParW107.third_threshold
#print axioms Gap.ParW107.zig_left
#print axioms Gap.ParW107.zig_mid
#print axioms Gap.ParW107.zig_right
#print axioms Gap.ParW107.zig_certifies
#print axioms Gap.ParW107.zig_cliff_fails
#print axioms Gap.ParW107.gzig_fails
#print axioms Gap.ParW107.affine_fails
#print axioms Gap.ParW107.third_roles_fail
#print axioms Gap.ParW107.fa_zones
#print axioms Gap.ParW107.fa_L1_L2
#print axioms Gap.ParW107.twofifths_L1_L2
#print axioms Gap.ParW107.lem24_a
#print axioms Gap.ParW107.lem24_c
#print axioms Gap.ParW107.lem24_not_heavy
#print axioms Gap.ParW107.lem24_half_fails
#print axioms Gap.ParW107.lem24_threshold
#print axioms Gap.ParW107.sq2
#print axioms Gap.ParW107.sq2_ne
#print axioms Gap.ParW107.om_mul
#print axioms Gap.ParW107.om_rot
#print axioms Gap.ParW107.dust_eq
#print axioms Gap.ParW107.dust_iff
#print axioms Gap.ParW107.dust_contact
#print axioms Gap.ParW107.dust_contact_needs_sign
#print axioms Gap.ParW107.dust_ghost
#print axioms Gap.ParW107.ghost_shape
#print axioms Gap.ParW107.rigid_lin
#print axioms Gap.ParW107.rigid_dy
#print axioms Gap.ParW107.rigid_perp
#print axioms Gap.ParW107.rigid_kernel

end Gap.ParW107
