import Gap.ParW652
import Gap.ParW653

/-!
# ParW655: inequality (10) and Theorem 6 (b) in polar coordinates, with the numbers of the paper

Paper: "Folded spirals without inscribed squares", proof of Theorem 6: end of Step 2, Step 3 with (10), and Step 4. Over a line: `ParW653`, `ParW654`. Areas are `½∫ r² dθ`, angles are real numbers.

**Setting** (`Ring`). Outer graph `W` (in the paper `v`), legs `1 ≤ C₀ ≤ C ≤ 1 + w`, `w ≤ 1/200`, with Lipschitz constant `1/80` in `θ`; the squares over each angle `y ∈ [α, γ]` as in `ParW652`: `θ₁ 0 y = θ⁺(y)`, `θ₂ 0 y = θ⁻(y)`, with the signs of Step 1.
The corner `R` of the squares with free corner on the ray `y` runs along `r = E(θ)` from `C` to `C₀` with `0.96 ≤ -dE/dθ ≤ 1.05` (`steep`, (8) of the paper).

* **`ten`: (10), `V(z + t) - V(z) ≥ (4/5)·m·t`**, from `θ⁺(z) - z ≤ (6/5)(θ⁺(y) - y)`, for `y ≤ z`.
* **`theorem6b`: Theorem 6 (b)**, `V(c) - V(b) ≥ (4/5)·(c - b - 1/100)/(b + 1/100)·V(b)`, from `0.969g ≤ θ⁺ - y ≤ 1.027g`, `g(z) ≤ (9/8)g(y)` and `t ≤ 1/100`.
* `ten17`: `17/20` in place of `4/5`, if the two short squares are compared directly: `θ⁺(z) - z ≤ 1.08(θ⁺(y) - y)`. By Lemma 4 (a) and Lemma 1 of the paper the factor is `(1.001/0.999)·1.0652·(1.002/0.994) < 1.08` (`ratio_direct`).
* `steep_number`: the numbers `1.05` and `0.96` of (8) come from the slopes `-1.029` and `-0.972` in the frame at `y`, if the angle between `R` and the ray `y` is at most `0.00551`. With only the general bound `2w` for this angle `0.96` would be false (`steep_number_sharp`).

**Hypotheses, not proved here:** existence and absolute continuity of the squares and of the path, (8) itself, the sizes in Lemma 4 (c), (a) of the theorem, and the signs.
-/

namespace Gap.ParW655

open Set MeasureTheory
open Gap.ParW394 (Slope)
open Gap.ParW397 (int_half slope_cont)
open Gap.ParW646 (Path Q)
open Gap.ParW652 (Strip area S_law S_mono)
open Gap.ParW653 (triangle_down triangle_up arith cover)

variable {σ : ℂ} {W C C₀ : ℝ → ℝ} {r₁ θ₁ r₂ θ₂ : Fin 4 → ℝ → ℝ} {α β γ w P : ℝ}

/-! ## PART 1. Two numbers -/

/-- **(8):** slopes between `-1.029` and `-0.972` in the frame at `y` give `-1.05 ≤ dr/dθ ≤ -0.96`, if the point is at an angle `φ ≤ 0.00551` from the axis. For a direction `(1, -s)` at the point `r(sin φ, cos φ)`: `dr/dθ = r(sin φ - s·cos φ)/(cos φ + s·sin φ)`. -/
theorem steep_number {r s φ : ℝ} (hr : 0.9988 ≤ r) (hr' : r ≤ 1.0054) (hs : 0.972 ≤ s) (hs' : s ≤ 1.029) (h0 : 0 ≤ φ) (h1 : φ ≤ 0.00551) :
    0.96 ≤ r * (s * Real.cos φ - Real.sin φ) / (Real.cos φ + s * Real.sin φ) ∧ r * (s * Real.cos φ - Real.sin φ) / (Real.cos φ + s * Real.sin φ) ≤ 1.05 := by
  have s1 := Real.sin_le h0
  have s0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
  have c1 := Real.cos_le_one φ
  have c0 : 0.99998 ≤ Real.cos φ := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ)
    have := pow_le_pow_left₀ h0 h1 2
    linarith
  have s2 := s1.trans h1
  generalize Real.sin φ = S at *
  generalize Real.cos φ = c at *
  have sS := mul_nonneg (show 0 ≤ s by linarith) s0
  have pos : 0 < c + s * S := by linarith
  have a1 : 0.972 * c - S ≤ s * c - S := by have := mul_le_mul_of_nonneg_right hs (show 0 ≤ c by linarith); linarith
  constructor
  · rw [le_div_iff₀ pos]
    have b1 := mul_le_mul_of_nonneg_right hr (show 0 ≤ s * c - S by linarith)
    have b2 := mul_nonneg (show 0 ≤ s - 0.972 by linarith) (show 0 ≤ 0.9988 * c - 0.96 * S by linarith)
    linarith
  · rw [div_le_iff₀ pos]
    have b1 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ s * c - S by linarith)
    have b2 := mul_le_mul_of_nonneg_right hs' (show 0 ≤ c by linarith)
    linarith

/-- For the angle `1/100 = 2w` the number `0.96` is false. -/
theorem steep_number_sharp : 1 * (0.972 * Real.cos (1 / 100) - Real.sin (1 / 100)) / (Real.cos (1 / 100) + 0.972 * Real.sin (1 / 100)) < 0.953 := by
  have s1 := Real.sin_gt_sub_cube (x := 1 / 100) (by norm_num)
  have c1 := Real.cos_le_one (1 / 100)
  have c0 := Real.one_sub_sq_div_two_le_cos (x := 1 / 100)
  norm_num at s1 c0
  rw [div_lt_iff₀ (by norm_num; linarith)]
  norm_num; linarith

/-- The factor `6/5`: from Lemma 4 (c) and (a) of the theorem. -/
theorem ratio {g g' s x : ℝ} (h1 : 0.969 * g ≤ s) (h2 : x ≤ 1.027 * g') (h3 : g' ≤ 9 / 8 * g) (hg : 0 ≤ g) : x ≤ 6 / 5 * s := by linarith

/-- The factor `1.08`: from Lemma 1 and Lemma 4 (a), without the gap `g`. `h`, `h'` the heights of the outer graph over `R`, `ρ`, `ρ'` the sides, `q ≤ q'` the numbers `𝒬`. -/
theorem ratio_direct {h h' ρ ρ' q q' s x : ℝ} (hh : 0 ≤ h) (h1 : 0.994 * h ≤ s) (h2 : ρ ≤ 1.002 * h) (hρ : 0 ≤ ρ) (h3 : q ≤ 0.5315 * ρ ^ 2) (h4 : 0.4685 * ρ' ^ 2 ≤ q') (h5 : q' ≤ q) (h6 : 0.999 * h' ≤ ρ') (h7 : x ≤ 1.001 * h') : x ≤ 1.08 * s := by
  have a : ρ' ≤ 1.0652 * ρ := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow]; linarith [sq_nonneg ρ]
  linarith

/-! ## PART 2. The setting -/

/-- **The setting:** the strip in the ring with the squares and the paths of the corner `R`. -/
structure Ring (σ : ℂ) (W C C₀ : ℝ → ℝ) (r₁ θ₁ r₂ θ₂ : Fin 4 → ℝ → ℝ) (α γ w P : ℝ) : Prop where
  S : ∀ y ∈ Icc α γ, ∀ y' ∈ Icc α γ, y ≤ y' → Path σ W C r₁ θ₁ y y'
  L : ∀ y ∈ Icc α γ, ∀ y' ∈ Icc α γ, y ≤ y' → Path σ W C₀ r₂ θ₂ y y'
  f₁ : ∀ y ∈ Icc α γ, θ₁ 3 y = y
  f₂ : ∀ y ∈ Icc α γ, θ₂ 3 y = y
  I : ∀ y ∈ Icc α γ, C y ^ 2 ≤ r₁ 3 y ^ 2
  I' : ∀ y ∈ Icc α γ, r₂ 3 y ^ 2 ≤ C₀ y ^ 2
  hw : w ≤ 1 / 200
  sC : Slope (1 / 80) C
  sC₀ : Slope (1 / 80) C₀
  one : ∀ x ∈ Icc α (γ + P), 1 ≤ C₀ x
  o : ∀ x ∈ Icc α (γ + P), C₀ x ≤ C x
  top : ∀ x ∈ Icc α (γ + P), C x ≤ 1 + w
  pos : ∀ y ∈ Icc α γ, y < θ₁ 0 y
  ord : ∀ y ∈ Icc α γ, θ₁ 0 y ≤ θ₂ 0 y
  len : ∀ y ∈ Icc α γ, θ₂ 0 y - y ≤ P
  steep : ∀ y ∈ Icc α γ, ∃ E r θ, Path σ W E r θ 0 1 ∧ (∀ t ∈ uIcc (0 : ℝ) 1, θ 3 t = y) ∧ (∀ k, θ k 0 = θ₁ k y) ∧ (∀ k, θ k 1 = θ₂ k y) ∧
    E (θ₁ 0 y) = C (θ₁ 0 y) ∧ E (θ₂ 0 y) = C₀ (θ₂ 0 y) ∧ ∀ x ∈ Icc (θ₁ 0 y) (θ₂ 0 y), ∀ x' ∈ Icc (θ₁ 0 y) (θ₂ 0 y), x ≤ x' → 0.96 * (x' - x) ≤ E x - E x' ∧ E x - E x' ≤ 1.05 * (x' - x)

lemma sl {f : ℝ → ℝ} (hf : Slope (1 / 80) f) {s t : ℝ} (h : s ≤ t) : -(1 / 80 * (t - s)) ≤ f t - f s ∧ f t - f s ≤ 1 / 80 * (t - s) := by
  have := hf t s
  rw [abs_of_nonneg (sub_nonneg.2 h)] at this; exact abs_le.1 this

/-- **The way of `R` lies between the legs**, by (8). -/
lemma between {E : ℝ → ℝ} {x₁ x₂ : ℝ} (sC : Slope (1 / 80) C) (sC₀ : Slope (1 / 80) C₀) (a : E x₁ = C x₁) (b : E x₂ = C₀ x₂) (h : ∀ x ∈ Icc x₁ x₂, ∀ x' ∈ Icc x₁ x₂, x ≤ x' → 0.96 * (x' - x) ≤ E x - E x' ∧ E x - E x' ≤ 1.05 * (x' - x)) {x : ℝ} (hx : x ∈ Icc x₁ x₂) :
    C₀ x ≤ E x ∧ E x ≤ C x := by
  have i1 : x₁ ∈ Icc x₁ x₂ := ⟨le_rfl, hx.1.trans hx.2⟩
  have i2 : x₂ ∈ Icc x₁ x₂ := ⟨hx.1.trans hx.2, le_rfl⟩
  have h1 := (h x₁ i1 x hx hx.1).1; have h2 := (h x hx x₂ i2 hx.2).1
  have h3 := (sl sC hx.1).1; have h4 := (sl sC₀ hx.2).1
  constructor <;> linarith [hx.1, hx.2]

lemma Ring.inside (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ α γ w P) {y x : ℝ} (hy : y ∈ Icc α γ) (h1 : y ≤ x) (h2 : x ≤ θ₂ 0 y) : x ∈ Icc α (γ + P) := ⟨hy.1.trans h1, by linarith [H.len y hy, hy.2]⟩

/-- The setting of ParW652. -/
lemma Ring.strip (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ α γ w P) : Strip σ W C C₀ r₁ θ₁ r₂ θ₂ α γ := by
  refine ⟨H.S, H.L, H.f₁, H.f₂, H.I, H.I', H.ord, fun y hy => ?_⟩
  obtain ⟨E, r, θ, p, c, k0, k1, a, b, st⟩ := H.steep y hy
  refine ⟨E, r, θ, p, c, k0, k1, fun x hx => ?_⟩
  have B := between H.sC H.sC₀ a b st hx
  have o1 := H.one x (H.inside hy ((H.pos y hy).le.trans hx.1) hx.2)
  exact ⟨pow_le_pow_left₀ (by linarith) B.1 2, pow_le_pow_left₀ (by linarith) B.2 2⟩

/-! ## PART 3. Inequality (10) -/

/-- **(10) with the ratio `χ` of the short squares and the constant `κ` as parameters.** The numbers `1.05`, `0.96`, `0.47`, `0.995`, `1/80` are those of the paper. -/
theorem ten_gen (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ α γ w P) {κ χ τ δ : ℝ} (κ0 : 0 ≤ κ) (τ0 : 0 < τ) (h1 : κ ^ 2 * τ ≤ 4 * 0.47 * (1 - κ * χ)) (h2 : 1 / 80 ≤ (0.995 - δ) * τ) (h3 : κ ≤ 2 * 0.47 * δ)
    {y z : ℝ} (hy : y ∈ Icc α γ) (hz : z ∈ Icc α γ) (h : y ≤ z) (hχ : θ₁ 0 z - z ≤ χ * (θ₁ 0 y - y)) :
    κ * area C C₀ y (θ₁ 0 y) * (θ₂ 0 z - z) ≤ (θ₁ 0 y - y) * area C C₀ z (θ₂ 0 z) := by
  have mono := S_mono H.strip hy hz h
  have cC := slope_cont (by norm_num) H.sC; have cC₀ := slope_cont (by norm_num) H.sC₀
  obtain ⟨Y, r, θ, p, c, k0, k1, a, b, st⟩ := H.steep y hy
  obtain ⟨Z, r', θ', p', c', k0', k1', a', b', st'⟩ := H.steep z hz
  have lawy := S_law cC cC₀ p c
  have lawz := S_law cC cC₀ p' c'
  rw [show Q W C₀ θ 1 = Q W C₀ θ₂ y by simp only [Q, k1], show Q W C θ 0 = Q W C θ₁ y by simp only [Q, k0], k0, k1] at lawy
  rw [show Q W C₀ θ' 1 = Q W C₀ θ₂ z by simp only [Q, k1'], show Q W C θ' 0 = Q W C θ₁ z by simp only [Q, k0'], k0', k1'] at lawz
  have oy := H.ord y hy; have oz := H.ord z hz
  have py := H.pos y hy; have pz := H.pos z hz
  have By := fun x hx => between H.sC H.sC₀ a b st (x := x) hx
  have Bz := fun x hx => between H.sC H.sC₀ a' b' st' (x := x) hx
  have iq : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → ∀ s t : ℝ, IntervalIntegrable (fun x => f x ^ 2 - g x ^ 2) volume s t := fun hf hg s t => ((hf.pow 2).sub (hg.pow 2)).intervalIntegrable _ _
  have il : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → ∀ s t : ℝ, IntervalIntegrable (fun x => f x - g x) volume s t := fun hf hg s t => (hf.sub hg).intervalIntegrable _ _
  -- `½(f² - g²) ≥ f - g` for `f ≥ g ≥ 1`
  have low : ∀ {f g : ℝ → ℝ} {s t : ℝ}, Continuous f → Continuous g → s ≤ t → (∀ x ∈ Icc s t, 1 ≤ g x ∧ g x ≤ f x) → ∫ x in s..t, (f x - g x) ≤ area f g s t := fun {f g s t} hf hg hst hb => by
    have := intervalIntegral.integral_mono_on (μ := volume) hst ((il hf hg s t).const_mul 2) (iq hf hg s t) fun x hx => by
      have := hb x hx
      have := mul_nonneg (show 0 ≤ f x - g x by linarith) (show 0 ≤ f x + g x - 2 by linarith)
      show 2 * (f x - g x) ≤ f x ^ 2 - g x ^ 2
      linarith
    rw [intervalIntegral.integral_const_mul] at this
    unfold area; linarith
  -- the triangle over `y`: `0.47 f₁²`
  obtain ⟨f, hf⟩ : ∃ f, f = C (θ₁ 0 y) - C₀ (θ₁ 0 y) := ⟨_, rfl⟩
  have i1 : θ₁ 0 y ∈ Icc (θ₁ 0 y) (θ₂ 0 y) := ⟨le_rfl, oy⟩
  have i2 : θ₂ 0 y ∈ Icc (θ₁ 0 y) (θ₂ 0 y) := ⟨oy, le_rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; exact sub_nonneg.2 (H.o _ (H.inside hy py.le oy))
  have T1 : 0.47 * f ^ 2 ≤ area Y C₀ (θ₁ 0 y) (θ₂ 0 y) := by
    have t := triangle_down (h := fun x => Y x - C₀ x) (p.cC.sub cC₀) (a := θ₁ 0 y) (b := θ₂ 0 y) (A := f) (r := 1.05 + 1 / 80) (by norm_num) f0
      (by have := (st _ i1 _ i2 oy).2; have := (sl H.sC₀ oy).2; linarith)
      (fun x hx => sub_nonneg.2 (By x hx).1)
      (fun x hx => by have := (st _ i1 x hx hx.1).2; have := (sl H.sC₀ hx.1).2; linarith)
    have l := low p.cC cC₀ oy fun x hx => ⟨H.one x (H.inside hy (py.le.trans hx.1) hx.2), (By x hx).1⟩
    refine le_trans ?_ (t.trans l)
    rw [le_div_iff₀ (by norm_num)]
    linarith [sq_nonneg f]
  -- the triangle over `z`: `0.47 ζ²`
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = θ₂ 0 z - θ₁ 0 z := ⟨_, rfl⟩
  have T2 : 0.47 * ζ ^ 2 ≤ area C Z (θ₁ 0 z) (θ₂ 0 z) := by
    have t := triangle_up (h := fun x => C x - Z x) (cC.sub p'.cC) (r := 0.96 - 1 / 80) oz
      (fun x hx => by have := (st' _ ⟨le_rfl, oz⟩ x hx hx.1).1; have := (sl H.sC hx.1).1; linarith)
    have l := low cC p'.cC oz fun x hx => ⟨(H.one x (H.inside hz (pz.le.trans hx.1) hx.2)).trans (Bz x hx).1, (Bz x hx).2⟩
    rw [← hζ] at t
    refine le_trans ?_ (t.trans l)
    linarith [sq_nonneg ζ]
  have j1 : area C C₀ z (θ₂ 0 z) = area C C₀ z (θ₁ 0 z) + area Z C₀ (θ₁ 0 z) (θ₂ 0 z) + area C Z (θ₁ 0 z) (θ₂ 0 z) := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (iq cC cC₀ z (θ₁ 0 z)) (iq cC cC₀ (θ₁ 0 z) (θ₂ 0 z))
    have e2 : (∫ x in (θ₁ 0 z)..(θ₂ 0 z), (C x ^ 2 - C₀ x ^ 2)) = (∫ x in (θ₁ 0 z)..(θ₂ 0 z), (Z x ^ 2 - C₀ x ^ 2)) + ∫ x in (θ₁ 0 z)..(θ₂ 0 z), (C x ^ 2 - Z x ^ 2) := by
      rw [← intervalIntegral.integral_add (iq p'.cC cC₀ _ _) (iq cC p'.cC _ _)]
      exact intervalIntegral.integral_congr fun x _ => by ring
    unfold area; linarith
  -- the mean `m` and `f₁ ≥ 0.995 m - s/80`
  obtain ⟨s, hs⟩ : ∃ s, s = θ₁ 0 y - y := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  obtain ⟨M, hM⟩ : ∃ M, area C C₀ y (θ₁ 0 y) = M * s := ⟨area C C₀ y (θ₁ 0 y) / s, by field_simp⟩
  have bd : ∀ x ∈ Icc y (θ₁ 0 y), 1 ≤ C₀ x ∧ C₀ x ≤ C x ∧ C x ≤ 1 + w := fun x hx => by
    have i := H.inside hy hx.1 (hx.2.trans oy); exact ⟨H.one x i, H.o x i, H.top x i⟩
  have M0 : 0 ≤ M := by
    have := low cC cC₀ py.le fun x hx => ⟨(bd x hx).1, (bd x hx).2.1⟩
    have := intervalIntegral.integral_nonneg (μ := volume) py.le fun x hx => sub_nonneg.2 (bd x hx).2.1
    exact nonneg_of_mul_nonneg_left (by rw [← hM]; linarith) s0
  have sb : Slope (1 / 40) fun x => C x - C₀ x := fun x x' => by
    have x1 := H.sC x x'; have x2 := H.sC₀ x x'
    rw [show C x - C₀ x - (C x' - C₀ x') = (C x - C x') - (C₀ x - C₀ x') by ring]
    exact (abs_sub _ _).trans (by linarith)
  have up : area C C₀ y (θ₁ 0 y) ≤ 1.005 * ∫ x in y..(θ₁ 0 y), (C x - C₀ x) := by
    have := intervalIntegral.integral_mono_on (μ := volume) py.le (iq cC cC₀ _ _) ((il cC cC₀ _ _).const_mul 2.01) fun x hx => by
      have b := bd x hx
      have := mul_nonneg (show 0 ≤ C x - C₀ x by linarith) (show 0 ≤ 2.01 - (C x + C₀ x) by linarith [H.hw])
      show C x ^ 2 - C₀ x ^ 2 ≤ 2.01 * (C x - C₀ x)
      linarith
    rw [intervalIntegral.integral_const_mul] at this
    unfold area; linarith
  have fM : 0.995 * M - 1 / 80 * s ≤ f := by
    have x1 := (abs_le.1 (int_half (by norm_num) sb py.le).2).2
    rw [← hs] at x1
    have x2 : M * s ≤ 1.005 * (f * s + 1 / 80 * s ^ 2) := by rw [← hM, hf]; linarith
    have x3 : M ≤ 1.005 * (f + 1 / 80 * s) := le_of_mul_le_mul_right (by linarith) s0
    linarith
  have ar := arith (g := 0.47) (c := 0.995) (d := 1 / 80) (M := M) (f := f) (s := s) (x := θ₁ 0 z - z) (ζ := ζ) κ0 (by norm_num) (by norm_num) τ0 h1 h2 h3 M0 s0.le (by linarith) fM (by rw [hs]; exact hχ)
  have fin : M * s + 0.47 * f ^ 2 + 0.47 * ζ ^ 2 ≤ area C C₀ z (θ₂ 0 z) := by rw [j1]; linarith
  rw [hM, ← hs]
  calc κ * (M * s) * (θ₂ 0 z - z) = s * (κ * M * (θ₁ 0 z - z + ζ)) := by rw [hζ]; ring
    _ ≤ s * area C C₀ z (θ₂ 0 z) := mul_le_mul_of_nonneg_left (ar.trans fin) s0.le

/-- **Inequality (10) of the paper**, with `6/5`, threshold `s/9`, `0.88`. -/
theorem ten (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ α γ w P) {y z : ℝ} (hy : y ∈ Icc α γ) (hz : z ∈ Icc α γ) (h : y ≤ z) (hχ : θ₁ 0 z - z ≤ 6 / 5 * (θ₁ 0 y - y)) :
    4 / 5 * area C C₀ y (θ₁ 0 y) * (θ₂ 0 z - z) ≤ (θ₁ 0 y - y) * area C C₀ z (θ₂ 0 z) :=
  ten_gen H (τ := 1 / 9) (δ := 0.88) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy hz h hχ

/-- `17/20`, if the short squares grow by at most the factor `1.08`. -/
theorem ten17 (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ α γ w P) {y z : ℝ} (hy : y ∈ Icc α γ) (hz : z ∈ Icc α γ) (h : y ≤ z) (hχ : θ₁ 0 z - z ≤ 1.08 * (θ₁ 0 y - y)) :
    17 / 20 * area C C₀ y (θ₁ 0 y) * (θ₂ 0 z - z) ≤ (θ₁ 0 y - y) * area C C₀ z (θ₂ 0 z) :=
  ten_gen H (τ := 0.2) (δ := 0.93) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy hz h hχ

/-! ## PART 4. Step 4 -/

/-- The covering in the ring with a constant `κ`. -/
theorem covering (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ α γ w P) {ε κ : ℝ} (κ0 : 0 ≤ κ) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hε : 0 < ε) (lo : ∀ y ∈ Icc α γ, ε ≤ θ₁ 0 y - y)
    (T : ∀ y ∈ Icc α γ, ∀ z ∈ Icc α γ, y ≤ z → κ * area C C₀ y (θ₁ 0 y) * (θ₂ 0 z - z) ≤ (θ₁ 0 y - y) * area C C₀ z (θ₂ 0 z)) :
    κ * ((γ - β - P) / (β - α + P)) * area C C₀ α β ≤ area C C₀ β γ := by
  have ih : ∀ s t : ℝ, IntervalIntegrable (fun x => C x ^ 2 - C₀ x ^ 2) volume s t := fun s t => (((slope_cont (by norm_num) H.sC).pow 2).sub ((slope_cont (by norm_num) H.sC₀).pow 2)).intervalIntegrable _ _
  let F : ℝ → ℝ := fun y => area C C₀ α y
  have dF : ∀ s t, F t - F s = area C C₀ s t := fun s t => by
    have := intervalIntegral.integral_interval_sub_left (ih α t) (ih α s)
    simp only [F, area]; linarith
  have mF : MonotoneOn F (Icc α (γ + P)) := fun s hs t ht h => by
    have := dF s t
    have := intervalIntegral.integral_nonneg (μ := volume) h fun x hx => by
      have i : x ∈ Icc α (γ + P) := ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
      exact sub_nonneg.2 (pow_le_pow_left₀ (by linarith [H.one x i]) (H.o x i) 2)
    simp only [area] at *; linarith
  have i1 : ∀ y ∈ Icc α β, y ∈ Icc α γ := fun y hy => ⟨hy.1, hy.2.trans hβγ⟩
  have i2 : ∀ z ∈ Icc β γ, z ∈ Icc α γ := fun z hz => ⟨hαβ.trans hz.1, hz.2⟩
  have := cover (F := F) (R := θ₁ 0) (R' := θ₂ 0) hαβ hβγ hε κ0 mF (fun y hy => ⟨lo y (i1 y hy), by linarith [H.ord y (i1 y hy), H.len y (i1 y hy)]⟩)
    (fun z hz => ⟨by linarith [lo z (i2 z hz), H.ord z (i2 z hz)], H.len z (i2 z hz)⟩) (fun y hy z hz => by rw [dF, dF]; exact T y (i1 y hy) z (i2 z hz) (hy.2.trans hz.1))
  rwa [dF, dF] at this

/-- **Theorem 6 (b) of the paper**, with its numbers: `b = β`, `c = γ`, tip at `0`. `g` is the distance to the outer graph; the hypotheses on it are Lemma 4 (c) and (a) of the theorem. -/
theorem theorem6b {b c ε : ℝ} (H : Ring σ W C C₀ r₁ θ₁ r₂ θ₂ 0 c w (1 / 100)) {g : ℝ → ℝ} (hb : 0 ≤ b) (hc : b ≤ c) (hε : 0 < ε) (g0 : ∀ y ∈ Icc 0 c, ε ≤ g y)
    (size : ∀ y ∈ Icc 0 c, 0.969 * g y ≤ θ₁ 0 y - y ∧ θ₁ 0 y - y ≤ 1.027 * g y) (ga : ∀ y ∈ Icc 0 c, ∀ z ∈ Icc 0 c, y ≤ z → g z ≤ 9 / 8 * g y) :
    4 / 5 * ((c - b - 1 / 100) / (b + 1 / 100)) * area C C₀ 0 b ≤ area C C₀ 0 c - area C C₀ 0 b := by
  have k := covering H (ε := 0.969 * ε) (κ := 4 / 5) (by norm_num) hb hc (by linarith) (fun y hy => by linarith [g0 y hy, (size y hy).1])
    fun y hy z hz h => ten H hy hz h (ratio (size y hy).1 (size z hz).2 (ga y hy z hz h) (hε.le.trans (g0 y hy)))
  have ih : ∀ s t : ℝ, IntervalIntegrable (fun x => C x ^ 2 - C₀ x ^ 2) volume s t := fun s t => (((slope_cont (by norm_num) H.sC).pow 2).sub ((slope_cont (by norm_num) H.sC₀).pow 2)).intervalIntegrable _ _
  have j := intervalIntegral.integral_add_adjacent_intervals (ih 0 b) (ih b c)
  rw [sub_zero] at k
  unfold area at k ⊢; linarith

end Gap.ParW655
