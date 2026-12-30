import Gap.ParW650

/-!
# ParW653: two squares and one strip, over a line, with `4/5` and `9/10`

Paper: "Folded spirals without inscribed squares", proof of Theorem 6, Step 3 with inequality (10), and Step 4, for graphs over a line. Setting and names as in `ParW650`: `w` (in the paper `v`), legs `m ≤ u` (`C₀ ≤ C`), `V` the area of the strip.

**(10) over a line.** `y ≤ z`; `s = r₁ - y` the width of the short square over `y`, `t = s₂ - z` that of the long square over `z`. Then `V(z + t) - V(z) ≥ κ·M·t`, `M = (V(y + s) - V(y))/s` the mean thickness over the short square. Written without division: `κ·area[y, r₁]·(s₂ - z) ≤ (r₁ - y)·area[z, s₂]`.

* **`ten`**: `κ = 4/5` for slopes `K ≤ 1/25`.
* **`ten_sharp`**: `κ = 9/10` for slopes `K ≤ 1/80`, the slope of Proposition 8 of the paper.
* `ten_gen`: the inequality with all numbers as parameters.

**The proof is that of the paper:** `area[z, s₂] = S(z) + ∫ (u - η) ≥ S(y) + gζ²`, `S(y) ≥ M·s + g·f₁²`; the two triangles are `triangle_down` and `triangle_up`, the case distinction `M ≤ τs` or `M ≥ τs` is in `arith`. `f₁` is the thickness at `r₁`, `ζ = s₂ - s₁`.
**One difference:** the paper compares the short squares over `y` and `z` through the gap `g`, `1.027·(9/8)/0.969 ≤ 6/5`. Comparing the two squares directly by `𝒬` gives `1.026` in place of `6/5` here (`short_gen`); this makes `9/10` possible.

* **`cover`**: Step 4, for any function `F` and any two families of steps.
-/

namespace Gap.ParW653

open Set MeasureTheory
open Gap.ParW394 (Slope)
open Gap.ParW397 (Fam G int_half G_bounds slope_cont)
open Gap.ParW647 (sizes foot_le)
open Gap.ParW650 (Leg2 Locus eta eta_slope area S_law S_mono cross Q_anti locus_exists fill_ge fill_le)

variable {w u m p q p' q' : ℝ → ℝ} {K ℓ a c : ℝ}

/-! ## PART 1. Tools for both forms -/

/-- A function that starts at height `A` and falls at rate at most `r`, down to `0` at the latest at `b`: area at least `A²/(2r)`. -/
lemma triangle_down {h : ℝ → ℝ} (ch : Continuous h) {a b A r : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hb : A ≤ r * (b - a)) (h0 : ∀ x ∈ Icc a b, 0 ≤ h x) (h1 : ∀ x ∈ Icc a b, A - r * (x - a) ≤ h x) : A ^ 2 / (2 * r) ≤ ∫ x in a..b, h x := by
  have i : ∀ s t, IntervalIntegrable h volume s t := fun s t => ch.intervalIntegrable s t
  have e0 : 0 ≤ A / r := div_nonneg hA hr.le
  have e1 : a + A / r ≤ b := by have := (div_le_iff₀' hr).2 hb; linarith
  have j := intervalIntegral.integral_add_adjacent_intervals (i a (a + A / r)) (i (a + A / r) b)
  have n := intervalIntegral.integral_nonneg (μ := volume) e1 fun x hx => h0 x ⟨by linarith [hx.1], hx.2⟩
  have k := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a + A / r by linarith) ((by fun_prop : Continuous fun x => A - r * (x - a)).intervalIntegrable _ _) (i _ _) fun x hx => h1 x ⟨hx.1, hx.2.trans e1⟩
  have v : ∫ x in a..(a + A / r), (A - r * (x - a)) = A ^ 2 / (2 * r) := by
    rw [intervalIntegral.integral_sub (by simp) ((by fun_prop : Continuous fun x => r * (x - a)).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x) a]
    simp; field_simp; ring
  linarith

/-- A function that starts at `0` and grows at rate at least `r`. -/
lemma triangle_up {h : ℝ → ℝ} (ch : Continuous h) {a b r : ℝ} (hab : a ≤ b) (h1 : ∀ x ∈ Icc a b, r * (x - a) ≤ h x) : r * (b - a) ^ 2 / 2 ≤ ∫ x in a..b, h x := by
  have k := intervalIntegral.integral_mono_on (μ := volume) hab ((by fun_prop : Continuous fun x => r * (x - a)).intervalIntegrable _ _) (ch.intervalIntegrable _ _) h1
  have v : ∫ x in a..b, r * (x - a) = r * (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x) a]
    simp; ring
  linarith

/-- **The case distinction of Step 3.** `M` mean thickness, `f` thickness at the corner, `s` short square over `y`, `x ≤ χs` short square over `z`, `ζ` the way across the strip. The paper has `κ = 4/5`, `g = 0.47`, `χ = 6/5`, `τ = 1/9`, `c = 0.995`, `d = 1/80`, `δ = 0.88`. -/
lemma arith {κ g χ τ c d δ M f s x ζ : ℝ} (κ0 : 0 ≤ κ) (g0 : 0 < g) (d0 : 0 ≤ d) (τ0 : 0 < τ) (h1 : κ ^ 2 * τ ≤ 4 * g * (1 - κ * χ)) (h2 : d ≤ (c - δ) * τ) (h3 : κ ≤ 2 * g * δ)
    (M0 : 0 ≤ M) (s0 : 0 ≤ s) (ζ0 : 0 ≤ ζ) (hf : c * M - d * s ≤ f) (hx : x ≤ χ * s) : κ * M * (x + ζ) ≤ M * s + g * f ^ 2 + g * ζ ^ 2 := by
  have a1 := mul_le_mul_of_nonneg_left hx (mul_nonneg κ0 M0)
  rcases le_total M (τ * s) with h | h
  · -- `M ≤ τs`
    have b1 : κ ^ 2 * M ^ 2 ≤ 4 * g * ((1 - κ * χ) * (M * s)) := by
      have x1 := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg κ) M0)
      have x2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg M0 s0)
      linarith
    have b2 := sq_nonneg (2 * g * ζ - κ * M)
    have b3 : 4 * g * (κ * M * ζ) ≤ 4 * g * (g * ζ ^ 2 + (1 - κ * χ) * (M * s)) := by linarith
    have b4 := le_of_mul_le_mul_left b3 (by linarith)
    have := mul_nonneg g0.le (sq_nonneg f)
    linarith
  · -- `M ≥ τs`
    have b1 : d * s ≤ (c - δ) * M := by
      have x1 := mul_le_mul_of_nonneg_right h2 s0
      have cd : 0 ≤ c - δ := by
        by_contra hc
        have := mul_neg_of_neg_of_pos (not_le.1 hc) τ0; linarith
      have x2 := mul_le_mul_of_nonneg_left h cd
      linarith
    have b2 : δ * M ≤ f := by linarith
    have b3 := mul_le_mul_of_nonneg_right b2 ζ0
    have b4 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 2 * g by linarith)
    have b5 := mul_le_mul_of_nonneg_right h3 (mul_nonneg M0 ζ0)
    have b6 := mul_nonneg g0.le (sq_nonneg (f - ζ))
    have b7 : κ * χ ≤ 1 := by
      by_contra hc
      have := mul_neg_of_pos_of_neg (show 0 < 4 * g by linarith) (show 1 - κ * χ < 0 by linarith [not_le.1 hc])
      have := mul_nonneg (sq_nonneg κ) τ0.le
      linarith
    have b8 := mul_le_mul_of_nonneg_right b7 (mul_nonneg M0 s0)
    linarith

/-- **Step 4, the covering.** Steps `y ↦ R y` from `[α, β]` and `z ↦ R' z` from `[β, γ]`, all of length at most `P`; the mean growth of `F` over each `R'`-step is at least `κ` times that over each `R`-step. -/
lemma cover {F R R' : ℝ → ℝ} {α β γ ε P κ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ) (hε : 0 < ε) (hκ : 0 ≤ κ) (mF : MonotoneOn F (Icc α (γ + P))) (s1 : ∀ y ∈ Icc α β, ε ≤ R y - y ∧ R y - y ≤ P) (s2 : ∀ z ∈ Icc β γ, ε ≤ R' z - z ∧ R' z - z ≤ P)
    (cmp : ∀ y ∈ Icc α β, ∀ z ∈ Icc β γ, κ * (F (R y) - F y) * (R' z - z) ≤ (R y - y) * (F (R' z) - F z)) : κ * ((γ - β - P) / (β - α + P)) * (F β - F α) ≤ F γ - F β := by
  have iα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have P0 : 0 < P := by linarith [(s1 α iα).1, (s1 α iα).2]
  have big : ∀ y ∈ Icc α γ, y ∈ Icc α (γ + P) := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have tot : ∀ y ∈ Icc α β, 0 ≤ F (R y) - F y ∧ F (R y) - F y ≤ F (γ + P) - F α := fun y hy => by
    have s := s1 y hy
    have i1 := big y ⟨hy.1, hy.2.trans hβγ⟩
    have i2 : R y ∈ Icc α (γ + P) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := mF i1 i2 (by linarith)
    have := mF i2 (⟨by linarith, le_rfl⟩ : γ + P ∈ Icc α (γ + P)) i2.2
    have := mF (big α ⟨le_rfl, hαβ.trans hβγ⟩) i1 hy.1
    constructor <;> linarith
  let X : Set ℝ := (fun y => (F (R y) - F y) / (R y - y)) '' Icc α β
  have bX : BddAbove X := by
    refine ⟨(F (γ + P) - F α) / ε, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact div_le_div₀ ((tot y hy).1.trans (tot y hy).2) (tot y hy).2 hε (s1 y hy).1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = sSup X := ⟨_, rfl⟩
  have leμ : ∀ y ∈ Icc α β, (F (R y) - F y) / (R y - y) ≤ μ := fun y hy => by rw [hμ]; exact le_csSup bX (mem_image_of_mem (fun y => (F (R y) - F y) / (R y - y)) hy)
  have μ0 : 0 ≤ μ := (div_nonneg (tot α iα).1 (by linarith [(s1 α iα).1])).trans (leμ α iα)
  have up := fill_le (F := F) (st := R) (P := P) (μ := μ) hε μ0 (mF.mono (Icc_subset_Icc le_rfl (by linarith))) s1
    (fun y hy => by have := leμ y hy; rwa [div_le_iff₀ (by linarith [(s1 y hy).1])] at this) hαβ
  have dn := fill_ge (F := F) (st := R') (P := P) (ν := κ * μ) hε (mul_nonneg hκ μ0) (mF.mono (Icc_subset_Icc hαβ (by linarith))) s2
    (fun z hz => by
      have pos : 0 < R' z - z := by linarith [(s2 z hz).1]
      rcases hκ.eq_or_lt with k0 | k0
      · rw [← k0, zero_mul, zero_mul]
        exact sub_nonneg.2 (mF (big z ⟨hαβ.trans hz.1, hz.2⟩) ⟨by linarith [hz.1], by linarith [hz.2, (s2 z hz).2]⟩ (by linarith))
      · have : μ ≤ (F (R' z) - F z) / (κ * (R' z - z)) := by
          rw [hμ]
          refine csSup_le ((nonempty_Icc.2 hαβ).image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          show (F (R y) - F y) / (R y - y) ≤ _
          rw [div_le_div_iff₀ (by linarith [(s1 y hy).1]) (mul_pos k0 pos)]
          linarith [cmp y hy z hz]
        rw [le_div_iff₀ (mul_pos k0 pos)] at this; linarith) hβγ
  have q0 : 0 < β - α + P := by linarith
  have e : κ * ((γ - β - P) / (β - α + P)) * (F β - F α) = κ * (γ - β - P) * (F β - F α) / (β - α + P) := by ring
  rw [e, div_le_iff₀ q0]
  have a1 := mF (big α ⟨le_rfl, hαβ.trans hβγ⟩) (big β ⟨hαβ, hβγ⟩) hαβ
  have a2 := mF (big β ⟨hαβ, hβγ⟩) (big γ ⟨hαβ.trans hβγ, le_rfl⟩) hβγ
  rcases le_or_gt (γ - β - P) 0 with n | n
  · have x1 := mul_nonneg (mul_nonneg hκ (neg_nonneg.2 n)) (sub_nonneg.2 a1)
    have x2 := mul_nonneg (sub_nonneg.2 a2) q0.le
    linarith
  · have x1 := mul_le_mul_of_nonneg_left up (mul_nonneg hκ n.le)
    have x2 := mul_le_mul_of_nonneg_right dn q0.le
    linarith

/-! ## PART 2. The flat estimates with the slope as a parameter -/

variable {Q : ℝ → ℝ} {y k e : ℝ}

/-- The way `η` of the lower right corner falls with slopes between `-(1 + e)` and `-(1 - e)`, `e = k(1 - k)/(1 - 2k)`. -/
lemma fall_gen (hw : Slope K w) (L : Locus w y Q) (hk : K ≤ k) (k0 : 0 ≤ k) (k8 : k ≤ 1 / 8) (he : k * (1 - k) ≤ e * (1 - 2 * k)) {x x' : ℝ} (h : x ≤ x') :
    (1 - e) * (x' - x) ≤ eta w y Q x - eta w y Q x' ∧ eta w y Q x - eta w y Q x' ≤ (1 + e) * (x' - x) := by
  have e1 := L.e (x - y); have e2 := L.e (x' - y)
  rw [show y + (x - y) - Q (x - y) = x - Q (x - y) by ring] at e1
  rw [show y + (x' - y) - Q (x' - y) = x' - Q (x' - y) by ring] at e2
  obtain ⟨D, hD⟩ : ∃ D, D = |Q (x' - y) - Q (x - y)| := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact abs_nonneg _
  have X0 := sub_nonneg.2 h
  have A : |w (x' - Q (x' - y)) - w (x - Q (x - y))| ≤ k * ((x' - x) + D) := by
    refine (hw _ _).trans (mul_le_mul hk ?_ (abs_nonneg _) k0)
    rw [show x' - Q (x' - y) - (x - Q (x - y)) = (x' - x) - (Q (x' - y) - Q (x - y)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg X0, hD]
  have B : |w (y - Q (x' - y)) - w (y - Q (x - y))| ≤ k * D := by
    refine (hw _ _).trans (mul_le_mul hk ?_ (abs_nonneg _) k0)
    rw [show y - Q (x' - y) - (y - Q (x - y)) = -(Q (x' - y) - Q (x - y)) by ring, abs_neg, hD]
  have A' := abs_le.1 A; have B' := abs_le.1 B
  have C : D ≤ k * ((x' - x) + D) + k * D := by rw [hD, abs_le]; rw [hD] at A' B'; constructor <;> linarith
  have E : k * ((x' - x) + D) ≤ e * (x' - x) := by
    refine le_of_mul_le_mul_left (a := 1 - 2 * k) ?_ (by linarith)
    have x1 := mul_le_mul_of_nonneg_left (show (1 - 2 * k) * D ≤ k * (x' - x) by linarith) k0
    have x2 := mul_le_mul_of_nonneg_right he X0
    linarith
  simp only [eta]
  constructor <;> linarith [A'.1, A'.2]

/-- The short squares do not grow by more than the factor `χ`. -/
lemma short_gen (H : Leg2 K ℓ a c w u m p q p' q') {χ : ℝ} (hk : K ≤ k) (k8 : k ≤ 1 / 8) (χ0 : 0 ≤ χ) (hχ : 1 / 2 + k + k ^ 2 / 2 ≤ χ ^ 2 * (1 / 2 - k)) {r s : ℝ} (hr : r ∈ Icc a c) (hs : s ∈ Icc a c) (h : r ≤ s) (ha : a ≤ r - p r) : p s ≤ χ * p r := by
  have g := Q_anti H.T H.I hr hs h ha
  have z := sizes H.h0 H.h1 H.hw H.F (H.T.hd r hr)
  have z' := sizes H.h0 H.h1 H.hw H.F (H.T.hd s hs)
  have b := (G_bounds H.h0 H.hw H.hu H.F z.1.le).2
  have b' := (G_bounds H.h0 H.hw H.hu H.F z'.1.le).1
  have q2 : q r ^ 2 ≤ k ^ 2 * p r ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (z.2.2.2.trans (mul_le_mul_of_nonneg_right hk z.1.le)) 2
    rw [sq_abs, mul_pow] at this; exact this
  have k1 := mul_le_mul_of_nonneg_right hk (sq_nonneg (p r))
  have k2 := mul_le_mul_of_nonneg_right hk (sq_nonneg (p s))
  have k3 := mul_le_mul_of_nonneg_right hχ (sq_nonneg (p r))
  refine le_of_sq_le_sq ?_ (mul_nonneg χ0 z.1.le)
  refine le_of_mul_le_mul_left (a := 1 / 2 - k) ?_ (by linarith)
  rw [mul_pow]
  linarith [sq_nonneg (q s)]

/-- **(10), flat form, with parameters:** slope `k`, rate `e` as in `fall_gen`, area factor `g` of the two triangles, ratio `χ` of the short squares, threshold `τ`. -/
theorem ten_gen (H : Leg2 K ℓ a c w u m p q p' q') {g κ χ τ δ : ℝ} (hk : K ≤ k) (k0 : 0 ≤ k) (k8 : k ≤ 1 / 8) (he : k * (1 - k) ≤ e * (1 - 2 * k)) (e0 : 0 ≤ e) (g0 : 0 < g) (g1 : 2 * g * (1 + e + k) ≤ 1) (g2 : 2 * g ≤ 1 - e - k)
    (χ0 : 0 ≤ χ) (hχ : 1 / 2 + k + k ^ 2 / 2 ≤ χ ^ 2 * (1 / 2 - k)) (κ0 : 0 ≤ κ) (τ0 : 0 < τ) (h1 : κ ^ 2 * τ ≤ 4 * g * (1 - κ * χ)) (h2 : k ≤ (1 - δ) * τ) (h3 : κ ≤ 2 * g * δ)
    {y z r₁ r₂ s₁ s₂ : ℝ} (ha : a ≤ y) (h : y ≤ z) (i₁ : r₁ ∈ Icc a c) (i₂ : r₂ ∈ Icc a c) (j₁ : s₁ ∈ Icc a c) (j₂ : s₂ ∈ Icc a c) (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (f₁ : s₁ - p s₁ = z) (f₂ : s₂ - p' s₂ = z) :
    κ * area u m y r₁ * (s₂ - z) ≤ (r₁ - y) * area u m z s₂ := by
  have h0 := H.h0; have h8 := H.h1
  have mono := S_mono H ha h i₁ i₂ j₁ j₂ e₁ e₂ f₁ f₂
  have p0 := (sizes h0 h8 H.hw H.F (H.T.hd r₁ i₁)).1
  have sh := short_gen H hk k8 χ0 hχ i₁ j₁ ((foot_le h8 H.hw H.hu H.F).1 (by rw [e₁, f₁]; exact h)) (by rw [e₁]; exact ha)
  obtain ⟨Qy, L⟩ := locus_exists h0 h8 H.hw y
  obtain ⟨Qz, L'⟩ := locus_exists h0 h8 H.hw z
  obtain ⟨o1, C1⟩ := cross h8 H.hw H.hu H.hm H.F H.F' L e₁ e₂ (H.o _ i₂)
  obtain ⟨o2, C2⟩ := cross h8 H.hw H.hu H.hm H.F H.F' L' f₁ f₂ (H.o _ j₂)
  have lawy := S_law h0 h8 H.hw H.hu H.hm H.F H.F' L e₁ e₂ o1
  have lawz := S_law h0 h8 H.hw H.hu H.hm H.F H.F' L' f₁ f₂ o2
  have cu := slope_cont h0 H.hu; have cm := slope_cont h0 H.hm
  have cy := slope_cont (by norm_num) (eta_slope h8 H.hw L); have cz := slope_cont (by norm_num) (eta_slope h8 H.hw L')
  have E1 := (L.fam h8 H.hw H.F e₁).1; have E2 := (L.fam h8 H.hw H.F' e₂).1
  have E3 := (L'.fam h8 H.hw H.F f₁).1
  have kk : ∀ {f : ℝ → ℝ}, Slope K f → ∀ s t, s ≤ t → -(k * (t - s)) ≤ f t - f s ∧ f t - f s ≤ k * (t - s) := fun hf s t h => by
    have := (hf t s).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.2 h)] at this; exact abs_le.1 this
  -- the triangle over `y`
  obtain ⟨f, hf⟩ : ∃ f, f = u r₁ - m r₁ := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; exact sub_nonneg.2 (H.o _ i₁)
  have rp : 0 < 1 + e + k := by linarith
  have T1 : g * f ^ 2 ≤ ∫ x in r₁..r₂, (eta w y Qy x - m x) := by
    have t := triangle_down (h := fun x => eta w y Qy x - m x) (cy.sub cm) (a := r₁) (b := r₂) (A := f) rp f0
      (by have := (fall_gen H.hw L hk k0 k8 he o1).2; have := (kk H.hm r₁ r₂ o1).2; linarith)
      (fun x hx => sub_nonneg.2 (C1 x hx).1)
      (fun x hx => by have := (fall_gen H.hw L hk k0 k8 he hx.1).2; have := (kk H.hm r₁ x hx.1).2; linarith)
    refine le_trans ?_ t
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg f); linarith
  -- the triangle over `z`
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = s₂ - s₁ := ⟨_, rfl⟩
  have T2 : g * ζ ^ 2 ≤ ∫ x in s₁..s₂, (u x - eta w z Qz x) := by
    have t := triangle_up (h := fun x => u x - eta w z Qz x) (cu.sub cz) (r := 1 - e - k) o2
      (fun x hx => by have := (fall_gen H.hw L' hk k0 k8 he hx.1).1; have := (kk H.hu s₁ x hx.1).1; linarith)
    rw [← hζ] at t
    have := mul_le_mul_of_nonneg_right g2 (sq_nonneg ζ); linarith
  have iv : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → ∀ s t : ℝ, IntervalIntegrable (fun x => f x - g x) volume s t := fun hf hg s t => (hf.sub hg).intervalIntegrable _ _
  have j1 := intervalIntegral.integral_add_adjacent_intervals (iv cu cm z s₁) (iv cu cm s₁ s₂)
  have j2 : (∫ x in s₁..s₂, (u x - m x)) = (∫ x in s₁..s₂, (eta w z Qz x - m x)) + ∫ x in s₁..s₂, (u x - eta w z Qz x) := by
    rw [← intervalIntegral.integral_add (iv cz cm _ _) (iv cu cz _ _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  -- the mean thickness
  obtain ⟨s, hs⟩ : ∃ s, s = r₁ - y := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  obtain ⟨M, hM⟩ : ∃ M, area u m y r₁ = M * s := ⟨area u m y r₁ / s, by field_simp⟩
  have A0 : 0 ≤ area u m y r₁ := intervalIntegral.integral_nonneg (by linarith) fun x hx => sub_nonneg.2 (H.o x ⟨ha.trans hx.1, hx.2.trans i₁.2⟩)
  have M0 : 0 ≤ M := by rw [hM] at A0; exact nonneg_of_mul_nonneg_left A0 s0
  have sb : Slope (2 * k) fun x => u x - m x := fun x x' => by
    have x1 := H.hu x x'; have x2 := H.hm x x'
    have := mul_le_mul_of_nonneg_right hk (abs_nonneg (x - x'))
    rw [show u x - m x - (u x' - m x') = (u x - u x') - (m x - m x') by ring]
    exact (abs_sub _ _).trans (by linarith)
  have fM : 1 * M - k * s ≤ f := by
    have x1 := (abs_le.1 (int_half (by linarith) sb (show y ≤ r₁ by linarith)).2).2
    change area u m y r₁ - (u r₁ - m r₁) * (r₁ - y) ≤ _ at x1
    rw [hM, ← hf, ← hs] at x1
    refine le_of_mul_le_mul_right (a := s) ?_ s0
    linarith
  have ar := arith (M := M) (f := f) (s := s) (x := s₁ - z) (ζ := ζ) κ0 g0 k0 τ0 h1 h2 h3 M0 s0.le (by linarith) fM (by rw [hs]; linarith [show p s₁ = s₁ - z by linarith, show p r₁ = r₁ - y by linarith, mul_comm χ (p r₁), congrArg (χ * ·) (show p r₁ = r₁ - y by linarith)])
  have low : M * s + g * f ^ 2 + g * ζ ^ 2 ≤ area u m z s₂ := by
    have := hM; unfold area at this ⊢; linarith
  rw [hM, ← hs]
  calc κ * (M * s) * (s₂ - z) = s * (κ * M * (s₁ - z + ζ)) := by rw [hζ]; ring
    _ ≤ s * area u m z s₂ := mul_le_mul_of_nonneg_left (ar.trans low) s0.le

/-! ## PART 3. The two cases -/

/-- **(10) of the paper, flat form: `4/5`, for slopes up to `1/25`.** -/
theorem ten (H : Leg2 K ℓ a c w u m p q p' q') (hK : K ≤ 1 / 25) {y z r₁ r₂ s₁ s₂ : ℝ} (ha : a ≤ y) (h : y ≤ z) (i₁ : r₁ ∈ Icc a c) (i₂ : r₂ ∈ Icc a c) (j₁ : s₁ ∈ Icc a c) (j₂ : s₂ ∈ Icc a c)
    (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (f₁ : s₁ - p s₁ = z) (f₂ : s₂ - p' s₂ = z) : 4 / 5 * area u m y r₁ * (s₂ - z) ≤ (r₁ - y) * area u m z s₂ :=
  ten_gen H (k := 1 / 25) (e := 0.0418) (g := 0.459) (χ := 1.085) (τ := 0.37) (δ := 0.89) hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha h i₁ i₂ j₁ j₂ e₁ e₂ f₁ f₂

/-- **The same with `9/10`, for slopes up to `1/80`.** -/
theorem ten_sharp (H : Leg2 K ℓ a c w u m p q p' q') (hK : K ≤ 1 / 80) {y z r₁ r₂ s₁ s₂ : ℝ} (ha : a ≤ y) (h : y ≤ z) (i₁ : r₁ ∈ Icc a c) (i₂ : r₂ ∈ Icc a c) (j₁ : s₁ ∈ Icc a c) (j₂ : s₂ ∈ Icc a c)
    (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (f₁ : s₁ - p s₁ = z) (f₂ : s₂ - p' s₂ = z) : 9 / 10 * area u m y r₁ * (s₂ - z) ≤ (r₁ - y) * area u m z s₂ :=
  ten_gen H (k := 1 / 80) (e := 0.0127) (g := 0.487) (χ := 1.026) (τ := 0.18) (δ := 0.93) hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha h i₁ i₂ j₁ j₂ e₁ e₂ f₁ f₂

end Gap.ParW653
