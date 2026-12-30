import Gap.ParW650

/-!
# ParW651: once its area is larger than the square of the gaps, the strip of a double spiral does not thin out, over a line, for slopes up to `1/8`

Paper: "Folded spirals without inscribed squares". Flat form of Theorem 6 with other constants, and Step 1 of its proof (`alternatives`), which `ParW654` uses.

Three graphs over an interval `[a, c]` of a line, slope bound `K ≤ 1/8` (`Spiral`): `m ≤ u < w`, `m a = u a` (the tip), `w - m ≤ ℓ`; no square of side at most `2ℓ` has all its corners on the two legs over `[a, c]` and the graph `w` over `[a - ℓ/4, c + ℓ/4]`.
In the annulus of the paper `m`, `u` are the two legs `C₀`, `C` and `w` is the next turn `C(· + 2π)` of the leg `C`. `V(b) = area u m a b` is the area of the strip up to `b`, `g(x) = w x - u x` the gap, `P = (64/63)ℓ`.

* **`alternatives`**: if `V(b) ≥ g(a)²` and `V(b) ≥ g(θ₀)²` for some `θ₀ ∈ [b, c - P]`, then the free corner is above `u` for the squares from `u`, and below `m` for those from `m`. Otherwise `V(b) ≤ (3/4)·((64/63)g(a))² < g(a)²` (squares at the tip), or
  `V(b) ≤ V(θ₀) ≤ (3/4)·((64/63)g(θ₀))² < g(θ₀)²`.
* **`P3_flat`**: under the same conditions, for all `γ ∈ [b, c - P]`: `V(γ) - V(b) ≥ (γ - b - P)/(4(b - a + P))·V(b)`, and `g(x') ≤ 2g(x)` for all `a ≤ x ≤ x' ≤ c`. By `gap_later`, `g(x') ≤ (7/5)g(x)` if the free corner of the square at `x` is not before the tip.
-/

namespace Gap.ParW651

open Set MeasureTheory
open Gap.ParW394 (Slope Wall)
open Gap.ParW397 (Fam G G_bounds slope_cont)
open Gap.ParW647 (Tip sizes foot_le fam_exists)
open Gap.ParW650 (Leg2 area covering short_le)
open Gap.ParW389.Geom (IsSq)

variable {w u m p q p' q' : ℝ → ℝ} {K ℓ a c : ℝ}

/-- **The flat double spiral with its next turn:** two legs `m ≤ u` from a common tip over `a`, the graph `w` above them, no square. -/
structure Spiral (K ℓ a c : ℝ) (w u m : ℝ → ℝ) : Prop where
  h0 : 0 ≤ K
  h1 : K ≤ 1 / 8
  l0 : 0 < ℓ
  hw : Slope K w
  hu : Slope K u
  hm : Slope K m
  tip : m a = u a
  o : ∀ x ∈ Icc a c, m x ≤ u x
  gap : ∀ x ∈ Icc a c, u x < w x
  wide : ∀ x ∈ Icc a c, w x - m x ≤ ℓ
  free : ∀ y : Fin 4 → ℂ, IsSq y → dist (y 0) (y 1) ≤ 2 * ℓ → ¬ ∀ i, y i ∈ Wall w (a - ℓ / 4) (c + ℓ / 4) ∪ (Wall u a c ∪ Wall m a c)

/-- No square: the free corner is on neither leg. -/
lemma Spiral.off (H : Spiral K ℓ a c w u m) {f : ℝ → ℝ} (hf : f = u ∨ f = m) (F : Fam w f p q) {x : ℝ} (hx : x ∈ Icc a c) (hL : a ≤ x - p x) :
    f x - q x ≠ u (x - p x) ∧ f x - q x ≠ m (x - p x) := by
  have d : 0 < w x - f x ∧ w x - f x ≤ ℓ := by
    rcases hf with rfl | rfl
    · exact ⟨by linarith [H.gap x hx], by linarith [H.wide x hx, H.o x hx]⟩
    · exact ⟨by linarith [H.gap x hx, H.o x hx], H.wide x hx⟩
  obtain ⟨p0, -, p1, qb⟩ := sizes H.h0 H.h1 H.hw F d
  have qb := abs_le.1 (qb.trans (mul_le_mul_of_nonneg_right H.h1 p0.le))
  have e1 := F.e1 x; have e2 := F.e2 x
  have l0 := H.l0
  have key : (⟨x - p x, f x - q x⟩ : ℂ) ∈ Wall u a c ∪ Wall m a c → False := fun h4 => by
    refine H.free _ (Gap.ParW394.isSq_corners (R := ⟨x, f x⟩) (v := ⟨p x, q x⟩) (fun e => p0.ne' (congrArg Complex.re e))) ?_ fun i => ?_
    · show dist (⟨x, f x⟩ : ℂ) (⟨x, f x⟩ + Complex.I * ⟨p x, q x⟩) ≤ 2 * ℓ
      rw [dist_self_add_right, norm_mul, Complex.norm_I, one_mul]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |p x| + |q x| ≤ 2 * ℓ
      rw [abs_of_pos p0]; linarith [abs_le.2 qb]
    revert i; rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hf with rfl | rfl
      · exact Or.inr (Or.inl ⟨hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨hx, rfl⟩)
    · rw [show (⟨x, f x⟩ : ℂ) + Complex.I * ⟨p x, q x⟩ = ⟨x - q x, f x + p x⟩ by apply Complex.ext <;> simp; ring]
      exact Or.inl ⟨⟨by show a - ℓ / 4 ≤ x - q x; linarith, by show x - q x ≤ c + ℓ / 4; linarith [hx.2]⟩, by show f x + p x = w (x - q x); linarith⟩
    · rw [show (⟨x, f x⟩ : ℂ) + Complex.I * ⟨p x, q x⟩ - ⟨p x, q x⟩ = ⟨x - q x - p x, f x + p x - q x⟩ by apply Complex.ext <;> simp; ring]
      exact Or.inl ⟨⟨by show a - ℓ / 4 ≤ x - q x - p x; linarith, by show x - q x - p x ≤ c + ℓ / 4; linarith [hx.2]⟩, by show f x + p x - q x = w (x - q x - p x); linarith⟩
    · rw [show (⟨x, f x⟩ : ℂ) - ⟨p x, q x⟩ = ⟨x - p x, f x - q x⟩ by apply Complex.ext <;> simp]
      exact Or.inr h4
  exact ⟨fun e => key (Or.inl ⟨⟨hL, by show x - p x ≤ c; linarith [hx.2]⟩, e⟩), fun e => key (Or.inr ⟨⟨hL, by show x - p x ≤ c; linarith [hx.2]⟩, e⟩)⟩

lemma Spiral.T (H : Spiral K ℓ a c w u m) (F : Fam w u p q) : Tip K ℓ a c w u m p q :=
  ⟨H.h0, H.h1, H.l0, H.hw, H.hu, slope_cont H.h0 H.hm, F, fun x hx => ⟨by linarith [H.gap x hx], by linarith [H.wide x hx, H.o x hx]⟩, H.tip, fun _ hx h => H.off (Or.inl rfl) F hx h⟩

lemma Spiral.T' (H : Spiral K ℓ a c w u m) (F' : Fam w m p' q') : Tip K ℓ a c w m u p' q' :=
  ⟨H.h0, H.h1, H.l0, H.hw, H.hm, slope_cont H.h0 H.hu, F', fun x hx => ⟨by linarith [H.gap x hx, H.o x hx], H.wide x hx⟩, H.tip.symm, fun _ hx h => (H.off (Or.inr rfl) F' hx h).symm⟩

/-- **The two conditions on the gaps give the signs:** free corner above the leg next to `w`, and below the other one. -/
theorem alternatives (H : Spiral K ℓ a c w u m) (F : Fam w u p q) (F' : Fam w m p' q') {b θ₀ : ℝ} (hb : a ≤ b) (hθ : b ≤ θ₀) (hc : θ₀ + 64 / 63 * ℓ ≤ c)
    (c1 : (w a - u a) ^ 2 ≤ area u m a b) (c2 : (w θ₀ - u θ₀) ^ 2 ≤ area u m a b) : Leg2 K ℓ a c w u m p q p' q' := by
  have T := H.T F; have T' := H.T' F'
  have l0 := H.l0
  have cu := slope_cont H.h0 H.hu; have cm := slope_cont H.h0 H.hm
  have ib : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  have ia : a ∈ Icc a c := ⟨le_rfl, by linarith⟩
  have iθ : θ₀ ∈ Icc a c := ⟨by linarith, by linarith⟩
  refine ⟨H.h0, H.h1, H.l0, H.hw, H.hu, H.hm, F, F', H.o, H.gap, H.wide, ?_, ?_⟩
  · rcases T.dich with S | S
    · exact fun x hx h => (S x hx h).1
    · exfalso
      have A := T.area_before (fun x hx h => (S x hx h).2) iθ.1 (by linarith)
      have z := sizes H.h0 H.h1 H.hw F (T.hd _ iθ)
      have j := intervalIntegral.integral_add_adjacent_intervals (ib a b) (ib b θ₀)
      have n := intervalIntegral.integral_nonneg (μ := volume) hθ fun z hz => sub_nonneg.2 (H.o z ⟨hb.trans hz.1, hz.2.trans iθ.2⟩)
      have g0 := (T.hd _ iθ).1
      have s := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 63) z.1.le) z.2.1 2
      have := pow_pos g0 2
      unfold area at c2
      linarith
  · rcases T'.dich with S | S
    · exfalso
      have A := T'.area_behind (fun x hx h => (S x hx h).2) le_rfl hb (by linarith)
      have z := sizes H.h0 H.h1 H.hw F' (T'.hd _ ia)
      have g0 := (T.hd _ ia).1
      rw [H.tip] at z
      have s := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 63) z.1.le) z.2.1 2
      have := pow_pos g0 2
      unfold area at c1
      linarith
    · exact fun x hx h => (S x hx h).1

/-- The gap at the lower right corner in terms of the square: `g(x) ≤ (65/64)p(x)`. -/
lemma gap_le_side (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (F : Fam w u p q) {x : ℝ} (hd : 0 < w x - u x ∧ w x - u x ≤ ℓ) : w x - u x ≤ 65 / 64 * p x := by
  obtain ⟨p0, -, -, qb⟩ := sizes h0 h1 hw F hd
  have e := F.e1 x
  have s := hw x (x - q x)
  rw [show x - (x - q x) = q x by ring] at s
  have s := (abs_le.1 (s.trans (mul_le_mul h1 (qb.trans (mul_le_mul_of_nonneg_right h1 p0.le)) (abs_nonneg _) (by norm_num)))).2
  linarith

/-- **The gaps do not grow:** by a factor of at most `7/5`, from the first square on. -/
theorem gap_later (H : Leg2 K ℓ a c w u m p q p' q') {x x' : ℝ} (hx : x ∈ Icc a c) (hx' : x' ∈ Icc a c) (h : x ≤ x') (hL : a ≤ x - p x) : w x' - u x' ≤ 7 / 5 * (w x - u x) := by
  have a1 := short_le H.T H.I hx hx' h hL
  have a2 := gap_le_side H.h0 H.h1 H.hw H.F (H.T.hd x' hx')
  have a3 := sizes H.h0 H.h1 H.hw H.F (H.T.hd x hx)
  linarith [a3.1, a3.2.1, (H.T.hd x hx).1]

/-- The same from the tip on, with the factor `2`. -/
theorem gap_all (H : Leg2 K ℓ a c w u m p q p' q') (hc : a + 64 / 63 * ℓ ≤ c) {x x' : ℝ} (hx : x ∈ Icc a c) (hx' : x' ∈ Icc a c) (h : x ≤ x') : w x' - u x' ≤ 2 * (w x - u x) := by
  obtain ⟨x₁, i₁, e₁⟩ := H.T.place le_rfl (by linarith)
  have z := sizes H.h0 H.h1 H.hw H.F (H.T.hd x₁ i₁)
  have g0 := (H.T.hd x hx).1
  -- change of the gap over a short way
  have ch : ∀ s t, s ≤ t → |(w t - u t) - (w s - u s)| ≤ 1 / 4 * (t - s) := fun s t hs => by
    have b1 := H.hw t s; have b2 := H.hu t s
    have := mul_le_mul_of_nonneg_right H.h1 (abs_nonneg (t - s))
    rw [abs_of_nonneg (sub_nonneg.2 hs)] at b1 b2 this
    rw [show w t - u t - (w s - u s) = (w t - w s) - (u t - u s) by ring]
    exact (abs_sub _ _).trans (by linarith)
  rcases le_total x₁ x with k | k
  · have := gap_later H hx hx' h (by rw [← e₁]; exact (foot_le H.h1 H.hw H.hu H.F).2 k)
    linarith
  · have b1 := (abs_le.1 (ch x x₁ k)).2
    have b2 : w x₁ - u x₁ ≤ 63 / 47 * (w x - u x) := by linarith [hx.1, z.2.1]
    rcases le_total x' x₁ with k' | k'
    · have b3 := (abs_le.1 (ch x x' h)).2
      linarith [hx.1, z.2.1]
    · have := gap_later H i₁ hx' k' (by rw [e₁])
      linarith

/-- **The strip does not thin out.** If the area of the strip up to `b` is at least the square of the gap at the tip and of the gap at one place `θ₀ ≥ b`, then from `b` on it grows at least linearly, and the gaps never grow by more than the factor `2`. -/
theorem P3_flat (H : Spiral K ℓ a c w u m) {b θ₀ : ℝ} (hb : a ≤ b) (hθ : b ≤ θ₀) (hc : θ₀ + 64 / 63 * ℓ ≤ c) (c1 : (w a - u a) ^ 2 ≤ area u m a b) (c2 : (w θ₀ - u θ₀) ^ 2 ≤ area u m a b) :
    (∀ γ, b ≤ γ → γ + 64 / 63 * ℓ ≤ c → (γ - b - 64 / 63 * ℓ) / (4 * (b - a + 64 / 63 * ℓ)) * area u m a b ≤ area u m a γ - area u m a b) ∧
    ∀ x ∈ Icc a c, ∀ x' ∈ Icc a c, x ≤ x' → w x' - u x' ≤ 2 * (w x - u x) := by
  obtain ⟨p, q, F⟩ := fam_exists H.h0 H.h1 H.hw u
  obtain ⟨p', q', F'⟩ := fam_exists H.h0 H.h1 H.hw m
  have L := alternatives H F F' hb hθ hc c1 c2
  have cu := slope_cont H.h0 H.hu; have cm := slope_cont H.h0 H.hm
  have ib : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  refine ⟨fun γ h1 h2 => ?_, fun x hx x' hx' h => gap_all L (by linarith) hx hx' h⟩
  have := covering L le_rfl hb h1 h2
  have j := intervalIntegral.integral_add_adjacent_intervals (ib a b) (ib b γ)
  unfold area at this ⊢
  linarith

end Gap.ParW651
