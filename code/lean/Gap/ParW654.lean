import Gap.ParW651
import Gap.ParW653

/-!
# ParW654: Theorem 6 over a line, and Proposition 8 (b)

Paper: "Folded spirals without inscribed squares". Steps 2 and 3 of the proof of Theorem 6 are in `ParW650` and `ParW653`, the signs (Step 1) in `ParW651`.

**Setting** (`Flat`), as in Proposition 8 (b): `C₀ ≤ C < v` over `[0, e]`, Lipschitz constant `1/80` on these intervals only, `C₀ 0 = C 0`, `v - C₀ ≤ ℓ`, `v` goes on to the left to `-2ℓ`; no square of side at most `2ℓ` has its corners on the three graphs. `V(x) = ∫_0^x (C - C₀)`, `g = v - C`.
All squares are considered as in the paper, of any position and orientation.

* **`prop8b`: Proposition 8 (b) as printed.** `V(b) ≥ g(0)²`, `V(b) ≥ g(b)²` give `V(c) - V(b) ≥ (4/5)·(c - b - 2ℓ)/(b + 2ℓ)·V(b)` for `b ≤ c ≤ e - 2ℓ`.
* **`theorem6`: Theorem 6 over a line**, for a sharp tip, with a free place `θ₀ ∈ [b, e - 2ℓ]`: (a) `g(x') ≤ (9/8)g(x)` for `0 ≤ x ≤ x' ≤ e - 2ℓ`; (b) as above.
* `theorem6_sharp`: (b) with `9/10` in place of `4/5` and `P = (6400/6399)ℓ` in place of `2ℓ`.
* `covering_ten`, `covering_sharp`: the covering for the setting `Leg2` of `ParW650` (no tip): `4/5`, `P = (625/624)ℓ` for slopes up to `1/25`; `9/10`, `P = (6400/6399)ℓ` for slopes up to `1/80`. `side_le`: all squares have width at most `ℓ/(1 - k²)`.
* `gap_foot`: (a) for the setting `Leg2`, at the free corners.

Not here: end arcs (Proposition 8 has none, either).
-/

namespace Gap.ParW654

open Set MeasureTheory
open Gap.ParW394 (Slope Wall extend_slope)
open Gap.ParW397 (Fam slope_cont)
open Gap.ParW647 (sizes foot_le fam_exists)
open Gap.ParW650 (Leg2 area)
open Gap.ParW651 (Spiral alternatives)
open Gap.ParW653 (cover short_gen ten ten_sharp)
open Gap.ParW389.Geom (IsSq)

variable {w u m p q p' q' : ℝ → ℝ} {K ℓ a c k : ℝ}

/-! ## PART 1. The covering without a tip -/

/-- The width of a square is at most `h/(1 - k²)`, `h` the height of `w` over its lower right corner. -/
lemma side_le (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (F : Fam w u p q) (hk : K ≤ k) {x : ℝ} (hd : 0 < w x - u x ∧ w x - u x ≤ ℓ) : |p x - (w x - u x)| ≤ k ^ 2 * p x := by
  have z := sizes h0 h1 hw F hd
  have e := F.e1 x
  have s := hw (x - q x) x
  rw [show x - q x - x = -q x by ring, abs_neg] at s
  rw [show p x - (w x - u x) = w (x - q x) - w x by linarith]
  refine s.trans ((mul_le_mul hk (z.2.2.2.trans (mul_le_mul_of_nonneg_right hk z.1.le)) (abs_nonneg _) (h0.trans hk)).trans (le_of_eq (by ring)))

/-- **The covering** with a constant `κ` for two squares. -/
theorem covering_gen (H : Leg2 K ℓ a c w u m p q p' q') {κ P : ℝ} (κ0 : 0 ≤ κ) (hk : K ≤ k) (k8 : k ≤ 1 / 8) (hP : ℓ ≤ (1 - k ^ 2) * P)
    (T10 : ∀ {y z r₁ r₂ s₁ s₂ : ℝ}, a ≤ y → y ≤ z → r₁ ∈ Icc a c → r₂ ∈ Icc a c → s₁ ∈ Icc a c → s₂ ∈ Icc a c → r₁ - p r₁ = y → r₂ - p' r₂ = y → s₁ - p s₁ = z → s₂ - p' s₂ = z → κ * area u m y r₁ * (s₂ - z) ≤ (r₁ - y) * area u m z s₂)
    {α β γ : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγ : γ + P ≤ c) (hγ' : γ + 64 / 63 * ℓ ≤ c) :
    κ * ((γ - β - P) / (β - α + P)) * area u m α β ≤ area u m β γ := by
  have k2 : 0 < 1 - k ^ 2 := by nlinarith [H.h0, hk]
  have cu := slope_cont H.h0 H.hu; have cm := slope_cont H.h0 H.hm
  have ib : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  have wid : ∀ {x P'}, |P' - (w x - u x)| ≤ k ^ 2 * P' ∧ w x - u x ≤ ℓ ∨ |P' - (w x - m x)| ≤ k ^ 2 * P' ∧ w x - m x ≤ ℓ → P' ≤ P := fun h => by
    refine le_of_mul_le_mul_left (a := 1 - k ^ 2) ?_ k2
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith [(abs_le.1 h).2]
  have r1 : ∀ y, ∃ r, y ∈ Icc a γ → r ∈ Icc a c ∧ r - p r = y := fun y => by
    by_cases hy : y ∈ Icc a γ
    · obtain ⟨r, hr, e⟩ := H.T.place hy.1 (by linarith [hy.2]); exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  have r2 : ∀ y, ∃ r, y ∈ Icc a γ → r ∈ Icc a c ∧ r - p' r = y := fun y => by
    by_cases hy : y ∈ Icc a γ
    · obtain ⟨r, hr, e⟩ := H.T'.place hy.1 (by linarith [hy.2]); exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose R hR using r1
  choose R' hR' using r2
  have ac : (Icc a c).Nonempty := nonempty_Icc.2 (by linarith [H.l0])
  obtain ⟨x₀, hx₀, mn⟩ := isCompact_Icc.exists_isMinOn ac (Gap.ParW397.p_cont H.h1 H.hw H.hu H.F).continuousOn
  obtain ⟨x₁, hx₁, mn'⟩ := isCompact_Icc.exists_isMinOn ac (Gap.ParW397.p_cont H.h1 H.hw H.hm H.F').continuousOn
  have ε0 := (sizes H.h0 H.h1 H.hw H.F (H.T.hd x₀ hx₀)).1
  have ε1 := (sizes H.h0 H.h1 H.hw H.F' (H.T'.hd x₁ hx₁)).1
  let F : ℝ → ℝ := fun y => ∫ z in α..y, (u z - m z)
  have dF : ∀ s t, F t - F s = area u m s t := fun s t => intervalIntegral.integral_interval_sub_left (ib _ _) (ib _ _)
  have mF : MonotoneOn F (Icc α (γ + P)) := fun s hs t ht h => by
    have := dF s t
    have := intervalIntegral.integral_nonneg (μ := volume) h fun z hz => sub_nonneg.2 (H.o z ⟨(hα.trans hs.1).trans hz.1, (hz.2.trans ht.2).trans hγ⟩)
    unfold area at *; linarith
  have g1 : ∀ y ∈ Icc a γ, min (p x₀) (p' x₁) ≤ R y - y ∧ R y - y ≤ P := fun y hy => by
    obtain ⟨i, e⟩ := hR y hy
    have h1 : p x₀ ≤ p (R y) := mn i
    have h2 : p (R y) ≤ P := wid (Or.inl ⟨side_le H.h0 H.h1 H.hw H.F hk (H.T.hd _ i), (H.T.hd _ i).2⟩)
    exact ⟨(min_le_left _ _).trans (by linarith), by linarith⟩
  have g2 : ∀ y ∈ Icc a γ, min (p x₀) (p' x₁) ≤ R' y - y ∧ R' y - y ≤ P := fun y hy => by
    obtain ⟨i, e⟩ := hR' y hy
    have h1 : p' x₁ ≤ p' (R' y) := mn' i
    have h2 : p' (R' y) ≤ P := wid (Or.inr ⟨side_le H.h0 H.h1 H.hw H.F' hk (H.T'.hd _ i), (H.T'.hd _ i).2⟩)
    exact ⟨(min_le_right _ _).trans (by linarith), by linarith⟩
  have := cover (F := F) (R := R) (R' := R') hαβ hβγ (lt_min ε0 ε1) κ0 mF (fun y hy => g1 y ⟨hα.trans hy.1, hy.2.trans hβγ⟩) (fun z hz => g2 z ⟨(hα.trans hαβ).trans hz.1, hz.2⟩) (fun y hy z hz => by
    have iy : y ∈ Icc a γ := ⟨hα.trans hy.1, hy.2.trans hβγ⟩
    have iz : z ∈ Icc a γ := ⟨(hα.trans hαβ).trans hz.1, hz.2⟩
    rw [dF, dF]
    exact T10 iy.1 (hy.2.trans hz.1) (hR y iy).1 (hR' y iy).1 (hR z iz).1 (hR' z iz).1 (hR y iy).2 (hR' y iy).2 (hR z iz).2 (hR' z iz).2)
  rwa [dF, dF] at this

/-- `4/5` for slopes up to `1/25`. -/
theorem covering_ten (H : Leg2 K ℓ a c w u m p q p' q') (hK : K ≤ 1 / 25) {α β γ : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγ : γ + 64 / 63 * ℓ ≤ c) :
    4 / 5 * ((γ - β - 625 / 624 * ℓ) / (β - α + 625 / 624 * ℓ)) * area u m α β ≤ area u m β γ :=
  covering_gen H (k := 1 / 25) (by norm_num) hK (by norm_num) (by linarith) (ten H hK) hα hαβ hβγ (by linarith [H.l0]) hγ

/-- `9/10` for slopes up to `1/80`. -/
theorem covering_sharp (H : Leg2 K ℓ a c w u m p q p' q') (hK : K ≤ 1 / 80) {α β γ : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγ : γ + 64 / 63 * ℓ ≤ c) :
    9 / 10 * ((γ - β - 6400 / 6399 * ℓ) / (β - α + 6400 / 6399 * ℓ)) * area u m α β ≤ area u m β γ :=
  covering_gen H (k := 1 / 80) (by norm_num) hK (by norm_num) (by linarith) (ten_sharp H hK) hα hαβ hβγ (by linarith [H.l0]) hγ

/-- **(a): the gap at the free corners grows by at most the factor `9/8`.** -/
theorem gap_foot (H : Leg2 K ℓ a c w u m p q p' q') (hK : K ≤ 1 / 80) {y z : ℝ} (ha : a ≤ y) (h : y ≤ z) (hz : z + 64 / 63 * ℓ ≤ c) : w z - u z ≤ 9 / 8 * (w y - u y) := by
  obtain ⟨r, i, e⟩ := H.T.place ha (by linarith)
  obtain ⟨s, j, f⟩ := H.T.place (ha.trans h) (by linarith)
  have sh := short_gen H (k := 1 / 80) (χ := 1.026) hK (by norm_num) (by norm_num) (by norm_num) i j ((foot_le H.h1 H.hw H.hu H.F).1 (by rw [e, f]; exact h)) (by rw [e]; exact ha)
  have pr := (sizes H.h0 H.h1 H.hw H.F (H.T.hd r i)).1
  have ps := (sizes H.h0 H.h1 H.hw H.F (H.T.hd s j)).1
  have a1 := (abs_le.1 (side_le H.h0 H.h1 H.hw H.F hK (H.T.hd r i))).2
  have a2 := (abs_le.1 (side_le H.h0 H.h1 H.hw H.F hK (H.T.hd s j))).1
  have ch : ∀ s t, s ≤ t → |(w t - u t) - (w s - u s)| ≤ 1 / 40 * (t - s) := fun s t hs => by
    have b1 := H.hw t s; have b2 := H.hu t s
    have := mul_le_mul_of_nonneg_right hK (abs_nonneg (t - s))
    rw [abs_of_nonneg (sub_nonneg.2 hs)] at b1 b2 this
    rw [show w t - u t - (w s - u s) = (w t - w s) - (u t - u s) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have b1 := (abs_le.1 (ch y r (by linarith))).2
  have b2 := (abs_le.1 (ch z s (by linarith))).1
  linarith

/-! ## PART 2. Theorem 6 and Proposition 8 (b) -/

/-- **The setting of Proposition 8 (b).** -/
structure Flat (ℓ e : ℝ) (v C C₀ : ℝ → ℝ) : Prop where
  l0 : 0 < ℓ
  hv : ∀ s ∈ Icc (-(2 * ℓ)) e, ∀ t ∈ Icc (-(2 * ℓ)) e, |v s - v t| ≤ 1 / 80 * |s - t|
  hC : ∀ s ∈ Icc 0 e, ∀ t ∈ Icc 0 e, |C s - C t| ≤ 1 / 80 * |s - t|
  hC₀ : ∀ s ∈ Icc 0 e, ∀ t ∈ Icc 0 e, |C₀ s - C₀ t| ≤ 1 / 80 * |s - t|
  tip : C₀ 0 = C 0
  o : ∀ x ∈ Icc 0 e, C₀ x ≤ C x
  gap : ∀ x ∈ Icc 0 e, C x < v x
  wide : ∀ x ∈ Icc 0 e, v x - C₀ x ≤ ℓ
  free : ∀ y : Fin 4 → ℂ, IsSq y → dist (y 0) (y 1) ≤ 2 * ℓ → ¬ ∀ i, y i ∈ Wall v (-(2 * ℓ)) e ∪ (Wall C 0 e ∪ Wall C₀ 0 e)

/-- The area `V(x)` of the strip up to `x`. -/
noncomputable def V (C C₀ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, (C s - C₀ s)

/-- Reduction to graphs over the whole line. -/
lemma Flat.reduce {e : ℝ} {v C C₀ : ℝ → ℝ} (H : Flat ℓ e v C C₀) (he : 0 ≤ e) : ∃ w u m : ℝ → ℝ, Spiral (1 / 80) ℓ 0 (e - ℓ / 4) w u m ∧ (∀ x ∈ Icc (-(2 * ℓ)) e, v x = w x) ∧ (∀ x ∈ Icc 0 e, C x = u x) ∧ ∀ x ∈ Icc 0 e, C₀ x = m x := by
  have l0 := H.l0
  obtain ⟨w, sw, ew⟩ := extend_slope (by norm_num) H.hv
  obtain ⟨u, su, eu⟩ := extend_slope (by norm_num) H.hC
  obtain ⟨m, sm, em⟩ := extend_slope (by norm_num) H.hC₀
  have i : ∀ x ∈ Icc 0 (e - ℓ / 4), x ∈ Icc 0 e := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have j : ∀ x ∈ Icc 0 e, x ∈ Icc (-(2 * ℓ)) e := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  refine ⟨w, u, m, ⟨by norm_num, by norm_num, l0, sw, su, sm, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun y hy hd hc => H.free y hy hd fun k => ?_⟩, ew, eu, em⟩
  · rw [← eu 0 ⟨le_rfl, he⟩, ← em 0 ⟨le_rfl, he⟩, H.tip]
  · rw [← eu x (i x hx), ← em x (i x hx)]; exact H.o x (i x hx)
  · rw [← eu x (i x hx), ← ew x (j x (i x hx))]; exact H.gap x (i x hx)
  · rw [← em x (i x hx), ← ew x (j x (i x hx))]; exact H.wide x (i x hx)
  · rcases hc k with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · have h2 : (y k).re ∈ Icc (-(2 * ℓ)) e := ⟨by linarith [h.1], by linarith [h.2]⟩
      exact Or.inl ⟨h2, by rw [h', ew _ h2]⟩
    · exact Or.inr (Or.inl ⟨i _ h, by rw [h', eu _ (i _ h)]⟩)
    · exact Or.inr (Or.inr ⟨i _ h, by rw [h', em _ (i _ h)]⟩)

lemma Flat.main {e : ℝ} {v C C₀ : ℝ → ℝ} (H : Flat ℓ e v C C₀) {b θ₀ : ℝ} (hb : 0 ≤ b) (hθ : b ≤ θ₀) (he : θ₀ ≤ e - 2 * ℓ) (c1 : (v 0 - C 0) ^ 2 ≤ V C C₀ b) (c2 : (v θ₀ - C θ₀) ^ 2 ≤ V C C₀ b) :
    (∀ x x', 0 ≤ x → x ≤ x' → x' ≤ e - 2 * ℓ → v x' - C x' ≤ 9 / 8 * (v x - C x)) ∧
    ∀ c, b ≤ c → c ≤ e - 2 * ℓ → 0 ≤ V C C₀ b ∧ 0 ≤ V C C₀ c - V C C₀ b ∧ 9 / 10 * ((c - b - 6400 / 6399 * ℓ) / (b + 6400 / 6399 * ℓ)) * V C C₀ b ≤ V C C₀ c - V C C₀ b := by
  have l0 := H.l0
  have e0 : 0 ≤ e := by linarith
  obtain ⟨w, u, m, S, ew, eu, em⟩ := H.reduce e0
  have eV : ∀ x, 0 ≤ x → x ≤ e → V C C₀ x = area u m 0 x := fun x h0 h1 => by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h0] at ht
    show C t - C₀ t = u t - m t
    rw [eu t ⟨ht.1, ht.2.trans h1⟩, em t ⟨ht.1, ht.2.trans h1⟩]
  have j : ∀ x ∈ Icc 0 e, v x - C x = w x - u x := fun x hx => by rw [ew x ⟨by linarith [hx.1], hx.2⟩, eu x hx]
  obtain ⟨p, q, F⟩ := fam_exists S.h0 S.h1 S.hw u
  obtain ⟨p', q', F'⟩ := fam_exists S.h0 S.h1 S.hw m
  rw [j 0 ⟨le_rfl, e0⟩, eV b hb (by linarith)] at c1
  rw [j θ₀ ⟨by linarith, by linarith⟩, eV b hb (by linarith)] at c2
  have L := alternatives S F F' hb hθ (by linarith) c1 c2
  refine ⟨fun x x' h0 h h' => ?_, fun c h h' => ?_⟩
  · rw [j x ⟨h0, by linarith⟩, j x' ⟨by linarith, by linarith⟩]
    exact gap_foot L le_rfl h0 h (by linarith)
  · have ib : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => ((slope_cont S.h0 S.hu).sub (slope_cont S.h0 S.hm)).intervalIntegrable _ _
    have j := intervalIntegral.integral_add_adjacent_intervals (ib 0 b) (ib b c)
    have k := covering_sharp L le_rfl le_rfl hb h (by linarith)
    have n := intervalIntegral.integral_nonneg (μ := volume) hb fun z hz => sub_nonneg.2 (S.o z ⟨hz.1, by linarith [hz.2]⟩)
    have n' := intervalIntegral.integral_nonneg (μ := volume) h fun z hz => sub_nonneg.2 (S.o z ⟨hb.trans hz.1, by linarith [hz.2]⟩)
    rw [eV b hb (by linarith), eV c (by linarith) (by linarith)]
    rw [sub_zero] at k
    unfold area at k ⊢
    exact ⟨n, by linarith, by linarith⟩

/-- **Theorem 6 (b) in flat form with `9/10` and the error term `(6400/6399)ℓ`.** -/
theorem theorem6_sharp {e : ℝ} {v C C₀ : ℝ → ℝ} (H : Flat ℓ e v C C₀) {b θ₀ : ℝ} (hb : 0 ≤ b) (hθ : b ≤ θ₀) (he : θ₀ ≤ e - 2 * ℓ) (c1 : (v 0 - C 0) ^ 2 ≤ V C C₀ b) (c2 : (v θ₀ - C θ₀) ^ 2 ≤ V C C₀ b) {c : ℝ} (h : b ≤ c) (h' : c ≤ e - 2 * ℓ) :
    9 / 10 * ((c - b - 6400 / 6399 * ℓ) / (b + 6400 / 6399 * ℓ)) * V C C₀ b ≤ V C C₀ c - V C C₀ b := ((H.main hb hθ he c1 c2).2 c h h').2.2

/-- **Theorem 6 of the paper in flat form:** (a) and (b) with the numbers of the paper. -/
theorem theorem6 {e : ℝ} {v C C₀ : ℝ → ℝ} (H : Flat ℓ e v C C₀) {b θ₀ : ℝ} (hb : 0 ≤ b) (hθ : b ≤ θ₀) (he : θ₀ ≤ e - 2 * ℓ) (c1 : (v 0 - C₀ 0) ^ 2 ≤ V C C₀ b) (c2 : (v θ₀ - C θ₀) ^ 2 ≤ V C C₀ b) :
    (∀ x x', 0 ≤ x → x ≤ x' → x' ≤ e - 2 * ℓ → v x' - C x' ≤ 9 / 8 * (v x - C x)) ∧ ∀ c, b ≤ c → c ≤ e - 2 * ℓ → 4 / 5 * ((c - b - 2 * ℓ) / (b + 2 * ℓ)) * V C C₀ b ≤ V C C₀ c - V C C₀ b := by
  rw [H.tip] at c1
  have M := H.main hb hθ he c1 c2
  refine ⟨M.1, fun c h h' => ?_⟩
  obtain ⟨n, n', k⟩ := M.2 c h h'
  have l0 := H.l0
  rcases le_or_gt (c - b - 2 * ℓ) 0 with x | x
  · have : 4 / 5 * ((c - b - 2 * ℓ) / (b + 2 * ℓ)) * V C C₀ b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by have := div_nonpos_of_nonpos_of_nonneg x (show 0 ≤ b + 2 * ℓ by linarith); linarith) n
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ n) k
    have d1 : (c - b - 2 * ℓ) / (b + 2 * ℓ) ≤ (c - b - 6400 / 6399 * ℓ) / (b + 6400 / 6399 * ℓ) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have d0 := div_nonneg x.le (show 0 ≤ b + 2 * ℓ by linarith)
    linarith

/-- **Proposition 8 (b) of the paper, as printed.** -/
theorem prop8b {e : ℝ} {v C C₀ : ℝ → ℝ} (H : Flat ℓ e v C C₀) {b c : ℝ} (hb : 0 ≤ b) (c1 : (v 0 - C 0) ^ 2 ≤ V C C₀ b) (c2 : (v b - C b) ^ 2 ≤ V C C₀ b) (h : b ≤ c) (h' : c ≤ e - 2 * ℓ) :
    4 / 5 * ((c - b - 2 * ℓ) / (b + 2 * ℓ)) * V C C₀ b ≤ V C C₀ c - V C C₀ b :=
  (theorem6 H hb le_rfl (h.trans h') (by rw [H.tip]; exact c1) c2).2 c h h'

end Gap.ParW654
