import Gap.ParW397
import Gap.ParW644

/-!
# ParW647: two hairpins that face each other, over a line

Paper: "Folded spirals without inscribed squares", Proposition 8 (a) and the flat form of Theorem B (b), in a variant.

**Setting** `TwoTips`. `u` (below) and `v` (above) are graphs with slope bound `K ≤ 1/8`, `0 < v - u ≤ ℓ` over `[a, b]`, `b - a ≥ 4ℓ`. `u` has a tip over `a` and `v` one over `b`: `u'`, `v'` are *continuous* functions on `[a, b]` with `u'(a) = u(a)`, `v'(b) = v(b)`.
`u` goes on to `b + 2ℓ`, `v` to `a - 2ℓ`. No square, of any size, has all corners on the four graphs. For `x` let `ρ(x)` be the side of the square with lower right corner `(x, u x)` and both upper corners on `v` (`Up`), `σ(x)` the side of the square with
upper left corner `(x, v x)` and both lower corners on `u` (`Lo`); both exist and are unique (`up_exists_unique`, `lo_exists_unique`).

* **`outside`, case (a):** `∫_a^x (u - u') ≤ (3/4) ρ(x)²` for all `x ∈ [a, b - 3ℓ]`, or `∫_x^b (v' - v) ≤ (3/4) σ(x)²` for all `x ∈ [a + 3ℓ, b]`.
* **`inside`, case (b):** `∫_x^y (u' - u) ≤ (3/4) ρ(x)²` for all `a ≤ x ≤ y ≤ b - 3ℓ`, or `∫_y^x (v - v') ≤ (3/4) σ(x)²` for all `a + 3ℓ ≤ y ≤ x ≤ b`.

The conditions `u' ≤ u`, `v ≤ v'` (in (b) the reverse) are not needed: they only say that the integral is the area.

**Proof.** `exact_law`: `G(t) - G(s) = ∫ (u - λ)` over the way of the free corner, without error term; `λ(y)` is the height of the free corner over `y`, a Lipschitz function (`Lam`). `Tip.dich`: the free corner is on one side of both legs (intermediate value
theorem; at the tip both legs have the same height). `Tip.area_before`, `Tip.area_behind`: the area at one tip. Here one uses the square whose *free corner* is over `x` and compares its area with `ρ(x)²`: `G(x₁) ≤ (3/4) p(x)²` for `x₁ - p(x₁) = x` (`G_le`), so nothing
is asked of the slope of the inner leg. The second tip is the first one turned by 180°; `ParW644.lemma4` at one place couples them.
-/

namespace Gap.ParW647

open Set MeasureTheory
open Gap.ParW394 (Slope Wall)
open Gap.ParW389.Geom (IsSq)
open Gap.ParW397 (Fam G moves incr mono_of_quad int_half int_crude G_bounds p_cont slope_cont)

variable {w u m p q : ℝ → ℝ} {K ℓ a c : ℝ}

/-! ## PART 1. The free corner as a graph, and the exact area law -/

/-- The family of squares exists. -/
lemma fam_exists (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (u : ℝ → ℝ) : ∃ p q : ℝ → ℝ, Fam w u p q := by
  choose V hV using fun s : ℝ => Gap.ParW394.sol_exists h0 (by nlinarith) hw (⟨s, u s⟩ : ℂ)
  exact ⟨fun s => (V s).re, fun s => (V s).im, fun s => (Gap.ParW394.sol_iff.1 (hV s)).1, fun s => (Gap.ParW394.sol_iff.1 (hV s)).2⟩

/-- `λ`: the free corner of the square at `r` is `(r - p r, λ (r - p r))`. -/
def Lam (u p q lam : ℝ → ℝ) : Prop := ∀ r, lam (r - p r) = u r - q r

lemma foot_surj (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) (y : ℝ) : ∃ r, r - p r = y := by
  have c : Continuous fun r => r - p r := continuous_id.sub (p_cont h1 hw hu F)
  refine mem_range_of_exists_le_of_exists_ge c ⟨-(2 * |y - (0 - p 0)|), ?_⟩ ⟨2 * |y - (0 - p 0)|, ?_⟩
  · have := (moves h1 hw hu F (show -(2 * |y - (0 - p 0)|) ≤ 0 by linarith [abs_nonneg (y - (0 - p 0))])).2.2
    linarith [neg_abs_le (y - (0 - p 0))]
  · have := (moves h1 hw hu F (show 0 ≤ 2 * |y - (0 - p 0)| by positivity)).2.2
    linarith [le_abs_self (y - (0 - p 0))]

lemma foot_le (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) {r s : ℝ} : r - p r ≤ s - p s ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hc
    have := (moves h1 hw hu F (not_le.1 hc).le).2.2; linarith [not_le.1 hc]
  · intro h; have := (moves h1 hw hu F h).2.2; linarith

lemma lam_exists (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) : ∃ lam, Lam u p q lam ∧ Slope (5 / 4) lam := by
  choose r hr using foot_surj h1 hw hu F
  have H : Lam u p q fun y => u (r y) - q (r y) := fun s => by
    have : r (s - p s) = s := le_antisymm ((foot_le h1 hw hu F).1 (hr _).le) ((foot_le h1 hw hu F).1 (hr _).ge)
    simp only [this]
  refine ⟨_, H, ?_⟩
  have key : ∀ x y, x ≤ y → |(u (r y) - q (r y)) - (u (r x) - q (r x))| ≤ 5 / 4 * (y - x) := fun x y h => by
    have l : r x ≤ r y := (foot_le h1 hw hu F).1 (by rw [hr, hr]; exact h)
    obtain ⟨-, a2, a3⟩ := moves h1 hw hu F l
    rw [hr, hr] at a3
    have b := hu (r y) (r x)
    rw [abs_of_nonneg (sub_nonneg.2 l)] at b
    have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 l)
    rw [show u (r y) - q (r y) - (u (r x) - q (r x)) = (u (r y) - u (r x)) - (q (r y) - q (r x)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  intro x y
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h)]; exact key x y h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key y x h

/-- **The exact area law over a line:** `G(t) - G(s) = ∫ (u - λ)` over the way of the free corner. -/
theorem exact_law (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) {lam : ℝ → ℝ} (hl : Lam u p q lam) (sl : Slope (5 / 4) lam) {s t : ℝ} (h : s ≤ t) :
    G w u p q t - G w u p q s = ∫ y in (s - p s)..(t - p t), (u y - lam y) := by
  have sb : Slope (3 / 2) fun y => u y - lam y := fun x y => by
    have a := hu x y; have b := sl x y
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - y))
    rw [show u x - lam x - (u y - lam y) = (u x - u y) - (lam x - lam y) by ring]
    exact (abs_sub _ _).trans (by linarith [abs_nonneg (x - y)])
  have ii : ∀ x y : ℝ, IntervalIntegrable (fun y => u y - lam y) volume x y := fun x y => (slope_cont (by norm_num) sb).intervalIntegrable _ _
  -- the difference has only quadratic increments
  have est : ∀ x y, x ≤ y → |(G w u p q y - ∫ z in (0 : ℝ)..(y - p y), (u z - lam z)) - (G w u p q x - ∫ z in (0 : ℝ)..(x - p x), (u z - lam z))| ≤ 16 * (y - x) ^ 2 := fun x y hxy => by
    have i := abs_le.1 (incr h0 h1 hw hu F hxy)
    obtain ⟨x1, -, x2⟩ := moves h1 hw hu F hxy
    have x1 := (abs_le.1 x1).1
    have j := abs_le.1 (int_crude (by norm_num) sb (x - p x) (y - p y))
    have j2 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (x - p x)) (ii (x - p x) (y - p y))
    have z : ((y - p y) - (x - p x)) ^ 2 ≤ (2 * (y - x)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hl x] at j
    rw [abs_le]; constructor <;> linarith [i.1, i.2, j.1, j.2]
  have m1 := mono_of_quad (a := s) (b := t) (C := 16) (by norm_num) (fun x _ y _ hxy => (abs_le.1 (est x y hxy)).1) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  have m2 := mono_of_quad (f := fun r => -(G w u p q r - ∫ z in (0 : ℝ)..(r - p r), (u z - lam z))) (a := s) (b := t) (C := 16) (by norm_num)
    (fun x _ y _ hxy => by have := (abs_le.1 (est x y hxy)).2; linarith) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  have j2 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (s - p s)) (ii (s - p s) (t - p t))
  simp only at m1 m2
  linarith

/-- **The square whose free corner is over `x`:** `G(x₁) ≤ (3/4) p(x)²` for `x₁ - p(x₁) = x`. -/
lemma G_le (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) {x x₁ : ℝ} (e : x₁ - p x₁ = x) (hp : 0 < p x ∧ |q x| ≤ K * p x) (hp₁ : 0 < p x₁ ∧ |q x₁| ≤ K * p x₁) :
    G w u p q x₁ ≤ 3 / 4 * p x ^ 2 := by
  obtain ⟨p0, q0⟩ := hp
  obtain ⟨P0, Q0⟩ := hp₁
  have A := (abs_le.1 (int_half h0 hw (show x₁ - q x₁ - p x₁ ≤ x₁ - q x₁ by linarith)).1).2
  have B := (abs_le.1 (int_half h0 hu (show x₁ - p x₁ ≤ x₁ by linarith)).1).1
  have C := (abs_le.1 (hw (x₁ - q x₁ - p x₁) (x - q x))).2
  rw [show x₁ - q x₁ - p x₁ - (x - q x) = q x - q x₁ by linarith] at C
  have e1 := F.e1 x
  rw [e] at B
  rw [show x₁ - q x₁ - (x₁ - q x₁ - p x₁) = p x₁ by ring] at A
  rw [show x₁ - x = p x₁ by linarith] at B
  simp only [G, e]
  set P := p x₁; set Q := q x₁
  have k1 : K * |q x - Q| ≤ 1 / 64 * (p x + P) := by
    have a1 : |q x - Q| ≤ K * (p x + P) := (abs_sub _ _).trans (by linarith)
    have a2 : K * (p x + P) ≤ 1 / 8 * (p x + P) := mul_le_mul_of_nonneg_right h1 (by linarith)
    calc K * |q x - Q| ≤ 1 / 8 * (1 / 8 * (p x + P)) := mul_le_mul h1 (a1.trans a2) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have k2 : Q ^ 2 ≤ 1 / 64 * P ^ 2 := by
    have : |Q| ≤ 1 / 8 * P := Q0.trans (mul_le_mul_of_nonneg_right h1 P0.le)
    calc Q ^ 2 = |Q| ^ 2 := (sq_abs Q).symm
      _ ≤ (1 / 8 * P) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring
  have k3 : K * P ^ 2 ≤ 1 / 8 * P ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg P)
  have k4 := mul_le_mul_of_nonneg_right (show w (x₁ - Q - P) ≤ u x + p x + 1 / 64 * (p x + P) by linarith) P0.le
  have fin : 65 / 64 * (p x * P) ≤ 3 / 4 * p x ^ 2 + 45 / 128 * P ^ 2 := by nlinarith [sq_nonneg (p x - 65 / 96 * P), sq_nonneg P]
  linarith

/-! ## PART 2. One tip -/

/-- One tip, over `a`, of the legs `u` and `m`; the graph `w` is above `u`, at distance `≤ ℓ` over `[a, c]`. `free`: the free corner of no square at `x ∈ [a, c]` is on a leg. -/
structure Tip (K ℓ a c : ℝ) (w u m p q : ℝ → ℝ) : Prop where
  h0 : 0 ≤ K
  h1 : K ≤ 1 / 8
  l0 : 0 < ℓ
  hw : Slope K w
  hu : Slope K u
  cm : Continuous m
  F : Fam w u p q
  hd : ∀ x ∈ Icc a c, 0 < w x - u x ∧ w x - u x ≤ ℓ
  tip : m a = u a
  free : ∀ x ∈ Icc a c, a ≤ x - p x → u x - q x ≠ u (x - p x) ∧ u x - q x ≠ m (x - p x)

/-- Size and slope of the square at `x`. -/
lemma sizes (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (F : Fam w u p q) {x : ℝ} (hd : 0 < w x - u x ∧ w x - u x ≤ ℓ) :
    0 < p x ∧ 63 * p x ≤ 64 * (w x - u x) ∧ 63 * p x ≤ 64 * ℓ ∧ |q x| ≤ K * p x := by
  obtain ⟨a1, a2, a3⟩ := Gap.ParW394.sol_bounds (R := ⟨x, u x⟩) (v := ⟨p x, q x⟩) h0 (by nlinarith) hw (Gap.ParW394.sol_iff.2 ⟨F.e1 x, F.e2 x⟩) hd.1 rfl
  simp only at a1 a2 a3
  have k : 63 / 64 ≤ 1 - K ^ 2 := by nlinarith
  rw [le_div_iff₀ (by linarith)] at a2
  have := mul_le_mul_of_nonneg_left k a1.le
  exact ⟨a1, by linarith, by linarith [hd.2], a3⟩

/-- A continuous function without zero keeps its sign. -/
lemma keeps {f : ℝ → ℝ} {s t : ℝ} (h : s ≤ t) (cf : Continuous f) (n : ∀ r ∈ Icc s t, f r ≠ 0) : 0 < f s ↔ 0 < f t := by
  constructor
  · intro a
    by_contra hc
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' h cf.continuousOn ⟨not_lt.1 hc, a.le⟩
    exact n r hr e
  · intro a
    by_contra hc
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc h cf.continuousOn ⟨not_lt.1 hc, a.le⟩
    exact n r hr e

lemma q_cont (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (F : Fam w u p q) : Continuous q := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · rw [abs_sub_comm (q s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h)]; linarith [(moves h1 hw hu F h).2.1]
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith [(moves h1 hw hu F h).2.1]

namespace Tip

/-- The place whose free corner is over `y`. -/
lemma place (T : Tip K ℓ a c w u m p q) {y : ℝ} (hy : a ≤ y) (hc : 63 * y + 64 * ℓ ≤ 63 * c) : ∃ x ∈ Icc a c, x - p x = y := by
  have yc : y ≤ c := by linarith [T.l0]
  have s1 := sizes T.h0 T.h1 T.hw T.F (T.hd y ⟨hy, yc⟩)
  have s2 := sizes T.h0 T.h1 T.hw T.F (T.hd c ⟨hy.trans yc, le_rfl⟩)
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc yc (continuous_id.sub (p_cont T.h1 T.hw T.hu T.F)).continuousOn (show y ∈ Icc (y - p y) (c - p c) from ⟨by linarith [s1.1], by linarith [s2.2.2.1]⟩)
  exact ⟨x, ⟨hy.trans hx.1, hx.2⟩, e⟩

/-- **The free corner is on one side of both legs, all along the leg.** -/
theorem dich (T : Tip K ℓ a c w u m p q) :
    (∀ x ∈ Icc a c, a ≤ x - p x → u (x - p x) < u x - q x ∧ m (x - p x) < u x - q x) ∨ (∀ x ∈ Icc a c, a ≤ x - p x → u x - q x < u (x - p x) ∧ u x - q x < m (x - p x)) := by
  by_cases hT : ∃ x ∈ Icc a c, a ≤ x - p x
  swap
  · exact Or.inl fun x hx h => absurd ⟨x, hx, h⟩ hT
  obtain ⟨x, hx, h⟩ := hT
  have cp := p_cont T.h1 T.hw T.hu T.F
  have cq := q_cont T.h1 T.hw T.hu T.F
  have cu := slope_cont T.h0 T.hu
  have cm := T.cm
  have pa := (sizes T.h0 T.h1 T.hw T.F (T.hd a ⟨le_rfl, hx.1.trans hx.2⟩)).1
  obtain ⟨x₀, h₀, e₀⟩ := intermediate_value_Icc hx.1 (continuous_id.sub cp).continuousOn (show a ∈ Icc (a - p a) (x - p x) from ⟨by linarith, h⟩)
  have e₀ : x₀ - p x₀ = a := e₀
  have I₀ : x₀ ∈ Icc a c := ⟨h₀.1, h₀.2.trans hx.2⟩
  have from₀ : ∀ y ∈ Icc a c, a ≤ y - p y → x₀ ≤ y := fun y _ hy => (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e₀]; exact hy)
  have nz : ∀ y ∈ Icc a c, x₀ ≤ y → u y - q y - u (y - p y) ≠ 0 ∧ u y - q y - m (y - p y) ≠ 0 := fun y hy h => by
    obtain ⟨n1, n2⟩ := T.free y hy (by rw [← e₀]; exact (foot_le T.h1 T.hw T.hu T.F).2 h)
    exact ⟨sub_ne_zero.2 n1, sub_ne_zero.2 n2⟩
  have k1 : ∀ y ∈ Icc a c, x₀ ≤ y → (0 < u x₀ - q x₀ - u a ↔ 0 < u y - q y - u (y - p y)) := fun y hy h => by
    have := keeps (f := fun r => u r - q r - u (r - p r)) h (by fun_prop) fun r hr => (nz r ⟨I₀.1.trans hr.1, hr.2.trans hy.2⟩ hr.1).1
    simpa only [e₀] using this
  have k2 : ∀ y ∈ Icc a c, x₀ ≤ y → (0 < u x₀ - q x₀ - u a ↔ 0 < u y - q y - m (y - p y)) := fun y hy h => by
    have := keeps (f := fun r => u r - q r - m (r - p r)) h (by fun_prop) fun r hr => (nz r ⟨I₀.1.trans hr.1, hr.2.trans hy.2⟩ hr.1).2
    simpa only [e₀, T.tip] using this
  by_cases s : 0 < u x₀ - q x₀ - u a
  · exact Or.inl fun y hy h => ⟨sub_pos.1 ((k1 y hy (from₀ y hy h)).1 s), sub_pos.1 ((k2 y hy (from₀ y hy h)).1 s)⟩
  · refine Or.inr fun y hy h => ⟨?_, ?_⟩
    · exact sub_neg.1 (lt_of_le_of_ne (not_lt.1 fun h' => s ((k1 y hy (from₀ y hy h)).2 h')) (nz y hy (from₀ y hy h)).1)
    · exact sub_neg.1 (lt_of_le_of_ne (not_lt.1 fun h' => s ((k2 y hy (from₀ y hy h)).2 h')) (nz y hy (from₀ y hy h)).2)

lemma G_nonneg (T : Tip K ℓ a c w u m p q) {x : ℝ} (hx : x ∈ Icc a c) : 0 ≤ G w u p q x := by
  refine le_trans ?_ (G_bounds T.h0 T.hw T.hu T.F (sizes T.h0 T.h1 T.hw T.F (T.hd x hx)).1.le).1
  have := mul_nonneg (show 0 ≤ 1 / 2 - K by linarith [T.h1]) (sq_nonneg (p x))
  linarith [sq_nonneg (q x)]

/-- **Free corner below the inner leg:** the area from the tip up to `x` is at most `(3/4) p(x)²`. -/
theorem area_before (T : Tip K ℓ a c w u m p q) (S : ∀ x ∈ Icc a c, a ≤ x - p x → u x - q x < m (x - p x)) {x : ℝ} (hx : a ≤ x) (hc : 63 * x + 64 * ℓ ≤ 63 * c) :
    ∫ y in a..x, (u y - m y) ≤ 3 / 4 * p x ^ 2 := by
  obtain ⟨x₁, h₁, e₁⟩ := T.place hx hc
  obtain ⟨x₀, h₀, e₀⟩ := T.place le_rfl (by linarith)
  obtain ⟨lam, hl, sl⟩ := lam_exists T.h1 T.hw T.hu T.F
  have l01 : x₀ ≤ x₁ := (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e₀, e₁]; exact hx)
  have law := exact_law T.h0 T.h1 T.hw T.hu T.F hl sl l01
  rw [e₀, e₁] at law
  have g0 := T.G_nonneg h₀
  have z1 := sizes T.h0 T.h1 T.hw T.F (T.hd x₁ h₁)
  have z := sizes T.h0 T.h1 T.hw T.F (T.hd x ⟨hx, by linarith [z1.1, h₁.2]⟩)
  have g1 := G_le T.h0 T.h1 T.hw T.hu T.F e₁ ⟨z.1, z.2.2.2⟩ ⟨z1.1, z1.2.2.2⟩
  have cu := slope_cont T.h0 T.hu
  have cl := slope_cont (by norm_num) sl
  have cm := T.cm
  have : ∫ y in a..x, (u y - m y) ≤ ∫ y in a..x, (u y - lam y) := by
    refine intervalIntegral.integral_mono_on hx ((cu.sub cm).intervalIntegrable _ _) ((cu.sub cl).intervalIntegrable _ _) fun y hy => ?_
    obtain ⟨r, hr, e⟩ := T.place hy.1 (by linarith [hy.2])
    have := S r hr (by rw [e]; exact hy.1)
    rw [← hl r, e] at this; linarith
  linarith

/-- **Free corner above the inner leg:** the area behind `x`, up to `y`, is at most `(3/4) p(x)²`. -/
theorem area_behind (T : Tip K ℓ a c w u m p q) (S : ∀ x ∈ Icc a c, a ≤ x - p x → m (x - p x) < u x - q x) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hc : 63 * y + 64 * ℓ ≤ 63 * c) :
    ∫ z in x..y, (m z - u z) ≤ 3 / 4 * p x ^ 2 := by
  obtain ⟨x₁, h₁, e₁⟩ := T.place hx (by linarith)
  obtain ⟨x₂, h₂, e₂⟩ := T.place (hx.trans hxy) hc
  obtain ⟨lam, hl, sl⟩ := lam_exists T.h1 T.hw T.hu T.F
  have l12 : x₁ ≤ x₂ := (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e₁, e₂]; exact hxy)
  have law := exact_law T.h0 T.h1 T.hw T.hu T.F hl sl l12
  rw [e₁, e₂] at law
  have g2 := T.G_nonneg h₂
  have z1 := sizes T.h0 T.h1 T.hw T.F (T.hd x₁ h₁)
  have z := sizes T.h0 T.h1 T.hw T.F (T.hd x ⟨hx, by linarith [z1.1, h₁.2]⟩)
  have g1 := G_le T.h0 T.h1 T.hw T.hu T.F e₁ ⟨z.1, z.2.2.2⟩ ⟨z1.1, z1.2.2.2⟩
  have cu := slope_cont T.h0 T.hu
  have cl := slope_cont (by norm_num) sl
  have cm := T.cm
  have : ∫ z in x..y, (u z - lam z) ≤ ∫ z in x..y, (u z - m z) := by
    refine intervalIntegral.integral_mono_on hxy ((cu.sub cl).intervalIntegrable _ _) ((cu.sub cm).intervalIntegrable _ _) fun z hz => ?_
    obtain ⟨r, hr, e⟩ := T.place (hx.trans hz.1) (by linarith [hz.2])
    have := S r hr (by rw [e]; exact hx.trans hz.1)
    rw [← hl r, e] at this; linarith
  have neg : ∫ z in x..y, (m z - u z) = -∫ z in x..y, (u z - m z) := by rw [← intervalIntegral.integral_neg]; congr 1; funext z; ring
  linarith

end Tip

/-! ## PART 3. Two tips -/

variable {b : ℝ} {v u' v' : ℝ → ℝ}

/-- The four graphs. -/
def Four (ℓ a b : ℝ) (u v u' v' : ℝ → ℝ) : Set ℂ := (Wall u a (b + 2 * ℓ) ∪ Wall v (a - 2 * ℓ) b) ∪ (Wall u' a b ∪ Wall v' a b)

/-- **The setting.** -/
structure TwoTips (K ℓ a b : ℝ) (u v u' v' : ℝ → ℝ) : Prop where
  h0 : 0 ≤ K
  h1 : K ≤ 1 / 8
  hab : a + 4 * ℓ ≤ b
  l0 : 0 < ℓ
  hu : ∀ s ∈ Icc a (b + 2 * ℓ), ∀ t ∈ Icc a (b + 2 * ℓ), |u s - u t| ≤ K * |s - t|
  hv : ∀ s ∈ Icc (a - 2 * ℓ) b, ∀ t ∈ Icc (a - 2 * ℓ) b, |v s - v t| ≤ K * |s - t|
  hd : ∀ x ∈ Icc a b, 0 < v x - u x ∧ v x - u x ≤ ℓ
  cu : ContinuousOn u' (Icc a b)
  cv : ContinuousOn v' (Icc a b)
  tu : u' a = u a
  tv : v' b = v b
  free : ∀ y : Fin 4 → ℂ, IsSq y → ¬ ∀ i, y i ∈ Four ℓ a b u v u' v'

/-- `s` is the lower side of the square with lower right corner `(x, u x)` and both upper corners on the upper graph; `ρ(x) = ‖s‖`. -/
def Up (ℓ a b : ℝ) (u v : ℝ → ℝ) (x : ℝ) (s : ℂ) : Prop := (⟨x, u x⟩ : ℂ) + Complex.I * s ∈ Wall v (a - 2 * ℓ) b ∧ (⟨x, u x⟩ : ℂ) + Complex.I * s - s ∈ Wall v (a - 2 * ℓ) b

/-- `s` is the upper side of the square with upper left corner `(x, v x)` and both lower corners on the lower graph; `σ(x) = ‖s‖`. -/
def Lo (ℓ a b : ℝ) (u v : ℝ → ℝ) (x : ℝ) (s : ℂ) : Prop := (⟨x, v x⟩ : ℂ) - Complex.I * s ∈ Wall u a (b + 2 * ℓ) ∧ (⟨x, v x⟩ : ℂ) + s - Complex.I * s ∈ Wall u a (b + 2 * ℓ)

lemma no_sq {T : Set ℂ} (free : ∀ y : Fin 4 → ℂ, IsSq y → ¬ ∀ i, y i ∈ T) {R s : ℂ} (hs : s ≠ 0) (h1 : R ∈ T) (h2 : R + Complex.I * s ∈ T) (h3 : R + Complex.I * s - s ∈ T) (h4 : R - s ∈ T) : False :=
  free _ (Gap.ParW394.isSq_corners (R := R) hs) fun i => by fin_cases i <;> simp <;> assumption

/-- Everything on the whole line: the two tips, the second one turned by 180°. -/
lemma TwoTips.reduce (T : TwoTips K ℓ a b u v u' v') : ∃ U V M N p q p' q' : ℝ → ℝ,
    Tip K ℓ a (b - ℓ) V U M p q ∧ Tip K ℓ (-b) (-a - ℓ) (fun t => -U (-t)) (fun t => -V (-t)) (fun t => -N (-t)) p' q' ∧
    EqOn u U (Icc a (b + 2 * ℓ)) ∧ EqOn v V (Icc (a - 2 * ℓ) b) ∧ EqOn u' M (Icc a b) ∧ EqOn v' N (Icc a b) := by
  have l0 := T.l0; have hab := T.hab
  obtain ⟨U, sU, eU⟩ := Gap.ParW394.extend_slope T.h0 T.hu
  obtain ⟨V, sV, eV⟩ := Gap.ParW394.extend_slope T.h0 T.hv
  have ab : a ≤ b := by linarith
  let M := IccExtend ab ((Icc a b).domRestrict u')
  let N := IccExtend ab ((Icc a b).domRestrict v')
  have cM : Continuous M := (continuousOn_iff_continuous_domRestrict.1 T.cu).Icc_extend'
  have cN : Continuous N := (continuousOn_iff_continuous_domRestrict.1 T.cv).Icc_extend'
  have eM : EqOn u' M (Icc a b) := fun x hx => by simp only [M]; rw [IccExtend_of_mem _ _ hx]; rfl
  have eN : EqOn v' N (Icc a b) := fun x hx => by simp only [N]; rw [IccExtend_of_mem _ _ hx]; rfl
  have sU' : Slope K fun t => -U (-t) := fun s t => by
    have := sU (-s) (-t); rwa [show -s - -t = -(s - t) by ring, abs_neg, ← abs_neg, show -(U (-s) - U (-t)) = -U (-s) - -U (-t) by ring] at this
  have sV' : Slope K fun t => -V (-t) := fun s t => by
    have := sV (-s) (-t); rwa [show -s - -t = -(s - t) by ring, abs_neg, ← abs_neg, show -(V (-s) - V (-t)) = -V (-s) - -V (-t) by ring] at this
  obtain ⟨p, q, F⟩ := fam_exists T.h0 T.h1 sV U
  obtain ⟨p', q', F'⟩ := fam_exists T.h0 T.h1 sU' fun t => -V (-t)
  have hd1 : ∀ x ∈ Icc a (b - ℓ), 0 < V x - U x ∧ V x - U x ≤ ℓ := fun x hx => by
    have := T.hd x ⟨hx.1, by linarith [hx.2]⟩
    rwa [eU x ⟨hx.1, by linarith [hx.2]⟩, eV x ⟨by linarith [hx.1], by linarith [hx.2]⟩] at this
  have hd2 : ∀ x ∈ Icc (-b) (-a - ℓ), 0 < -U (-x) - -V (-x) ∧ -U (-x) - -V (-x) ≤ ℓ := fun x hx => by
    have := T.hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [eU (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, eV (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩] at this
    constructor <;> linarith
  have k8 : ∀ {P : ℝ}, 0 < P → K * P ≤ 1 / 8 * P := fun h => mul_le_mul_of_nonneg_right T.h1 h.le
  have memU : ∀ {x y : ℝ}, x ∈ Icc a (b + 2 * ℓ) → y = U x → (⟨x, y⟩ : ℂ) ∈ Four ℓ a b u v u' v' := fun h e => Or.inl (Or.inl ⟨h, by rw [e]; exact (eU _ h).symm⟩)
  have memV : ∀ {x y : ℝ}, x ∈ Icc (a - 2 * ℓ) b → y = V x → (⟨x, y⟩ : ℂ) ∈ Four ℓ a b u v u' v' := fun h e => Or.inl (Or.inr ⟨h, by rw [e]; exact (eV _ h).symm⟩)
  have memM : ∀ {x y : ℝ}, x ∈ Icc a b → y = M x → (⟨x, y⟩ : ℂ) ∈ Four ℓ a b u v u' v' := fun h e => Or.inr (Or.inl ⟨h, by rw [e]; exact (eM h).symm⟩)
  have memN : ∀ {x y : ℝ}, x ∈ Icc a b → y = N x → (⟨x, y⟩ : ℂ) ∈ Four ℓ a b u v u' v' := fun h e => Or.inr (Or.inr ⟨h, by rw [e]; exact (eN h).symm⟩)
  refine ⟨U, V, M, N, p, q, p', q', ⟨T.h0, T.h1, l0, sV, sU, cM, F, hd1, ?_, ?_⟩, ⟨T.h0, T.h1, l0, sU', sV', by fun_prop, F', hd2, ?_, ?_⟩, eU, eV, eM, eN⟩
  · rw [← eM ⟨le_rfl, ab⟩, ← eU a ⟨le_rfl, by linarith⟩, T.tu]
  · intro x hx hL
    obtain ⟨p0, -, p1, qb⟩ := sizes T.h0 T.h1 sV F (hd1 x hx)
    have qb := abs_le.1 (qb.trans (k8 p0))
    have e1 := F.e1 x; have e2 := F.e2 x
    have key : ∀ y : ℝ, y = u x - q x → (⟨x - p x, y⟩ : ℂ) ∈ Four ℓ a b u v u' v' → False := fun y hy h4 => by
      have eu := eU x ⟨hx.1, by linarith [hx.2]⟩
      refine no_sq T.free (R := ⟨x, U x⟩) (s := ⟨p x, q x⟩) (fun e => p0.ne' (congrArg Complex.re e)) (memU ⟨hx.1, by linarith [hx.2]⟩ rfl) ?_ ?_ ?_
      · rw [show (⟨x, U x⟩ : ℂ) + Complex.I * ⟨p x, q x⟩ = ⟨x - q x, U x + p x⟩ by apply Complex.ext <;> simp; ring]
        exact memV ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith)
      · rw [show (⟨x, U x⟩ : ℂ) + Complex.I * ⟨p x, q x⟩ - ⟨p x, q x⟩ = ⟨x - q x - p x, U x + p x - q x⟩ by apply Complex.ext <;> simp; ring]
        exact memV ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith)
      · rw [show (⟨x, U x⟩ : ℂ) - ⟨p x, q x⟩ = ⟨x - p x, y⟩ by rw [hy, eu]; apply Complex.ext <;> simp]
        exact h4
    have eu := eU x ⟨hx.1, by linarith [hx.2]⟩
    exact ⟨fun e => key _ rfl (memU ⟨hL, by linarith [hx.2]⟩ (by rw [eu]; exact e)), fun e => key _ rfl (memM ⟨hL, by linarith [hx.2]⟩ (by rw [eu]; exact e))⟩
  · rw [neg_neg, ← eN ⟨ab, le_rfl⟩, ← eV b ⟨by linarith, le_rfl⟩, T.tv]
  · intro t ht hL
    obtain ⟨p0, -, p1, qb⟩ := sizes T.h0 T.h1 sU' F' (hd2 t ht)
    have qb := abs_le.1 (qb.trans (k8 p0))
    have e1 := F'.e1 t; have e2 := F'.e2 t
    simp only [show -(t - q' t) = -t + q' t by ring, show -(t - q' t - p' t) = -t + q' t + p' t by ring] at e1 e2
    have key : (⟨-t + p' t, V (-t) + q' t⟩ : ℂ) ∈ Four ℓ a b u v u' v' → False := fun h2 => by
      refine no_sq T.free (R := ⟨-t + p' t + q' t, V (-t) + q' t - p' t⟩) (s := ⟨p' t, q' t⟩) (fun e => p0.ne' (congrArg Complex.re e)) (memU ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by
        rw [show -t + p' t + q' t = -t + q' t + p' t by ring]; linarith)) ?_ ?_ ?_
      · rw [show (⟨-t + p' t + q' t, V (-t) + q' t - p' t⟩ : ℂ) + Complex.I * ⟨p' t, q' t⟩ = ⟨-t + p' t, V (-t) + q' t⟩ by apply Complex.ext <;> simp]
        exact h2
      · rw [show (⟨-t + p' t + q' t, V (-t) + q' t - p' t⟩ : ℂ) + Complex.I * ⟨p' t, q' t⟩ - ⟨p' t, q' t⟩ = ⟨-t, V (-t)⟩ by apply Complex.ext <;> simp]
        exact memV ⟨by linarith [ht.2], by linarith [ht.1]⟩ rfl
      · rw [show (⟨-t + p' t + q' t, V (-t) + q' t - p' t⟩ : ℂ) - ⟨p' t, q' t⟩ = ⟨-t + q' t, V (-t) - p' t⟩ by apply Complex.ext <;> simp <;> ring]
        exact memU ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)
    have i1 : -t + p' t ∈ Icc a b := ⟨by linarith [ht.2], by linarith⟩
    rw [show -(t - p' t) = -t + p' t by ring]
    exact ⟨fun e => key (memV ⟨by linarith [i1.1], i1.2⟩ (by linarith)), fun e => key (memN i1 (by linarith))⟩

/-- **The coupling** (`ParW644.lemma4` at one place): the free corners of the two tips are not on the same side of their legs, seen from each tip. -/
lemma couple {U V M N p q p' q' : ℝ → ℝ} (hab : a + 4 * ℓ ≤ b) (T₁ : Tip K ℓ a (b - ℓ) V U M p q) (T₂ : Tip K ℓ (-b) (-a - ℓ) (fun t => -U (-t)) (fun t => -V (-t)) (fun t => -N (-t)) p' q') :
    ∃ r ∈ Icc a (b - ℓ), a ≤ r - p r ∧ ∃ t ∈ Icc (-b) (-a - ℓ), -b ≤ t - p' t ∧ (U (r - p r) < U r - q r ↔ -V (-t) - q' t < -V (-(t - p' t))) ∧ (U r - q r < U (r - p r) ↔ -V (-(t - p' t)) < -V (-t) - q' t) := by
  have l0 := T₁.l0
  have k8 : ∀ {P : ℝ}, 0 < P → K * P ≤ 1 / 8 * P := fun h => mul_le_mul_of_nonneg_right T₁.h1 h.le
  obtain ⟨r, hr⟩ : ∃ r, r = a + 9 / 4 * ℓ := ⟨_, rfl⟩
  have Ir : r ∈ Icc a (b - ℓ) := ⟨by linarith, by linarith⟩
  obtain ⟨p0, -, p1, qb⟩ := sizes T₁.h0 T₁.h1 T₁.hw T₁.F (T₁.hd r Ir)
  have qb := abs_le.1 (qb.trans (k8 p0))
  obtain ⟨x, hx⟩ : ∃ x, x = r - q r - p r := ⟨_, rfl⟩
  have It : -x ∈ Icc (-b) (-a - ℓ) := ⟨by linarith, by linarith⟩
  obtain ⟨P0, -, P1, Qb⟩ := sizes T₂.h0 T₂.h1 T₂.hw T₂.F (T₂.hd (-x) It)
  have e1 := T₁.F.e1 r; have e2 := T₁.F.e2 r
  have E1 := T₂.F.e1 (-x); have E2 := T₂.F.e2 (-x)
  simp only [neg_neg, show -(-x - q' (-x)) = x + q' (-x) by ring, show -(-x - q' (-x) - p' (-x)) = x + q' (-x) + p' (-x) by ring] at E1 E2
  rw [← hx] at e2
  have f1 : Gap.ParW644.First U V x ⟨p r, q r⟩ := Gap.ParW644.first_iff.2 ⟨by simp only; rw [show x + p r = r - q r by linarith]; linarith, by simp only; rw [show x + p r + q r = r by linarith]; linarith⟩
  have f2 : Gap.ParW644.Second U V x ⟨p' (-x), q' (-x)⟩ := Gap.ParW644.second_iff.2 ⟨by simp only; linarith, by simp only; rw [show x + p' (-x) + q' (-x) = x + q' (-x) + p' (-x) by ring]; linarith⟩
  obtain ⟨c1, -, c3⟩ := Gap.ParW644.lemma4 T₁.h0 (by nlinarith [T₁.h0, T₁.h1]) T₁.hu T₁.hw f1 f2
  have g1 : (Gap.ParW644.pt V x - Complex.I * ⟨p r, q r⟩).re = r - p r := by simp [Gap.ParW644.pt]; linarith
  have g2 : (Gap.ParW644.pt V x - Complex.I * ⟨p r, q r⟩).im = U r - q r := by simp [Gap.ParW644.pt]; linarith
  have g3 : (Gap.ParW644.pt V x + ⟨p' (-x), q' (-x)⟩).re = x + p' (-x) := by simp [Gap.ParW644.pt]
  have g4 : (Gap.ParW644.pt V x + ⟨p' (-x), q' (-x)⟩).im = V x + q' (-x) := by simp [Gap.ParW644.pt]
  rw [g1, g2, g3, g4] at c1 c3
  refine ⟨r, Ir, by linarith, -x, It, by linarith, ?_, ?_⟩ <;> rw [neg_neg, show -(-x - p' (-x)) = x + p' (-x) by ring]
  · rw [c1]; constructor <;> intro h <;> linarith
  · rw [c3]; constructor <;> intro h <;> linarith

lemma up_eq {U V p q : ℝ → ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (sV : Slope K V) (F : Fam V U p q) (eU : EqOn u U (Icc a (b + 2 * ℓ))) (eV : EqOn v V (Icc (a - 2 * ℓ) b)) {x : ℝ} (hx : x ∈ Icc a (b + 2 * ℓ)) {s : ℂ} (hs : Up ℓ a b u v x s) :
    s = ⟨p x, q x⟩ := by
  refine Gap.ParW394.sol_unique (R := ⟨x, U x⟩) h0 (by nlinarith) sV ?_ (Gap.ParW394.sol_iff.2 ⟨F.e1 x, F.e2 x⟩)
  rw [← eU hx]
  exact ⟨hs.1.2.trans (eV hs.1.1), hs.2.2.trans (eV hs.2.1)⟩

lemma lo_eq {U V p' q' : ℝ → ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (sU : Slope K fun t => -U (-t)) (F : Fam (fun t => -U (-t)) (fun t => -V (-t)) p' q') (eU : EqOn u U (Icc a (b + 2 * ℓ))) (eV : EqOn v V (Icc (a - 2 * ℓ) b)) {x : ℝ} (hx : x ∈ Icc (a - 2 * ℓ) b)
    {s : ℂ} (hs : Lo ℓ a b u v x s) : s = ⟨p' (-x), q' (-x)⟩ := by
  refine Gap.ParW394.sol_unique (R := ⟨-x, -V (-(-x))⟩) h0 (by nlinarith) sU ?_ (Gap.ParW394.sol_iff.2 ⟨F.e1 (-x), F.e2 (-x)⟩)
  have a1 := hs.1.2.trans (eU hs.1.1)
  have a2 := hs.2.2.trans (eU hs.2.1)
  rw [eV hx] at a1 a2
  constructor
  · simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, neg_neg, zero_mul, one_mul, zero_sub, zero_add, sub_neg_eq_add, neg_add_rev] at a1 ⊢
    rw [show s.im + x = x + s.im by ring]; linarith
  · simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, neg_neg, zero_mul, one_mul, zero_sub, zero_add, sub_neg_eq_add] at a2 ⊢
    rw [show -(-x + -s.im - s.re) = x + s.re + s.im by ring]; linarith

lemma sq_le_norm (x y : ℝ) : 3 / 4 * x ^ 2 ≤ 3 / 4 * ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only; nlinarith [mul_self_nonneg y]

/-- An integral after the half turn. -/
lemma turn (f : ℝ → ℝ) (x y : ℝ) : ∫ t in (-y)..(-x), f (-t) = ∫ t in x..y, f t := by
  rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg]

/-- **Case (a):** both strips outside the two graphs (`u' ≤ u`, `v ≤ v'`; the order is not used). One of the two strips has, from its tip up to any `x`, at most the area `(3/4) ρ(x)²`. -/
theorem outside (T : TwoTips K ℓ a b u v u' v') :
    (∀ x ∈ Icc a (b - 3 * ℓ), ∀ s, Up ℓ a b u v x s → ∫ y in a..x, (u y - u' y) ≤ 3 / 4 * ‖s‖ ^ 2) ∨
    (∀ x ∈ Icc (a + 3 * ℓ) b, ∀ s, Lo ℓ a b u v x s → ∫ y in x..b, (v' y - v y) ≤ 3 / 4 * ‖s‖ ^ 2) := by
  obtain ⟨U, V, M, N, p, q, p', q', T₁, T₂, eU, eV, eM, eN⟩ := T.reduce
  have l0 := T.l0; have hab := T.hab
  obtain ⟨r, hr, hr', t, ht, ht', c1, -⟩ := couple hab T₁ T₂
  rcases T₁.dich with S | S
  · right
    have S₂ := T₂.dich.resolve_left fun S₂ => lt_asymm (c1.1 (S r hr hr').1) (S₂ t ht ht').1
    intro x hx s hs
    have := T₂.area_before (fun y hy h => (S₂ y hy h).2) (x := -x) (by linarith [hx.2]) (by linarith [hx.1])
    rw [lo_eq T.h0 T.h1 T₂.hw T₂.F eU eV ⟨by linarith [hx.1], hx.2⟩ hs]
    refine le_trans (le_of_eq ?_) (this.trans (sq_le_norm _ _))
    rw [← turn fun y => v' y - v y]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith [hx.2])] at hy
    have i1 : -y ∈ Icc a b := ⟨by linarith [hy.2, hx.1], by linarith [hy.1]⟩
    simp only [eN i1, eV ⟨by linarith [i1.1], i1.2⟩]; ring
  · left
    intro x hx s hs
    have := T₁.area_before (fun y hy h => (S y hy h).2) hx.1 (by linarith [hx.2])
    rw [up_eq T.h0 T.h1 T₁.hw T₁.F eU eV ⟨hx.1, by linarith [hx.2]⟩ hs]
    refine le_trans (le_of_eq ?_) (this.trans (sq_le_norm _ _))
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    simp only [eM ⟨hy.1, by linarith [hy.2, hx.2]⟩, eU ⟨hy.1, by linarith [hy.2, hx.2]⟩]

/-- **Case (b):** both strips between the two graphs (`u ≤ u'`, `v' ≤ v`; the order is not used). One of the two strips has, behind any `x`, at most the area `(3/4) ρ(x)²`. -/
theorem inside (T : TwoTips K ℓ a b u v u' v') :
    (∀ x y, a ≤ x → x ≤ y → y ≤ b - 3 * ℓ → ∀ s, Up ℓ a b u v x s → ∫ z in x..y, (u' z - u z) ≤ 3 / 4 * ‖s‖ ^ 2) ∨
    (∀ x y, a + 3 * ℓ ≤ y → y ≤ x → x ≤ b → ∀ s, Lo ℓ a b u v x s → ∫ z in y..x, (v z - v' z) ≤ 3 / 4 * ‖s‖ ^ 2) := by
  obtain ⟨U, V, M, N, p, q, p', q', T₁, T₂, eU, eV, eM, eN⟩ := T.reduce
  have l0 := T.l0; have hab := T.hab
  obtain ⟨r, hr, hr', t, ht, ht', -, c2⟩ := couple hab T₁ T₂
  rcases T₁.dich with S | S
  · left
    intro x y hx hxy hy s hs
    have := T₁.area_behind (fun z hz h => (S z hz h).2) hx hxy (by linarith)
    rw [up_eq T.h0 T.h1 T₁.hw T₁.F eU eV ⟨hx, by linarith⟩ hs]
    refine le_trans (le_of_eq ?_) (this.trans (sq_le_norm _ _))
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hxy] at hz
    have i1 : z ∈ Icc a b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simp only [eM i1, eU ⟨i1.1, by linarith [i1.2]⟩]
  · right
    have S₂ := T₂.dich.resolve_right fun S₂ => lt_asymm (c2.1 (S r hr hr').1) (S₂ t ht ht').1
    intro x y hy hxy hx s hs
    have := T₂.area_behind (fun z hz h => (S₂ z hz h).2) (x := -x) (y := -y) (by linarith) (by linarith) (by linarith)
    rw [lo_eq T.h0 T.h1 T₂.hw T₂.F eU eV ⟨by linarith, hx⟩ hs]
    refine le_trans (le_of_eq ?_) (this.trans (sq_le_norm _ _))
    rw [← turn fun z => v z - v' z]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by linarith)] at hz
    have i1 : -z ∈ Icc a b := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    simp only [eN i1, eV ⟨by linarith [i1.1], i1.2⟩]; ring

/-! ## The squares of the statement -/

/-- For `x ∈ [a, b - ℓ]` there is exactly one square as in the statement; its side is at most `(16/15) (v x - u x)`. -/
theorem up_exists_unique (T : TwoTips K ℓ a b u v u' v') {x : ℝ} (hx : x ∈ Icc a (b - ℓ)) : (∃! s, Up ℓ a b u v x s) ∧ ∀ s, Up ℓ a b u v x s → 0 < s.re ∧ ‖s‖ ^ 2 ≤ 16 / 15 * (v x - u x) ^ 2 := by
  obtain ⟨U, V, M, N, p, q, p', q', T₁, T₂, eU, eV, eM, eN⟩ := T.reduce
  have l0 := T.l0; have hab := T.hab
  have xu : x ∈ Icc a (b + 2 * ℓ) := ⟨hx.1, by linarith [hx.2]⟩
  have xv : x ∈ Icc (a - 2 * ℓ) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨p0, p2, p1, qb⟩ := sizes T.h0 T.h1 T₁.hw T₁.F (T₁.hd x hx)
  have qb := qb.trans (mul_le_mul_of_nonneg_right T.h1 p0.le)
  have qb' := abs_le.1 qb
  have un := fun s (hs : Up ℓ a b u v x s) => up_eq T.h0 T.h1 T₁.hw T₁.F eU eV xu hs
  refine ⟨⟨⟨p x, q x⟩, ?_, un⟩, fun s hs => ?_⟩
  · have e1 := T₁.F.e1 x; have e2 := T₁.F.e2 x
    show Up ℓ a b u v x _
    unfold Up
    rw [eU xu, show (⟨x, U x⟩ : ℂ) + Complex.I * ⟨p x, q x⟩ = ⟨x - q x, U x + p x⟩ by apply Complex.ext <;> simp; ring]
    have i1 : x - q x ∈ Icc (a - 2 * ℓ) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have i2 : x - q x - p x ∈ Icc (a - 2 * ℓ) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨⟨i1, ?_⟩, ⟨by simpa using i2, ?_⟩⟩
    · simp only; rw [eV i1]; linarith
    · simp only [Complex.sub_re, Complex.sub_im]; rw [eV i2]; linarith
  · rw [un s hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, eU xu, eV xv]
    refine ⟨p0, ?_⟩
    have d0 := (T₁.hd x hx).1
    have a1 : q x * q x ≤ 1 / 64 * (p x * p x) := by
      have := mul_self_le_mul_self (abs_nonneg _) qb; rw [abs_mul_abs_self] at this; linarith
    have a2 := mul_self_le_mul_self (by positivity : 0 ≤ 63 * p x) p2
    simp only; nlinarith [mul_pos d0 d0]

/-- The same at the upper graph, for `x ∈ [a + ℓ, b]`. -/
theorem lo_exists_unique (T : TwoTips K ℓ a b u v u' v') {x : ℝ} (hx : x ∈ Icc (a + ℓ) b) : (∃! s, Lo ℓ a b u v x s) ∧ ∀ s, Lo ℓ a b u v x s → 0 < s.re ∧ ‖s‖ ^ 2 ≤ 16 / 15 * (v x - u x) ^ 2 := by
  obtain ⟨U, V, M, N, p, q, p', q', T₁, T₂, eU, eV, eM, eN⟩ := T.reduce
  have l0 := T.l0; have hab := T.hab
  have xu : x ∈ Icc a (b + 2 * ℓ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have xv : x ∈ Icc (a - 2 * ℓ) b := ⟨by linarith [hx.1], hx.2⟩
  have D := T₂.hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨p0, p2, p1, qb⟩ := sizes T.h0 T.h1 T₂.hw T₂.F D
  have qb := qb.trans (mul_le_mul_of_nonneg_right T.h1 p0.le)
  have qb' := abs_le.1 qb
  have un := fun s (hs : Lo ℓ a b u v x s) => lo_eq T.h0 T.h1 T₂.hw T₂.F eU eV xv hs
  refine ⟨⟨⟨p' (-x), q' (-x)⟩, ?_, un⟩, fun s hs => ?_⟩
  · have e1 := T₂.F.e1 (-x); have e2 := T₂.F.e2 (-x)
    simp only [neg_neg, show -(-x - q' (-x)) = x + q' (-x) by ring, show -(-x - q' (-x) - p' (-x)) = x + p' (-x) + q' (-x) by ring] at e1 e2
    show Lo ℓ a b u v x _
    unfold Lo
    rw [eV xv, show (⟨x, V x⟩ : ℂ) - Complex.I * ⟨p' (-x), q' (-x)⟩ = ⟨x + q' (-x), V x - p' (-x)⟩ by apply Complex.ext <;> simp,
      show (⟨x, V x⟩ : ℂ) + ⟨p' (-x), q' (-x)⟩ - Complex.I * ⟨p' (-x), q' (-x)⟩ = ⟨x + p' (-x) + q' (-x), V x + q' (-x) - p' (-x)⟩ by apply Complex.ext <;> simp]
    have i1 : x + q' (-x) ∈ Icc a (b + 2 * ℓ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have i2 : x + p' (-x) + q' (-x) ∈ Icc a (b + 2 * ℓ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨⟨i1, ?_⟩, ⟨i2, ?_⟩⟩
    · simp only; rw [eU i1]; linarith
    · simp only; rw [eU i2]; linarith
  · simp only [neg_neg] at D p2
    rw [un s hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, eU xu, eV xv]
    refine ⟨p0, ?_⟩
    have a1 : q' (-x) * q' (-x) ≤ 1 / 64 * (p' (-x) * p' (-x)) := by
      have := mul_self_le_mul_self (abs_nonneg _) qb; rw [abs_mul_abs_self] at this; linarith
    have a2 := mul_self_le_mul_self (by positivity : 0 ≤ 63 * p' (-x)) p2
    simp only; nlinarith [mul_pos D.1 D.1]

end Gap.ParW647
