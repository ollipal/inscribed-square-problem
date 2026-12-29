import Gap.FoldsBasic

/-!
# ParW366: three runs, and two U-shaped arcs, for runs of slope `≤ 1/8`

Paper: "Folded arcs in thin strips contain small squares", Section 8 and the remark on the constants: a second proof of Corollaries 19 and 20 with the constant
`81/128`, for branches with Lipschitz constant `1/8`. It does not use signs, and excludes fewer squares.

**Words.** A *run* is a branch of the paper: a part of the arc that is the graph of a function over the window. A *cap* is a turn: it joins two runs
beyond one end of the window. Squares have the corners `A, B, C, D`, counter-clockwise. The strip is `h < y < h + H`.

* `theorem_two` (Corollary 19): three runs `U`, `M`, `V` of one simple arc, setting `ThreeRuns`. If the arc has no square of side `< H` with its corners in the order
  `A, D, B, C` on the arc, one of the two regions between consecutive runs has area `< (81/128)H²`, over `[x₁, x₂ - H]` or over `[x₁ + H, x₂]`.
  The arc may not turn back by `135°` or more at a point of the caps (`Tame`), and its ends go on beyond the caps by `H`.
* `theorem_L` (Corollary 20): two linked U-shaped arcs, setting `Linked`, with the same constant.

**Proof.** For `B` on the middle run there is one square with `A`, `D` on the upper run (`mov_exists_unique`). `dQ`: the area `Q` that it cuts off changes at the rate
`-ζ`, where `ζ` is the height of the run above the free corner `C`; and `⅜p² ≤ Q ≤ (81/128)p²` (`QQ_bounds`). So the area is small if `C` stays on one side of the third run (`area_light`).
Otherwise the places at which `A` and `C` cross the runs are interleaved, and a crossing argument in the plane of the pairs `(D, B)` gives a square
(`Setup.turn_one`, `Setup.turn_two`). For it, `HasK` counts how often the arc before `D` passes between `A` and `B`, and `Good.route` is a continuous function that vanishes exactly
at the pairs for which `A` is on the arc.
-/

namespace Gap.ParW366

open Set Filter Topology MeasureTheory
open Complex (I)
open scoped Real

/-! ## The moving square and the area estimate, for graphs -/

/-- Slopes at most `1/8`. -/
def Lp (f : ℝ → ℝ) : Prop := ∀ x y, |f x - f y| ≤ |x - y| / 8

lemma Lp.continuous {f : ℝ → ℝ} (h : Lp f) : Continuous f := by
  have : LipschitzWith (1 / 8) f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; push_cast; linarith [h x y]
  exact this.continuous

/-- A continuous function that grows at least at the rate `c > 0` has exactly one zero. -/
lemma one_zero {h : ℝ → ℝ} {c : ℝ} (c0 : 0 < c) (ch : Continuous h) (hr : ∀ x y, x ≤ y → c * (y - x) ≤ h y - h x) : ∃! x, h x = 0 := by
  have e : c * (|h 0| / c) = |h 0| := by field_simp
  have k0 : 0 ≤ |h 0| / c := by positivity
  have h1 := hr 0 (|h 0| / c) k0
  have h2 := hr (-(|h 0| / c)) 0 (by linarith)
  have a1 := neg_abs_le (h 0)
  have a2 := le_abs_self (h 0)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(|h 0| / c) ≤ |h 0| / c by linarith) ch.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨by nlinarith, by nlinarith⟩)
  refine ⟨x, hx, fun y hy => ?_⟩
  simp only at hy
  rcases le_total x y with l | l
  · have := hr x y l; nlinarith
  · have := hr y x l; nlinarith

/-- **The moving square.** `A = (α, f₁ α)` and `D = (α + p, f₁ α + q)` lie on the graph of `f₁`, `B = (α + q, f₁ α - p)` is the point of the graph of `f₂` over `x`. The fourth, free corner is `C = (x + p, f₂ x + q)`. -/
structure Mov (f₁ f₂ : ℝ → ℝ) (x α p q : ℝ) : Prop where
  hx : x = α + q
  hB : f₁ α = f₂ x + p
  hD : f₁ (α + p) = f₁ α + q

variable {f₁ f₂ f₃ : ℝ → ℝ} {x x' α α' p p' q q' : ℝ}

lemma Mov.q_le (h₁ : Lp f₁) (m : Mov f₁ f₂ x α p q) : |q| ≤ |p| / 8 := by
  have := h₁ (α + p) α
  rwa [m.hD, show f₁ α + q - f₁ α = q by ring, show α + p - α = p by ring] at this

/-- The side of the moving square is not degenerate, and `A` is to the left of `D`. -/
lemma Mov.p_pos (h₁ : Lp f₁) (h₂ : Lp f₂) (h : ∀ x, f₂ x < f₁ x) (m : Mov f₁ f₂ x α p q) : 0 < p := by
  by_contra! hp
  have a := m.q_le h₁
  have b := h₂ x α
  rw [show x - α = q by linarith [m.hx]] at b
  rw [abs_of_nonpos hp] at a
  linarith [abs_le.1 b, m.hB, h α]

/-- **Two positions of the moving square:** all corners move at a bounded rate, and `|Δp| ≤ 0.3|Δx|`. -/
lemma Mov.diff (h₁ : Lp f₁) (h₂ : Lp f₂) (m : Mov f₁ f₂ x α p q) (m' : Mov f₁ f₂ x' α' p' q') :
    |p' - p| ≤ 3 / 10 * |x' - x| ∧ |q' - q| ≤ 4 / 10 * |x' - x| ∧ |α' - α| ≤ 14 / 10 * |x' - x| ∧ |(α' + p') - (α + p)| ≤ 17 / 10 * |x' - x| := by
  have a := h₁ α' α
  have b := h₂ x' x
  have c := h₁ (α' + p') (α + p)
  have e1 : |p' - p| ≤ |f₁ α' - f₁ α| + |f₂ x' - f₂ x| := by
    rw [show p' - p = (f₁ α' - f₁ α) - (f₂ x' - f₂ x) by linarith [m.hB, m'.hB]]; exact abs_sub _ _
  have e2 : |q' - q| ≤ |f₁ (α' + p') - f₁ (α + p)| + |f₁ α' - f₁ α| := by
    rw [show q' - q = (f₁ (α' + p') - f₁ (α + p)) - (f₁ α' - f₁ α) by linarith [m.hD, m'.hD]]; exact abs_sub _ _
  have e3 : |α' - α| ≤ |x' - x| + |q' - q| := by
    rw [show α' - α = (x' - x) - (q' - q) by linarith [m.hx, m'.hx]]; exact abs_sub _ _
  have e4 : |(α' + p') - (α + p)| ≤ |α' - α| + |p' - p| := by
    rw [show (α' + p') - (α + p) = (α' - α) + (p' - p) by ring]; exact abs_add_le _ _
  have e5 := abs_nonneg (x' - x)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Existence and uniqueness** of the square with `A, D ∈ U`, `B = m`, for slopes `≤ 1/8`. -/
theorem mov_exists_unique (h₁ : Lp f₁) (h₂ : Lp f₂) (x : ℝ) : ∃! z : ℝ × ℝ × ℝ, Mov f₁ f₂ x z.1 z.2.1 z.2.2 := by
  have c₁ := h₁.continuous
  obtain ⟨X, hX, -⟩ := one_zero (h := fun X => (X - x + f₁ X + f₂ x) / 2 - f₁ ((X + x - f₁ X + f₂ x) / 2)) (c := 47 / 128) (by norm_num) (by fun_prop) (fun X Y hXY => by
    have a := abs_le.1 (h₁ Y X)
    have b := abs_le.1 (h₁ ((Y + x - f₁ Y + f₂ x) / 2) ((X + x - f₁ X + f₂ x) / 2))
    rw [abs_of_nonneg (by linarith : 0 ≤ Y - X)] at a
    rw [abs_of_nonneg (by linarith : 0 ≤ (Y + x - f₁ Y + f₂ x) / 2 - (X + x - f₁ X + f₂ x) / 2)] at b
    linarith)

  refine ⟨((X + x - f₁ X + f₂ x) / 2, (X - x + f₁ X - f₂ x) / 2, (f₁ X - f₂ x - X + x) / 2), ⟨by ring, by linarith, ?_⟩, ?_⟩
  · rw [show (X + x - f₁ X + f₂ x) / 2 + (X - x + f₁ X - f₂ x) / 2 = X by ring]; linarith
  · intro z hz
    have m : Mov f₁ f₂ x ((X + x - f₁ X + f₂ x) / 2) ((X - x + f₁ X - f₂ x) / 2) ((f₁ X - f₂ x - X + x) / 2) :=
      ⟨by ring, by linarith, by rw [show (X + x - f₁ X + f₂ x) / 2 + (X - x + f₁ X - f₂ x) / 2 = X by ring]; linarith⟩
    obtain ⟨a, b, c, -⟩ := m.diff h₁ h₂ hz
    simp only [sub_self, abs_zero, mul_zero, abs_nonpos_iff] at a b c
    exact Prod.ext (by linarith) (Prod.ext (by simp only; linarith) (by simp only; linarith))

/-- **Continuity** (even Lipschitz) of the moving square; and its free corner `C` moves to the right at least at the rate `0.7`. -/
theorem mov_moves (h₁ : Lp f₁) (h₂ : Lp f₂) (hxx : x ≤ x') (m : Mov f₁ f₂ x α p q) (m' : Mov f₁ f₂ x' α' p' q') :
    7 / 10 * (x' - x) ≤ (x' + p') - (x + p) ∧ (x' + p') - (x + p) ≤ 13 / 10 * (x' - x) := by
  have := abs_le.1 (m.diff h₁ h₂ m').1
  rw [abs_of_nonneg (by linarith : 0 ≤ x' - x)] at this
  constructor <;> linarith

/-- `Q` = area between the graphs over the square, with sign, minus half its size: `∫_{x_A}^{x_D} f₁ - ∫_{x_B}^{x_C} f₂ - ½(p² - q²)`. (`2 d_x d_y = -½(p² - q²)`.) -/
noncomputable def QQ (f₁ f₂ : ℝ → ℝ) (x α p q : ℝ) : ℝ := (∫ t in α..(α + p), f₁ t) - (∫ t in x..(x + p), f₂ t) - (p ^ 2 - q ^ 2) / 2

/-- The integral of a graph over a short piece. -/
lemma int_near {f : ℝ → ℝ} (h : Lp f) (u v : ℝ) : |(∫ t in u..v, f t) - f u * (v - u)| ≤ (v - u) ^ 2 / 8 := by
  have c := h.continuous
  have e : (∫ t in u..v, f t) - f u * (v - u) = ∫ t in u..v, (f t - f u) := by
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (by simp)]; simp; ring
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := fun t => f t - f u) (C := |v - u| / 8) (fun t ht => by
    rw [Real.norm_eq_abs]
    refine (h t u).trans ?_
    have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
    linarith)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [← sq_abs]; ring

lemma int_split {f : ℝ → ℝ} (h : Lp f) (u v u' v' : ℝ) : (∫ t in u'..v', f t) - (∫ t in u..v, f t) = (∫ t in v..v', f t) - ∫ t in u..u', f t := by
  have c := h.continuous
  have i : ∀ a b, IntervalIntegrable f volume a b := fun a b => c.intervalIntegrable a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (i u u') (i u' v')
  have e2 := intervalIntegral.integral_add_adjacent_intervals (i u v) (i v v')
  linarith

/-- **The identity `dQ = -ζ dx_C`, without derivatives:** the error is of second order. Here `ζ = f₂(x_C) - y_C` is the height of `M` above the free corner `C`. -/
theorem dQ (h₁ : Lp f₁) (h₂ : Lp f₂) (m : Mov f₁ f₂ x α p q) (m' : Mov f₁ f₂ x' α' p' q') :
    |QQ f₁ f₂ x' α' p' q' - QQ f₁ f₂ x α p q + (f₂ (x + p) - (f₂ x + q)) * ((x' + p') - (x + p))| ≤ 10 * (x' - x) ^ 2 := by
  obtain ⟨d1, d2, d3, d4⟩ := m.diff h₁ h₂ m'
  have d5 : |(x' + p') - (x + p)| ≤ 13 / 10 * |x' - x| := by
    rw [show (x' + p') - (x + p) = (x' - x) + (p' - p) by ring]
    linarith [abs_add_le (x' - x) (p' - p)]
  have sq : ∀ {u k : ℝ}, 0 ≤ k → |u| ≤ k * |x' - x| → u ^ 2 ≤ k ^ 2 * (x' - x) ^ 2 := fun {u k} hk hu => by
    rw [← sq_abs u, ← sq_abs (x' - x), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have s1 := sq (by norm_num) d1
  have s2 := sq (by norm_num) d2
  have s3 := sq (by norm_num) d3
  have s4 := sq (by norm_num) d4
  have s5 := sq (by norm_num) d5
  have i1 := abs_le.1 (int_near h₁ (α + p) (α' + p'))
  have i2 := abs_le.1 (int_near h₁ α α')
  have i3 := abs_le.1 (int_near h₂ (x + p) (x' + p'))
  have i4 := abs_le.1 (int_near h₂ x x')
  have j1 := int_split h₁ α (α + p) α' (α' + p')
  have j2 := int_split h₂ x (x + p) x' (x' + p')
  rw [m.hD] at i1
  rw [m.hB] at i1 i2
  have e : QQ f₁ f₂ x' α' p' q' - QQ f₁ f₂ x α p q + (f₂ (x + p) - (f₂ x + q)) * ((x' + p') - (x + p))
      = ((∫ t in (α + p)..(α' + p'), f₁ t) - (f₂ x + p + q) * ((α' + p') - (α + p))) - ((∫ t in α..α', f₁ t) - (f₂ x + p) * (α' - α))
        - ((∫ t in (x + p)..(x' + p'), f₂ t) - f₂ (x + p) * ((x' + p') - (x + p))) + ((∫ t in x..x', f₂ t) - f₂ x * (x' - x)) - (p' - p) ^ 2 / 2 + (q' - q) ^ 2 / 2 := by
    have k : α = x - q := by linarith [m.hx]
    have k' : α' = x' - q' := by linarith [m'.hx]
    have : QQ f₁ f₂ x' α' p' q' - QQ f₁ f₂ x α p q = ((∫ t in (α + p)..(α' + p'), f₁ t) - ∫ t in α..α', f₁ t) - ((∫ t in (x + p)..(x' + p'), f₂ t) - ∫ t in x..x', f₂ t) - (p' ^ 2 - q' ^ 2) / 2 + (p ^ 2 - q ^ 2) / 2 := by
      unfold QQ; linarith
    rw [this]
    generalize (∫ t in (α + p)..(α' + p'), f₁ t) = J1
    generalize (∫ t in α..α', f₁ t) = J2
    subst k k'
    ring
  rw [e, abs_le]
  constructor <;> nlinarith [sq_nonneg (x' - x), sq_nonneg (p' - p), sq_nonneg (q' - q)]

/-- **The size of `Q`:** `⅜p² ≤ Q ≤ (81/128)p²`, `p` the horizontal width of `AD`. In particular `0 < Q < 0.7ρ²`. -/
theorem QQ_bounds (h₁ : Lp f₁) (h₂ : Lp f₂) (h : ∀ x, f₂ x < f₁ x) (m : Mov f₁ f₂ x α p q) : 3 / 8 * p ^ 2 ≤ QQ f₁ f₂ x α p q ∧ QQ f₁ f₂ x α p q ≤ 81 / 128 * p ^ 2 := by
  have p0 := m.p_pos h₁ h₂ h
  have a := m.q_le h₁
  rw [abs_of_pos p0] at a
  have qq : q ^ 2 ≤ (p / 8) ^ 2 := by rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
  have key : ∀ {f : ℝ → ℝ}, Lp f → ∀ u, f u * p - p ^ 2 / 16 ≤ (∫ t in u..(u + p), f t) ∧ (∫ t in u..(u + p), f t) ≤ f u * p + p ^ 2 / 16 := fun {f} hf u => by
    have c := hf.continuous
    have I1 : ∀ s : ℝ, (∫ t in u..(u + p), (f u + s * (t - u))) = f u * p + s * p ^ 2 / 2 := fun s => by
      rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp), integral_id]
      simp; ring
    have g : ∀ t ∈ Icc u (u + p), f u + (-(1 / 8)) * (t - u) ≤ f t ∧ f t ≤ f u + (1 / 8) * (t - u) := fun t ht => by
      have := abs_le.1 (hf t u)
      rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - u)] at this
      constructor <;> linarith
    have l1 := intervalIntegral.integral_mono_on (by linarith : u ≤ u + p) (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) (c.intervalIntegrable _ _) fun t ht => (g t ht).1
    have l2 := intervalIntegral.integral_mono_on (by linarith : u ≤ u + p) (c.intervalIntegrable _ _) (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) fun t ht => (g t ht).2
    rw [I1] at l1 l2
    constructor <;> linarith
  have k1 := key h₁ α
  have k2 := key h₂ x
  rw [m.hB] at k1
  unfold QQ
  constructor <;> nlinarith

/-- A function whose increase over a step is at most of second order does not increase. -/
lemma anti_of_quad {F : ℝ → ℝ} {K a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F y - F x ≤ K * (y - x) ^ 2) : F b ≤ F a := by
  have key : ∀ n : ℕ, F b - F a ≤ (K * (b - a) ^ 2) * (1 / ((n : ℝ) + 1)) := fun n => by
    have n0 : (0 : ℝ) < n + 1 := by positivity
    set d := (b - a) / ((n : ℝ) + 1) with hd
    have d0 : 0 ≤ d := by rw [hd]; exact div_nonneg (by linarith) n0.le
    have dn : ((n : ℝ) + 1) * d = b - a := by rw [hd]; field_simp
    have step : ∀ k : ℕ, k ≤ n + 1 → F (a + k * d) - F a ≤ k * (K * d ^ 2) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hk
        have m1 : (k : ℝ) * d ≤ (n + 1) * d := by gcongr; linarith
        have m2 : ((k : ℝ) + 1) * d ≤ (n + 1) * d := by gcongr
        have m3 : 0 ≤ (k : ℝ) * d := by positivity
        have := h (a + k * d) ⟨by linarith, by linarith⟩ (a + (k + 1) * d) ⟨by linarith, by linarith⟩ (by linarith)
        rw [show a + (k + 1) * d - (a + k * d) = d by ring] at this
        have i := ih (by omega)
        push_cast
        linarith
    have := step (n + 1) le_rfl
    push_cast at this
    rw [dn, show a + (b - a) = b by ring] at this
    refine this.trans (le_of_eq ?_)
    rw [hd]; field_simp
  have := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K * (b - a) ^ 2)) key
  linarith

/-- **The area estimate.** While `m` runs through `M` over `[x₁, x₂]`, let the free corner `C` of the square with `A, D ∈ U`, `B = m` stay on or below `V`. Then the area between `M` and `V` over the whole path of `C` is at most `Q(x₁) - Q(x₂)`, hence less than `(81/128)p²`, `p ≤` the height of the strip. -/
theorem area_light (h₁ : Lp f₁) (h₂ : Lp f₂) (h₃ : Lp f₃) (h : ∀ x, f₂ x < f₁ x) {α p q : ℝ → ℝ} {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (m : ∀ x ∈ Icc x₁ x₂, Mov f₁ f₂ x (α x) (p x) (q x)) (hC : ∀ x ∈ Icc x₁ x₂, f₂ x + q x ≤ f₃ (x + p x)) :
    (∫ t in (x₁ + p x₁)..(x₂ + p x₂), (f₂ t - f₃ t)) ≤ QQ f₁ f₂ x₁ (α x₁) (p x₁) (q x₁) - QQ f₁ f₂ x₂ (α x₂) (p x₂) (q x₂)
      ∧ (∫ t in (x₁ + p x₁)..(x₂ + p x₂), (f₂ t - f₃ t)) < 81 / 128 * p x₁ ^ 2 := by
  have c₂ := h₂.continuous
  have c₃ := h₃.continuous
  have key := anti_of_quad (F := fun x => QQ f₁ f₂ x (α x) (p x) (q x) + ∫ t in (x₁ + p x₁)..(x + p x), (f₂ t - f₃ t)) (K := 11) hx (fun x mx y my hxy => by
    have mm := mov_moves h₁ h₂ hxy (m x mx) (m y my)
    have d := abs_le.1 (dQ h₁ h₂ (m x mx) (m y my))
    have ad := intervalIntegral.integral_add_adjacent_intervals (f := fun t => f₂ t - f₃ t) (μ := volume) ((c₂.sub c₃).intervalIntegrable (x₁ + p x₁) (x + p x)) ((c₂.sub c₃).intervalIntegrable (x + p x) (y + p y))
    have sp : (∫ t in (x + p x)..(y + p y), (f₂ t - f₃ t)) = (∫ t in (x + p x)..(y + p y), f₂ t) - ∫ t in (x + p x)..(y + p y), f₃ t :=
      intervalIntegral.integral_sub (c₂.intervalIntegrable _ _) (c₃.intervalIntegrable _ _)
    have n2 := abs_le.1 (int_near h₂ (x + p x) (y + p y))
    have n3 := abs_le.1 (int_near h₃ (x + p x) (y + p y))
    have c0 := hC x mx
    have s : ((y + p y) - (x + p x)) ^ 2 ≤ (13 / 10 * (y - x)) ^ 2 := pow_le_pow_left₀ (by linarith) mm.2 2
    have z : (f₂ x + q x) * ((y + p y) - (x + p x)) ≤ f₃ (x + p x) * ((y + p y) - (x + p x)) := mul_le_mul_of_nonneg_right c0 (by linarith)
    nlinarith [sq_nonneg (y - x)])
  simp only [intervalIntegral.integral_same, add_zero] at key
  have b1 := (QQ_bounds h₁ h₂ h (m x₁ ⟨le_rfl, hx⟩)).2
  have b2 := (QQ_bounds h₁ h₂ h (m x₂ ⟨hx, le_rfl⟩)).1
  have p2 := (m x₂ ⟨hx, le_rfl⟩).p_pos h₁ h₂ h
  have : 0 < p x₂ ^ 2 := by positivity
  constructor <;> linarith

/-! ## The four words -/

/-- The corner `A = D + (B - D)(1 - i)/2` of the square with opposite corners `D`, `B`. -/
noncomputable def cA (D B : ℂ) : ℂ := D + (B - D) * (1 - I) / 2
/-- The corner `C = D + (B - D)(1 + i)/2`. -/
noncomputable def cC (D B : ℂ) : ℂ := D + (B - D) * (1 + I) / 2

/-- The point of the graph of `f` over `x`. -/
def pt (f : ℝ → ℝ) (x : ℝ) : ℂ := ⟨x, f x⟩

@[simp] lemma pt_re (f : ℝ → ℝ) (x : ℝ) : (pt f x).re = x := rfl
@[simp] lemma pt_im (f : ℝ → ℝ) (x : ℝ) : (pt f x).im = f x := rfl

lemma cA_eq (D B : ℂ) : cA D B = ⟨(D.re + B.re - D.im + B.im) / 2, (D.im + B.im + D.re - B.re) / 2⟩ := by
  apply Complex.ext <;> simp [cA] <;> ring
lemma cC_eq (D B : ℂ) : cC D B = ⟨(D.re + B.re + D.im - B.im) / 2, (D.im + B.im - D.re + B.re) / 2⟩ := by
  apply Complex.ext <;> simp [cC] <;> ring

/-- `A, D, C, B` in this cyclic order: `cA`, `cC` are the other two corners of the square on the diagonal `D`, `B`. -/
lemma cA_cC_square {D B : ℂ} (h : D ≠ B) : Basic.IsSquare (cA D B) B (cC D B) D := by
  refine ⟨fun e => h ?_, ?_, ?_⟩
  · have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    rw [cA_eq] at e1 e2
    simp only at e1 e2
    apply Complex.ext <;> linarith
  · rw [cA_eq]; apply Complex.ext <;> simp <;> ring
  · rw [cA_eq, cC_eq]; apply Complex.ext <;> simp <;> ring

lemma cA_swap (D B : ℂ) : cA B D = cC D B := by rw [cA_eq, cC_eq]; congr 1 <;> ring
lemma cC_swap (D B : ℂ) : cC B D = cA D B := by rw [cA_eq, cC_eq]; congr 1 <;> ring
lemma cA_neg (D B : ℂ) : cA (-D) (-B) = -cA D B := by unfold cA; ring
lemma cC_neg (D B : ℂ) : cC (-D) (-B) = -cC D B := by unfold cC; ring

/-- Height of `A` over the graph of `f`. -/
noncomputable def hA (f : ℝ → ℝ) (D B : ℂ) : ℝ := (cA D B).im - f (cA D B).re
/-- Height of `C` over the graph of `f`. -/
noncomputable def hC (f : ℝ → ℝ) (D B : ℂ) : ℝ := (cC D B).im - f (cC D B).re

variable {f g : ℝ → ℝ} {D B : ℂ} {X Y : ℝ}

/-- `D` moves to the right along a graph, `B` stays: `A` rises through every graph. -/
lemma rate_AD (hf : Lp f) (hg : Lp g) (B : ℂ) (h : X ≤ Y) : 47 / 128 * (Y - X) ≤ hA f (pt g Y) B - hA f (pt g X) B := by
  simp only [hA, cA_eq, pt_re, pt_im]
  have a := abs_le.1 (hg Y X)
  have b := abs_le.1 (hf ((Y + B.re - g Y + B.im) / 2) ((X + B.re - g X + B.im) / 2))
  rw [abs_of_nonneg (by linarith : 0 ≤ Y - X)] at a
  rw [abs_of_nonneg (by linarith : 0 ≤ (Y + B.re - g Y + B.im) / 2 - (X + B.re - g X + B.im) / 2)] at b
  linarith
/-- `D` moves to the right along a graph, `B` stays: `C` falls through every graph. -/
lemma rate_CD (hf : Lp f) (hg : Lp g) (B : ℂ) (h : X ≤ Y) : 47 / 128 * (Y - X) ≤ hC f (pt g X) B - hC f (pt g Y) B := by
  simp only [hC, cC_eq, pt_re, pt_im]
  have a := abs_le.1 (hg Y X)
  have b := abs_le.1 (hf ((Y + B.re + g Y - B.im) / 2) ((X + B.re + g X - B.im) / 2))
  rw [abs_of_nonneg (by linarith : 0 ≤ Y - X)] at a
  rw [abs_of_nonneg (by linarith : 0 ≤ (Y + B.re + g Y - B.im) / 2 - (X + B.re + g X - B.im) / 2)] at b
  linarith

lemma hA_cont (hf : Lp f) (hg : Lp g) (B : ℂ) : Continuous fun X => hA f (pt g X) B := by
  have := hf.continuous; have := hg.continuous; simp only [hA, cA_eq, pt_re, pt_im]; fun_prop
lemma hC_cont (hf : Lp f) (hg : Lp g) (B : ℂ) : Continuous fun X => hC f (pt g X) B := by
  have := hf.continuous; have := hg.continuous; simp only [hC, cC_eq, pt_re, pt_im]; fun_prop

/-- `h` changes its sign once, at `c`, from `-` to `+`. -/
def Up (h : ℝ → ℝ) (c : ℝ) : Prop := h c = 0 ∧ (∀ X < c, h X < 0) ∧ ∀ X, c < X → 0 < h X
/-- `h` changes its sign once, at `c`, from `+` to `-`. -/
def Down (h : ℝ → ℝ) (c : ℝ) : Prop := h c = 0 ∧ (∀ X < c, 0 < h X) ∧ ∀ X, c < X → h X < 0

lemma Up.of_neg {h : ℝ → ℝ} {c : ℝ} (u : Up h c) (hX : h X < 0) : X < c := by
  by_contra! k; rcases k.eq_or_lt with rfl | k
  · linarith [u.1]
  · linarith [u.2.2 _ k]
lemma Up.of_pos {h : ℝ → ℝ} {c : ℝ} (u : Up h c) (hX : 0 < h X) : c < X := by
  by_contra! k; rcases k.eq_or_lt with rfl | k
  · linarith [u.1]
  · linarith [u.2.1 _ k]
lemma Down.of_pos {h : ℝ → ℝ} {c : ℝ} (u : Down h c) (hX : 0 < h X) : X < c := by
  by_contra! k; rcases k.eq_or_lt with rfl | k
  · linarith [u.1]
  · linarith [u.2.2 _ k]

lemma up_exists {h : ℝ → ℝ} (ch : Continuous h) (hr : ∀ x y, x ≤ y → 47 / 128 * (y - x) ≤ h y - h x) : ∃ c, Up h c := by
  obtain ⟨c, hc, -⟩ := one_zero (by norm_num) ch hr
  exact ⟨c, hc, fun X hX => by nlinarith [hr X c hX.le], fun X hX => by nlinarith [hr c X hX.le]⟩
lemma down_exists {h : ℝ → ℝ} (ch : Continuous h) (hr : ∀ x y, x ≤ y → 47 / 128 * (y - x) ≤ h x - h y) : ∃ c, Down h c := by
  obtain ⟨c, hc, h1, h2⟩ := up_exists (h := fun x => -h x) ch.neg fun x y hxy => by linarith [hr x y hxy]
  exact ⟨c, by linarith, fun X hX => by linarith [h1 X hX], fun X hX => by linarith [h2 X hX]⟩

/-- `D` is above the cone of slope `1/8` below `B` (true if `D` is on a graph above a graph through `B`). If `C` is not to the right of `B`, then `C` is above every graph through or below `B`. -/
lemma C_left_high (hf : Lp f) (hB : f B.re ≤ B.im) (h : B.im - |D.re - B.re| / 8 < D.im) (hC' : (cC D B).re ≤ B.re) : 0 < hC f D B := by
  rw [cC_eq] at hC'
  simp only [hC, cC_eq] at hC' ⊢
  have a := abs_le.1 (hf ((D.re + B.re + D.im - B.im) / 2) B.re)
  rw [abs_of_nonpos (by linarith : (D.re + B.re + D.im - B.im) / 2 - B.re ≤ 0)] at a
  rcases abs_cases (D.re - B.re) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;> linarith
/-- If `A` is not to the left of `D`, then `A` is below every graph through or above `D`. -/
lemma A_right_low (hf : Lp f) (hD : D.im ≤ f D.re) (h : B.im - |D.re - B.re| / 8 < D.im) (hA' : D.re ≤ (cA D B).re) : hA f D B < 0 := by
  rw [cA_eq] at hA'
  simp only [hA, cA_eq] at hA' ⊢
  have a := abs_le.1 (hf ((D.re + B.re - D.im + B.im) / 2) D.re)
  rw [abs_of_nonneg (by linarith : 0 ≤ (D.re + B.re - D.im + B.im) / 2 - D.re)] at a
  rcases abs_cases (D.re - B.re) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;> linarith

/-- **Word (iii), `υ(m)`:** `B = m`, `D ∈ U` runs to the right. `A` crosses `U` exactly once, upwards, and there `A` is to the left of `D`; `C` crosses `V` exactly once, downwards, and there `C` is to the right of `m`; as long as `C` is not to the right of `m` it is above `M`. -/
theorem word_U (h₁ : Lp f₁) (h₂ : Lp f₂) (h₃ : Lp f₃) (h12 : ∀ x, f₂ x < f₁ x) (h23 : ∀ x, f₃ x < f₂ x) (x : ℝ) :
    ∃ a c, Up (fun X => hA f₁ (pt f₁ X) (pt f₂ x)) a ∧ Down (fun X => hC f₃ (pt f₁ X) (pt f₂ x)) c
      ∧ (∀ X, a ≤ X → (cA (pt f₁ X) (pt f₂ x)).re < X) ∧ (∀ X, c ≤ X → x < (cC (pt f₁ X) (pt f₂ x)).re)
      ∧ ∀ X, (cC (pt f₁ X) (pt f₂ x)).re ≤ x → 0 < hC f₂ (pt f₁ X) (pt f₂ x) := by
  have hs : ∀ X, f₂ x - |X - x| / 8 < f₁ X := fun X => by have := abs_le.1 (h₂ X x); linarith [h12 X]
  obtain ⟨a, ha⟩ := up_exists (hA_cont h₁ h₁ (pt f₂ x)) fun X Y h => rate_AD h₁ h₁ _ h
  obtain ⟨c, hc⟩ := down_exists (hC_cont h₃ h₁ (pt f₂ x)) fun X Y h => rate_CD h₃ h₁ _ h
  refine ⟨a, c, ha, hc, fun X hX => ?_, fun X hX => ?_, fun X hX => C_left_high h₂ le_rfl (hs X) hX⟩
  · by_contra! k
    have := ha.of_neg (A_right_low h₁ (D := pt f₁ X) (B := pt f₂ x) le_rfl (hs X) k)
    linarith
  · by_contra! k
    have := hc.of_pos (C_left_high h₃ (D := pt f₁ X) (B := pt f₂ x) (h23 x).le (hs X) k)
    linarith

/-- The half turn of a graph. -/
def turn (f : ℝ → ℝ) (x : ℝ) : ℝ := -f (-x)
lemma turn_Lp (h : Lp f) : Lp (turn f) := fun x y => by
  have := h (-x) (-y)
  rw [show -x - -y = -(x - y) by ring, abs_neg] at this
  rwa [turn, turn, show -f (-x) - -f (-y) = -(f (-x) - f (-y)) by ring, abs_neg]
lemma turn_pt (f : ℝ → ℝ) (x : ℝ) : pt (turn f) (-x) = -pt f x := by apply Complex.ext <;> simp [turn]
/-- The half turn, with the order on the curve reversed, interchanges the roles of `A` and `C`. -/
lemma turn_hA (f : ℝ → ℝ) (D B : ℂ) : hA (turn f) (-B) (-D) = -hC f D B := by
  rw [hA, hC, cA_neg, cA_swap]; simp only [turn, Complex.neg_im, Complex.neg_re, neg_neg]; ring
lemma turn_hC (f : ℝ → ℝ) (D B : ℂ) : hC (turn f) (-B) (-D) = -hA f D B := by
  rw [hA, hC, cC_neg, cC_swap]; simp only [turn, Complex.neg_im, Complex.neg_re, neg_neg]; ring

/-- The moving square of Part 1 is the square with `A, D ∈ U`, `B = m`; its free corner is `C`. -/
lemma Mov.corners {x α p q : ℝ} (m : Mov f₁ f₂ x α p q) : cA (pt f₁ (α + p)) (pt f₂ x) = pt f₁ α ∧ cC (pt f₁ (α + p)) (pt f₂ x) = ⟨x + p, f₂ x + q⟩ := by
  have h1 := m.hx; have h2 := m.hB; have h3 := m.hD
  rw [cA_eq, cC_eq]
  constructor <;> apply Complex.ext <;> simp only [pt_re, pt_im, h3] <;> linarith

lemma Mov.hC_eq {x α p q : ℝ} (m : Mov f₁ f₂ x α p q) : hC f₃ (pt f₁ (α + p)) (pt f₂ x) = f₂ x + q - f₃ (x + p) := by
  rw [hC, m.corners.2]
lemma Mov.hA_eq {x α p q : ℝ} (m : Mov f₁ f₂ x α p q) : hA f₁ (pt f₁ (α + p)) (pt f₂ x) = 0 := by
  rw [hA, m.corners.1]; simp

/-! ## Routes: when does a corner lie on the arc -/

section Routes

/-- `γ(r) - A` for the pair `z = (s, t)`, `r = p₀ + l(s - p₀)` on the arc before `D = γ(s)`, `B = δ(t)`. -/
noncomputable def nA (γ δ : ℝ → ℂ) (p₀ l : ℝ) (z : ℝ × ℝ) : ℂ := γ (p₀ + l * (z.1 - p₀)) - cA (γ z.1) (δ z.2)
/-- `γ(r) - B`. -/
noncomputable def nB (γ δ : ℝ → ℂ) (p₀ l : ℝ) (z : ℝ × ℝ) : ℂ := γ (p₀ + l * (z.1 - p₀)) - δ z.2

/-- **`k_A(D, B) = k`.** `θ` is a continuous angle of `(γ(r) - A)/(γ(r) - B)`, `r` from the start of the arc to `D`. It begins in `(-π, π)` and ends at `-π/4 + 2πk`. (At `D` the quotient is always `(1 - i)/2`.) So `k` is the signed number of times that the arc before `D` crosses the side `AB`. -/
def HasK (γ δ : ℝ → ℂ) (p₀ : ℝ) (z : ℝ × ℝ) (k : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ (∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ nA γ δ p₀ l z = ρ * Complex.exp (θ l * I) * nB γ δ p₀ l z)
    ∧ |θ 0| < π ∧ θ 1 = -(π / 4) + 2 * π * k

variable {γ δ : ℝ → ℂ} {p₀ s₀ t₀ : ℝ} {z z₀ : ℝ × ℝ} {k k' : ℤ}

lemma n_end (γ δ : ℝ → ℂ) (p₀ : ℝ) (z : ℝ × ℝ) : nA γ δ p₀ 1 z = (1 - I) / 2 * nB γ δ p₀ 1 z := by
  simp only [nA, nB, cA, one_mul, add_sub_cancel]; ring

lemma corner_exp : ((1 : ℂ) - I) / 2 = ((√2 / 2 : ℝ) : ℂ) * Complex.exp ((-(π / 4) : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma ang_int {a b ρ ρ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ') (e : (ρ : ℂ) * Complex.exp (a * I) = ρ' * Complex.exp (b * I)) : ∃ n : ℤ, a = b + 2 * π * n := by
  have n1 := congrArg norm e
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos h, abs_of_pos h'] at n1
  subst n1
  have : Complex.exp (a * I) = Complex.exp (b * I) := mul_left_cancel₀ (by exact_mod_cast h.ne') e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- At the end the angle is `-π/4` up to full turns. -/
lemma end_int {a ρ : ℝ} (h : 0 < ρ) (h0 : nB γ δ p₀ 1 z ≠ 0) (e : nA γ δ p₀ 1 z = ρ * Complex.exp (a * I) * nB γ δ p₀ 1 z) : ∃ n : ℤ, a = -(π / 4) + 2 * π * n := by
  rw [n_end, corner_exp] at e
  exact ang_int h (by positivity) (mul_right_cancel₀ h0 e).symm

lemma HasK.unique (h : HasK γ δ p₀ z k) (h' : HasK γ δ p₀ z k') : k = k' := by
  obtain ⟨θ, c, e, s, f⟩ := h
  obtain ⟨θ', c', e', s', f'⟩ := h'
  have key : ∀ l ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, θ l = θ' l + 2 * π * n := fun l hl => by
    obtain ⟨h0, ρ, r0, r⟩ := e l hl
    obtain ⟨-, ρ', r0', r'⟩ := e' l hl
    exact ang_int r0 r0' (mul_right_cancel₀ h0 (r.symm.trans r'))
  have cd : ContinuousOn (fun l => (θ l - θ' l) / (2 * π)) (Icc 0 1) := (c.sub c').div_const _
  have hp := Real.pi_pos
  have ei : ∀ l ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, (θ l - θ' l) / (2 * π) = n := fun l hl => by
    obtain ⟨n, hn⟩ := key l hl; exact ⟨n, by rw [hn]; field_simp; ring⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have z0 : (θ 0 - θ' 0) / (2 * π) = 0 := by
    obtain ⟨n, hn⟩ := ei 0 m0
    have b : |(θ 0 - θ' 0) / (2 * π)| < 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π), div_lt_one (by positivity)]
      linarith [abs_sub (θ 0) (θ' 0)]
    rw [hn] at b ⊢
    have : |n| < 1 := by exact_mod_cast b
    rw [Int.abs_lt_one_iff.1 this]; simp
  have z1 : (θ 1 - θ' 1) / (2 * π) = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := ei 1 m1
    have n0 : n ≠ 0 := fun h => hne (by rw [hn, h]; simp)
    obtain ⟨y, hy, hhy⟩ : ∃ y ∈ Icc (0 : ℝ) 1, |(θ y - θ' y) / (2 * π)| = 1 / 2 := by
      have := intermediate_value_Icc (zero_le_one (α := ℝ)) cd.abs
      refine this ⟨by rw [z0]; norm_num, ?_⟩
      rw [hn, ← Int.cast_abs]
      have : (1 : ℝ) ≤ (|n| : ℤ) := by exact_mod_cast Int.one_le_abs n0
      linarith
    obtain ⟨j, hj⟩ := ei y hy
    rw [hj, ← Int.cast_abs] at hhy
    have h2 : 2 * |j| = 1 := by
      have : (2 : ℝ) * (|j| : ℤ) = 1 := by rw [hhy]; norm_num
      exact_mod_cast this
    omega
  rw [f, f'] at z1
  have : (k : ℝ) = k' := by
    field_simp at z1
    nlinarith
  exact_mod_cast this

/-- `k_A = 0` if the arc before `D` does not meet the side `AB`. -/
lemma HasK.zero (cγ : Continuous γ) (h : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 ∧ nA γ δ p₀ l z / nB γ δ p₀ l z ∈ Complex.slitPlane) : HasK γ δ p₀ z 0 := by
  have cA' : Continuous fun l => nA γ δ p₀ l z := by unfold nA; fun_prop
  have cB' : Continuous fun l => nB γ δ p₀ l z := by unfold nB; fun_prop
  have p : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ nA γ δ p₀ l z = ρ * Complex.exp (Complex.arg (nA γ δ p₀ l z / nB γ δ p₀ l z) * I) * nB γ δ p₀ l z := fun l hl => by
    obtain ⟨h0, h1⟩ := h l hl
    refine ⟨h0, ‖nA γ δ p₀ l z / nB γ δ p₀ l z‖, norm_pos_iff.2 (Complex.slitPlane_ne_zero h1), ?_⟩
    rw [Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ h0]
  refine ⟨fun l => Complex.arg (nA γ δ p₀ l z / nB γ δ p₀ l z), fun l hl => ?_, p, ?_, ?_⟩
  · exact (ContinuousAt.comp (g := Complex.arg) (f := fun l => nA γ δ p₀ l z / nB γ δ p₀ l z) (Complex.continuousAt_arg (h l hl).2) (cA'.continuousAt.div cB'.continuousAt (h l hl).1)).continuousWithinAt
  · have := (h 0 (by simp)).2
    exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi this)⟩
  · have h1 := (h 1 (by simp)).1
    simp only [n_end, mul_div_assoc, div_self h1, mul_one]
    rw [corner_exp, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    simp

/-- `k_A` exists if the arc before `D` meets neither `A` nor `B` and the start is not on the side `AB`. -/
lemma HasK.exists (cγ : Continuous γ) (h : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 ∧ nA γ δ p₀ l z ≠ 0) (h0 : nA γ δ p₀ 0 z / nB γ δ p₀ 0 z ∈ Complex.slitPlane) : ∃ k, HasK γ δ p₀ z k := by
  have m : ∀ l : ℝ, ((projIcc (0 : ℝ) 1 zero_le_one l : ℝ)) ∈ Icc (0 : ℝ) 1 := fun l => (projIcc (0 : ℝ) 1 zero_le_one l).2
  have cp : Continuous fun l : ℝ => (projIcc (0 : ℝ) 1 zero_le_one l : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have cA' : Continuous fun l => nA γ δ p₀ l z := by unfold nA; fun_prop
  have cB' : Continuous fun l => nB γ δ p₀ l z := by unfold nB; fun_prop
  obtain ⟨L, cL, hL⟩ := Basic.exists_log (f := fun l => nA γ δ p₀ (projIcc (0 : ℝ) 1 zero_le_one l) z / nB γ δ p₀ (projIcc (0 : ℝ) 1 zero_le_one l) z)
    ((cA'.comp cp).div (cB'.comp cp) fun l => (h _ (m l)).1) fun l => div_ne_zero (h _ (m l)).2 (h _ (m l)).1
  set a := Complex.arg (nA γ δ p₀ 0 z / nB γ δ p₀ 0 z)
  have e0 := hL 0
  have pr : ∀ l ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one l : ℝ) = l := fun l hl => by rw [projIcc_of_mem _ hl]
  simp only [pr 0 (by simp)] at e0
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (L 0).im = a + 2 * π * n := by
    refine ang_int (ρ := Real.exp (L 0).re) (ρ' := ‖nA γ δ p₀ 0 z / nB γ δ p₀ 0 z‖) (Real.exp_pos _) (norm_pos_iff.2 (Complex.slitPlane_ne_zero h0)) ?_
    rw [Complex.norm_mul_exp_arg_mul_I, ← e0, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have p : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ nA γ δ p₀ l z = ρ * Complex.exp (((L l).im - 2 * π * n : ℝ) * I) * nB γ δ p₀ l z := fun l hl => by
    refine ⟨(h l hl).1, Real.exp (L l).re, Real.exp_pos _, ?_⟩
    have e := hL l
    simp only [pr l hl] at e
    have e2 : Complex.exp (((L l).im - 2 * π * n : ℝ) * I) = Complex.exp ((L l).im * I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-n, by push_cast; ring⟩
    rw [e2, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, e, div_mul_cancel₀ _ (h l hl).1]
  obtain ⟨b1, ρ, r0, r⟩ := p 1 (by simp)
  obtain ⟨j, hj⟩ := end_int r0 b1 r
  refine ⟨j, fun l => (L l).im - 2 * π * n, ((Complex.continuous_im.comp cL).sub continuous_const).continuousOn, p, ?_, hj⟩
  simp only [hn, add_sub_cancel_right]
  exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi h0)⟩

/-- **`k_A` is locally constant.** -/
lemma HasK.nhds (cγ : Continuous γ) (cδ : Continuous δ) (h : HasK γ δ p₀ z₀ k) : ∀ᶠ z in 𝓝 z₀, HasK γ δ p₀ z k := by
  obtain ⟨θ, cθ, e, s, f⟩ := h
  have cA' : Continuous fun q : (ℝ × ℝ) × ℝ => nA γ δ p₀ q.2 q.1 := by unfold nA cA; fun_prop
  have cB' : Continuous fun q : (ℝ × ℝ) × ℝ => nB γ δ p₀ q.2 q.1 := by unfold nB; fun_prop
  have cA0 : Continuous fun q : (ℝ × ℝ) × ℝ => nA γ δ p₀ q.2 z₀ := by unfold nA cA; fun_prop
  have cB0 : Continuous fun q : (ℝ × ℝ) × ℝ => nB γ δ p₀ q.2 z₀ := by unfold nB; fun_prop
  have b0 : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z₀ ≠ 0 := fun l hl => (e l hl).1
  have a0 : ∀ l ∈ Icc (0 : ℝ) 1, nA γ δ p₀ l z₀ ≠ 0 := fun l hl => by
    obtain ⟨h0, ρ, r0, r⟩ := e l hl
    rw [r]; exact mul_ne_zero (mul_ne_zero (by exact_mod_cast r0.ne') (Complex.exp_ne_zero _)) h0
  have tube := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := z₀) (K := Icc (0 : ℝ) 1)
    (P := fun z l => ‖nA γ δ p₀ l z * nB γ δ p₀ l z₀ - nA γ δ p₀ l z₀ * nB γ δ p₀ l z‖ < ‖nA γ δ p₀ l z₀ * nB γ δ p₀ l z‖) (fun l hl =>
      (isOpen_lt ((cA'.mul cB0).sub (cA0.mul cB')).norm (cA0.mul cB').norm).mem_nhds (by
        show ‖nA γ δ p₀ l z₀ * nB γ δ p₀ l z₀ - nA γ δ p₀ l z₀ * nB γ δ p₀ l z₀‖ < ‖nA γ δ p₀ l z₀ * nB γ δ p₀ l z₀‖
        rw [sub_self, norm_zero]; exact norm_pos_iff.2 (mul_ne_zero (a0 l hl) (b0 l hl))))
  let w : (ℝ × ℝ) → ℝ → ℂ := fun z l => (nA γ δ p₀ l z * nB γ δ p₀ l z₀) / (nA γ δ p₀ l z₀ * nB γ δ p₀ l z)
  have w00 : w z₀ 0 = 1 := div_self (mul_ne_zero (a0 0 (by simp)) (b0 0 (by simp)))
  have cw0 : ContinuousAt (fun z => Complex.arg (w z 0)) z₀ := by
    have c1 : Continuous fun z : ℝ × ℝ => nA γ δ p₀ 0 z := cA'.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z, (0 : ℝ)))
    have c2 : Continuous fun z : ℝ × ℝ => nB γ δ p₀ 0 z := cB'.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z, (0 : ℝ)))
    refine ContinuousAt.comp (g := Complex.arg) (f := fun z => w z 0) (Complex.continuousAt_arg (by rw [w00]; exact Complex.one_mem_slitPlane)) ?_
    exact (c1.mul continuous_const).continuousAt.div (continuous_const.mul c2).continuousAt (mul_ne_zero (a0 0 (by simp)) (b0 0 (by simp)))
  have st : ∀ᶠ z in 𝓝 z₀, |θ 0 + Complex.arg (w z 0)| < π := by
    have : ContinuousAt (fun z => |θ 0 + Complex.arg (w z 0)|) z₀ := (continuousAt_const.add cw0).abs
    refine this.eventually_lt continuousAt_const ?_
    rw [w00, Complex.arg_one, add_zero]; exact s
  filter_upwards [tube, st] with z hz hst
  have g0 : ∀ l ∈ Icc (0 : ℝ) 1, nA γ δ p₀ l z₀ * nB γ δ p₀ l z ≠ 0 := fun l hl => norm_pos_iff.1 ((norm_nonneg _).trans_lt (hz l hl))
  have b1 : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 := fun l hl => right_ne_zero_of_mul (g0 l hl)
  have sl : ∀ l ∈ Icc (0 : ℝ) 1, w z l ∈ Complex.slitPlane := fun l hl => by
    have : ‖w z l - 1‖ < 1 := by
      have : w z l - 1 = (nA γ δ p₀ l z * nB γ δ p₀ l z₀ - nA γ δ p₀ l z₀ * nB γ δ p₀ l z) / (nA γ δ p₀ l z₀ * nB γ δ p₀ l z) := by
        simp only [w]; rw [sub_div, div_self (g0 l hl)]
      rw [this, norm_div, div_lt_one (norm_pos_iff.2 (g0 l hl))]; exact hz l hl
    have k := Complex.mem_slitPlane_of_norm_lt_one this
    rwa [add_sub_cancel] at k
  have w1 : w z 1 = 1 := by
    have := g0 1 (by simp)
    simp only [w]
    rw [div_eq_one_iff_eq this, n_end, n_end γ δ p₀ z₀]; ring
  refine ⟨fun l => θ l + Complex.arg (w z l), fun l hl => ?_, fun l hl => ⟨b1 l hl, ?_⟩, hst, by simp only [w1, Complex.arg_one, add_zero, f]⟩
  · have d1 : Continuous fun l => nA γ δ p₀ l z := by unfold nA; fun_prop
    have d2 : Continuous fun l => nB γ δ p₀ l z := by unfold nB; fun_prop
    have d3 : Continuous fun l => nA γ δ p₀ l z₀ := by unfold nA; fun_prop
    have d4 : Continuous fun l => nB γ δ p₀ l z₀ := by unfold nB; fun_prop
    exact (cθ l hl).add ((Complex.continuousAt_arg (sl l hl)).comp ((d1.mul d4).continuousAt.div (d3.mul d2).continuousAt (g0 l hl))).continuousWithinAt
  · obtain ⟨h0, ρ, r0, r⟩ := e l hl
    have wn : 0 < ‖w z l‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero (sl l hl))
    refine ⟨ρ * ‖w z l‖, by positivity, ?_⟩
    have we : w z l * (nA γ δ p₀ l z₀ * nB γ δ p₀ l z) = nA γ δ p₀ l z * nB γ δ p₀ l z₀ := div_mul_cancel₀ _ (g0 l hl)
    have wa := Complex.norm_mul_exp_arg_mul_I (w z l)
    rw [r] at we
    have : nA γ δ p₀ l z = w z l * (ρ * Complex.exp (θ l * I)) * nB γ δ p₀ l z := mul_right_cancel₀ h0 (by linear_combination -we)
    rw [this]
    conv_lhs => rw [← wa]
    push_cast
    rw [add_mul, Complex.exp_add]; ring

/-- **Far pairs have `k_A = 1`:** the arc before `D` stays below `A` and does not meet the vertical ray down from `B`; it starts to the left of `A` and `B`, and `D` is to the right of `B`. -/
lemma HasK.one (cγ : Continuous γ) (h1 : ∀ l ∈ Icc (0 : ℝ) 1, (nA γ δ p₀ l z).im < 0) (h2 : ∀ l ∈ Icc (0 : ℝ) 1, 0 < (nB γ δ p₀ l z).im ∨ (nB γ δ p₀ l z).re ≠ 0)
    (h3 : (nA γ δ p₀ 0 z).re < 0) (h4 : (nB γ δ p₀ 0 z).re < 0) (h5 : 0 < (nB γ δ p₀ 1 z).re) : HasK γ δ p₀ z 1 := by
  have cA' : Continuous fun l => nA γ δ p₀ l z := by unfold nA; fun_prop
  have cB' : Continuous fun l => nB γ δ p₀ l z := by unfold nB; fun_prop
  have sA : ∀ l ∈ Icc (0 : ℝ) 1, I * nA γ δ p₀ l z ∈ Complex.slitPlane := fun l hl => Or.inl (by simpa using h1 l hl)
  have sB : ∀ l ∈ Icc (0 : ℝ) 1, -I * nB γ δ p₀ l z ∈ Complex.slitPlane := fun l hl => by
    rcases h2 l hl with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have b0 : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 := fun l hl => right_ne_zero_of_mul (Complex.slitPlane_ne_zero (sB l hl))
  have hp := Real.pi_pos
  have p : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ nA γ δ p₀ l z = ρ * Complex.exp ((Complex.arg (I * nA γ δ p₀ l z) - Complex.arg (-I * nB γ δ p₀ l z) + π : ℝ) * I) * nB γ δ p₀ l z := fun l hl => by
    have na := norm_pos_iff.2 (Complex.slitPlane_ne_zero (sA l hl))
    have nb := norm_pos_iff.2 (Complex.slitPlane_ne_zero (sB l hl))
    refine ⟨b0 l hl, ‖I * nA γ δ p₀ l z‖ / ‖-I * nB γ δ p₀ l z‖, by positivity, ?_⟩
    have ea := Complex.norm_mul_exp_arg_mul_I (I * nA γ δ p₀ l z)
    have eb := Complex.norm_mul_exp_arg_mul_I (-I * nB γ δ p₀ l z)
    set x := Complex.arg (I * nA γ δ p₀ l z)
    set y := Complex.arg (-I * nB γ δ p₀ l z)
    have nb' : ((‖-I * nB γ δ p₀ l z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast nb.ne'
    have ex : Complex.exp ((x - y + π : ℝ) * I) = -(Complex.exp (x * I) / Complex.exp (y * I)) := by
      push_cast
      rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    rw [ex]
    have e1 : nA γ δ p₀ l z = -I * (‖I * nA γ δ p₀ l z‖ * Complex.exp (x * I)) := by rw [ea]; linear_combination (nA γ δ p₀ l z) * Complex.I_mul_I
    have e2 : nB γ δ p₀ l z = I * (‖-I * nB γ δ p₀ l z‖ * Complex.exp (y * I)) := by rw [eb]; linear_combination (nB γ δ p₀ l z) * Complex.I_mul_I
    push_cast
    generalize ((‖I * nA γ δ p₀ l z‖ : ℝ) : ℂ) = u at e1 ⊢
    generalize ((‖-I * nB γ δ p₀ l z‖ : ℝ) : ℂ) = v at e2 nb' ⊢
    rw [e1, e2]
    field_simp [Complex.exp_ne_zero (y * I)]
  obtain ⟨b1, ρ, r0, r⟩ := p 1 (by simp)
  obtain ⟨j, hj⟩ := end_int r0 b1 r
  have a1 : |Complex.arg (I * nA γ δ p₀ 1 z)| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using h1 1 (by simp)))
  have a2 : Complex.arg (-I * nB γ δ p₀ 1 z) < 0 := Complex.arg_neg_iff.2 (by simpa using h5)
  have a3 := Complex.neg_pi_lt_arg (-I * nB γ δ p₀ 1 z)
  have a4 : |Complex.arg (I * nA γ δ p₀ 0 z)| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using h1 0 (by simp)))
  have a5 : Complex.arg (I * nA γ δ p₀ 0 z) < 0 := Complex.arg_neg_iff.2 (by simpa using h3)
  have a6 : 0 < Complex.arg (-I * nB γ δ p₀ 0 z) := by
    have q : 0 < (-I * nB γ δ p₀ 0 z).im := by simpa using h4
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 q.le) fun e => by
      have := Complex.arg_eq_zero_iff.1 e.symm; linarith [this.2]
  have a7 := lt_of_le_of_ne (Complex.arg_le_pi (-I * nB γ δ p₀ 0 z)) (Complex.slitPlane_arg_ne_pi (sB 0 (by simp)))
  rw [abs_lt] at a1 a4
  have j1 : j = 1 := by
    have l1 : (0 : ℝ) < j := by by_contra! h; nlinarith
    have l2 : (j : ℝ) < 2 := by by_contra! h; nlinarith
    have : 0 < j := by exact_mod_cast l1
    have : j < 2 := by exact_mod_cast l2
    omega
  refine ⟨fun l => Complex.arg (I * nA γ δ p₀ l z) - Complex.arg (-I * nB γ δ p₀ l z) + π, fun l hl => ?_, p, ?_, hj.trans (by rw [j1])⟩
  · exact ((((Complex.continuousAt_arg (sA l hl)).comp (f := fun l => I * nA γ δ p₀ l z) (continuous_const.mul cA').continuousAt).sub
      ((Complex.continuousAt_arg (sB l hl)).comp (f := fun l => -I * nB γ δ p₀ l z) (continuous_const.mul cB').continuousAt)).add continuousAt_const).continuousWithinAt
  · rw [abs_lt]; constructor <;> linarith

/-- **The local condition (TAME), in place of `C¹`:** near `r₀` the direction of the arc turns from one chord to the next by less than `135°`. True for `C¹` arcs with derivative `≠ 0`, for graphs of slope `≤ 1/8`, and for polygons with right-angled caps. -/
def Tame (γ : ℝ → ℂ) (r₀ : ℝ) : Prop :=
  ∃ ε > 0, ∀ r s t : ℝ, |r - r₀| < ε → |s - r₀| < ε → |t - r₀| < ε → r < s → s < t →
    -|(γ s - γ r).im * (γ t - γ s).re - (γ s - γ r).re * (γ t - γ s).im| < (γ s - γ r).re * (γ t - γ s).re + (γ s - γ r).im * (γ t - γ s).im

/-- If `G` is on the side `AB`, the chord `GD` turns back against `DB` by at least `135°`. -/
lemma turns_back {G D B : ℂ} {c : ℝ} (c0 : 0 ≤ c) (h : G = cA D B + c * (B - cA D B)) :
    (D - G).re * (B - D).re + (D - G).im * (B - D).im ≤ -|(D - G).im * (B - D).re - (D - G).re * (B - D).im| := by
  have e1 := congrArg Complex.re h
  have e2 := congrArg Complex.im h
  rw [cA_eq] at e1 e2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at e1 e2
  simp only [Complex.sub_re, Complex.sub_im]
  rw [e1, e2]
  set u := B.re - D.re with hu
  set v := B.im - D.im with hv
  have b1 : B.re = D.re + u := by rw [hu]; ring
  have b2 : B.im = D.im + v := by rw [hv]; ring
  rw [b1, b2]
  have n : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  rw [le_neg, abs_le]
  constructor <;> nlinarith [mul_nonneg c0 n]

/-- Not on the side `AB`: the quotient is off the negative axis. -/
lemma slit_of_seg {G A B : ℂ} (h0 : G - B ≠ 0) (h : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → G ≠ A + c * (B - A)) : (G - A) / (G - B) ∈ Complex.slitPlane := by
  by_contra hs
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  obtain ⟨h1, h2⟩ := hs
  set x := ((G - A) / (G - B)).re with hx
  have e : (G - A) / (G - B) = (x : ℂ) := Complex.ext (by simp [hx]) (by simp [h2])
  have e' : G - A = x * (G - B) := by rw [← e, div_mul_cancel₀ _ h0]
  have x1 : (0 : ℝ) < 1 - x := by linarith
  have x1' : (1 : ℂ) - x ≠ 0 := by exact_mod_cast x1.ne'
  refine h (-x / (1 - x)) (by apply div_nonneg <;> linarith) (by rw [div_le_one x1]; linarith) ?_
  push_cast
  field_simp
  linear_combination e'

/-- `B` is not on the arc before `D` (and not equal to `D`). On one simple arc this means `D` before `B`; on two disjoint arcs it is always true. -/
def Off (γ δ : ℝ → ℂ) (p₀ : ℝ) (z : ℝ × ℝ) : Prop := ∀ r ∈ Icc p₀ z.1, γ r ≠ δ z.2

/-- `𝒜`: the corner `A` lies on the arc before `D`. -/
def AA (γ δ : ℝ → ℂ) (p₀ : ℝ) : Set (ℝ × ℝ) := {z | Off γ δ p₀ z ∧ ∃ r ∈ Icc p₀ z.1, γ r = cA (γ z.1) (δ z.2)}

/-- **What the route function needs, for any region `R` of pairs `(D, B)` on one arc or on two arcs:** continuity; the start of the arc is on no side `AB`; near pairs with `D = B` the corner `A` counts `0`. -/
structure Good (γ δ : ℝ → ℂ) (p₀ : ℝ) (R : Set (ℝ × ℝ)) : Prop where
  cont : Continuous γ
  cont' : Continuous δ
  ps : ∀ z ∈ R, p₀ ≤ z.1
  start : ∀ z ∈ R, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → γ p₀ ≠ cA (γ z.1) (δ z.2) + c * (δ z.2 - cA (γ z.1) (δ z.2))
  diag : ∀ z₀ ∈ R, ¬ Off γ δ p₀ z₀ → ∀ᶠ z in 𝓝[R] z₀, Off γ δ p₀ z → HasK γ δ p₀ z 0

variable {R : Set (ℝ × ℝ)}

lemma par_mem {s : ℝ} (h : p₀ ≤ s) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : p₀ + l * (s - p₀) ∈ Icc p₀ s :=
  ⟨by nlinarith [mul_nonneg hl.1 (sub_nonneg.2 h)], by nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (sub_nonneg.2 h)]⟩

lemma par_of {s r : ℝ} (hr : r ∈ Icc p₀ s) : ∃ l ∈ Icc (0 : ℝ) 1, p₀ + l * (s - p₀) = r := by
  rcases (hr.1.trans hr.2).eq_or_lt with h | h
  · exact ⟨0, by simp, by simp; linarith [hr.1, hr.2]⟩
  · have : 0 < s - p₀ := by linarith
    exact ⟨(r - p₀) / (s - p₀), ⟨div_nonneg (by linarith [hr.1]) this.le, by rw [div_le_one this]; linarith [hr.2]⟩, by field_simp; ring⟩

/-- `HasK.one`, with the points of the arc in place of the parameter. -/
lemma HasK.one' (cγ : Continuous γ) (hp : p₀ ≤ z.1) (h1 : ∀ r ∈ Icc p₀ z.1, (γ r).im < (cA (γ z.1) (δ z.2)).im) (h2 : ∀ r ∈ Icc p₀ z.1, (δ z.2).im < (γ r).im ∨ (γ r).re ≠ (δ z.2).re)
    (h3 : (γ p₀).re < (cA (γ z.1) (δ z.2)).re) (h4 : (γ p₀).re < (δ z.2).re) (h5 : (δ z.2).re < (γ z.1).re) : HasK γ δ p₀ z 1 := by
  refine HasK.one cγ (fun l hl => ?_) (fun l hl => ?_) ?_ ?_ ?_
  · rw [nA, Complex.sub_im]; linarith [h1 _ (par_mem hp hl)]
  · rw [nB, Complex.sub_im, Complex.sub_re]
    exact (h2 _ (par_mem hp hl)).imp (fun h => by linarith) sub_ne_zero.2
  · rw [nA, zero_mul, add_zero, Complex.sub_re]; linarith
  · rw [nB, zero_mul, add_zero, Complex.sub_re]; linarith
  · rw [nB, one_mul, add_sub_cancel, Complex.sub_re]; linarith

lemma Off.nB_ne (h : Off γ δ p₀ z) (hp : p₀ ≤ z.1) : ∀ l ∈ Icc (0 : ℝ) 1, nB γ δ p₀ l z ≠ 0 := fun _ hl e => h _ (par_mem hp hl) (sub_eq_zero.1 e)

lemma HasK.off (h : HasK γ δ p₀ z k) : Off γ δ p₀ z := fun r hr e => by
  obtain ⟨l, hl, rfl⟩ := par_of hr
  obtain ⟨_, _, e', _⟩ := h
  exact (e' l hl).1 (sub_eq_zero.2 e)

lemma HasK.not_AA (h : HasK γ δ p₀ z k) : z ∉ AA γ δ p₀ := fun ⟨_, r, hr, e⟩ => by
  obtain ⟨l, hl, rfl⟩ := par_of hr
  obtain ⟨_, _, e', _⟩ := h
  obtain ⟨h0, ρ, r0, q⟩ := e' l hl
  have : nA γ δ p₀ l z ≠ 0 := by rw [q]; exact mul_ne_zero (mul_ne_zero (by exact_mod_cast r0.ne') (Complex.exp_ne_zero _)) h0
  exact this (sub_eq_zero.2 e)

/-- `k_A = 0` if the arc before `D` misses the side `AB`. -/
lemma HasK.zero_of_seg (cγ : Continuous γ) (hp : p₀ ≤ z.1) (h : Off γ δ p₀ z)
    (hs : ∀ r ∈ Icc p₀ z.1, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → γ r ≠ cA (γ z.1) (δ z.2) + c * (δ z.2 - cA (γ z.1) (δ z.2))) : HasK γ δ p₀ z 0 :=
  HasK.zero cγ fun l hl => ⟨h.nB_ne hp l hl, slit_of_seg (h.nB_ne hp l hl) (hs _ (par_mem hp hl))⟩

lemma Good.exists (g : Good γ δ p₀ R) (hz : z ∈ R) (h : Off γ δ p₀ z) (hA : z ∉ AA γ δ p₀) : ∃ k, HasK γ δ p₀ z k := by
  have nb := h.nB_ne (g.ps z hz)
  refine HasK.exists g.cont (fun l hl => ⟨nb l hl, fun e => hA ⟨h, _, par_mem (g.ps z hz) hl, sub_eq_zero.1 e⟩⟩) ?_
  refine slit_of_seg (G := γ (p₀ + 0 * (z.1 - p₀))) (nb 0 (by simp)) fun c c0 c1 e => ?_
  rw [zero_mul, add_zero] at e
  exact g.start z hz c c0 c1 e

open Classical in
/-- The sign: `+` if `k_A ≥ 1`. -/
noncomputable def sg (γ δ : ℝ → ℂ) (p₀ : ℝ) (z : ℝ × ℝ) : ℝ := if ∃ k : ℤ, 1 ≤ k ∧ HasK γ δ p₀ z k then 1 else -1

lemma sg_of (hk : HasK γ δ p₀ z k) : sg γ δ p₀ z = if 1 ≤ k then 1 else -1 := by
  unfold sg
  by_cases h1 : 1 ≤ k
  · rw [ite_eq_left ⟨k, h1, hk⟩, ite_eq_left h1]
  · rw [ite_eq_right fun ⟨j, j1, hj⟩ => h1 (by rwa [hk.unique hj]), ite_eq_right h1]

lemma sg_diag (h : ¬ Off γ δ p₀ z) : sg γ δ p₀ z = -1 := ite_eq_right fun ⟨_, _, q⟩ => h q.off

lemma Good.locally (g : Good γ δ p₀ R) (hz : z₀ ∈ R) (h : z₀ ∉ AA γ δ p₀) : ∀ᶠ z in 𝓝[R] z₀, z ∉ AA γ δ p₀ ∧ sg γ δ p₀ z = sg γ δ p₀ z₀ := by
  by_cases q : Off γ δ p₀ z₀
  · obtain ⟨k, hk⟩ := g.exists hz q h
    filter_upwards [nhdsWithin_le_nhds (hk.nhds g.cont g.cont')] with z h1
    exact ⟨h1.not_AA, by rw [sg_of h1, sg_of hk]⟩
  · filter_upwards [g.diag z₀ hz q] with z h1
    rw [sg_diag q]
    by_cases l : Off γ δ p₀ z
    · exact ⟨(h1 l).not_AA, by rw [sg_of (h1 l)]; norm_num⟩
    · exact ⟨fun h => l h.1, sg_diag l⟩

/-- **The route function.** On any region of pairs there is a continuous function that vanishes exactly at the pairs of `𝒜`, is `≤ 0` where `k_A ≤ 0` and at pairs `D = B`, and `≥ 0` where `k_A ≥ 1`. It replaces the map into the grid. -/
theorem Good.route (g : Good γ δ p₀ R) : ∃ u : ℝ × ℝ → ℝ, ContinuousOn u R ∧ (∀ z ∈ R, u z = 0 ↔ z ∈ AA γ δ p₀)
    ∧ (∀ z, ¬ Off γ δ p₀ z → u z ≤ 0) ∧ (∀ z, HasK γ δ p₀ z 0 → u z ≤ 0) ∧ ∀ z, HasK γ δ p₀ z 1 → 0 ≤ u z := by
  obtain ⟨d, cd, d0, dS⟩ : ∃ d : ℝ × ℝ → ℝ, Continuous d ∧ (∀ z, 0 ≤ d z) ∧ ∀ z, d z = 0 ↔ z ∈ closure (AA γ δ p₀ ∩ R) := by
    rcases (AA γ δ p₀ ∩ R).eq_empty_or_nonempty with e | e
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun z => by simp [e]⟩
    · exact ⟨fun z => Metric.infDist z (AA γ δ p₀ ∩ R), Metric.continuous_infDist_pt _, fun _ => Metric.infDist_nonneg, fun z => (Metric.mem_closure_iff_infDist_zero e).symm⟩
  have ab : ∀ z, |sg γ δ p₀ z| = 1 := fun z => by unfold sg; split_ifs <;> simp
  have dz : ∀ z ∈ R, z ∈ AA γ δ p₀ → d z = 0 := fun z hz h => (dS z).2 (subset_closure ⟨h, hz⟩)
  refine ⟨fun z => sg γ δ p₀ z * d z, fun z hz => ?_, fun z hz => ⟨fun h => ?_, fun h => by simp only [dz z hz h, mul_zero]⟩, fun z h => ?_, fun z hk => ?_, fun z hk => ?_⟩
  · by_cases hA : z ∈ AA γ δ p₀
    · show Tendsto _ _ (𝓝 (sg γ δ p₀ z * d z))
      rw [dz z hz hA, mul_zero]
      refine squeeze_zero_norm (a := d) (fun y => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, ab, one_mul, abs_of_nonneg (d0 y)]
      · have := (cd.tendsto z).mono_left (nhdsWithin_le_nhds (s := R))
        rwa [dz z hz hA] at this
    · have c : ContinuousWithinAt (fun y => sg γ δ p₀ z * d y) R z := (continuous_const.mul cd).continuousWithinAt
      exact c.congr_of_eventuallyEq ((g.locally hz hA).mono fun y hy => by simp only [hy.2]) rfl
  · by_contra hA
    have h0 : d z = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · have := ab z; rw [h] at this; simp at this
      · exact h
    have mc := (dS z).1 h0
    have nT := g.locally hz hA
    rw [eventually_nhdsWithin_iff] at nT
    obtain ⟨y, hy, h1⟩ := ((mem_closure_iff_frequently.1 mc).and_eventually nT).exists
    exact (h1 hy.2).1 hy.1
  · simp only [sg_diag h]; linarith [d0 z]
  · simp only [sg_of hk]; norm_num; exact d0 z
  · simp only [sg_of hk]; norm_num; exact d0 z

/-- A continuous function without zeros keeps its sign along a connected set. -/
lemma keep_neg {X : Type*} [TopologicalSpace X] {u : X → ℝ} {S : Set X} (hS : IsPreconnected S) (cu : ContinuousOn u S) (h0 : ∀ z ∈ S, u z ≠ 0) {a : X} (ha : a ∈ S) (hu : u a ≤ 0) : ∀ z ∈ S, u z ≤ 0 := fun z hz => by
  by_contra! h
  obtain ⟨y, hy, e⟩ := hS.intermediate_value ha hz cu ⟨hu, h.le⟩
  exact h0 y hy e
lemma keep_pos {X : Type*} [TopologicalSpace X] {u : X → ℝ} {S : Set X} (hS : IsPreconnected S) (cu : ContinuousOn u S) (h0 : ∀ z ∈ S, u z ≠ 0) {a : X} (ha : a ∈ S) (hu : 0 ≤ u a) : ∀ z ∈ S, 0 ≤ u z := fun z hz => by
  have := keep_neg (u := fun z => -u z) hS cu.neg (fun z hz => neg_ne_zero.2 (h0 z hz)) ha (by simpa using hu) z hz
  simpa using this

/-! ### One arc: the triangle -/

/-- The pairs `D = γ(s)`, `B = γ(t)` with `s₀ ≤ s ≤ t ≤ t₁`: the closed triangle. -/
def Tr (s₀ t₁ : ℝ) : Set (ℝ × ℝ) := {z | s₀ ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ t₁}

variable {t₁ : ℝ}

lemma off_iff (hp : p₀ ≤ s₀) (inj : InjOn γ (Icc p₀ t₁)) (hz : z ∈ Tr s₀ t₁) : Off γ γ p₀ z ↔ z.1 < z.2 := by
  constructor
  · intro h
    refine lt_of_le_of_ne hz.2.1 fun e => h z.1 ⟨hp.trans hz.1, le_rfl⟩ (by rw [e])
  · intro h r hr e
    have := inj ⟨hr.1, by linarith [hr.2, hz.2.2]⟩ ⟨by linarith [hr.1, hr.2], hz.2.2⟩ e
    linarith [hr.2]

/-- Near the diagonal `k_A = 0`. -/
lemma diag_zero (cγ : Continuous γ) (hp : p₀ ≤ s₀) (inj : InjOn γ (Icc p₀ t₁)) {r₀ : ℝ} (hr : r₀ ∈ Icc s₀ t₁) (ht : Tame γ r₀) : ∀ᶠ z in 𝓝[Tr s₀ t₁] (r₀, r₀), z.1 < z.2 → HasK γ γ p₀ z 0 := by
  obtain ⟨ε, e0, he⟩ := ht
  have c1 : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => γ q.2.1 := by fun_prop
  have c2 : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => cA (γ q.1.1) (γ q.1.2) + (q.2.2 : ℂ) * (γ q.1.2 - cA (γ q.1.1) (γ q.1.2)) := by unfold cA; fun_prop
  have tube := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (x₀ := (r₀, r₀)) (K := Icc p₀ (r₀ - ε / 2) ×ˢ Icc (0 : ℝ) 1)
    (P := fun z y => γ y.1 ≠ cA (γ z.1) (γ z.2) + (y.2 : ℂ) * (γ z.2 - cA (γ z.1) (γ z.2))) (fun y hy =>
      (isOpen_ne_fun c1 c2).mem_nhds (by
        show γ y.1 ≠ cA (γ r₀) (γ r₀) + (y.2 : ℂ) * (γ r₀ - cA (γ r₀) (γ r₀))
        have : cA (γ r₀) (γ r₀) = γ r₀ := by simp [cA]
        rw [this, sub_self, mul_zero, add_zero]
        intro e
        have := inj ⟨hy.1.1, by linarith [hy.1.2, hr.2]⟩ ⟨hp.trans hr.1, hr.2⟩ e
        linarith [hy.1.2]))
  have near : ∀ᶠ z in 𝓝 (r₀, r₀), |z.1 - r₀| < ε / 2 ∧ |z.2 - r₀| < ε / 2 := by
    have := Metric.ball_mem_nhds ((r₀, r₀) : ℝ × ℝ) (half_pos e0)
    filter_upwards [this] with z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    exact hz
  filter_upwards [nhdsWithin_le_nhds tube, nhdsWithin_le_nhds near, self_mem_nhdsWithin] with z h1 h2 hz h
  refine HasK.zero_of_seg cγ (hp.trans hz.1) ((off_iff hp inj hz).2 h) fun r hr' c c0 c1 e => ?_
  by_cases hf : r ≤ r₀ - ε / 2
  · exact h1 (r, c) ⟨⟨hr'.1, hf⟩, c0, c1⟩ e
  push Not at hf
  have tb := turns_back c0 e
  have a1 := abs_lt.1 h2.1
  rcases hr'.2.eq_or_lt with q | q
  · subst q
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    rw [cA_eq] at e1 e2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at e1 e2
    have k1 : (1 + c) * ((γ z.2).re - (γ z.1).re) + (1 - c) * ((γ z.2).im - (γ z.1).im) = 0 := by linarith
    have k2 : (1 + c) * ((γ z.2).im - (γ z.1).im) - (1 - c) * ((γ z.2).re - (γ z.1).re) = 0 := by linarith
    have k3 : ((1 + c) ^ 2 + (1 - c) ^ 2) * ((γ z.2).re - (γ z.1).re) = 0 := by linear_combination (1 + c) * k1 - (1 - c) * k2
    have k4 : ((1 + c) ^ 2 + (1 - c) ^ 2) * ((γ z.2).im - (γ z.1).im) = 0 := by linear_combination (1 - c) * k1 + (1 + c) * k2
    have p : (1 + c) ^ 2 + (1 - c) ^ 2 ≠ 0 := by nlinarith
    have := inj ⟨hp.trans hz.1, h.le.trans hz.2.2⟩ ⟨(hp.trans hz.1).trans h.le, hz.2.2⟩ (Complex.ext (by linarith [(mul_eq_zero.1 k3).resolve_left p]) (by linarith [(mul_eq_zero.1 k4).resolve_left p]))
    linarith
  · have := he r z.1 z.2 (by rw [abs_lt]; constructor <;> linarith) (by linarith [h2.1]) (by linarith [h2.2]) q h
    linarith

/-- One simple arc with (TAME) is good on the triangle. -/
lemma good_tri (cγ : Continuous γ) (hp : p₀ ≤ s₀) (inj : InjOn γ (Icc p₀ t₁)) (ht : ∀ r ∈ Icc s₀ t₁, Tame γ r)
    (start : ∀ z ∈ Tr s₀ t₁, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → γ p₀ ≠ cA (γ z.1) (γ z.2) + c * (γ z.2 - cA (γ z.1) (γ z.2))) : Good γ γ p₀ (Tr s₀ t₁) where
  cont := cγ
  cont' := cγ
  ps z hz := hp.trans hz.1
  start := start
  diag z hz h := by
    have q : z.1 = z.2 := le_antisymm hz.2.1 (not_lt.1 fun l => h ((off_iff hp inj hz).2 l))
    have := diag_zero cγ hp inj (r₀ := z.1) ⟨hz.1, by linarith [hz.2.2]⟩ (ht _ ⟨hz.1, by linarith [hz.2.2]⟩)
    rw [show (z.1, z.1) = z from Prod.ext rfl q] at this
    filter_upwards [this, self_mem_nhdsWithin] with y h1 h2 h3
    exact h1 ((off_iff hp inj h2).1 h3)

/-- Two disjoint arcs are good on every region. -/
lemma good_two (cγ : Continuous γ) (cδ : Continuous δ) (ps : ∀ z ∈ R, p₀ ≤ z.1) (dis : ∀ z ∈ R, ∀ r ∈ Icc p₀ z.1, γ r ≠ δ z.2)
    (start : ∀ z ∈ R, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → γ p₀ ≠ cA (γ z.1) (δ z.2) + c * (δ z.2 - cA (γ z.1) (δ z.2))) : Good γ δ p₀ R where
  cont := cγ
  cont' := cδ
  ps := ps
  start := start
  diag z hz h := absurd (dis z hz) h

/-! ### The other corner: the half turn with the order reversed -/

/-- The arc after a half turn of the plane, run through backwards. -/
def hat (γ : ℝ → ℂ) (r : ℝ) : ℂ := -γ (-r)

/-- `𝒞`: the corner `C` lies on the arc after `B`, up to its end `q`. -/
def CC (γ δ : ℝ → ℂ) (q : ℝ) : Set (ℝ × ℝ) := {z | (∀ r ∈ Icc z.2 q, δ r ≠ γ z.1) ∧ ∃ r ∈ Icc z.2 q, δ r = cC (γ z.1) (δ z.2)}

/-- The pair seen from the other side. -/
def sw (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, -z.1)

lemma sw_cont : Continuous sw := by unfold sw; fun_prop
@[simp] lemma sw_sw (z : ℝ × ℝ) : sw (sw z) = z := by simp [sw]
@[simp] lemma hat_hat (γ : ℝ → ℂ) : hat (hat γ) = γ := by funext r; simp [hat]
lemma hat_cont (h : Continuous γ) : Continuous (hat γ) := by unfold hat; fun_prop

lemma mem_CC {q : ℝ} : z ∈ CC γ δ q ↔ sw z ∈ AA (hat δ) (hat γ) (-q) := by
  have k : cA (-δ z.2) (-γ z.1) = -cC (γ z.1) (δ z.2) := by rw [cA_neg, cA_swap]
  simp only [CC, AA, Off, sw, hat, mem_ofPred_eq, neg_neg, k, neg_inj, ne_eq]
  constructor
  · rintro ⟨h, r, hr, e⟩
    exact ⟨fun r hr => h (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩, -r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by rw [neg_neg]; exact e⟩
  · rintro ⟨h, r, hr, e⟩
    exact ⟨fun r hr => by simpa using h (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩, -r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, e⟩

lemma hat_tame {r₀ : ℝ} (h : Tame γ r₀) : Tame (hat γ) (-r₀) := by
  obtain ⟨ε, e0, he⟩ := h
  have n : ∀ x : ℝ, |x - -r₀| < ε → |-x - r₀| < ε := fun x hx => by rwa [show -x - r₀ = -(x - -r₀) by ring, abs_neg]
  refine ⟨ε, e0, fun r s t hr hs ht rs st => ?_⟩
  have := he (-t) (-s) (-r) (n t ht) (n s hs) (n r hr) (by linarith) (by linarith)
  simp only [hat, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] at this ⊢
  have e : (-(γ (-s)).im - -(γ (-r)).im) * (-(γ (-t)).re - -(γ (-s)).re) - (-(γ (-s)).re - -(γ (-r)).re) * (-(γ (-t)).im - -(γ (-s)).im)
      = -(((γ (-s)).im - (γ (-t)).im) * ((γ (-r)).re - (γ (-s)).re) - ((γ (-s)).re - (γ (-t)).re) * ((γ (-r)).im - (γ (-s)).im)) := by ring
  rw [e, abs_neg]
  linarith

/-- **Crossing (planar Poincaré–Miranda), for a convex region `R` of pairs.** A closed path runs from `β 0` along a segment to `a`, on to `β 1`, and back along `β`. On it `w` changes its sign at `a`, `u ≤ 0` on `β` and `u ≥ 0` at `a`. Then `u`, `w` have a common zero in `R`. -/
theorem cross_gen (cR : Convex ℝ R) {u w : ℝ × ℝ → ℝ} {β : ℝ → ℝ × ℝ} (cβ : Continuous β) (bR : ∀ x ∈ Icc (0 : ℝ) 1, β x ∈ R) {a : ℝ × ℝ} (ha : a ∈ R)
    (cu : ContinuousOn u R) (cw : ContinuousOn w R) (w0 : ∀ l ∈ Icc (0 : ℝ) 1, w ((1 - l) • β 0 + l • a) ≤ 0) (w1 : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ w ((1 - l) • β 1 + l • a))
    (ub : ∀ x ∈ Icc (0 : ℝ) 1, u (β x) ≤ 0) (ua : 0 ≤ u a) : ∃ z ∈ R, u z = 0 ∧ w z = 0 := by
  let P : (Fin 2 → ℝ) → ℝ × ℝ := fun x => (1 - x 1) • β (x 0) + x 1 • a
  have cP : Continuous P := by simp only [P]; fun_prop
  have mm : ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun x hx i => ⟨hx.1 i, hx.2 i⟩
  have PR : ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, P x ∈ R := fun x hx => cR (bR _ (mm x hx 0)) ha (by linarith [(mm x hx 1).2]) (mm x hx 1).1 (by ring)
  obtain ⟨x, hx, h0⟩ := Gap.Miranda.poincareMiranda 2 0 1 zero_le_one (fun x => ![w (P x), u (P x)]) (by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact cw.comp cP.continuousOn PR
      · exact cu.comp cP.continuousOn PR)
    (fun x hx i hi => by
      fin_cases i
      · have hi' : x 0 = 0 := hi
        show w (P x) ≤ 0
        simp only [P, hi']; exact w0 _ (mm x hx 1)
      · have hi' : x 1 = 0 := hi
        show u (P x) ≤ 0
        simp only [P, hi', sub_zero, one_smul, zero_smul, add_zero]; exact ub _ (mm x hx 0))
    (fun x hx i hi => by
      fin_cases i
      · have hi' : x 0 = 1 := hi
        show 0 ≤ w (P x)
        simp only [P, hi']; exact w1 _ (mm x hx 1)
      · have hi' : x 1 = 1 := hi
        show 0 ≤ u (P x)
        simp only [P, hi', sub_self, one_smul, zero_smul, zero_add]; exact ua)
  exact ⟨P x, PR x hx, congrFun h0 1, congrFun h0 0⟩

variable {t₀ s₁ c₁ c₂ : ℝ}

lemma Tr_convex (s₀ t₁ : ℝ) : Convex ℝ (Tr s₀ t₁) := fun x hx y hy a b ha hb hab => by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  have e : b = 1 - a := by linarith
  subst e
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg hb (sub_nonneg.2 k1), mul_nonneg ha (sub_nonneg.2 h2), mul_nonneg hb (sub_nonneg.2 k2), mul_nonneg ha (sub_nonneg.2 h3), mul_nonneg hb (sub_nonneg.2 k3)]

lemma seg_side {s c l t : ℝ} : (1 - l) • ((s, t) : ℝ × ℝ) + l • (c, t) = ((1 - l) * s + l * c, t) := by
  ext <;> simp; ring

/-- **The triangle.** On the side `B = t₁` let `w` change its sign at `c₁`, `u ≥ 0` at `c₁` and `u ≤ 0` from `c₂` on; on the two other sides `u ≤ 0`. Then `u`, `w` have a common zero. -/
theorem cross_tri {u w : ℝ × ℝ → ℝ} (h1 : s₀ ≤ c₁) (h2 : c₁ ≤ c₂) (h3 : c₂ ≤ t₁) (cu : ContinuousOn u (Tr s₀ t₁)) (cw : ContinuousOn w (Tr s₀ t₁))
    (w1 : ∀ s ∈ Icc s₀ c₁, w (s, t₁) ≤ 0) (u1 : 0 ≤ u (c₁, t₁)) (w2 : ∀ s ∈ Icc c₁ c₂, 0 ≤ w (s, t₁)) (u2 : ∀ s ∈ Icc c₂ t₁, u (s, t₁) ≤ 0)
    (u3 : ∀ t ∈ Icc s₀ t₁, u (s₀, t) ≤ 0) (u4 : ∀ s ∈ Icc s₀ t₁, u (s, s) ≤ 0) : ∃ z ∈ Tr s₀ t₁, u z = 0 ∧ w z = 0 := by
  have d0 : 0 ≤ t₁ - s₀ := by linarith
  have e0 : 0 ≤ t₁ - c₂ := by linarith
  let b1 : ℝ → ℝ := fun x => s₀ + (t₁ - s₀) * min 1 (max 0 (3 * x - 1)) - (t₁ - c₂) * max 0 (3 * x - 2)
  let b2 : ℝ → ℝ := fun x => s₀ + (t₁ - s₀) * min 1 |3 * x - 1|
  have B1 : ∀ x, 0 ≤ x → x ≤ 1 / 3 → b1 x = s₀ ∧ b2 x ∈ Icc s₀ t₁ := fun x x0 x1 => by
    have e : b2 x = s₀ + (t₁ - s₀) * (1 - 3 * x) := by simp only [b2]; rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
    refine ⟨by simp only [b1]; rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num)]; ring, ?_⟩
    rw [e]; constructor <;> nlinarith
  have B2 : ∀ x, 1 / 3 ≤ x → x ≤ 2 / 3 → b1 x = b2 x ∧ b2 x ∈ Icc s₀ t₁ := fun x x0 x1 => by
    have e : b2 x = s₀ + (t₁ - s₀) * (3 * x - 1) := by simp only [b2]; rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    refine ⟨by rw [e]; simp only [b1]; rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring, ?_⟩
    rw [e]; constructor <;> nlinarith
  have B3 : ∀ x, 2 / 3 ≤ x → x ≤ 1 → b2 x = t₁ ∧ b1 x ∈ Icc c₂ t₁ := fun x x0 x1 => by
    have e : b1 x = t₁ - (t₁ - c₂) * (3 * x - 2) := by simp only [b1]; rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    refine ⟨by simp only [b2]; rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring, ?_⟩
    rw [e]; constructor <;> nlinarith
  have bT : ∀ x ∈ Icc (0 : ℝ) 1, (b1 x, b2 x) ∈ Tr s₀ t₁ ∧ u (b1 x, b2 x) ≤ 0 := fun x ⟨x0, x1⟩ => by
    rcases le_total x (1 / 3) with l | l
    · obtain ⟨a, b⟩ := B1 x x0 l; rw [a]; exact ⟨⟨le_rfl, b.1, b.2⟩, u3 _ b⟩
    rcases le_total x (2 / 3) with l' | l'
    · obtain ⟨a, b⟩ := B2 x l l'; rw [a]; exact ⟨⟨b.1, le_rfl, b.2⟩, u4 _ b⟩
    · obtain ⟨a, b⟩ := B3 x l' x1; rw [a]; exact ⟨⟨by dsimp only; linarith [b.1], b.2, le_rfl⟩, u2 _ b⟩
  have p0 : ((b1 0, b2 0) : ℝ × ℝ) = (s₀, t₁) := by simp only [b1, b2]; norm_num
  have p1 : ((b1 1, b2 1) : ℝ × ℝ) = (c₂, t₁) := by simp only [b1, b2]; norm_num
  refine cross_gen (Tr_convex s₀ t₁) (β := fun x => (b1 x, b2 x)) (by simp only [b1, b2]; fun_prop) (fun x hx => (bT x hx).1) (a := (c₁, t₁)) ⟨h1, h2.trans h3, le_rfl⟩ cu cw
    (fun l hl => ?_) (fun l hl => ?_) (fun x hx => (bT x hx).2) u1
  · simp only [p0]; rw [seg_side]; exact w1 _ ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩
  · simp only [p1]; rw [seg_side]; exact w2 _ ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩

/-- **The rectangle** (two arcs). As `cross_tri`, with `u ≤ 0` on the three other sides. -/
theorem cross_rect {u w : ℝ × ℝ → ℝ} (h1 : s₀ ≤ c₁) (h2 : c₁ ≤ c₂) (h3 : c₂ ≤ s₁) (ht : t₀ ≤ t₁) (cu : ContinuousOn u (Icc s₀ s₁ ×ˢ Icc t₀ t₁)) (cw : ContinuousOn w (Icc s₀ s₁ ×ˢ Icc t₀ t₁))
    (w1 : ∀ s ∈ Icc s₀ c₁, w (s, t₁) ≤ 0) (u1 : 0 ≤ u (c₁, t₁)) (w2 : ∀ s ∈ Icc c₁ c₂, 0 ≤ w (s, t₁)) (u2 : ∀ s ∈ Icc c₂ s₁, u (s, t₁) ≤ 0)
    (u3 : ∀ t ∈ Icc t₀ t₁, u (s₀, t) ≤ 0) (u4 : ∀ s ∈ Icc s₀ s₁, u (s, t₀) ≤ 0) (u5 : ∀ t ∈ Icc t₀ t₁, u (s₁, t) ≤ 0) : ∃ z ∈ Icc s₀ s₁ ×ˢ Icc t₀ t₁, u z = 0 ∧ w z = 0 := by
  have d0 : 0 ≤ s₁ - s₀ := by linarith
  have e0 : 0 ≤ s₁ - c₂ := by linarith
  have f0 : 0 ≤ t₁ - t₀ := by linarith
  let b1 : ℝ → ℝ := fun x => s₀ + (s₁ - s₀) * min 1 (max 0 (4 * x - 1)) - (s₁ - c₂) * max 0 (4 * x - 3)
  let b2 : ℝ → ℝ := fun x => t₁ - (t₁ - t₀) * (min 1 (4 * x) - min 1 (max 0 (4 * x - 2)))
  have bT : ∀ x ∈ Icc (0 : ℝ) 1, (b1 x, b2 x) ∈ Icc s₀ s₁ ×ˢ Icc t₀ t₁ ∧ u (b1 x, b2 x) ≤ 0 := fun x ⟨x0, x1⟩ => by
    rcases le_total x (1 / 4) with l | l
    · have a : b1 x = s₀ := by simp only [b1]; rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num)]; ring
      have b : b2 x = t₁ - (t₁ - t₀) * (4 * x) := by simp only [b2]; rw [max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right (by norm_num)]; ring
      have m : b2 x ∈ Icc t₀ t₁ := by rw [b]; constructor <;> nlinarith
      rw [a]; exact ⟨⟨⟨le_rfl, by linarith⟩, m⟩, u3 _ m⟩
    rcases le_total x (1 / 2) with l' | l'
    · have a : b1 x = s₀ + (s₁ - s₀) * (4 * x - 1) := by simp only [b1]; rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring
      have b : b2 x = t₀ := by simp only [b2]; rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_right (by norm_num)]; ring
      have m : b1 x ∈ Icc s₀ s₁ := by rw [a]; constructor <;> nlinarith
      rw [b]; exact ⟨⟨m, ⟨le_rfl, ht⟩⟩, u4 _ m⟩
    rcases le_total x (3 / 4) with l'' | l''
    · have a : b1 x = s₁ := by simp only [b1]; rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      have b : b2 x = t₁ - (t₁ - t₀) * (3 - 4 * x) := by simp only [b2]; rw [max_eq_right (by linarith), min_eq_left (by linarith), min_eq_right (by linarith)]; ring
      have m : b2 x ∈ Icc t₀ t₁ := by rw [b]; constructor <;> nlinarith
      rw [a]; exact ⟨⟨⟨by linarith, le_rfl⟩, m⟩, u5 _ m⟩
    · have a : b1 x = s₁ - (s₁ - c₂) * (4 * x - 3) := by simp only [b1]; rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have b : b2 x = t₁ := by simp only [b2]; rw [max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; ring
      have m : b1 x ∈ Icc c₂ s₁ := by rw [a]; constructor <;> nlinarith
      rw [b]; exact ⟨⟨⟨by linarith [m.1], m.2⟩, ⟨ht, le_rfl⟩⟩, u2 _ m⟩
  have p0 : ((b1 0, b2 0) : ℝ × ℝ) = (s₀, t₁) := by simp only [b1, b2]; norm_num
  have p1 : ((b1 1, b2 1) : ℝ × ℝ) = (c₂, t₁) := by simp only [b1, b2]; norm_num
  refine cross_gen ((convex_Icc s₀ s₁).prod (convex_Icc t₀ t₁)) (β := fun x => (b1 x, b2 x)) (by simp only [b1, b2]; fun_prop) (fun x hx => (bT x hx).1) (a := (c₁, t₁)) ⟨⟨h1, h2.trans h3⟩, ht, le_rfl⟩ cu cw
    (fun l hl => ?_) (fun l hl => ?_) (fun x hx => (bT x hx).2) u1
  · simp only [p0]; rw [seg_side]; exact w1 _ ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩
  · simp only [p1]; rw [seg_side]; exact w2 _ ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩

end Routes

/-! ## Reading the words on true arcs -/

section Arcs

/-- **An arc with one turn:** a beginning in `x ≤ L`; a run to the right on the graph of `f` from `x = L` to `x = R`; a cap in `x ≥ R`; a run to the left on the graph of `g` from `R` to `L`. The caps are arbitrary. -/
structure DArc (γ : ℝ → ℂ) (L R : ℝ) (f g : ℝ → ℝ) (p a₁ a₂ b₁ b₂ : ℝ) : Prop where
  cont : Continuous γ
  o1 : p ≤ a₁
  o2 : a₁ < a₂
  o3 : a₂ ≤ b₁
  o4 : b₁ < b₂
  pre : ∀ r ∈ Icc p a₁, (γ r).re ≤ L
  cap : ∀ r ∈ Icc a₂ b₁, R ≤ (γ r).re
  mU : StrictMonoOn (fun r => (γ r).re) (Icc a₁ a₂)
  gU : ∀ r ∈ Icc a₁ a₂, (γ r).im = f (γ r).re
  l1 : (γ a₁).re = L
  l2 : (γ a₂).re = R
  mM : StrictAntiOn (fun r => (γ r).re) (Icc b₁ b₂)
  gM : ∀ r ∈ Icc b₁ b₂, (γ r).im = g (γ r).re
  l3 : (γ b₁).re = R
  l4 : (γ b₂).re = L

variable {γ δ : ℝ → ℂ} {L R H h : ℝ} {f g f₁ f₂ f₃ : ℝ → ℝ} {p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q : ℝ}

lemma DArc.exU (A : DArc γ L R f g p a₁ a₂ b₁ b₂) {X : ℝ} (hX : X ∈ Icc L R) : ∃ s ∈ Icc a₁ a₂, γ s = pt f X := by
  have := intermediate_value_Icc A.o2.le (Complex.continuous_re.comp A.cont).continuousOn
  simp only [Function.comp, A.l1, A.l2] at this
  obtain ⟨s, hs, e⟩ := this hX
  have e' : (γ s).re = X := e
  exact ⟨s, hs, Complex.ext e' (by rw [A.gU s hs, e']; rfl)⟩

lemma DArc.exM (A : DArc γ L R f g p a₁ a₂ b₁ b₂) {X : ℝ} (hX : X ∈ Icc L R) : ∃ s ∈ Icc b₁ b₂, γ s = pt g X := by
  have := intermediate_value_Icc' A.o4.le (Complex.continuous_re.comp A.cont).continuousOn
  simp only [Function.comp, A.l3, A.l4] at this
  obtain ⟨s, hs, e⟩ := this hX
  have e' : (γ s).re = X := e
  exact ⟨s, hs, Complex.ext e' (by rw [A.gM s hs, e']; rfl)⟩

lemma DArc.ptU (A : DArc γ L R f g p a₁ a₂ b₁ b₂) {s : ℝ} (hs : s ∈ Icc a₁ a₂) : γ s = pt f (γ s).re ∧ (γ s).re ∈ Icc L R :=
  ⟨Complex.ext rfl (A.gU s hs), by rw [← A.l1]; exact A.mU.monotoneOn ⟨le_rfl, A.o2.le⟩ hs hs.1, by rw [← A.l2]; exact A.mU.monotoneOn hs ⟨A.o2.le, le_rfl⟩ hs.2⟩
lemma DArc.ptM (A : DArc γ L R f g p a₁ a₂ b₁ b₂) {s : ℝ} (hs : s ∈ Icc b₁ b₂) : γ s = pt g (γ s).re ∧ (γ s).re ∈ Icc L R :=
  ⟨Complex.ext rfl (A.gM s hs), by rw [← A.l4]; exact A.mM.antitoneOn hs ⟨A.o4.le, le_rfl⟩ hs.2, by rw [← A.l3]; exact A.mM.antitoneOn ⟨le_rfl, A.o4.le⟩ hs hs.1⟩

/-- The part of the arc before a point of the first run. -/
lemma DArc.beforeU (A : DArc γ L R f g p a₁ a₂ b₁ b₂) {s r : ℝ} (hs : s ∈ Icc a₁ a₂) (hr : r ∈ Icc p s) : (γ r).re ≤ L ∨ ((γ r).im = f (γ r).re ∧ (γ r).re ≤ (γ s).re ∧ L ≤ (γ r).re) := by
  rcases le_total r a₁ with h | h
  · exact Or.inl (A.pre r ⟨hr.1, h⟩)
  · have m : r ∈ Icc a₁ a₂ := ⟨h, hr.2.trans hs.2⟩
    exact Or.inr ⟨A.gU r m, A.mU.monotoneOn m hs hr.2, (A.ptU m).2.1⟩

/-- The part of the arc before any of its points: beginning, first run, cap, or the second run at places further to the right. -/
lemma DArc.before (A : DArc γ L R f g p a₁ a₂ b₁ b₂) {s r : ℝ} (hs : s ∈ Icc p b₂) (hr : r ∈ Icc p s) :
    (γ r).re ≤ L ∨ (γ r).im = f (γ r).re ∨ R ≤ (γ r).re ∨ ((γ r).im = g (γ r).re ∧ b₁ ≤ s ∧ (γ s).re ≤ (γ r).re) := by
  rcases le_total r a₁ with h | h
  · exact Or.inl (A.pre r ⟨hr.1, h⟩)
  rcases le_total r a₂ with h' | h'
  · exact Or.inr (Or.inl (A.gU r ⟨h, h'⟩))
  rcases le_total r b₁ with h'' | h''
  · exact Or.inr (Or.inr (Or.inl (A.cap r ⟨h', h''⟩)))
  · have m : r ∈ Icc b₁ b₂ := ⟨h'', hr.2.trans hs.2⟩
    have m' : s ∈ Icc b₁ b₂ := ⟨h''.trans hr.2, hs.2⟩
    exact Or.inr (Or.inr (Or.inr ⟨A.gM r m, m'.1, A.mM.antitoneOn m m' hr.2⟩))

/-- **The common setting.** `D` runs on `γ`: first run `f₁`, second run `g`. `B = δ(t)` is a point of the graph of `f₂` over `x`; after it `δ` runs on to the left on `f₂`, turns in `x ≤ L`, comes back on `f₃` and ends in `x ≥ R`. Theorem 2: `δ = γ`, `g = f₂`. Corollary 20: two arcs. -/
structure Setup (γ δ : ℝ → ℂ) (L R H h : ℝ) (f₁ g f₂ f₃ : ℝ → ℝ) (p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q : ℝ) : Prop where
  H0 : 0 < H
  AD : DArc γ L R f₁ g p a₁ a₂ b₁ b₂
  AB : DArc (hat δ) (-R) (-L) (turn f₃) (turn f₂) (-q) (-c₂) (-c₁) (-e₂) (-e₁)
  l₁ : Lp f₁
  lg : Lp g
  l₂ : Lp f₂
  l₃ : Lp f₃
  h1 : ∀ x, g x < f₁ x
  h2 : ∀ x, f₂ x ≤ g x
  h3 : ∀ x, f₃ x < f₂ x
  thin : ∀ r ∈ Icc p b₂, h < (γ r).im ∧ (γ r).im < h + H
  thin' : ∀ r ∈ Icc e₁ q, h < (δ r).im ∧ (δ r).im < h + H
  beg' : ∀ r ∈ Icc e₂ c₁, (γ p).re + H ≤ (δ r).re
  fin : ∀ r ∈ Icc a₂ b₁, (γ r).re + H ≤ (δ q).re

variable {x t : ℝ}

section Side
variable (S : Setup γ δ L R H h f₁ g f₂ f₃ p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q)
include S

lemma Setup.o : p ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ b₁ ∧ b₁ < b₂ ∧ e₁ < e₂ ∧ e₂ ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ q := by
  have a := S.AD; have b := S.AB
  exact ⟨a.o1, a.o2, a.o3, a.o4, by linarith [b.o4], by linarith [b.o3], by linarith [b.o2], by linarith [b.o1]⟩

lemma Setup.fin' : R + H ≤ (δ q).re := by
  have := S.fin a₂ ⟨le_rfl, S.AD.o3⟩
  rwa [S.AD.l2] at this

lemma Setup.beg : (γ p).re + H ≤ L := by
  have := S.beg' e₂ ⟨le_rfl, by linarith [S.AB.o3]⟩
  have k := S.AB.l3
  simp only [hat, neg_neg, Complex.neg_re, neg_inj] at k
  rwa [k] at this

/-- The arc from `B` on. -/
lemma Setup.after (ht : t ∈ Icc e₁ e₂) {r : ℝ} (hr : r ∈ Icc t q) :
    (δ r).re ≤ L ∨ (δ r).im = f₃ (δ r).re ∨ R ≤ (δ r).re ∨ ((δ r).im = f₂ (δ r).re ∧ (δ r).re ≤ (δ t).re) := by
  obtain ⟨-, -, -, -, -, o6, o7, o8⟩ := S.o
  have := S.AB.before (s := -t) (r := -r) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simp only [hat, neg_neg, Complex.neg_re, Complex.neg_im, turn, neg_inj, neg_le_neg_iff] at this
  rcases this with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.2⟩))

lemma Setup.exV {X : ℝ} (hX : X ∈ Icc L R) : ∃ r ∈ Icc c₁ c₂, δ r = pt f₃ X := by
  obtain ⟨s, hs, e⟩ := S.AB.exU (X := -X) ⟨by linarith [hX.2], by linarith [hX.1]⟩
  rw [turn_pt] at e
  exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_inj.1 e⟩

lemma Setup.exM' {X : ℝ} (hX : X ∈ Icc L R) : ∃ r ∈ Icc e₁ e₂, δ r = pt f₂ X := by
  obtain ⟨s, hs, e⟩ := S.AB.exM (X := -X) ⟨by linarith [hX.2], by linarith [hX.1]⟩
  rw [turn_pt] at e
  exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_inj.1 e⟩

lemma Setup.t₁ {X : ℝ} (hX : X ∈ Icc L R) : h < f₁ X ∧ f₁ X < h + H := by
  obtain ⟨s, hs, e⟩ := S.AD.exU hX
  obtain ⟨o1, o2, o3, o4, -⟩ := S.o
  have := S.thin s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [e] at this
lemma Setup.tg {X : ℝ} (hX : X ∈ Icc L R) : h < g X ∧ g X < h + H := by
  obtain ⟨s, hs, e⟩ := S.AD.exM hX
  obtain ⟨o1, o2, o3, o4, -⟩ := S.o
  have := S.thin s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [e] at this
lemma Setup.t₂ {X : ℝ} (hX : X ∈ Icc L R) : h < f₂ X ∧ f₂ X < h + H := by
  obtain ⟨s, hs, e⟩ := S.exM' hX
  obtain ⟨-, -, -, -, o1, o2, o3, o4⟩ := S.o
  have := S.thin' s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [e] at this
lemma Setup.t₃ {X : ℝ} (hX : X ∈ Icc L R) : h < f₃ X ∧ f₃ X < h + H := by
  obtain ⟨s, hs, e⟩ := S.exV hX
  obtain ⟨-, -, -, -, o1, o2, o3, o4⟩ := S.o
  have := S.thin' s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [e] at this

/-- **`C` as `D` runs along a graph `k` (`U` or the second run) above `B`.** At places where `C` is not on `V`, and is above `V` if it is not to the right of `B`, the pair is not in `𝒞`. -/
lemma Setup.not_CC (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (ht : t ∈ Icc e₁ e₂) (e : δ t = pt f₂ x) {k : ℝ → ℝ} (hk : ∀ X, f₂ X ≤ k X)
    {s X : ℝ} (hX : X ∈ Icc (x - 7 / 2 * H) R) (es : γ s = pt k X) (hs : h < k X ∧ k X < h + H) (lk : Lp k) (hC0 : hC f₃ (pt k X) (pt f₂ x) ≠ 0) (hne : pt k X ≠ pt f₂ x) : (s, t) ∉ CC γ δ q := by
  have H0 := S.H0
  rintro ⟨-, r, hr, er⟩
  simp only at hr er
  rw [e, es] at er
  have hB := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  obtain ⟨-, -, -, -, o1, o2, o3, o4⟩ := S.o
  have th := S.thin' r ⟨by linarith [ht.1, hr.1], hr.2⟩
  have r1 : (δ r).re = (X + x + k X - f₂ x) / 2 := by rw [er, cC_eq]; rfl
  have r2 : (δ r).im = (k X + f₂ x - X + x) / 2 := by rw [er, cC_eq]; rfl
  have h0 : hC f₃ (pt k X) (pt f₂ x) = (δ r).im - f₃ (δ r).re := by rw [hC, er]
  rw [h0] at hC0
  have X2 : X ≤ x + 3 * H := by linarith [hB.1, th.1, th.2, hs.2]
  rcases S.after ht hr with h | h | h | h
  · linarith [hX.1, hB.2, hs.1]
  · exact hC0 (by rw [h, sub_self])
  · linarith [hB.1, hs.2]
  · rw [e] at h
    have l := abs_le.1 (S.l₂ (δ r).re x)
    have kk := abs_le.1 (lk X x)
    have k0 := hk x
    have h2 := h.2
    rw [pt_re] at h2
    have n := h.1
    rw [abs_of_nonpos (by linarith : (δ r).re - x ≤ 0)] at l
    rcases abs_cases (X - x) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at kk
    · have : X = x := by linarith
      subst this
      exact hne (Complex.ext rfl (by simp only [pt_im]; linarith))
    · linarith

/-- The heights of `A` and `C` at a far pair. -/
lemma Setup.far (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) {D : ℂ} (hD : h < D.im ∧ D.im < h + H) (hX : x + 3 * H ≤ D.re) :
    h + H < (cA D (pt f₂ x)).im ∧ (cC D (pt f₂ x)).im < h := by
  have H0 := S.H0
  have hB := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  rw [cA_eq, cC_eq]
  simp only [pt_re, pt_im]
  constructor <;> linarith [hD.1, hD.2, hB.1, hB.2]

/-- **`k_C = 0` at the start of word (iii).** -/
lemma Setup.C_zero (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (ht : t ∈ Icc e₁ e₂) (e : δ t = pt f₂ x) {s : ℝ} (hs : s ∈ Icc a₁ a₂) (es : γ s = pt f₁ (x - 7 / 2 * H))
    (off : ∀ r ∈ Icc t q, δ r ≠ γ s) (cγ : Continuous γ) : HasK (hat δ) (hat γ) (-q) (sw (s, t)) 0 := by
  have H0 := S.H0
  obtain ⟨-, -, -, -, o1, o2, o3, o4⟩ := S.o
  have _ := cγ
  have _ := hs
  refine HasK.zero_of_seg S.AB.cont (by simp only [sw]; linarith [ht.2]) (fun r hr => ?_) fun r hr c c0 c1 er => ?_
  · simp only [sw, hat, neg_neg] at hr ⊢
    exact fun h => off (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ (neg_inj.1 h)
  · simp only [sw, hat, neg_neg] at hr er
    have m : -r ∈ Icc t q := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have k : cA (-δ t) (-γ s) = -cC (γ s) (δ t) := by rw [cA_neg, cA_swap]
    rw [k, e, es, cC_eq] at er
    have B := S.t₂ (X := x) ⟨by linarith, by linarith⟩
    have d1 := S.t₁ (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
    have r1 := congrArg Complex.re er
    have r2 := congrArg Complex.im er
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, pt_re, pt_im, zero_mul, sub_zero, add_zero] at r1 r2
    set F := f₁ (x - 7 / 2 * H)
    set G := f₂ x
    -- the point of the side at the parameter `τ = 1 - c` from `D`
    have q1 : (δ (-r)).re = (x - 7 / 2 * H) + (1 - c) * ((7 / 2 * H + F - G) / 2) := by linarith
    have q2 : (δ (-r)).im = F + (1 - c) * ((7 / 2 * H + G - F) / 2) := by linarith
    have c' : 0 ≤ 1 - c := by linarith
    have u1 : (1 - c) * ((7 / 2 * H + F - G) / 2) ≤ 9 / 4 * H := by nlinarith [B.1, B.2, d1.1, d1.2]
    have u0 : (1 - c) * (5 / 4 * H) ≤ (1 - c) * ((7 / 2 * H + F - G) / 2) := by gcongr; linarith [B.1, B.2, d1.1, d1.2]
    have v0 : (1 - c) * (5 / 4 * H) ≤ (1 - c) * ((7 / 2 * H + G - F) / 2) := by gcongr; linarith [B.1, B.2, d1.1, d1.2]
    have u2 : (1 - c) * ((7 / 2 * H + F - G) / 2) ≤ (1 - c) * (9 / 4 * H) := by gcongr; linarith [B.1, B.2, d1.1, d1.2]
    have w0 : 0 ≤ (1 - c) * H := by positivity
    have l := abs_le.1 (S.l₁ (δ (-r)).re (x - 7 / 2 * H))
    rw [abs_of_nonneg (by linarith : 0 ≤ (δ (-r)).re - (x - 7 / 2 * H))] at l
    have e0 : (1 - c) * H = 0 → False := fun z => by
      have z' : 1 - c = 0 := (mul_eq_zero.1 z).resolve_right H0.ne'
      rw [z', zero_mul, add_zero] at q1 q2
      exact off _ m (by rw [es]; exact Complex.ext q1 q2)
    have h1 := S.h1 (δ (-r)).re
    have h2 := S.h2 (δ (-r)).re
    have h3 := S.h3 (δ (-r)).re
    rcases S.after ht m with h | h | h | h
    · exact e0 (by linarith)
    · linarith
    · linarith
    · linarith [h.1]

/-- **`k_C = 1` at a far pair.** -/
lemma Setup.C_one (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (ht : t ∈ Icc e₁ e₂) (e : δ t = pt f₂ x) {s : ℝ} (es : γ s = pt f₁ (x + 13 / 4 * H)) : HasK (hat δ) (hat γ) (-q) (sw (s, t)) 1 := by
  have H0 := S.H0
  obtain ⟨-, -, -, -, o1, o2, o3, o4⟩ := S.o
  have d1 := S.t₁ (X := x + 13 / 4 * H) ⟨by linarith, by linarith⟩
  have B := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  have ff := (S.far hx hx' (D := γ s) (by rw [es]; exact d1) (by rw [es, pt_re]; linarith)).2
  have fi := S.fin'
  have k : cA (-δ t) (-γ s) = -cC (γ s) (δ t) := by rw [cA_neg, cA_swap]
  have cr : (cC (γ s) (δ t)).re ≤ x + 9 / 4 * H := by rw [es, e, cC_eq]; simp only [pt_re, pt_im]; linarith [d1.2, B.1]
  refine HasK.one' S.AB.cont (by simp only [sw]; linarith [ht.2]) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_ ?_
  · simp only [sw, hat, neg_neg, k, Complex.neg_im] at hr ⊢
    have := S.thin' (-r) ⟨by linarith [hr.2, ht.1], by linarith [hr.1]⟩
    rw [e] at *
    linarith [this.1]
  · simp only [sw, hat, neg_neg, Complex.neg_im, Complex.neg_re, ne_eq, neg_inj] at hr ⊢
    have m : -r ∈ Icc t q := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    by_cases n : (δ (-r)).re = (γ s).re
    · left
      have n' := n
      rw [es, pt_re] at n'
      rw [es, pt_im]
      have h1 := S.h1 (δ (-r)).re
      have h2 := S.h2 (δ (-r)).re
      have h3 := S.h3 (δ (-r)).re
      rw [n'] at h1 h2 h3
      rcases S.after ht m with h | h | h | h
      · linarith
      · rw [n'] at h; linarith
      · linarith
      · rw [e, pt_re] at h; linarith [h.2]
    · exact Or.inr n
  · simp only [sw, hat, neg_neg, k, Complex.neg_re]; linarith
  · simp only [sw, hat, neg_neg, Complex.neg_re, es, pt_re]; linarith
  · simp only [sw, hat, neg_neg, Complex.neg_re, es, e, pt_re]; linarith

/-- **`k_A = 1` at a far pair.** -/
lemma Setup.A_one (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (e : δ t = pt f₂ x) {s : ℝ} (hs : s ∈ Icc a₁ a₂) (es : γ s = pt f₁ (x + 13 / 4 * H)) : HasK γ δ p (s, t) 1 := by
  have H0 := S.H0
  obtain ⟨o1, o2, o3, o4, -⟩ := S.o
  have d1 := S.t₁ (X := x + 13 / 4 * H) ⟨by linarith, by linarith⟩
  have B := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  have ff := (S.far hx hx' (D := γ s) (by rw [es]; exact d1) (by rw [es, pt_re]; linarith)).1
  have be := S.beg
  have cr : x + 9 / 8 * H ≤ (cA (γ s) (δ t)).re := by rw [es, e, cA_eq]; simp only [pt_re, pt_im]; linarith [d1.2, B.1]
  refine HasK.one' S.AD.cont (by simp only; linarith [hs.1]) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_ ?_
  · simp only at hr ⊢
    have := S.thin r ⟨hr.1, by linarith [hr.2, hs.2]⟩
    rw [e]
    linarith [this.2]
  · simp only at hr ⊢
    rw [e, pt_re, pt_im]
    by_cases n : (γ r).re = x
    · left
      rcases S.AD.beforeU hs hr with h | h
      · linarith
      · rw [h.1, n]; linarith [S.h1 x, S.h2 x]
    · exact Or.inr n
  · simp only; linarith
  · simp only [e, pt_re]; linarith
  · simp only [es, e, pt_re]; linarith

/-- **`k_A = 0` as long as the arc before `D` is to the left of `D`, and `A`, `B` to the right of it.** -/
lemma Setup.A_zero {s : ℝ} (hs : s ∈ Icc a₁ a₂) (hB : (γ s).re < (δ t).re) (hA' : (γ s).re < (cA (γ s) (δ t)).re) : HasK γ δ p (s, t) 0 := by
  have b : ∀ r ∈ Icc p s, (γ r).re ≤ (γ s).re := fun r hr => by
    rcases S.AD.beforeU hs hr with h | h
    · exact h.trans (S.AD.ptU hs).2.1
    · exact h.2.1
  refine HasK.zero_of_seg S.AD.cont (S.AD.o1.trans hs.1) (fun r hr e => ?_) fun r hr c c0 c1 e => ?_
  · have := b r hr; simp only at e; rw [e] at this; linarith
  · have h1 := b r hr
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    nlinarith [mul_nonneg c0 (sub_nonneg.2 hB.le), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hA'.le)]

/-- **`A` as `D` runs along a run.** If `A` is not on `U`, and not to the right of `D` when `D` is on the second run, then the pair is not in `𝒜`. -/
lemma Setup.not_AA (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (e : δ t = pt f₂ x) {k : ℝ → ℝ} {s X : ℝ} (hs : s ∈ Icc p b₂) (hX : X ∈ Icc (x - 7 / 2 * H) R) (es : γ s = pt k X) (hk : h < k X ∧ k X < h + H)
    (hA0 : hA f₁ (pt k X) (pt f₂ x) ≠ 0) (hU : (s ∈ Icc a₁ a₂) ∨ (k = g)) : (s, t) ∉ AA γ δ p := by
  have H0 := S.H0
  rintro ⟨off, r, hr, er⟩
  simp only at hr er
  have ne := off s ⟨hs.1, le_rfl⟩
  simp only at ne
  rw [e, es] at er ne
  have hB := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  have th := S.thin r ⟨hr.1, hr.2.trans hs.2⟩
  have r1 : (γ r).re = (X + x - k X + f₂ x) / 2 := by rw [er, cA_eq]; rfl
  have r2 : (γ r).im = (k X + f₂ x + X - x) / 2 := by rw [er, cA_eq]; rfl
  have h0 : hA f₁ (pt k X) (pt f₂ x) = (γ r).im - f₁ (γ r).re := by rw [hA, er]
  rw [h0] at hA0
  have X2 : X ≤ x + 3 * H := by linarith [hB.1, th.1, th.2, hk.1]
  rcases hU with hU | rfl
  · rcases S.AD.beforeU hU hr with h | h
    · linarith [hX.1, hB.1, hk.2]
    · exact hA0 (by rw [h.1, sub_self])
  · rcases S.AD.before hs hr with h | h | h | h
    · linarith [hX.1, hB.1, hk.2]
    · exact hA0 (by rw [h, sub_self])
    · linarith [hB.2, hk.1]
    · obtain ⟨n, -, m⟩ := h
      rw [es, pt_re] at m
      have l := abs_le.1 (S.lg (γ r).re X)
      have kk := abs_le.1 (S.lg X x)
      have k0 := S.h2 x
      rw [abs_of_nonneg (by linarith : 0 ≤ (γ r).re - X)] at l
      rcases abs_cases (X - x) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at kk
      · have : X = x := by linarith
        subst this
        exact ne (Complex.ext rfl (by simp only [pt_im]; linarith))
      · linarith

/-- The signs of `h_C` far to the left and far to the right. -/
lemma Setup.hC_far (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) {k : ℝ → ℝ} (tk : ∀ X ∈ Icc L R, h < k X ∧ k X < h + H) :
    hC f₃ (pt k (x + 3 * H)) (pt f₂ x) < 0 ∧ 0 < hC f₃ (pt k (x - 7 / 2 * H)) (pt f₂ x) := by
  have H0 := S.H0
  have B := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  have d1 := tk (x + 3 * H) ⟨by linarith, by linarith⟩
  have d2 := tk (x - 7 / 2 * H) ⟨by linarith, by linarith⟩
  simp only [hC, cC_eq, pt_re, pt_im]
  have v1 := S.t₃ (X := (x + 3 * H + x + k (x + 3 * H) - f₂ x) / 2) ⟨by linarith [d1.1, d1.2, B.1, B.2], by linarith [d1.1, d1.2, B.1, B.2]⟩
  have v2 := S.t₃ (X := (x - 7 / 2 * H + x + k (x - 7 / 2 * H) - f₂ x) / 2) ⟨by linarith [d2.1, d2.2, B.1, B.2], by linarith [d2.1, d2.2, B.1, B.2]⟩
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, B.1, B.2, v1.1, v1.2, v2.1, v2.2]

/-- A pair with `C` on the graph of `f₃` is in `𝒞`. -/
lemma Setup.mem_CC (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (ht : t ∈ Icc e₁ e₂) (e : δ t = pt f₂ x) {k : ℝ → ℝ} {s X : ℝ} (hX : X ∈ Icc (x - 7 / 2 * H) (x + 3 * H)) (es : γ s = pt k X) (hk : h < k X ∧ k X < h + H)
    (hC0 : hC f₃ (pt k X) (pt f₂ x) = 0) (off : ∀ r ∈ Icc t q, δ r ≠ γ s) : (s, t) ∈ CC γ δ q := by
  have H0 := S.H0
  obtain ⟨-, -, -, -, o1, o2, o3, o4⟩ := S.o
  have B := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  have cr : (cC (pt k X) (pt f₂ x)).re = (X + x + k X - f₂ x) / 2 := by rw [cC_eq]; rfl
  obtain ⟨r, hr, er⟩ := S.exV (X := (cC (pt k X) (pt f₂ x)).re) ⟨by rw [cr]; linarith [hX.1, B.1, B.2, hk.1, hk.2], by rw [cr]; linarith [hX.2, B.1, B.2, hk.1, hk.2]⟩
  refine ⟨off, r, ⟨by linarith [ht.2, hr.1], by linarith [hr.2]⟩, ?_⟩
  simp only
  rw [er, es, e]
  exact Complex.ext rfl (by rw [hC, sub_eq_zero] at hC0; exact hC0.symm)

/-- **The side `B = m`.** Let word (iii) be A-first (at `D = (c₁, f₁ c₁)`, `C` is on `V` and `A` above `U`) and the word on the second run C-first (at `D = (c₂, g c₂)`, `C` is on `V` and `A` below `U`). Then route functions `u` (for `A`) and `w` (for `C`) have interleaved signs along this side. -/
theorem Setup.side (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (ht : t ∈ Icc e₁ e₂) (e : δ t = pt f₂ x) {κ₁ κ₂ : ℝ}
    (k1 : hC f₃ (pt f₁ κ₁) (pt f₂ x) = 0) (k2 : 0 < hA f₁ (pt f₁ κ₁) (pt f₂ x)) (k3 : x < κ₂) (k4 : hC f₃ (pt g κ₂) (pt f₂ x) = 0) (k5 : hA f₁ (pt g κ₂) (pt f₂ x) < 0)
    {s₀ s₁ X₁ : ℝ} (hs₀ : s₀ ∈ Icc a₁ a₂) (es₀ : γ s₀ = pt f₁ (x - 7 / 2 * H)) (hs₁ : s₁ ∈ Icc b₁ b₂) (es₁ : γ s₁ = pt g X₁) (hX₁ : x - 7 / 2 * H ≤ X₁) (hX₁' : X₁ ≤ x)
    (off : ∀ s ∈ Ico s₀ s₁, ∀ r ∈ Icc t q, δ r ≠ γ s) {Ω : Set (ℝ × ℝ)} (hΩ : ∀ s ∈ Icc s₀ s₁, (s, t) ∈ Ω) {u w : ℝ × ℝ → ℝ} (cu : ContinuousOn u Ω) (cw : ContinuousOn w Ω)
    (u0 : ∀ z ∈ Ω, u z = 0 ↔ z ∈ AA γ δ p) (uone : ∀ z, HasK γ δ p z 1 → 0 ≤ u z) (w0 : ∀ z ∈ Ω, w z = 0 ↔ z ∈ CC γ δ q)
    (wz : ∀ z, HasK (hat δ) (hat γ) (-q) (sw z) 0 → w z ≤ 0) (wone : ∀ z, HasK (hat δ) (hat γ) (-q) (sw z) 1 → 0 ≤ w z) (uend : u (s₁, t) ≤ 0) :
    ∃ σ₁ σ₂, s₀ ≤ σ₁ ∧ σ₁ ≤ σ₂ ∧ σ₂ ≤ s₁ ∧ (∀ s ∈ Icc s₀ σ₁, w (s, t) ≤ 0) ∧ 0 ≤ u (σ₁, t) ∧ (∀ s ∈ Icc σ₁ σ₂, 0 ≤ w (s, t)) ∧ ∀ s ∈ Icc σ₂ s₁, u (s, t) ≤ 0 := by
  have H0 := S.H0
  obtain ⟨o1, o2, o3, o4, -⟩ := S.o
  have t1' : ∀ X ∈ Icc L R, h < f₁ X ∧ f₁ X < h + H := fun X hX => S.t₁ hX
  have tg' : ∀ X ∈ Icc L R, h < g X ∧ g X < h + H := fun X hX => S.tg hX
  obtain ⟨n1, n2⟩ := S.hC_far hx hx' t1'
  obtain ⟨m1, m2⟩ := S.hC_far hx hx' tg'
  -- the places `κ₁`, `κ₂` are near `x`
  have q1 : κ₁ < x + 3 * H := by by_contra! c; linarith [rate_CD S.l₃ S.l₁ (pt f₂ x) c]
  have q2 : x - 7 / 2 * H < κ₁ := by by_contra! c; linarith [rate_CD S.l₃ S.l₁ (pt f₂ x) c]
  have q3 : κ₂ < x + 3 * H := by by_contra! c; linarith [rate_CD S.l₃ S.lg (pt f₂ x) c]
  obtain ⟨σ₁, hσ₁, eσ₁⟩ := S.AD.exU (X := κ₁) ⟨by linarith, by linarith⟩
  obtain ⟨σ₂, hσ₂, eσ₂⟩ := S.AD.exM (X := κ₂) ⟨by linarith, by linarith⟩
  obtain ⟨σ, hσ, eσ⟩ := S.AD.exU (X := x + 13 / 4 * H) ⟨by linarith, by linarith⟩
  have i1 : s₀ < σ₁ := by
    by_contra! c; have := S.AD.mU.monotoneOn hσ₁ hs₀ c; simp only [eσ₁, es₀, pt_re] at this; linarith
  have i2 : σ₁ < σ := by
    by_contra! c; have := S.AD.mU.monotoneOn hσ hσ₁ c; simp only [eσ₁, eσ, pt_re] at this; linarith
  have i3 : σ₂ < s₁ := by
    by_contra! c; have := S.AD.mM.antitoneOn hs₁ hσ₂ c; simp only [eσ₂, es₁, pt_re] at this; linarith
  have i4 : b₁ < σ₂ := lt_of_le_of_ne hσ₂.1 fun c => by have := S.AD.l3; rw [c, eσ₂, pt_re] at this; linarith
  have offσ : ∀ s ∈ Ico s₀ s₁, ∀ r ∈ Icc t q, δ r ≠ γ s := off
  have cs : Continuous fun s : ℝ => (s, t) := by fun_prop
  have thr : ∀ s ∈ Icc s₀ s₁, h < (γ s).im ∧ (γ s).im < h + H := fun s hs => S.thin s ⟨by linarith [hs₀.1, hs.1], by linarith [hs.2, hs₁.2]⟩
  -- 𝒞 along the side
  have c1 : w (σ₁, t) = 0 := (w0 _ (hΩ _ ⟨i1.le, by linarith [hσ₁.2, hs₁.1]⟩)).2
    (S.mem_CC hx hx' ht e ⟨q2.le, q1.le⟩ eσ₁ (t1' _ ⟨by linarith, by linarith⟩) k1 (off _ ⟨i1.le, by linarith [hσ₁.2, hσ₂.1]⟩))
  have c2 : w (σ₂, t) = 0 := (w0 _ (hΩ _ ⟨by linarith [hσ₂.1, hs₀.2], i3.le⟩)).2
    (S.mem_CC hx hx' ht e ⟨by linarith, q3.le⟩ eσ₂ (tg' _ ⟨by linarith, by linarith⟩) k4 (off _ ⟨by linarith [hσ₂.1, hs₀.2], i3⟩))
  have nU : ∀ s ∈ Icc s₀ a₂, s ≠ σ₁ → (s, t) ∉ CC γ δ q := fun s hs ne => by
    have ms : s ∈ Icc a₁ a₂ := ⟨by linarith [hs₀.1, hs.1], hs.2⟩
    obtain ⟨p1, p2⟩ := S.AD.ptU ms
    have p3 := S.AD.mU.monotoneOn hs₀ ms hs.1
    simp only [es₀, pt_re] at p3
    refine S.not_CC hx hx' ht e (fun X => (S.h2 X).trans (S.h1 X).le) ⟨p3, p2.2⟩ p1 (t1' _ p2) S.l₁ (fun z => ne ?_) fun z => ?_
    · refine S.AD.mU.injOn ms hσ₁ ?_
      simp only [eσ₁, pt_re]
      rcases le_total (γ s).re κ₁ with c | c
      · linarith [rate_CD S.l₃ S.l₁ (pt f₂ x) c]
      · linarith [rate_CD S.l₃ S.l₁ (pt f₂ x) c]
    · have z1 := congrArg Complex.re z
      have z2 := congrArg Complex.im z
      simp only [pt_re, pt_im] at z1 z2
      rw [z1] at z2; linarith [S.h1 x, S.h2 x]
  have nM : ∀ s ∈ Ico b₁ σ₂, (s, t) ∉ CC γ δ q := fun s hs => by
    have ms : s ∈ Icc b₁ b₂ := ⟨hs.1, by linarith [hs.2, hσ₂.2]⟩
    obtain ⟨p1, p2⟩ := S.AD.ptM ms
    have p3 := S.AD.mM ms hσ₂ hs.2
    simp only [eσ₂, pt_re] at p3
    refine S.not_CC hx hx' ht e S.h2 ⟨by linarith, p2.2⟩ p1 (tg' _ p2) S.lg (fun z => ?_) fun z => ?_
    · linarith [rate_CD S.l₃ S.lg (pt f₂ x) p3.le]
    · have z1 := congrArg Complex.re z
      simp only [pt_re] at z1; linarith
  have nK : ∀ s ∈ Icc a₂ b₁, (s, t) ∉ CC γ δ q := fun s hs => by
    rintro ⟨-, r, hr, er⟩
    simp only at hr er
    obtain ⟨-, -, -, -, u1, u2, u3, u4⟩ := S.o
    have f1 := (S.far hx hx' (D := γ s) (thr s ⟨by linarith [hs₀.2, hs.1], by linarith [hs.2, hs₁.1]⟩) (by linarith [S.AD.cap s hs])).2
    rw [← e, ← er] at f1
    linarith [(S.thin' r ⟨by linarith [ht.1, hr.1], hr.2⟩).1]
  refine ⟨σ₁, σ₂, i1.le, by linarith [hσ₁.2], i3.le, fun s hs => ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rcases hs.2.eq_or_lt with c | c
    · rw [c, c1]
    · refine keep_neg (u := fun s => w (s, t)) (S := Ico s₀ σ₁) isPreconnected_Ico (cw.comp cs.continuousOn fun s hs => hΩ s ⟨hs.1, by linarith [hs.2, hσ₁.2, hs₁.1]⟩) (fun s hs => ?_) (a := s₀) ⟨le_rfl, i1⟩ ?_ s ⟨hs.1, c⟩
      · exact fun z => nU s ⟨hs.1, by linarith [hs.2, hσ₁.2]⟩ (by linarith [hs.2] : s < σ₁).ne ((w0 _ (hΩ s ⟨hs.1, by linarith [hs.2, hσ₁.2, hs₁.1]⟩)).1 z)
      · exact wz _ (S.C_zero hx hx' ht e hs₀ es₀ (off _ ⟨le_rfl, by linarith [hs₀.2]⟩) S.AD.cont)
  · refine keep_pos (u := fun s => u (s, t)) (S := Icc σ₁ σ) isPreconnected_Icc (cu.comp cs.continuousOn fun s hs => hΩ s ⟨by linarith [hs.1], by linarith [hs.2, hσ.2, hs₁.1]⟩) (fun s hs z => ?_) (a := σ) ⟨i2.le, le_rfl⟩ (uone _ (S.A_one hx hx' e hσ eσ)) σ₁ ⟨le_rfl, i2.le⟩
    have ms : s ∈ Icc a₁ a₂ := ⟨by linarith [hσ₁.1, hs.1], by linarith [hs.2, hσ.2]⟩
    obtain ⟨p1, p2⟩ := S.AD.ptU ms
    have p3 := S.AD.mU.monotoneOn hσ₁ ms hs.1
    simp only [eσ₁, pt_re] at p3
    exact S.not_AA hx hx' e ⟨by linarith [ms.1], by linarith [ms.2]⟩ ⟨by linarith, p2.2⟩ p1 (t1' _ p2) (by linarith [rate_AD S.l₁ S.l₁ (pt f₂ x) p3] : 0 < hA f₁ (pt f₁ (γ s).re) (pt f₂ x)).ne' (Or.inl ms)
      ((u0 _ (hΩ s ⟨by linarith [hs.1], by linarith [hs.2, hσ.2, hs₁.1]⟩)).1 z)
  · rcases hs.1.eq_or_lt with c | c
    · rw [← c, c1]
    rcases hs.2.eq_or_lt with c' | c'
    · rw [c', c2]
    refine keep_pos (u := fun s => w (s, t)) (S := Ioo σ₁ σ₂) isPreconnected_Ioo (cw.comp cs.continuousOn fun s hs => hΩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (fun s hs z => ?_) (a := σ) ⟨i2, by linarith [hσ.2]⟩ (wone _ (S.C_one hx hx' ht e eσ)) s ⟨c, c'⟩
    have z' := (w0 _ (hΩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1 z
    rcases le_total s a₂ with d | d
    · exact nU s ⟨by linarith [hs.1], d⟩ hs.1.ne' z'
    rcases le_or_gt b₁ s with d' | d'
    · exact nM s ⟨d', hs.2⟩ z'
    · exact nK s ⟨d, d'.le⟩ z'
  · refine keep_neg (u := fun s => u (s, t)) (S := Icc σ₂ s₁) isPreconnected_Icc (cu.comp cs.continuousOn fun s hs => hΩ s ⟨by linarith [hs.1, hσ₂.1, hs₀.2], hs.2⟩) (fun s hs z => ?_) (a := s₁) ⟨i3.le, le_rfl⟩ uend s hs
    have ms : s ∈ Icc b₁ b₂ := ⟨by linarith [hσ₂.1, hs.1], by linarith [hs.2, hs₁.2]⟩
    obtain ⟨p1, p2⟩ := S.AD.ptM ms
    have p3 := S.AD.mM.antitoneOn hσ₂ ms hs.1
    have p4 := S.AD.mM.antitoneOn ms hs₁ hs.2
    simp only [eσ₂, pt_re] at p3
    simp only [es₁, pt_re] at p4
    exact S.not_AA hx hx' e ⟨by linarith [ms.1], ms.2⟩ ⟨by linarith, p2.2⟩ p1 (tg' _ p2) (by linarith [rate_AD S.l₁ S.lg (pt f₂ x) p3] : hA f₁ (pt g (γ s).re) (pt f₂ x) < 0).ne (Or.inr rfl)
      ((u0 _ (hΩ s ⟨by linarith [hs.1, hσ₂.1, hs₀.2], hs.2⟩)).1 z)

end Side

end Arcs

/-! ## From the words to the area, for graphs -/

section Final

variable {γ δ : ℝ → ℂ} {L R H h : ℝ} {f g f₁ f₂ f₃ : ℝ → ℝ} {p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q x t : ℝ}

/-- **What is left of the curve after Part 4**, as a statement on four graphs `f₁ > g ≥ f₂ > f₃` over `[L, R]` in a strip of height `H`: words that are interleaved do not occur (`T`), and no square has `A` on `f₁`, `C` on `f₃`, `B` on `f₂` over the middle part, and `D` on `f₁` (`N₁`) or on `g` (`N₂`). -/
structure Words (L R H h : ℝ) (f₁ g f₂ f₃ : ℝ → ℝ) : Prop where
  H0 : 0 < H
  l₁ : Lp f₁
  lg : Lp g
  l₂ : Lp f₂
  l₃ : Lp f₃
  h1 : ∀ x, g x < f₁ x
  h2 : ∀ x, f₂ x ≤ g x
  h3 : ∀ x, f₃ x < f₂ x
  t₁ : ∀ X ∈ Icc L R, h < f₁ X ∧ f₁ X < h + H
  tg : ∀ X ∈ Icc L R, h < g X ∧ g X < h + H
  t₂ : ∀ X ∈ Icc L R, h < f₂ X ∧ f₂ X < h + H
  t₃ : ∀ X ∈ Icc L R, h < f₃ X ∧ f₃ X < h + H
  T : ∀ x ∈ Ioo (L + 7 / 2 * H) (R - 7 / 2 * H), ∀ κ₁ κ₂, hC f₃ (pt f₁ κ₁) (pt f₂ x) = 0 → 0 < hA f₁ (pt f₁ κ₁) (pt f₂ x) → x < κ₂ → hC f₃ (pt g κ₂) (pt f₂ x) = 0 → ¬ hA f₁ (pt g κ₂) (pt f₂ x) < 0
  N₁ : ∀ x ∈ Ioo (L + 7 / 2 * H) (R - 7 / 2 * H), ∀ X ∈ Ioo (x - 7 / 2 * H) (x + 3 * H), hA f₁ (pt f₁ X) (pt f₂ x) = 0 → hC f₃ (pt f₁ X) (pt f₂ x) ≠ 0
  N₂ : ∀ x ∈ Ioo (L + 7 / 2 * H) (R - 7 / 2 * H), ∀ X ∈ Ioo (x - 7 / 2 * H) (x + 3 * H), hA f₁ (pt g X) (pt f₂ x) = 0 → hC f₃ (pt g X) (pt f₂ x) ≠ 0

/-- Signs at far pairs, from the heights alone. -/
lemma far_signs (_ : 0 < H) {k f : ℝ → ℝ} (tk : ∀ X ∈ Icc L R, h < k X ∧ k X < h + H) (tf : ∀ X ∈ Icc L R, h < f X ∧ f X < h + H) (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (t₂ : h < f₂ x ∧ f₂ x < h + H) :
    (hC f (pt k (x + 3 * H)) (pt f₂ x) < 0 ∧ 0 < hC f (pt k (x - 7 / 2 * H)) (pt f₂ x)) ∧ 0 < hA f (pt k (x + 3 * H)) (pt f₂ x) ∧ hA f (pt k (x - 7 / 2 * H)) (pt f₂ x) < 0 := by
  obtain ⟨b1, b2⟩ := t₂
  obtain ⟨d1, d2⟩ := tk (x + 3 * H) ⟨by linarith, by linarith⟩
  obtain ⟨d3, d4⟩ := tk (x - 7 / 2 * H) ⟨by linarith, by linarith⟩
  simp only [hC, hA, cC_eq, cA_eq, pt_re, pt_im]
  obtain ⟨v1, v2⟩ := tf ((x + 3 * H + x + k (x + 3 * H) - f₂ x) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨v3, v4⟩ := tf ((x - 7 / 2 * H + x + k (x - 7 / 2 * H) - f₂ x) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨v5, v6⟩ := tf ((x + 3 * H + x - k (x + 3 * H) + f₂ x) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨v7, v8⟩ := tf ((x - 7 / 2 * H + x - k (x - 7 / 2 * H) + f₂ x) / 2) ⟨by linarith, by linarith⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A zero of `h_A` or `h_C` lies near `x`. -/
lemma near_A {k : ℝ → ℝ} (hf : Lp f) (hk : Lp k) {B : ℂ} {X lo hi : ℝ} (h0 : hA f (pt k X) B = 0) (h1 : hA f (pt k lo) B < 0) (h2 : 0 < hA f (pt k hi) B) : X ∈ Ioo lo hi := by
  constructor
  · by_contra! c; linarith [rate_AD hf hk B c]
  · by_contra! c; linarith [rate_AD hf hk B c]
lemma near_C {k : ℝ → ℝ} (hf : Lp f) (hk : Lp k) {B : ℂ} {X lo hi : ℝ} (h0 : hC f (pt k X) B = 0) (h1 : 0 < hC f (pt k lo) B) (h2 : hC f (pt k hi) B < 0) : X ∈ Ioo lo hi := by
  constructor
  · by_contra! c; linarith [rate_CD hf hk B c]
  · by_contra! c; linarith [rate_CD hf hk B c]

/-- The moving square as functions of `x`, and its continuity. -/
lemma mov_fun (l₁ : Lp f₁) (l₂ : Lp f₂) : ∃ α P Q : ℝ → ℝ, (∀ x, Mov f₁ f₂ x (α x) (P x) (Q x)) ∧ Continuous P ∧ Continuous Q := by
  choose z hz using fun x => (mov_exists_unique l₁ l₂ x).exists
  refine ⟨fun x => (z x).1, fun x => (z x).2.1, fun x => (z x).2.2, hz, ?_, ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; push_cast
    linarith [((hz y).diff l₁ l₂ (hz x)).1, abs_nonneg (x - y)]
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; push_cast
    linarith [((hz y).diff l₁ l₂ (hz x)).2.1, abs_nonneg (x - y)]

variable (W : Words L R H h f₁ g f₂ f₃)
include W

/-- Where the corners of the moving square are. -/
lemma Words.place (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) {α P Q : ℝ} (m : Mov f₁ f₂ x α P Q) : α + P ∈ Ioo (x - 7 / 2 * H) (x + 3 * H) ∧ 0 < P ∧ P < H := by
  have H0 := W.H0
  have B := W.t₂ x ⟨by linarith, by linarith⟩
  have s := (far_signs H0 W.t₁ W.t₁ hx hx' B).2
  have n := near_A W.l₁ W.l₁ m.hA_eq s.2 s.1
  have p0 := m.p_pos W.l₁ W.l₂ fun x => (W.h2 x).trans_lt (W.h1 x)
  have D := W.t₁ (α + P) ⟨by linarith [n.1], by linarith [n.2]⟩
  have e1 := m.hx; have e2 := m.hB; have e3 := m.hD
  have e : α = (α + P + x - f₁ (α + P) + f₂ x) / 2 := by linarith
  have A := W.t₁ α ⟨by linarith [n.1, D.1, D.2, B.1, B.2], by linarith [n.2, D.1, D.2, B.1, B.2]⟩
  exact ⟨n, p0, by linarith [A.2, B.1]⟩

/-- **One word decides all.** If word (iii) is A-first at one place, then for every place `x` and every `D` on the second run to the right of `x` with `C` on `V` the corner `A` is above `U`. -/
lemma Words.all_A {α P Q : ℝ → ℝ} (m : ∀ x, Mov f₁ f₂ x (α x) (P x) (Q x)) (cP : Continuous P) (cQ : Continuous Q) {y : ℝ} (hy : y ∈ Ioo (L + 7 / 2 * H) (R - 7 / 2 * H)) (h0 : 0 < f₂ y + Q y - f₃ (y + P y)) :
    ∀ x ∈ Ioo (L + 7 / 2 * H) (R - 7 / 2 * H), ∀ κ, x < κ → hC f₃ (pt g κ) (pt f₂ x) = 0 → 0 < hA f₁ (pt g κ) (pt f₂ x) := fun x hx κ xκ hκ => by
  have H0 := W.H0
  have c₂ := W.l₂.continuous
  have c₃ := W.l₃.continuous
  have pos := keep_pos (u := fun x => f₂ x + Q x - f₃ (x + P x)) (S := Ioo (L + 7 / 2 * H) (R - 7 / 2 * H)) isPreconnected_Ioo (by fun_prop) (fun x hx => by
    have := W.N₁ x hx _ (W.place hx.1.le hx.2.le (m x)).1 (m x).hA_eq
    rwa [(m x).hC_eq] at this) hy h0.le x hx
  have pos' : 0 < hC f₃ (pt f₁ (α x + P x)) (pt f₂ x) :=
    lt_of_le_of_ne (by rw [(m x).hC_eq]; exact pos) (W.N₁ x hx _ (W.place hx.1.le hx.2.le (m x)).1 (m x).hA_eq).symm
  obtain ⟨a, c, ua, dc, -⟩ := word_U W.l₁ W.l₂ W.l₃ (fun x => (W.h2 x).trans_lt (W.h1 x)) W.h3 x
  have ac : α x + P x < c := dc.of_pos pos'
  have kc : 0 < hA f₁ (pt f₁ c) (pt f₂ x) := by
    have := rate_AD W.l₁ W.l₁ (pt f₂ x) ac.le
    rw [(m x).hA_eq] at this; linarith
  have B := W.t₂ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have s := (far_signs H0 W.tg W.t₃ hx.1.le hx.2.le B).1
  have n := near_C W.l₃ W.lg hκ s.2 s.1
  have k1 := W.T x hx c κ dc.1 kc xκ hκ
  exact lt_of_le_of_ne (not_lt.1 k1) fun z => W.N₂ x hx κ n z.symm hκ

/-- If word (iii) is C-first at all places, the second gap is light. -/
lemma Words.light {α P Q : ℝ → ℝ} (m : ∀ x, Mov f₁ f₂ x (α x) (P x) (Q x)) {x₁ x₂ : ℝ} (hx₁ : L + 7 / 2 * H ≤ x₁) (hx₂ : x₂ ≤ R - 7 / 2 * H) (h12 : x₁ + H ≤ x₂) (h0 : ∀ x ∈ Icc x₁ x₂, f₂ x + Q x - f₃ (x + P x) ≤ 0) :
    (∫ t in (x₁ + H)..x₂, (f₂ t - f₃ t)) < 81 / 128 * H ^ 2 := by
  have H0 := W.H0
  have c₂ := W.l₂.continuous
  have c₃ := W.l₃.continuous
  have A := (area_light W.l₁ W.l₂ W.l₃ (fun x => (W.h2 x).trans_lt (W.h1 x)) (by linarith : x₁ ≤ x₂) (fun x _ => m x) fun x hx => by linarith [h0 x hx]).2
  have p1 := (W.place hx₁ (by linarith) (m x₁)).2
  have p2 := (W.place (by linarith) hx₂ (m x₂)).2
  have mono : (∫ t in (x₁ + H)..x₂, (f₂ t - f₃ t)) ≤ ∫ t in (x₁ + P x₁)..(x₂ + P x₂), (f₂ t - f₃ t) :=
    intervalIntegral.integral_mono_interval (by linarith) h12 (by linarith) (Eventually.of_forall fun t => by simp only [Pi.zero_apply]; linarith [W.h3 t]) ((c₂.sub c₃).intervalIntegrable _ _)
  have : P x₁ ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ p1.1.le p1.2.le 2
  linarith

omit W in
/-- **The end of the proof, for graphs.** `W` holds, and it holds after the half turn. Then one of the two outer gaps is light. -/
theorem light_or_light (W : Words L R H h f₁ g f₂ f₃) (W' : Words (-R) (-L) H (-h - H) (turn f₃) (turn f₂) (turn g) (turn f₁)) {x₁ x₂ : ℝ} (hx₁ : L + 4 * H ≤ x₁) (hx₂ : x₂ ≤ R - 4 * H) :
    (∫ t in x₁..(x₂ - H), (f₁ t - g t)) < 81 / 128 * H ^ 2 ∨ (∫ t in (x₁ + H)..x₂, (f₂ t - f₃ t)) < 81 / 128 * H ^ 2 := by
  have H0 := W.H0
  have c₂ := W.l₂.continuous
  have c₃ := W.l₃.continuous
  have H2 : 0 < H ^ 2 := by positivity
  rcases le_or_gt x₂ (x₁ + H) with sh | sh
  · right
    rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => f₂ t - f₃ t) sh fun t _ => by linarith [W.h3 t]
    linarith
  rcases le_or_gt x₂ (x₁ + 3 / 2 * H) with sh' | sh'
  · right
    have := intervalIntegral.integral_mono_on (μ := volume) sh.le ((c₂.sub c₃).intervalIntegrable _ _) (continuous_const (y := H).intervalIntegrable _ _) fun t ht => by
      have a := W.t₂ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have b := W.t₃ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      show f₂ t - f₃ t ≤ H
      linarith [a.2, b.1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, Pi.sub_apply] at this
    nlinarith
  obtain ⟨α, P, Q, m, cP, cQ⟩ := mov_fun W.l₁ W.l₂
  obtain ⟨α', P', Q', m', cP', cQ'⟩ := mov_fun W'.l₁ W'.l₂
  by_cases C1 : ∀ x ∈ Icc x₁ x₂, f₂ x + Q x - f₃ (x + P x) ≤ 0
  · exact Or.inr (W.light m (by linarith) (by linarith) sh.le C1)
  by_cases C2 : ∀ x ∈ Icc (-x₂) (-x₁), turn g x + Q' x - turn f₁ (x + P' x) ≤ 0
  · left
    have := W'.light m' (by linarith) (by linarith) (by linarith) C2
    rw [show (fun t => turn g t - turn f₁ t) = fun t => (fun s => f₁ s - g s) (-t) from funext fun t => by simp only [turn]; ring, intervalIntegral.integral_comp_neg fun s => f₁ s - g s] at this
    rwa [neg_neg, show -(-x₂ + H) = x₂ - H by ring] at this
  exfalso
  push Not at C1 C2
  obtain ⟨y, hy, hy0⟩ := C1
  obtain ⟨y', hy', hy0'⟩ := C2
  have F := W.all_A m cP cQ (y := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy0 x₁ ⟨by linarith, by linarith⟩
  have F' := W'.all_A m' cP' cQ' (y := y') ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ hy0'
  -- `B = m` over `x₁`, `D` on the second run: `A` crosses `U` at `a`, `C` crosses `V` at `c`
  have B := W.t₂ x₁ ⟨by linarith, by linarith⟩
  obtain ⟨a, ua⟩ := up_exists (hA_cont W.l₁ W.lg (pt f₂ x₁)) fun X Y h => rate_AD W.l₁ W.lg _ h
  obtain ⟨c, dc⟩ := down_exists (hC_cont W.l₃ W.lg (pt f₂ x₁)) fun X Y h => rate_CD W.l₃ W.lg _ h
  have xa : x₁ < a := ua.of_neg (by
    simp only [hA, cA_eq, pt_re, pt_im]
    have := abs_le.1 (W.l₁ ((x₁ + x₁ - g x₁ + f₂ x₁) / 2) x₁)
    rw [abs_of_nonpos (by linarith [W.h2 x₁])] at this
    linarith [W.h1 x₁, W.h2 x₁])
  have xc : x₁ < c := dc.of_pos (by
    simp only [hC, cC_eq, pt_re, pt_im]
    have := abs_le.1 (W.l₃ ((x₁ + x₁ + g x₁ - f₂ x₁) / 2) x₁)
    rw [abs_of_nonneg (by linarith [W.h2 x₁])] at this
    linarith [W.h3 x₁, W.h2 x₁])
  have ac : a < c := ua.of_pos (F c xc dc.1)
  have pa : 0 < hC f₃ (pt g a) (pt f₂ x₁) := dc.2.1 a ac
  have s := (far_signs H0 W.tg W.t₁ (by linarith : L + 7 / 2 * H ≤ x₁) (by linarith) B).2
  have n := near_A W.l₁ W.lg ua.1 s.2 s.1
  have aR : a < R - 7 / 2 * H := by
    have G := W.tg a ⟨by linarith [n.1], by linarith [n.2]⟩
    have z := ua.1
    simp only [hA, cA_eq, pt_re, pt_im] at z
    have A := W.t₁ ((a + x₁ - g a + f₂ x₁) / 2) ⟨by linarith [n.1, G.1, G.2, B.1, B.2], by linarith [n.2, G.1, G.2, B.1, B.2]⟩
    linarith [A.2, G.1, B.1]
  -- the same pair after the half turn
  have k := F' (-a) ⟨by linarith, by linarith⟩ (-x₁) (by linarith) (by rw [turn_pt, turn_pt, turn_hC]; linarith [ua.1])
  rw [turn_pt, turn_pt, turn_hA] at k
  linarith

end Final

/-! ## The squares given by interleaved words -/

section Theorems

variable {γ δ : ℝ → ℂ} {L R H h : ℝ} {f g f₁ f₂ f₃ : ℝ → ℝ} {p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q x t : ℝ}

/-- In a strip of height `H` a point of the side `AB` is less than `H` away from `B` in the direction of the strip. So no artificial ends are needed. -/
lemma side_near {D B G : ℂ} (hD : h < D.im ∧ D.im < h + H) (hB : h < B.im ∧ B.im < h + H) (hG : h < G.im ∧ G.im < h + H) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (e : G = cA D B + c * (B - cA D B)) : B.re - H < G.re ∧ G.re < B.re + H := by
  have r1 := congrArg Complex.re e
  have r2 := congrArg Complex.im e
  rw [cA_eq] at r1 r2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at r1 r2
  have k : G.re - B.re = G.im - (c * B.im + (1 - c) * D.im) := by rw [r1, r2]; ring
  have m1 := mul_nonneg c0 (sub_nonneg.2 hB.1.le)
  have m2 := mul_nonneg c0 (sub_nonneg.2 hB.2.le)
  have m3 := mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hD.1.le)
  have m4 := mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hD.2.le)
  constructor <;> nlinarith [hG.1, hG.2]

/-- A square in a strip of height `H` has side `< H`. -/
lemma side_lt {D B : ℂ} (hD : h < D.im ∧ D.im < h + H) (hB : h < B.im ∧ B.im < h + H) (hA' : h < (cA D B).im ∧ (cA D B).im < h + H) (hC' : h < (cC D B).im ∧ (cC D B).im < h + H) : ‖D - cA D B‖ < H := by
  have H0 : 0 < H := by linarith [hD.1, hD.2]
  rw [cA_eq] at hA' ⊢
  rw [cC_eq] at hC'
  simp only at hA' hC'
  have u1 : |D.re - B.re| < H := by rw [abs_lt]; constructor <;> linarith [hA'.1, hA'.2, hC'.1, hC'.2]
  have v1 : |D.im - B.im| < H := by rw [abs_lt]; constructor <;> linarith [hD.1, hD.2, hB.1, hB.2]
  have u2 := sq_lt_sq' (abs_lt.1 u1).1 (abs_lt.1 u1).2
  have v2 := sq_lt_sq' (abs_lt.1 v1).1 (abs_lt.1 v1).2
  rw [← abs_of_pos H0, ← abs_norm, ← sq_lt_sq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

/-- The half turn of the common setting. -/
lemma Setup.half (S : Setup γ δ L R H h f₁ g f₂ f₃ p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q) :
    Setup (hat δ) (hat γ) (-R) (-L) H (-h - H) (turn f₃) (turn f₂) (turn g) (turn f₁) (-q) (-c₂) (-c₁) (-e₂) (-e₁) (-b₂) (-b₁) (-a₂) (-a₁) (-p) where
  H0 := S.H0
  AD := S.AB
  AB := by
    have tt : ∀ f : ℝ → ℝ, turn (turn f) = f := fun f => funext fun x => by simp [turn]
    simpa only [hat_hat, tt, neg_neg] using S.AD
  l₁ := turn_Lp S.l₃
  lg := turn_Lp S.l₂
  l₂ := turn_Lp S.lg
  l₃ := turn_Lp S.l₁
  h1 x := by simp only [turn]; linarith [S.h3 (-x)]
  h2 x := by simp only [turn]; linarith [S.h2 (-x)]
  h3 x := by simp only [turn]; linarith [S.h1 (-x)]
  thin r hr := by
    have := S.thin' (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp only [hat, Complex.neg_im]; constructor <;> linarith [this.1, this.2]
  thin' r hr := by
    have := S.thin (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp only [hat, Complex.neg_im]; constructor <;> linarith [this.1, this.2]
  beg' r hr := by
    have := S.fin (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp only [hat, Complex.neg_re, neg_neg]; linarith
  fin r hr := by
    have := S.beg' (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp only [hat, Complex.neg_re, neg_neg]; linarith

lemma mem_AA_turn {z : ℝ × ℝ} : z ∈ AA (hat δ) (hat γ) (-q) ↔ sw z ∈ CC γ δ q := by rw [mem_CC, sw_sw]
lemma mem_CC_turn {z : ℝ × ℝ} : z ∈ CC (hat δ) (hat γ) (-p) ↔ sw z ∈ AA γ δ p := by rw [mem_CC, hat_hat, hat_hat, neg_neg]

/-- A route function for `C`. -/
lemma route_C {Ω Ω' : Set (ℝ × ℝ)} (G : Good (hat δ) (hat γ) (-q) Ω') (hΩ : ∀ z ∈ Ω, sw z ∈ Ω') : ∃ w : ℝ × ℝ → ℝ, ContinuousOn w Ω ∧ (∀ z ∈ Ω, w z = 0 ↔ z ∈ CC γ δ q)
    ∧ (∀ z, HasK (hat δ) (hat γ) (-q) (sw z) 0 → w z ≤ 0) ∧ ∀ z, HasK (hat δ) (hat γ) (-q) (sw z) 1 → 0 ≤ w z := by
  obtain ⟨w, cw, w0, -, w1, w2⟩ := G.route
  exact ⟨fun z => w (sw z), cw.comp sw_cont.continuousOn hΩ, fun z hz => (w0 _ (hΩ z hz)).trans mem_CC.symm, fun z => w1 _, fun z => w2 _⟩

section Two
variable (S : Setup γ δ L R H h f₁ g f₂ f₃ p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q)
include S

/-- **Interleaved words give a square, two arcs.** The run of `B` goes on (backwards from `e₁`) to a point that is by `H` further out than the cap of `γ`; there it is arbitrary. No regularity. -/
theorem Setup.turn_two {t₀ : ℝ} (ht₀ : t₀ ≤ e₁) (hR : ∀ r ∈ Icc t₀ e₁, R ≤ (δ r).re) (hth : ∀ r ∈ Icc t₀ e₁, h < (δ r).im ∧ (δ r).im < h + H) (hfar : ∀ r ∈ Icc a₂ b₁, (γ r).re + H ≤ (δ t₀).re)
    (dis : ∀ r ∈ Icc p b₂, ∀ r' ∈ Icc t₀ q, γ r ≠ δ r') (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) {κ₁ κ₂ : ℝ}
    (k1 : hC f₃ (pt f₁ κ₁) (pt f₂ x) = 0) (k2 : 0 < hA f₁ (pt f₁ κ₁) (pt f₂ x)) (k3 : x < κ₂) (k4 : hC f₃ (pt g κ₂) (pt f₂ x) = 0) (k5 : hA f₁ (pt g κ₂) (pt f₂ x) < 0) :
    ∃ z : ℝ × ℝ, z.1 ∈ Icc p b₂ ∧ z.2 ∈ Icc t₀ q ∧ z ∈ AA γ δ p ∧ z ∈ CC γ δ q := by
  have H0 := S.H0
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := S.o
  obtain ⟨t₁, ht₁, et₁⟩ := S.exM' (X := x) ⟨by linarith, by linarith⟩
  obtain ⟨s₀, hs₀, es₀⟩ := S.AD.exU (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
  obtain ⟨s₁, hs₁, es₁⟩ := S.AD.exM (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
  have t01 : t₀ ≤ t₁ := ht₀.trans ht₁.1
  have s01 : s₀ ≤ s₁ := by linarith [hs₀.2, hs₁.1]
  -- `B` is not to the left of `m`
  have Bre : ∀ r ∈ Icc t₀ t₁, x ≤ (δ r).re := fun r hr => by
    rcases le_total r e₁ with c | c
    · linarith [hR r ⟨hr.1, c⟩]
    · have := S.AB.mM.antitoneOn (a := -t₁) (b := -r) ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ ⟨by linarith [hr.2, ht₁.2], by linarith⟩ (by linarith [hr.2])
      simp only [hat, neg_neg, Complex.neg_re, et₁, pt_re] at this
      linarith
  have Bim : ∀ r ∈ Icc t₀ q, h < (δ r).im ∧ (δ r).im < h + H := fun r hr => by
    rcases le_total r e₁ with c | c
    · exact hth r ⟨hr.1, c⟩
    · exact S.thin' r ⟨c, hr.2⟩
  -- `D` is not further out than the cap
  have Dre : ∀ r ∈ Icc p s₁, (γ r).re + H ≤ (δ t₀).re := fun r hr => by
    have k := hfar a₂ ⟨le_rfl, o3⟩
    rw [S.AD.l2] at k
    rcases le_total r a₁ with c | c
    · linarith [S.AD.pre r ⟨hr.1, c⟩]
    rcases le_total r a₂ with c' | c'
    · linarith [(S.AD.ptU ⟨c, c'⟩).2.2]
    rcases le_total r b₁ with c'' | c''
    · exact hfar r ⟨c', c''⟩
    · linarith [(S.AD.ptM ⟨c'', hr.2.trans hs₁.2⟩).2.2]
  have Dre' : ∀ r ∈ Icc s₀ s₁, (γ r).re + H ≤ (δ q).re := fun r hr => by
    have k := S.fin'
    rcases le_total r a₂ with c' | c'
    · linarith [(S.AD.ptU ⟨by linarith [hs₀.1, hr.1], c'⟩).2.2]
    rcases le_total r b₁ with c'' | c''
    · exact S.fin r ⟨c', c''⟩
    · linarith [(S.AD.ptM ⟨c'', hr.2.trans hs₁.2⟩).2.2]
  have Dim : ∀ r ∈ Icc p s₁, h < (γ r).im ∧ (γ r).im < h + H := fun r hr => S.thin r ⟨hr.1, hr.2.trans hs₁.2⟩
  have ps₀ : p ≤ s₀ := o1.trans hs₀.1
  have beg := S.beg
  have GA : Good γ δ p (Icc s₀ s₁ ×ˢ Icc t₀ t₁) := good_two S.AD.cont (by have := hat_cont S.AB.cont; rwa [hat_hat] at this) (fun z hz => ps₀.trans hz.1.1)
    (fun z hz r hr => dis r ⟨hr.1, hr.2.trans (hz.1.2.trans hs₁.2)⟩ _ ⟨hz.2.1, by linarith [hz.2.2, ht₁.2]⟩) (fun z hz c c0 c1 er => by
      have := (side_near (Dim _ ⟨ps₀.trans hz.1.1, hz.1.2⟩) (Bim _ ⟨hz.2.1, by linarith [hz.2.2, ht₁.2]⟩) (Dim p ⟨le_rfl, ps₀.trans s01⟩) c0 c1 er).1
      linarith [Bre _ hz.2])
  have GC : Good (hat δ) (hat γ) (-q) (Icc (-t₁) (-t₀) ×ˢ Icc (-s₁) (-s₀)) := good_two S.AB.cont (hat_cont S.AD.cont) (fun z hz => by linarith [hz.1.1, ht₁.2])
    (fun z hz r hr e => dis (-z.2) ⟨by linarith [hz.2.2], by linarith [hz.2.1, hs₁.2]⟩ (-r) ⟨by linarith [hr.2, hz.1.2], by linarith [hr.1]⟩ (neg_inj.1 e).symm) (fun z hz c c0 c1 er => by
      have n : ∀ {v : ℂ}, (h < v.im ∧ v.im < h + H) → (-h - H < (-v).im ∧ (-v).im < -h - H + H) := fun hv => by rw [Complex.neg_im]; constructor <;> linarith [hv.1, hv.2]
      have := (side_near (h := -h - H) (H := H) (n (Bim (-z.1) ⟨by linarith [hz.1.2], by linarith [hz.1.1, ht₁.2]⟩)) (n (Dim (-z.2) ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩)) (n (Bim (- -q) (by rw [neg_neg]; exact ⟨by linarith, le_rfl⟩))) c0 c1 er).1
      simp only [neg_neg, Complex.neg_re] at this
      linarith [Dre' (-z.2) ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩])
  obtain ⟨u, cu, u0, -, uz, uone⟩ := GA.route
  obtain ⟨w, cw, w0, wz, wone⟩ := route_C (Ω := Icc s₀ s₁ ×ˢ Icc t₀ t₁) GC fun z hz => ⟨⟨by simp only [sw]; linarith [hz.2.2], by simp only [sw]; linarith [hz.2.1]⟩, ⟨by simp only [sw]; linarith [hz.1.2], by simp only [sw]; linarith [hz.1.1]⟩⟩
  -- the three other sides
  have u3 : ∀ r ∈ Icc t₀ t₁, u (s₀, r) ≤ 0 := fun r hr => by
    refine uz _ (S.A_zero hs₀ ?_ ?_)
    · rw [es₀, pt_re]; linarith [Bre r hr]
    · have b := Bim r ⟨hr.1, by linarith [hr.2, ht₁.2]⟩
      have d := S.t₁ (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
      rw [es₀, cA_eq]; simp only [pt_re, pt_im]; linarith [Bre r hr, b.1, d.2]
  have u4 : ∀ s ∈ Icc s₀ s₁, u (s, t₀) ≤ 0 := by
    refine keep_neg (u := fun s => u (s, t₀)) isPreconnected_Icc (cu.comp (by fun_prop) fun s hs => ⟨hs, le_rfl, t01⟩) (fun s hs z => ?_) (a := s₀) ⟨le_rfl, s01⟩ (u3 t₀ ⟨le_rfl, t01⟩)
    obtain ⟨-, r, hr, er⟩ := (u0 _ ⟨hs, le_rfl, t01⟩).1 z
    simp only at hr er
    have := (side_near (Dim s ⟨ps₀.trans hs.1, hs.2⟩) (Bim t₀ ⟨le_rfl, by linarith⟩) (Dim r ⟨hr.1, hr.2.trans hs.2⟩) (c := 0) le_rfl zero_le_one (by rw [er]; simp)).1
    linarith [Dre r ⟨hr.1, hr.2.trans hs.2⟩]
  have u5 : ∀ r ∈ Icc t₀ t₁, u (s₁, r) ≤ 0 := by
    refine keep_neg (u := fun r => u (s₁, r)) isPreconnected_Icc (cu.comp (by fun_prop) fun s hs => ⟨⟨s01, le_rfl⟩, hs⟩) (fun r hr z => ?_) (a := t₀) ⟨le_rfl, t01⟩ (u4 s₁ ⟨s01, le_rfl⟩)
    obtain ⟨-, r', hr', er⟩ := (u0 _ ⟨⟨s01, le_rfl⟩, hr⟩).1 z
    simp only at hr' er
    have A := Dim r' hr'
    have b := Bim r ⟨hr.1, by linarith [hr.2, ht₁.2]⟩
    have d := S.tg (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
    rw [er, es₁, cA_eq] at A
    simp only [pt_re, pt_im] at A
    linarith [Bre r hr, A.1, b.2, d.2]
  obtain ⟨σ₁, σ₂, i1, i2, i3, w1, u1, w2, u2⟩ := S.side hx hx' ht₁ et₁ k1 k2 k3 k4 k5 hs₀ es₀ hs₁ es₁ le_rfl (by linarith)
    (fun s hs r hr e => dis s ⟨by linarith [hs.1], by linarith [hs.2, hs₁.2]⟩ r ⟨by linarith [hr.1], hr.2⟩ e.symm) (Ω := Icc s₀ s₁ ×ˢ Icc t₀ t₁) (fun s hs => ⟨hs, t01, le_rfl⟩) cu cw u0 uone w0 wz wone (u5 t₁ ⟨t01, le_rfl⟩)
  obtain ⟨z, hz, z1, z2⟩ := cross_rect i1 i2 i3 t01 cu cw w1 u1 w2 u2 u3 u4 u5
  exact ⟨z, ⟨ps₀.trans hz.1.1, hz.1.2.trans hs₁.2⟩, ⟨hz.2.1, by linarith [hz.2.2, ht₁.2]⟩, (u0 z hz).1 z1, (w0 z hz).1 z2⟩

/-- A pair with `A` on the graph of `f₁` is in `𝒜`. -/
lemma Setup.mem_AA (hx : L + 7 / 2 * H ≤ x) (hx' : x ≤ R - 7 / 2 * H) (e : δ t = pt f₂ x) {k : ℝ → ℝ} {s X : ℝ} (hX : X ∈ Icc (x - 7 / 2 * H) (x + 3 * H)) (es : γ s = pt k X) (hk : h < k X ∧ k X < h + H)
    (hU : (s ∈ Icc a₁ a₂ ∧ k = f₁) ∨ b₁ ≤ s) (hA0 : hA f₁ (pt k X) (pt f₂ x) = 0) (off : Off γ δ p (s, t)) : (s, t) ∈ AA γ δ p := by
  have H0 := S.H0
  obtain ⟨o1, o2, o3, o4, -⟩ := S.o
  have B := S.t₂ (X := x) ⟨by linarith, by linarith⟩
  have cr : (cA (pt k X) (pt f₂ x)).re = (X + x - k X + f₂ x) / 2 := by rw [cA_eq]; rfl
  obtain ⟨r, hr, er⟩ := S.AD.exU (X := (cA (pt k X) (pt f₂ x)).re) ⟨by rw [cr]; linarith [hX.1, B.1, B.2, hk.1, hk.2], by rw [cr]; linarith [hX.2, B.1, B.2, hk.1, hk.2]⟩
  refine ⟨off, r, ⟨by linarith [hr.1], ?_⟩, ?_⟩
  · rcases hU with ⟨ms, rfl⟩ | c
    · by_contra! c
      have := S.AD.mU ms hr c
      simp only [er, es, pt_re] at this
      have l := abs_le.1 (S.l₁ X x)
      have low := A_right_low S.l₁ (D := pt k X) (B := pt f₂ x) le_rfl (by simp only [pt_re, pt_im]; linarith [S.h1 x, S.h2 x]) (by simpa using this.le)
      linarith
    · exact hr.2.trans (o3.trans c)
  · simp only
    rw [er, es, e]
    exact Complex.ext rfl (by rw [hA, sub_eq_zero] at hA0; exact hA0.symm)

/-- **From the curve to the graphs.** -/
lemma Setup.words (off : ∀ s ∈ Icc p b₂, ∀ t ∈ Icc e₁ e₂, (s ≤ a₂ ∨ (δ t).re < (γ s).re) → Off γ δ p (s, t) ∧ ∀ r ∈ Icc t q, δ r ≠ γ s) (N : ∀ s ∈ Icc p b₂, ∀ t ∈ Icc e₁ e₂, (s, t) ∈ AA γ δ p → (s, t) ∉ CC γ δ q)
    (T : ∀ x ∈ Ioo (L + 7 / 2 * H) (R - 7 / 2 * H), ∀ κ₁ κ₂, hC f₃ (pt f₁ κ₁) (pt f₂ x) = 0 → 0 < hA f₁ (pt f₁ κ₁) (pt f₂ x) → x < κ₂ → hC f₃ (pt g κ₂) (pt f₂ x) = 0 → ¬ hA f₁ (pt g κ₂) (pt f₂ x) < 0) :
    Words L R H h f₁ g f₂ f₃ where
  H0 := S.H0
  l₁ := S.l₁
  lg := S.lg
  l₂ := S.l₂
  l₃ := S.l₃
  h1 := S.h1
  h2 := S.h2
  h3 := S.h3
  t₁ _ hX := S.t₁ hX
  tg _ hX := S.tg hX
  t₂ _ hX := S.t₂ hX
  t₃ _ hX := S.t₃ hX
  T := T
  N₁ x hx X hX hA0 hC0 := by
    have H0 := S.H0
    obtain ⟨o1, o2, o3, o4, -⟩ := S.o
    have XI : X ∈ Icc L R := ⟨by linarith [hx.1, hX.1], by linarith [hx.2, hX.2]⟩
    obtain ⟨t, ht, et⟩ := S.exM' (X := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨s, hs, es⟩ := S.AD.exU XI
    have ms : s ∈ Icc p b₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨q1, q2⟩ := off s ms t ht (Or.inl hs.2)
    exact N s ms t ht (S.mem_AA hx.1.le hx.2.le et ⟨hX.1.le, hX.2.le⟩ es (S.t₁ XI) (Or.inl ⟨hs, rfl⟩) hA0 q1) (S.mem_CC hx.1.le hx.2.le ht et ⟨hX.1.le, hX.2.le⟩ es (S.t₁ XI) hC0 q2)
  N₂ x hx X hX hA0 hC0 := by
    have H0 := S.H0
    obtain ⟨o1, o2, o3, o4, -⟩ := S.o
    have XI : X ∈ Icc L R := ⟨by linarith [hx.1, hX.1], by linarith [hx.2, hX.2]⟩
    obtain ⟨t, ht, et⟩ := S.exM' (X := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨s, hs, es⟩ := S.AD.exM XI
    have ms : s ∈ Icc p b₂ := ⟨by linarith [hs.1], hs.2⟩
    have xX : x < X := by
      by_contra! c
      have m := rate_AD S.l₁ S.lg (pt f₂ x) c
      have : hA f₁ (pt g x) (pt f₂ x) < 0 := by
        simp only [hA, cA_eq, pt_re, pt_im]
        have := abs_le.1 (S.l₁ ((x + x - g x + f₂ x) / 2) x)
        rw [abs_of_nonpos (by linarith [S.h2 x])] at this
        linarith [S.h1 x, S.h2 x]
      linarith
    obtain ⟨q1, q2⟩ := off s ms t ht (Or.inr (by rw [et, es]; exact xX))
    exact N s ms t ht (S.mem_AA hx.1.le hx.2.le et ⟨hX.1.le, hX.2.le⟩ es (S.tg XI) (Or.inr hs.1) hA0 q1) (S.mem_CC hx.1.le hx.2.le ht et ⟨hX.1.le, hX.2.le⟩ es (S.tg XI) hC0 q2)

end Two

/-- Zero of `h`: a pair in `𝒜 ∩ 𝒞` is a square with `A` before `D` and `C` after `B`. -/
lemma square_of_pair {γ δ : ℝ → ℂ} {p q H h : ℝ} {z : ℝ × ℝ} (h1 : ∀ r ∈ Icc p z.1, h < (γ r).im ∧ (γ r).im < h + H) (h2 : ∀ r ∈ Icc z.2 q, h < (δ r).im ∧ (δ r).im < h + H) (hp : p ≤ z.1) (hq : z.2 ≤ q) (zA : z ∈ AA γ δ p) (zC : z ∈ CC γ δ q) :
    ∃ rA rC, p ≤ rA ∧ rA < z.1 ∧ z.2 < rC ∧ rC ≤ q ∧ Basic.IsSquare (γ rA) (δ z.2) (δ rC) (γ z.1) ∧ ‖γ z.1 - γ rA‖ < H := by
  obtain ⟨off, rA, hA', eA⟩ := zA
  obtain ⟨-, rC, hC', eC⟩ := zC
  have ne : γ z.1 ≠ δ z.2 := off z.1 ⟨hp, le_rfl⟩
  have sq := cA_cC_square ne
  refine ⟨rA, rC, hA'.1, lt_of_le_of_ne hA'.2 fun e => ne ?_, lt_of_le_of_ne hC'.1 fun e => ne ?_, hC'.2, by rw [eA, eC]; exact sq, ?_⟩
  · rw [e] at eA
    have : (1 - Complex.I) * (δ z.2 - γ z.1) = 0 := by unfold cA at eA; linear_combination -2 * eA
    rcases mul_eq_zero.1 this with k | k
    · have := congrArg Complex.re k; simp at this
    · exact (sub_eq_zero.1 k).symm
  · rw [← e] at eC
    have : (1 - Complex.I) * (δ z.2 - γ z.1) = 0 := by unfold cC at eC; linear_combination 2 * eC
    rcases mul_eq_zero.1 this with k | k
    · have := congrArg Complex.re k; simp at this
    · exact (sub_eq_zero.1 k).symm
  · rw [eA]
    exact side_lt (h1 _ ⟨hp, le_rfl⟩) (h2 _ ⟨le_rfl, hq⟩) (by rw [← eA]; exact h1 rA hA') (by rw [← eC]; exact h2 rC hC')

/-- Graphs of slope `≤ 1/8` satisfy (TAME). -/
lemma tame_graph {γ : ℝ → ℂ} {f : ℝ → ℝ} (hf : Lp f) {a b r₀ : ℝ} (hr : r₀ ∈ Ioo a b) (hm : StrictMonoOn (fun r => (γ r).re) (Icc a b) ∨ StrictAntiOn (fun r => (γ r).re) (Icc a b)) (hg : ∀ r ∈ Icc a b, (γ r).im = f (γ r).re) : Tame γ r₀ := by
  refine ⟨min (r₀ - a) (b - r₀), lt_min (by linarith [hr.1]) (by linarith [hr.2]), fun r s t h1 h2 h3 rs st => ?_⟩
  have m : ∀ y, |y - r₀| < min (r₀ - a) (b - r₀) → y ∈ Icc a b := fun y hy => by
    have := abs_lt.1 hy
    exact ⟨by linarith [min_le_left (r₀ - a) (b - r₀)], by linarith [min_le_right (r₀ - a) (b - r₀)]⟩
  have y1 := hf (γ s).re (γ r).re
  have y2 := hf (γ t).re (γ s).re
  rw [← hg s (m s h2), ← hg r (m r h1)] at y1
  rw [← hg t (m t h3), ← hg s (m s h2)] at y2
  have pos : 0 < ((γ s).re - (γ r).re) * ((γ t).re - (γ s).re) := by
    rcases hm with k | k
    · exact mul_pos (sub_pos.2 (k (m r h1) (m s h2) rs)) (sub_pos.2 (k (m s h2) (m t h3) st))
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (k (m r h1) (m s h2) rs)) (sub_neg.2 (k (m s h2) (m t h3) st))
  have y3 : |((γ s).im - (γ r).im) * ((γ t).im - (γ s).im)| ≤ ((γ s).re - (γ r).re) * ((γ t).re - (γ s).re) / 64 := by
    rw [abs_mul, ← abs_of_pos pos, abs_mul]
    calc _ ≤ (|(γ s).re - (γ r).re| / 8) * (|(γ t).re - (γ s).re| / 8) := mul_le_mul y1 y2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  simp only [Complex.sub_re, Complex.sub_im]
  linarith [(abs_le.1 y3).1, abs_nonneg (((γ s).im - (γ r).im) * ((γ t).re - (γ s).re) - ((γ s).re - (γ r).re) * ((γ t).im - (γ s).im))]

/-- **Interleaved words give a square, one arc.** -/
theorem Setup.turn_one {γ : ℝ → ℂ} {L R H h : ℝ} {f₁ f₂ f₃ : ℝ → ℝ} {p a₁ a₂ b₁ b₂ c₁ c₂ q x : ℝ} (S : Setup γ γ L R H h f₁ f₂ f₂ f₃ p a₁ a₂ b₁ b₂ b₁ b₂ c₁ c₂ q)
    (inj : InjOn γ (Icc p q)) (tame : ∀ r ∈ Icc a₂ b₁, Tame γ r) (hx : L + 7 / 2 * H < x) (hx' : x < R - 7 / 2 * H) {κ₁ κ₂ : ℝ}
    (k1 : hC f₃ (pt f₁ κ₁) (pt f₂ x) = 0) (k2 : 0 < hA f₁ (pt f₁ κ₁) (pt f₂ x)) (k3 : x < κ₂) (k4 : hC f₃ (pt f₂ κ₂) (pt f₂ x) = 0) (k5 : hA f₁ (pt f₂ κ₂) (pt f₂ x) < 0) :
    ∃ z : ℝ × ℝ, p ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ q ∧ z ∈ AA γ γ p ∧ z ∈ CC γ γ q := by
  have H0 := S.H0
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := S.o
  obtain ⟨t₁, ht₁, et₁⟩ := S.AD.exM (X := x) ⟨by linarith, by linarith⟩
  obtain ⟨s₀, hs₀, es₀⟩ := S.AD.exU (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
  have s1 : a₁ < s₀ := lt_of_le_of_ne hs₀.1 fun e => by have := S.AD.l1; rw [e, es₀, pt_re] at this; linarith
  have t1 : t₁ < b₂ := lt_of_le_of_ne ht₁.2 fun e => by have := S.AD.l4; rw [← e, et₁, pt_re] at this; linarith
  have s01 : s₀ < t₁ := by
    have : b₁ < t₁ := lt_of_le_of_ne ht₁.1 fun e => by have := S.AD.l3; rw [e, et₁, pt_re] at this; linarith
    linarith [hs₀.2]
  have ps₀ : p ≤ s₀ := by linarith
  have tq : t₁ ≤ q := by linarith
  have im : ∀ r ∈ Icc p q, h < (γ r).im ∧ (γ r).im < h + H := fun r hr => by
    rcases le_total r b₂ with c | c
    · exact S.thin r ⟨hr.1, c⟩
    · exact S.thin' r ⟨by linarith, hr.2⟩
  have tm : ∀ r ∈ Icc s₀ t₁, Tame γ r := fun r hr => by
    rcases lt_or_ge r a₂ with c | c
    · exact tame_graph S.l₁ (a := a₁) (b := a₂) ⟨by linarith [hr.1], c⟩ (Or.inl S.AD.mU) S.AD.gU
    rcases le_or_gt r b₁ with c' | c'
    · exact tame r ⟨c, c'⟩
    · exact tame_graph S.l₂ (a := b₁) (b := b₂) ⟨c', by linarith [hr.2]⟩ (Or.inr S.AD.mM) S.AD.gM
  -- where the arc between `d` and `m` is
  have re1 : ∀ r ∈ Ioc s₀ t₁, x - 7 / 2 * H < (γ r).re ∧ (γ r).re + H ≤ (γ q).re ∧ x - 7 / 2 * H < (cA (γ s₀) (γ r)).re := fun r hr => by
    have k := S.fin'
    have d := S.t₁ (X := x - 7 / 2 * H) ⟨by linarith, by linarith⟩
    have b := im r ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rcases le_total r a₂ with c | c
    · have mr : r ∈ Icc a₁ a₂ := ⟨by linarith [hr.1], c⟩
      have m := S.AD.mU hs₀ mr hr.1
      simp only [es₀, pt_re] at m
      refine ⟨m, by linarith [(S.AD.ptU mr).2.2], ?_⟩
      have l := abs_le.1 (S.l₁ (γ r).re (x - 7 / 2 * H))
      rw [abs_of_pos (by linarith), ← S.AD.gU r mr] at l
      rw [es₀, cA_eq]; simp only [pt_re, pt_im]; linarith
    · have big : x ≤ (γ r).re ∧ (γ r).re + H ≤ (γ q).re := by
        rcases le_total r b₁ with c' | c'
        · exact ⟨by linarith [S.AD.cap r ⟨c, c'⟩], S.fin r ⟨c, c'⟩⟩
        · have mr : r ∈ Icc b₁ b₂ := ⟨c', by linarith [hr.2]⟩
          have m := S.AD.mM.antitoneOn mr ht₁ hr.2
          simp only [et₁, pt_re] at m
          exact ⟨m, by linarith [(S.AD.ptM mr).2.2]⟩
      refine ⟨by linarith [big.1], big.2, ?_⟩
      rw [es₀, cA_eq]; simp only [pt_re, pt_im]; linarith [b.1, d.2, big.1]
  have re0 : x - 7 / 2 * H = (γ s₀).re := by rw [es₀, pt_re]
  have re2 : ∀ r ∈ Icc s₀ t₁, x - 7 / 2 * H ≤ (γ r).re ∧ (γ r).re + H ≤ (γ q).re := fun r hr => by
    rcases hr.1.eq_or_lt with c | c
    · rw [← c, ← re0]; exact ⟨le_rfl, by linarith [S.fin']⟩
    · exact ⟨(re1 r ⟨c, hr.2⟩).1.le, (re1 r ⟨c, hr.2⟩).2.1⟩
  have inj1 : InjOn γ (Icc p t₁) := inj.mono (Icc_subset_Icc_right tq)
  have beg := S.beg
  have GA : Good γ γ p (Tr s₀ t₁) := good_tri S.AD.cont ps₀ inj1 tm fun z hz c c0 c1 er => by
    have := (side_near (im z.1 ⟨ps₀.trans hz.1, by linarith [hz.2.1, hz.2.2]⟩) (im z.2 ⟨by linarith [hz.1, hz.2.1], by linarith [hz.2.2]⟩) (im p ⟨le_rfl, by linarith⟩) c0 c1 er).1
    linarith [(re2 z.2 ⟨by linarith [hz.1, hz.2.1], hz.2.2⟩).1]
  have GC : Good (hat γ) (hat γ) (-q) (Tr (-t₁) (-s₀)) := good_tri (hat_cont S.AD.cont) (by linarith) (fun a ha b hb e => by
      have := inj ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ (neg_inj.1 e); linarith)
    (fun r hr => by have := hat_tame (tm (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩); rwa [neg_neg] at this) fun z hz c c0 c1 er => by
      have n : ∀ {v : ℂ}, (h < v.im ∧ v.im < h + H) → (-h - H < (-v).im ∧ (-v).im < -h - H + H) := fun hv => by rw [Complex.neg_im]; constructor <;> linarith [hv.1, hv.2]
      have := (side_near (h := -h - H) (H := H) (n (im (-z.1) ⟨by linarith [hz.2.1, hz.2.2], by linarith [hz.1]⟩)) (n (im (-z.2) ⟨by linarith [hz.2.2], by linarith [hz.1, hz.2.1]⟩)) (n (im (- -q) (by rw [neg_neg]; exact ⟨by linarith, le_rfl⟩))) c0 c1 er).1
      simp only [neg_neg, Complex.neg_re] at this
      linarith [(re2 (-z.2) ⟨by linarith [hz.2.2], by linarith [hz.1, hz.2.1]⟩).2]
  obtain ⟨u, cu, u0, ud, uz, uone⟩ := GA.route
  obtain ⟨w, cw, w0, wz, wone⟩ := route_C (Ω := Tr s₀ t₁) GC fun z hz => ⟨by simp only [sw]; linarith [hz.2.2], by simp only [sw]; linarith [hz.2.1], by simp only [sw]; linarith [hz.1]⟩
  have u4 : ∀ s ∈ Icc s₀ t₁, u (s, s) ≤ 0 := fun s hs => ud _ fun k => k s ⟨ps₀.trans hs.1, le_rfl⟩ rfl
  have u3 : ∀ r ∈ Icc s₀ t₁, u (s₀, r) ≤ 0 := fun r hr => by
    rcases hr.1.eq_or_lt with c | c
    · rw [← c]; exact u4 s₀ ⟨le_rfl, s01.le⟩
    · obtain ⟨q1, -, q2⟩ := re1 r ⟨c, hr.2⟩
      exact uz _ (S.A_zero hs₀ (by rw [← re0]; exact q1) (by rw [← re0]; exact q2))
  obtain ⟨σ₁, σ₂, i1, i2, i3, w1, u1, w2, u2⟩ := S.side hx.le hx'.le ht₁ et₁ k1 k2 k3 k4 k5 hs₀ es₀ ht₁ et₁ (by linarith) le_rfl
    (fun s hs r hr e => by have := inj ⟨by linarith [hr.1], hr.2⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ e; linarith [hs.2, hr.1]) (Ω := Tr s₀ t₁) (fun s hs => ⟨hs.1, hs.2, le_rfl⟩) cu cw u0 uone w0 wz wone (u4 t₁ ⟨s01.le, le_rfl⟩)
  obtain ⟨z, hz, z1, z2⟩ := cross_tri i1 i2 i3 cu cw w1 u1 w2 u2 u3 u4
  have zA := (u0 z hz).1 z1
  exact ⟨z, ps₀.trans hz.1, (off_iff ps₀ inj1 hz).1 zA.1, hz.2.2.trans tq, zA, (w0 z hz).1 z2⟩

end Theorems

/-! ## The two theorems -/

section Statements

variable {γ δ : ℝ → ℂ} {L R H h : ℝ} {f g f₁ f₂ f₃ f₄ : ℝ → ℝ} {p a₁ a₂ b₁ b₂ b₃ e₁ e₂ c₁ c₂ q t₀ : ℝ}

/-- **The second arc:** a run to the left on the graph of `f` from `x = R` to `x = L`; a cap in `x ≤ L`; a run to the right on the graph of `g` from `L` to `R`; an end in `x ≥ R`. -/
structure EArc (δ : ℝ → ℂ) (L R : ℝ) (f g : ℝ → ℝ) (b₁ b₂ c₁ c₂ q : ℝ) : Prop where
  o1 : b₁ < b₂
  o2 : b₂ ≤ c₁
  o3 : c₁ < c₂
  o4 : c₂ ≤ q
  mM : StrictAntiOn (fun r => (δ r).re) (Icc b₁ b₂)
  gM : ∀ r ∈ Icc b₁ b₂, (δ r).im = f (δ r).re
  l1 : (δ b₁).re = R
  l2 : (δ b₂).re = L
  cap : ∀ r ∈ Icc b₂ c₁, (δ r).re ≤ L
  mV : StrictMonoOn (fun r => (δ r).re) (Icc c₁ c₂)
  gV : ∀ r ∈ Icc c₁ c₂, (δ r).im = g (δ r).re
  l3 : (δ c₁).re = L
  l4 : (δ c₂).re = R
  post : ∀ r ∈ Icc c₂ q, R ≤ (δ r).re

lemma EArc.half (E : EArc δ L R f g b₁ b₂ c₁ c₂ q) (hc : Continuous δ) : DArc (hat δ) (-R) (-L) (turn g) (turn f) (-q) (-c₂) (-c₁) (-b₂) (-b₁) where
  cont := hat_cont hc
  o1 := by linarith [E.o4]
  o2 := by linarith [E.o3]
  o3 := by linarith [E.o2]
  o4 := by linarith [E.o1]
  pre r hr := by simp only [hat, Complex.neg_re]; linarith [E.post (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  cap r hr := by simp only [hat, Complex.neg_re]; linarith [E.cap (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  mU a ha b hb ab := by
    have := E.mV (a := -b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (b := -a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    simp only [hat, Complex.neg_re] at this ⊢; linarith
  gU r hr := by simp only [hat, Complex.neg_re, Complex.neg_im, turn, neg_neg]; rw [E.gV (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  l1 := by simp only [hat, neg_neg, Complex.neg_re, E.l4]
  l2 := by simp only [hat, neg_neg, Complex.neg_re, E.l3]
  mM a ha b hb ab := by
    have := E.mM (a := -b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (b := -a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    simp only [hat, Complex.neg_re] at this ⊢; linarith
  gM r hr := by simp only [hat, Complex.neg_re, Complex.neg_im, turn, neg_neg]; rw [E.gM (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  l3 := by simp only [hat, neg_neg, Complex.neg_re, E.l2]
  l4 := by simp only [hat, neg_neg, Complex.neg_re, E.l1]

/-- Slopes `≤ 1/8` over `[L, R]` only. -/
def LpOn (f : ℝ → ℝ) (L R : ℝ) : Prop := ∀ x ∈ Icc L R, ∀ y ∈ Icc L R, |f x - f y| ≤ |x - y| / 8

/-- The graph, continued by constants outside `[L, R]`. -/
noncomputable def ext (hLR : L ≤ R) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (projIcc L R hLR x)

lemma ext_Lp (hLR : L ≤ R) (h : LpOn f L R) : Lp (ext hLR f) := fun x y =>
  (h _ (projIcc L R hLR x).2 _ (projIcc L R hLR y).2).trans (by linarith [abs_projIcc_sub_projIcc (h := hLR) (c := x) (d := y)])
lemma ext_eq (hLR : L ≤ R) {x : ℝ} (hx : x ∈ Icc L R) : ext hLR f x = f x := by rw [ext, projIcc_of_mem _ hx]
lemma ext_lt (hLR : L ≤ R) (h : ∀ x ∈ Icc L R, f x < g x) (x : ℝ) : ext hLR f x < ext hLR g x := h _ (projIcc L R hLR x).2

lemma DArc.ext (hLR : L ≤ R) (A : DArc γ L R f g p a₁ a₂ b₁ b₂) : DArc γ L R (ext hLR f) (ext hLR g) p a₁ a₂ b₁ b₂ :=
  { A with
    gU := fun r hr => by rw [A.gU r hr, ext_eq hLR (A.ptU hr).2]
    gM := fun r hr => by rw [A.gM r hr, ext_eq hLR (A.ptM hr).2] }

lemma EArc.ext (hLR : L ≤ R) (hc : Continuous δ) (E : EArc δ L R f g b₁ b₂ c₁ c₂ q) : EArc δ L R (ext hLR f) (ext hLR g) b₁ b₂ c₁ c₂ q := by
  have k := E.half hc
  have m : ∀ {r : ℝ}, (-(δ r).re) ∈ Icc (-R) (-L) → (δ r).re ∈ Icc L R := fun hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  exact { E with
    gM := fun r hr => by
      have := (k.ptM (s := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2
      simp only [hat, neg_neg, Complex.neg_re] at this
      rw [E.gM r hr, ext_eq hLR (m this)]
    gV := fun r hr => by
      have := (k.ptU (s := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2
      simp only [hat, neg_neg, Complex.neg_re] at this
      rw [E.gV r hr, ext_eq hLR (m this)] }

lemma int_ext (hLR : L ≤ R) {x y : ℝ} (hx : x ∈ Icc L R) (hy : y ∈ Icc L R) : (∫ t in x..y, (ext hLR f t - ext hLR g t)) = ∫ t in x..y, (f t - g t) :=
  intervalIntegral.integral_congr fun t ht => by
    have := (uIcc_subset_Icc hx hy) ht
    simp only [ext_eq hLR this]

/-- One arc: from the curve to the graphs. -/
lemma Setup.words_one (S : Setup γ γ L R H h f₁ f₂ f₂ f₃ p a₁ a₂ b₁ b₂ b₁ b₂ c₁ c₂ q) (inj : InjOn γ (Icc p q)) (tame : ∀ r ∈ Icc a₂ b₁, Tame γ r)
    (N : ∀ z : ℝ × ℝ, p ≤ z.1 → z.1 < z.2 → z.2 ≤ q → z ∈ AA γ γ p → z ∉ CC γ γ q) : Words L R H h f₁ f₂ f₂ f₃ := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := S.o
  have ab : a₂ < b₁ := lt_of_le_of_ne o3 fun e => by
    have k1 := S.AD.gU a₂ ⟨o2.le, le_rfl⟩
    have k2 := S.AD.gM b₁ ⟨le_rfl, o4.le⟩
    rw [← e, k1, S.AD.l2] at k2
    linarith [S.h1 R]
  refine S.words (fun s hs t ht k => ?_) (fun s hs t ht zA => N (s, t) hs.1 ?_ (by simp only; linarith [ht.2]) zA) fun x hx κ₁ κ₂ k1 k2 k3 k4 k5 => ?_
  · have st : s < t := by
      rcases k with k | k
      · linarith [ht.1]
      · by_contra! c
        have : (γ s).re ≤ (γ t).re := S.AD.mM.antitoneOn ht ⟨ht.1.trans c, hs.2⟩ c
        linarith
    exact ⟨fun r hr e => by have := inj ⟨hr.1, by linarith [hr.2, ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ e; linarith [hr.2],
      fun r hr e => by have := inj ⟨by linarith [ht.1, hr.1], hr.2⟩ ⟨hs.1, by linarith [hs.2]⟩ e; linarith [hr.1]⟩
  · by_contra! c
    exact zA.1 t ⟨by linarith [ht.1], c⟩ rfl
  · obtain ⟨z, z1, z2, z3, zA, zC⟩ := S.turn_one inj tame hx.1 hx.2 k1 k2 k3 k4 k5
    exact N z z1 z2 z3 zA zC

/-- **Setting (S): three consecutive runs `U`, `M`, `V` of one simple arc in a strip of height `H`.** Over `[L, R] = [x₁ - 4H, x₂ + 4H]` they are the graphs `f₁ > f₂ > f₃`, slopes `≤ 1/8`, and the arc has no other points strictly between `x = L` and `x = R`. The caps `c` (parameters `[a₂, b₁]`) and `c′` (`[b₂, c₁]`) are arbitrary up to (TAME). `V` ends at least `H` further out than `c`, `U` begins at least `H` further out than `c′`. -/
structure ThreeRuns (γ : ℝ → ℂ) (L R H h : ℝ) (f₁ f₂ f₃ : ℝ → ℝ) (p a₁ a₂ b₁ b₂ c₁ c₂ q : ℝ) : Prop where
  H0 : 0 < H
  first : DArc γ L R f₁ f₂ p a₁ a₂ b₁ b₂
  second : EArc γ L R f₂ f₃ b₁ b₂ c₁ c₂ q
  inj : InjOn γ (Icc p q)
  tame : ∀ r ∈ Icc a₂ b₁ ∪ Icc b₂ c₁, Tame γ r
  strip : ∀ r ∈ Icc p q, h < (γ r).im ∧ (γ r).im < h + H
  l₁ : LpOn f₁ L R
  l₂ : LpOn f₂ L R
  l₃ : LpOn f₃ L R
  o₁₂ : ∀ x ∈ Icc L R, f₂ x < f₁ x
  o₂₃ : ∀ x ∈ Icc L R, f₃ x < f₂ x
  long_V : ∀ r ∈ Icc a₂ b₁, (γ r).re + H ≤ (γ q).re
  long_U : ∀ r ∈ Icc b₂ c₁, (γ p).re + H ≤ (γ r).re

/-- **Corollary 19 with the constant `81/128`.** In the setting (S) let the arc have no square of side `< H` with its corners `A, D, B, C` in this order on the arc, `A` opposite `C`. Then one of the two gaps has area `< (81/128)H² < 0.64H²`: the one between `U` and `M` over `[x₁, x₂ - H]`, or the one between `M` and `V` over `[x₁ + H, x₂]`. -/
theorem theorem_two (S : ThreeRuns γ L R H h f₁ f₂ f₃ p a₁ a₂ b₁ b₂ c₁ c₂ q)
    (N : ∀ rA rD rB rC, p ≤ rA → rA < rD → rD < rB → rB < rC → rC ≤ q → Basic.IsSquare (γ rA) (γ rB) (γ rC) (γ rD) → ¬ ‖γ rD - γ rA‖ < H)
    {x₁ x₂ : ℝ} (hx₁ : L + 4 * H ≤ x₁) (hx₂ : x₂ ≤ R - 4 * H) (hx : x₁ ≤ x₂) :
    (∫ t in x₁..(x₂ - H), (f₁ t - f₂ t)) < 81 / 128 * H ^ 2 ∨ (∫ t in (x₁ + H)..x₂, (f₂ t - f₃ t)) < 81 / 128 * H ^ 2 := by
  have H0 := S.H0
  have hLR : L ≤ R := by linarith
  have hc := S.first.cont
  obtain ⟨o1, o2, o3, o4⟩ : p ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ b₁ ∧ b₁ < b₂ := ⟨S.first.o1, S.first.o2, S.first.o3, S.first.o4⟩
  obtain ⟨o5, o6, o7⟩ : b₂ ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ q := ⟨S.second.o2, S.second.o3, S.second.o4⟩
  have C : Setup γ γ L R H h (ext hLR f₁) (ext hLR f₂) (ext hLR f₂) (ext hLR f₃) p a₁ a₂ b₁ b₂ b₁ b₂ c₁ c₂ q :=
    ⟨H0, S.first.ext hLR, (S.second.ext hLR hc).half hc, ext_Lp hLR S.l₁, ext_Lp hLR S.l₂, ext_Lp hLR S.l₂, ext_Lp hLR S.l₃, ext_lt hLR S.o₁₂, fun _ => le_rfl, ext_lt hLR S.o₂₃,
      fun r hr => S.strip r ⟨hr.1, by linarith [hr.2]⟩, fun r hr => S.strip r ⟨by linarith [hr.1], hr.2⟩, S.long_U, S.long_V⟩
  have N' : ∀ z : ℝ × ℝ, p ≤ z.1 → z.1 < z.2 → z.2 ≤ q → z ∈ AA γ γ p → z ∉ CC γ γ q := fun z h1 h2 h3 zA zC => by
    obtain ⟨rA, rC, k1, k2, k3, k4, k5, k6⟩ := square_of_pair (fun r hr => S.strip r ⟨hr.1, by linarith [hr.2]⟩) (fun r hr => S.strip r ⟨by linarith [hr.1], hr.2⟩) h1 h3 zA zC
    exact N rA z.1 z.2 rC k1 k2 h2 k3 k4 k5 k6
  have W := C.words_one S.inj (fun r hr => S.tame r (Or.inl hr)) N'
  have W' := C.half.words_one (fun a ha b hb e => by
      have := S.inj ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ (neg_inj.1 e); linarith)
    (fun r hr => by have := hat_tame (S.tame (-r) (Or.inr ⟨by linarith [hr.2], by linarith [hr.1]⟩)); rwa [neg_neg] at this)
    (fun z h1 h2 h3 zA zC => N' (sw z) (by simp only [sw]; linarith) (by simp only [sw]; linarith) (by simp only [sw]; linarith) (mem_CC_turn.1 zC) (mem_AA_turn.1 zA))
  have F := light_or_light W W' hx₁ hx₂
  rcases le_or_gt (x₁ + H) x₂ with c | c
  · rwa [int_ext hLR ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, int_ext hLR ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at F
  · right
    rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => f₂ t - f₃ t) c.le fun t ht => by linarith [S.o₂₃ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    have : 0 < H ^ 2 := by positivity
    linarith

/-- **Setting (LINK): two linked folds on two disjoint arcs in a strip of height `H`.** `γ`: `U`, cap `c`, `X`; `δ`: `X′`, cap `c₃`, `U′`. Over `[L, R]` they are the graphs `f₁ > f₂ > f₃ > f₄`. Beyond `R` the run `X′` begins with a piece (`[t₀, e₁]`), beyond `L` the run `X` ends with a piece (`[b₂, b₃]`); these pieces and the caps are arbitrary. `X′` and `U′` pass `c` by `H`, `U` and `X` pass `c₃` by `H`. **No regularity is asked, and no artificial ends are used.** -/
structure Linked (γ δ : ℝ → ℂ) (L R H h : ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p a₁ a₂ b₁ b₂ b₃ t₀ e₁ e₂ c₁ c₂ q : ℝ) : Prop where
  H0 : 0 < H
  cont : Continuous δ
  first : DArc γ L R f₁ f₂ p a₁ a₂ b₁ b₂
  second : EArc δ L R f₃ f₄ e₁ e₂ c₁ c₂ q
  hb₃ : b₂ ≤ b₃
  ht₀ : t₀ ≤ e₁
  out_X : ∀ r ∈ Icc b₂ b₃, (γ r).re ≤ L
  out_X' : ∀ r ∈ Icc t₀ e₁, R ≤ (δ r).re
  disj : ∀ r ∈ Icc p b₃, ∀ r' ∈ Icc t₀ q, γ r ≠ δ r'
  strip : ∀ r ∈ Icc p b₃, h < (γ r).im ∧ (γ r).im < h + H
  strip' : ∀ r ∈ Icc t₀ q, h < (δ r).im ∧ (δ r).im < h + H
  l₁ : LpOn f₁ L R
  l₂ : LpOn f₂ L R
  l₃ : LpOn f₃ L R
  l₄ : LpOn f₄ L R
  o₁₂ : ∀ x ∈ Icc L R, f₂ x < f₁ x
  o₂₃ : ∀ x ∈ Icc L R, f₃ x < f₂ x
  o₃₄ : ∀ x ∈ Icc L R, f₄ x < f₃ x
  long_X' : ∀ r ∈ Icc a₂ b₁, (γ r).re + H ≤ (δ t₀).re
  long_U' : ∀ r ∈ Icc a₂ b₁, (γ r).re + H ≤ (δ q).re
  long_U : ∀ r ∈ Icc e₂ c₁, (γ p).re + H ≤ (δ r).re
  long_X : ∀ r ∈ Icc e₂ c₁, (γ b₃).re + H ≤ (δ r).re

/-- **Corollary 20 with the constant `81/128`.** In (LINK) let there be no square of side `< H` with two neighbouring corners `A, D` on the first arc (`A` before `D`) and the two others `B, C` on the second arc (`B` before `C`). Then the outer gap `U`–`X` has area `< (81/128)H²` over `[x₁, x₂ - H]`, or the outer gap `X′`–`U′` over `[x₁ + H, x₂]`. -/
theorem theorem_L (S : Linked γ δ L R H h f₁ f₂ f₃ f₄ p a₁ a₂ b₁ b₂ b₃ t₀ e₁ e₂ c₁ c₂ q)
    (N : ∀ rA rD rB rC, p ≤ rA → rA < rD → rD ≤ b₃ → t₀ ≤ rB → rB < rC → rC ≤ q → Basic.IsSquare (γ rA) (δ rB) (δ rC) (γ rD) → ¬ ‖γ rD - γ rA‖ < H)
    {x₁ x₂ : ℝ} (hx₁ : L + 4 * H ≤ x₁) (hx₂ : x₂ ≤ R - 4 * H) (hx : x₁ ≤ x₂) :
    (∫ t in x₁..(x₂ - H), (f₁ t - f₂ t)) < 81 / 128 * H ^ 2 ∨ (∫ t in (x₁ + H)..x₂, (f₃ t - f₄ t)) < 81 / 128 * H ^ 2 := by
  have H0 := S.H0
  have hLR : L ≤ R := by linarith
  have hb₃ := S.hb₃
  have ht₀ := S.ht₀
  have hc := S.first.cont
  obtain ⟨o1, o2, o3, o4⟩ : p ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ b₁ ∧ b₁ < b₂ := ⟨S.first.o1, S.first.o2, S.first.o3, S.first.o4⟩
  obtain ⟨o8, o5, o6, o7⟩ : e₁ < e₂ ∧ e₂ ≤ c₁ ∧ c₁ < c₂ ∧ c₂ ≤ q := ⟨S.second.o1, S.second.o2, S.second.o3, S.second.o4⟩
  have C : Setup γ δ L R H h (ext hLR f₁) (ext hLR f₂) (ext hLR f₃) (ext hLR f₄) p a₁ a₂ b₁ b₂ e₁ e₂ c₁ c₂ q :=
    ⟨H0, S.first.ext hLR, (S.second.ext hLR S.cont).half S.cont, ext_Lp hLR S.l₁, ext_Lp hLR S.l₂, ext_Lp hLR S.l₃, ext_Lp hLR S.l₄, ext_lt hLR S.o₁₂, fun x => (ext_lt hLR S.o₂₃ x).le, ext_lt hLR S.o₃₄,
      fun r hr => S.strip r ⟨hr.1, hr.2.trans hb₃⟩, fun r hr => S.strip' r ⟨ht₀.trans hr.1, hr.2⟩, S.long_U, S.long_U'⟩
  have N' : ∀ z : ℝ × ℝ, z.1 ∈ Icc p b₃ → z.2 ∈ Icc t₀ q → z ∈ AA γ δ p → z ∉ CC γ δ q := fun z h1 h2 zA zC => by
    obtain ⟨rA, rC, k1, k2, k3, k4, k5, k6⟩ := square_of_pair (fun r hr => S.strip r ⟨hr.1, hr.2.trans h1.2⟩) (fun r hr => S.strip' r ⟨h2.1.trans hr.1, hr.2⟩) h1.1 h2.2 zA zC
    exact N rA z.1 z.2 rC k1 k2 h1.2 h2.1 k3 k4 k5 k6
  have W := C.words (fun s hs t ht _ => ⟨fun r hr => S.disj r ⟨hr.1, by linarith [hr.2, hs.2]⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun r hr e => S.disj s ⟨hs.1, hs.2.trans hb₃⟩ r ⟨by linarith [ht.1, hr.1], hr.2⟩ e.symm⟩)
    (fun s hs t ht => N' (s, t) ⟨hs.1, hs.2.trans hb₃⟩ ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩)
    (fun x hx κ₁ κ₂ k1 k2 k3 k4 k5 => by
      obtain ⟨z, z1, z2, zA, zC⟩ := C.turn_two ht₀ S.out_X' (fun r hr => S.strip' r ⟨hr.1, by linarith [hr.2]⟩) S.long_X' (fun r hr => S.disj r ⟨hr.1, hr.2.trans hb₃⟩) hx.1.le hx.2.le k1 k2 k3 k4 k5
      exact N' z ⟨z1.1, z1.2.trans hb₃⟩ z2 zA zC)
  have W' := C.half.words (fun s hs t ht _ => ⟨fun r hr e => S.disj (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-r) ⟨by linarith [hr.2, hs.2], by linarith [hr.1]⟩ (neg_inj.1 e).symm,
      fun r hr e => S.disj (-r) ⟨by linarith [hr.2], by linarith [hr.1, ht.1]⟩ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_inj.1 e)⟩)
    (fun s hs t ht zA zC => N' (sw (s, t)) ⟨by simp only [sw]; linarith [ht.2], by simp only [sw]; linarith [ht.1]⟩ ⟨by simp only [sw]; linarith [hs.2], by simp only [sw]; linarith [hs.1]⟩ (mem_CC_turn.1 zC) (mem_AA_turn.1 zA))
    (fun x hx κ₁ κ₂ k1 k2 k3 k4 k5 => by
      obtain ⟨z, z1, z2, zA, zC⟩ := C.half.turn_two (t₀ := -b₃) (by linarith) (fun r hr => by simp only [hat, Complex.neg_re]; linarith [S.out_X (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩])
        (fun r hr => by have := S.strip (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩; simp only [hat, Complex.neg_im]; constructor <;> linarith [this.1, this.2])
        (fun r hr => by have := S.long_X (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩; simp only [hat, Complex.neg_re, neg_neg]; linarith)
        (fun r hr r' hr' e => S.disj (-r') ⟨by linarith [hr'.2], by linarith [hr'.1]⟩ (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ (neg_inj.1 e).symm) hx.1.le hx.2.le k1 k2 k3 k4 k5
      exact N' (sw z) ⟨by simp only [sw]; linarith [z2.2], by simp only [sw]; linarith [z2.1]⟩ ⟨by simp only [sw]; linarith [z1.2], by simp only [sw]; linarith [z1.1]⟩ (mem_CC_turn.1 zC) (mem_AA_turn.1 zA))
  have F := light_or_light W W' hx₁ hx₂
  rcases le_or_gt (x₁ + H) x₂ with c | c
  · rwa [int_ext hLR ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, int_ext hLR ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at F
  · right
    rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => f₃ t - f₄ t) c.le fun t ht => by linarith [S.o₃₄ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    have : 0 < H ^ 2 := by positivity
    linarith

end Statements

end Gap.ParW366

