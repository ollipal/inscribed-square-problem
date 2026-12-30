import Gap.ParW389

/-!
# ParW394: squares with two corners on a graph

`g` is a function on the line with slope bound `k`, `2k + k² < 1` (that is `k < √2 - 1`). For every point `R` there is exactly one `v` such that the two upper corners `R + iv`, `R + iv - v` of the square with lower right corner `R` and lower side
`[R - v, R]` lie on the graph (`sol_exists`, `sol_unique`), and `v` is a Lipschitz function of `R` (`sol_diff`). This is the flat form of Lemma 1 of the paper "Folded spirals without inscribed squares".
-/

namespace Gap.ParW394

open Set Filter Topology Complex
open Gap.ParW389.Geom (IsSq)

/-! ## The square -/

/-- The upper corners `R + iv` and `R + iv - v` of the square with lower side `[R - v, R]` lie on the graph of `g`. -/
def Sol (g : ℝ → ℝ) (R v : ℂ) : Prop := (R + I * v).im = g (R + I * v).re ∧ (R + I * v - v).im = g (R + I * v - v).re

lemma sol_iff {g : ℝ → ℝ} {R v : ℂ} : Sol g R v ↔ v.re = g (R.re - v.im) - R.im ∧ v.im = g (R.re - v.im) - g (R.re - v.im - v.re) := by
  unfold Sol
  simp only [add_im, add_re, sub_im, sub_re, mul_im, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add, ← sub_eq_add_neg]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The slope bound. -/
def Slope (k : ℝ) (g : ℝ → ℝ) : Prop := ∀ s t, |g s - g t| ≤ k * |s - t|

variable {g : ℝ → ℝ} {k : ℝ}

/-- Two squares: their sides differ by at most a constant times the distance of the corners `R`. -/
theorem sol_diff (h0 : 0 ≤ k) (hk : 2 * k + k ^ 2 < 1) (hg : Slope k g) {R R' v v' : ℂ} (h : Sol g R v) (h' : Sol g R' v') :
    ‖v - v'‖ ≤ (3 + 2 / (1 - 2 * k - k ^ 2)) * (2 * ‖R - R'‖) := by
  obtain ⟨a1, a2⟩ := sol_iff.1 h
  obtain ⟨b1, b2⟩ := sol_iff.1 h'
  have e1 := hg (R.re - v.im) (R'.re - v'.im)
  have e2 := hg (R.re - v.im - v.re) (R'.re - v'.im - v'.re)
  have t1 : |R.re - v.im - (R'.re - v'.im)| ≤ |R.re - R'.re| + |v.im - v'.im| := by
    rw [show R.re - v.im - (R'.re - v'.im) = (R.re - R'.re) - (v.im - v'.im) by ring]; exact abs_sub _ _
  have t2 : |R.re - v.im - v.re - (R'.re - v'.im - v'.re)| ≤ |R.re - R'.re| + |v.im - v'.im| + |v.re - v'.re| := by
    rw [show R.re - v.im - v.re - (R'.re - v'.im - v'.re) = ((R.re - v.im) - (R'.re - v'.im)) - (v.re - v'.re) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have p1 : |v.re - v'.re| ≤ k * (|R.re - R'.re| + |v.im - v'.im|) + |R.im - R'.im| := by
    rw [show v.re - v'.re = (g (R.re - v.im) - g (R'.re - v'.im)) - (R.im - R'.im) by rw [a1, b1]; ring]
    exact (abs_sub _ _).trans (by linarith [e1.trans (mul_le_mul_of_nonneg_left t1 h0)])
  have p2 : |v.im - v'.im| ≤ k * (|R.re - R'.re| + |v.im - v'.im|) + k * (|R.re - R'.re| + |v.im - v'.im| + |v.re - v'.re|) := by
    have : v.im - v'.im = (g (R.re - v.im) - g (R'.re - v'.im)) - (g (R.re - v.im - v.re) - g (R'.re - v'.im - v'.re)) := by
      linear_combination a2 - b2
    calc |v.im - v'.im| = _ := congrArg _ this
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (e1.trans (mul_le_mul_of_nonneg_left t1 h0)) (e2.trans (mul_le_mul_of_nonneg_left t2 h0)))
  have r1 := abs_re_le_norm (R - R')
  have r2 := abs_im_le_norm (R - R')
  rw [sub_re] at r1; rw [sub_im] at r2
  have c0 : 0 < 1 - 2 * k - k ^ 2 := by linarith
  have k1 : k ≤ 1 := by nlinarith
  set P := |v.re - v'.re|
  set Q := |v.im - v'.im|
  set X := |R.re - R'.re|
  set Y := |R.im - R'.im|
  have X0 : 0 ≤ X := abs_nonneg _
  have Y0 : 0 ≤ Y := abs_nonneg _
  have Q0 : 0 ≤ Q := abs_nonneg _
  have q1 : (1 - 2 * k - k ^ 2) * Q ≤ X + Y := by nlinarith [mul_le_mul_of_nonneg_left p1 h0, mul_nonneg h0 X0, mul_nonneg h0 Y0]
  have q2 : Q ≤ (X + Y) / (1 - 2 * k - k ^ 2) := by rw [le_div_iff₀ c0]; linarith
  have q3 : P ≤ X + Y + Q := by nlinarith [mul_nonneg (sub_nonneg.2 k1) X0, mul_nonneg (sub_nonneg.2 k1) Q0]
  have n1 : ‖v - v'‖ ≤ P + Q := by simpa [P, Q] using norm_le_abs_re_add_abs_im (v - v')
  have n2 : (X + Y) / (1 - 2 * k - k ^ 2) ≤ 2 * ‖R - R'‖ / (1 - 2 * k - k ^ 2) := by gcongr; linarith
  calc ‖v - v'‖ ≤ X + Y + 2 * ((X + Y) / (1 - 2 * k - k ^ 2)) := by linarith
    _ ≤ 2 * ‖R - R'‖ + 2 * (2 * ‖R - R'‖ / (1 - 2 * k - k ^ 2)) := by linarith
    _ ≤ _ := by
        have := norm_nonneg (R - R')
        have e : (3 + 2 / (1 - 2 * k - k ^ 2)) * (2 * ‖R - R'‖) = 3 * (2 * ‖R - R'‖) + 2 * (2 * ‖R - R'‖ / (1 - 2 * k - k ^ 2)) := by ring
        rw [e]; linarith

theorem sol_unique (h0 : 0 ≤ k) (hk : 2 * k + k ^ 2 < 1) (hg : Slope k g) {R v v' : ℂ} (h : Sol g R v) (h' : Sol g R v') : v = v' := by
  have := sol_diff h0 hk hg h h'
  rw [sub_self, norm_zero, mul_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem sol_exists (h0 : 0 ≤ k) (hk : 2 * k + k ^ 2 < 1) (hg : Slope k g) (R : ℂ) : ∃ v, Sol g R v := by
  let F : ℝ → ℝ := fun q => g (R.re - q) - g (R.re - q - (g (R.re - q) - R.im))
  have hF : ContractingWith ⟨2 * k + k ^ 2, by positivity⟩ F := by
    refine ⟨NNReal.coe_lt_coe.1 hk, LipschitzWith.of_dist_le_mul fun q q' => ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have e1 := hg (R.re - q) (R.re - q')
    have e2 := hg (R.re - q - (g (R.re - q) - R.im)) (R.re - q' - (g (R.re - q') - R.im))
    have t1 : |R.re - q - (R.re - q')| = |q - q'| := by rw [show R.re - q - (R.re - q') = -(q - q') by ring, abs_neg]
    rw [t1] at e1
    have t2 : |R.re - q - (g (R.re - q) - R.im) - (R.re - q' - (g (R.re - q') - R.im))| ≤ |q - q'| + k * |q - q'| := by
      rw [show R.re - q - (g (R.re - q) - R.im) - (R.re - q' - (g (R.re - q') - R.im)) = -(q - q') - (g (R.re - q) - g (R.re - q')) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]; linarith
    show |F q - F q'| ≤ (2 * k + k ^ 2) * |q - q'|
    rw [show F q - F q' = (g (R.re - q) - g (R.re - q')) - (g (R.re - q - (g (R.re - q) - R.im)) - g (R.re - q' - (g (R.re - q') - R.im))) by simp only [F]; ring]
    refine (abs_sub _ _).trans ((add_le_add e1 (e2.trans (mul_le_mul_of_nonneg_left t2 h0))).trans (le_of_eq (by ring)))
  have hq := hF.fixedPoint_isFixedPt
  set q := ContractingWith.fixedPoint F hF
  exact ⟨⟨g (R.re - q) - R.im, q⟩, sol_iff.2 ⟨rfl, hq.symm⟩⟩

/-- Size and slope of the side when `R` lies at depth `δ > 0` below the graph. -/
lemma sol_bounds (h0 : 0 ≤ k) (hk : 2 * k + k ^ 2 < 1) (hg : Slope k g) {R v : ℂ} (h : Sol g R v) {δ : ℝ} (hδ : 0 < δ) (e : g R.re - R.im = δ) :
    0 < v.re ∧ v.re ≤ δ / (1 - k ^ 2) ∧ |v.im| ≤ k * v.re := by
  obtain ⟨a1, a2⟩ := sol_iff.1 h
  have e1 := hg (R.re - v.im) R.re
  have e2 := hg (R.re - v.im) (R.re - v.im - v.re)
  rw [show R.re - v.im - R.re = -v.im by ring, abs_neg] at e1
  rw [show R.re - v.im - (R.re - v.im - v.re) = v.re by ring, ← a2] at e2
  have k1 : k < 1 := by nlinarith
  have k2 : 0 < 1 - k ^ 2 := by nlinarith
  have d1 := abs_le.1 (e1.trans (mul_le_mul_of_nonneg_left e2 h0))
  have pos : 0 < v.re := by
    by_contra hn
    push Not at hn
    rw [abs_of_nonpos hn] at d1
    nlinarith [d1.1]
  rw [abs_of_pos pos] at e2 d1
  exact ⟨pos, by rw [le_div_iff₀ k2]; nlinarith [d1.2], e2⟩

/-- The four points are the corners of a square. -/
lemma isSq_corners {R v : ℂ} (hv : v ≠ 0) : IsSq ![R, R + I * v, R + I * v - v, R - v] := by
  refine ⟨R + (I * v - v) / 2, (v - I * v) / 2, I, ?_, Or.inl rfl, fun i => ?_⟩
  · intro h
    have : v * (1 - I) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.1 this with h | h
    · exact hv h
    · have := congrArg Complex.re h; simp at this
  · fin_cases i
    · simp; ring
    · simp; linear_combination (v / 2) * I_sq
    · simp; ring
    · simp; linear_combination (-(v / 2)) * I_sq

/-! ## Graphs over an interval -/

/-- The graph of `w` over the interval `[a, b]`. -/
def Wall (w : ℝ → ℝ) (a b : ℝ) : Set ℂ := {z | z.re ∈ Icc a b ∧ z.im = w z.re}

/-- A slope bound on an interval extends to the line. -/
lemma extend_slope {w : ℝ → ℝ} {a b k : ℝ} (h0 : 0 ≤ k) (hw : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |w s - w t| ≤ k * |s - t|) :
    ∃ g, Slope k g ∧ ∀ s ∈ Icc a b, w s = g s := by
  obtain ⟨g, hg, e⟩ := (LipschitzOnWith.of_dist_le_mul (K := ⟨k, h0⟩) (f := w) (s := Icc a b) (fun s hs t ht => hw s hs t ht)).extend_real
  exact ⟨g, fun s t => hg.dist_le_mul s t, e⟩

end Gap.ParW394
