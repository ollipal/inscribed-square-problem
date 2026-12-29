import Mathlib

/-!
# The polygon `Q(m)`: all inscribed squares are small

Belongs to the paper "Inscribed squares can be small". `Q(m)` (real `m`) is the polygon with the sixteen vertices,
counterclockwise,

    (m, 1), (14, 1), (14, 14), (1, 14), (1, m−9), (−m−3, m−9), (−m−3, 1), (−14, 1),
    (−14, −2), (−m+7, −2), (−m+7, −m+10), (3, −m+10), (3, −13), (10, −13), (10, −m+1), (m, −m+1).

Side `Eᵢ` joins vertex `i` to vertex `i + 1`; all sides are axis-parallel. `Q(m)` runs round the three rectangles
`R₁ = [−m+7, 3] × [−m+10, −2]`, `R₂ = [10, m] × [−m+1, 1]`, `R₃ = [−m−3, 1] × [1, m−9]`, called *rooms* in the names
below, which meet in a central region, the *hub*.

A square is described by its bounding box `[x₁, x₁ + s] × [y₁, y₁ + s]` and a number `t ∈ [0, s]`: its corners,
counterclockwise, are `C0 = (x₁ + s, y₁ + s − t)`, `C1 = (x₁ + t, y₁ + s)`, `C2 = (x₁, y₁ + t)`,
`C3 = (x₁ + s − t, y₁)`. Equivalently, by its centre `c` and half-diagonal `w = (p, q)`: corners `c + w`,
`c + iw`, `c − w`, `c − iw`; the side is `√2 ‖w‖` and the bounding box has side `2 max(|p|, |q|)`.

* **Proposition 5 (iii):** `handproof_iii`. Stronger: `bbox_le` (for every real `m ≥ 35` the bounding box of every
  inscribed square has side at most `32`), `bbox_le_sharp` (`32` is attained), `side_sq_le`, `inscribed_side_le`.
  The proof does not follow the paper: every choice of four sides for the four corners gives a linear system in
  `(cx, cy, p, q, m)`, and each is infeasible for `m ≥ 35`, `p > 16`, `|q| ≤ p` (checked by `linarith`).
* **Proposition 5 (ii):** `big_disc_misses` (the disc meets no side; that it lies inside is not formalised).
* **Lemma 7:** `sep3`.
* **Steps of the proof by hand.** Lemma 9 (c), four corners on inner sides: `lemma1c_hub`. Lemma 13: `lemma4`.
  Lemma 14: `lemma5a_II`, `lemma5a_III`, `lemma5a_IV` (kind (3)), `lemma5b_rows`, `lemma5b_cols` (kind (4)).
  Lemma 15, all 41 cases: `room3_plus`, `room3_minus`, `room3_zero`, `room2_plus`, `room2_minus`, `room2_zero`,
  `room1_plus`, `room1_minus`, `room1_zero`. The passage to the limit is not formalised.

No `sorry`, no `native_decide`; axioms: `propext`, `Classical.choice`, `Quot.sound` (see `Axioms.lean`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Gap.CloverQ

/-! ## Part A. The polygon -/

/-- Side `E0`: `y = 1`, `14 ≤ x ≤ m`. -/
def E0 (m x y : ℝ) : Prop := y = 1 ∧ 14 ≤ x ∧ x ≤ m
/-- Side `E1`: `x = 14`, `1 ≤ y ≤ 14`. -/
def E1 (_m x y : ℝ) : Prop := x = 14 ∧ 1 ≤ y ∧ y ≤ 14
/-- Side `E2`: `y = 14`, `1 ≤ x ≤ 14`. -/
def E2 (_m x y : ℝ) : Prop := y = 14 ∧ 1 ≤ x ∧ x ≤ 14
/-- Side `E3`: `x = 1`, `14 ≤ y ≤ m − 9`. -/
def E3 (m x y : ℝ) : Prop := x = 1 ∧ 14 ≤ y ∧ y ≤ m - 9
/-- Side `E4`: `y = m − 9`, `−m − 3 ≤ x ≤ 1`. -/
def E4 (m x y : ℝ) : Prop := y = m - 9 ∧ -m - 3 ≤ x ∧ x ≤ 1
/-- Side `E5`: `x = −m − 3`, `1 ≤ y ≤ m − 9`. -/
def E5 (m x y : ℝ) : Prop := x = -m - 3 ∧ 1 ≤ y ∧ y ≤ m - 9
/-- Side `E6`: `y = 1`, `−m − 3 ≤ x ≤ −14`. -/
def E6 (m x y : ℝ) : Prop := y = 1 ∧ -m - 3 ≤ x ∧ x ≤ -14
/-- Side `E7`: `x = −14`, `−2 ≤ y ≤ 1`. -/
def E7 (_m x y : ℝ) : Prop := x = -14 ∧ -2 ≤ y ∧ y ≤ 1
/-- Side `E8`: `y = −2`, `−m + 7 ≤ x ≤ −14`. -/
def E8 (m x y : ℝ) : Prop := y = -2 ∧ -m + 7 ≤ x ∧ x ≤ -14
/-- Side `E9`: `x = −m + 7`, `−m + 10 ≤ y ≤ −2`. -/
def E9 (m x y : ℝ) : Prop := x = -m + 7 ∧ -m + 10 ≤ y ∧ y ≤ -2
/-- Side `E10`: `y = −m + 10`, `−m + 7 ≤ x ≤ 3`. -/
def E10 (m x y : ℝ) : Prop := y = -m + 10 ∧ -m + 7 ≤ x ∧ x ≤ 3
/-- Side `E11`: `x = 3`, `−m + 10 ≤ y ≤ −13`. -/
def E11 (m x y : ℝ) : Prop := x = 3 ∧ -m + 10 ≤ y ∧ y ≤ -13
/-- Side `E12`: `y = −13`, `3 ≤ x ≤ 10`. -/
def E12 (_m x y : ℝ) : Prop := y = -13 ∧ 3 ≤ x ∧ x ≤ 10
/-- Side `E13`: `x = 10`, `−m + 1 ≤ y ≤ −13`. -/
def E13 (m x y : ℝ) : Prop := x = 10 ∧ -m + 1 ≤ y ∧ y ≤ -13
/-- Side `E14`: `y = −m + 1`, `10 ≤ x ≤ m`. -/
def E14 (m x y : ℝ) : Prop := y = -m + 1 ∧ 10 ≤ x ∧ x ≤ m
/-- Side `E15`: `x = m`, `−m + 1 ≤ y ≤ 1`. -/
def E15 (m x y : ℝ) : Prop := x = m ∧ -m + 1 ≤ y ∧ y ≤ 1

/-- The point `(x, y)` lies on `Q(m)`. -/
def onQ (m x y : ℝ) : Prop :=
  E0 m x y ∨ E1 m x y ∨ E2 m x y ∨ E3 m x y ∨ E4 m x y ∨ E5 m x y ∨ E6 m x y ∨ E7 m x y ∨
  E8 m x y ∨ E9 m x y ∨ E10 m x y ∨ E11 m x y ∨ E12 m x y ∨ E13 m x y ∨ E14 m x y ∨ E15 m x y

/-- The sides as a family indexed by `Fin 16`. -/
def side (m : ℝ) : Fin 16 → ℝ → ℝ → Prop :=
  ![E0 m, E1 m, E2 m, E3 m, E4 m, E5 m, E6 m, E7 m, E8 m, E9 m, E10 m, E11 m, E12 m, E13 m, E14 m, E15 m]

/-- The hub list (H): the inner sides, the far ends of the long ones dropped. For `m ≥ 20` a point of `Q(m)` at distance less than
`m/2` from the origin (in each coordinate) satisfies it (`hub_list`). -/
def onH (x y : ℝ) : Prop :=
  (y = 1 ∧ 14 ≤ x) ∨ (y = 1 ∧ x ≤ -14) ∨ (y = 14 ∧ 1 ≤ x ∧ x ≤ 14) ∨ (y = -2 ∧ x ≤ -14) ∨
  (y = -13 ∧ 3 ≤ x ∧ x ≤ 10) ∨ (x = 1 ∧ 14 ≤ y) ∨ (x = 14 ∧ 1 ≤ y ∧ y ≤ 14) ∨
  (x = -14 ∧ -2 ≤ y ∧ y ≤ 1) ∨ (x = 3 ∧ y ≤ -13) ∨ (x = 10 ∧ y ≤ -13)

/-- An inscribed square of `Q(m)` with centre `(cx, cy)` and half-diagonal `(p, q)`: the four corners
`(cx + p, cy + q)`, `(cx − q, cy + p)`, `(cx − p, cy − q)`, `(cx + q, cy − p)` lie on `Q(m)`. -/
def sqOnQ (m cx cy p q : ℝ) : Prop :=
  onQ m (cx + p) (cy + q) ∧ onQ m (cx - q) (cy + p) ∧ onQ m (cx - p) (cy - q) ∧ onQ m (cx + q) (cy - p)

section Members
variable {m x y : ℝ}
theorem onQ_of_E0 (h : E0 m x y) : onQ m x y := Or.inl h
theorem onQ_of_E1 (h : E1 m x y) : onQ m x y := Or.inr (Or.inl h)
theorem onQ_of_E2 (h : E2 m x y) : onQ m x y := Or.inr (Or.inr (Or.inl h))
theorem onQ_of_E3 (h : E3 m x y) : onQ m x y := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem onQ_of_E4 (h : E4 m x y) : onQ m x y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem onQ_of_E5 (h : E5 m x y) : onQ m x y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem onQ_of_E6 (h : E6 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem onQ_of_E7 (h : E7 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem onQ_of_E8 (h : E8 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
theorem onQ_of_E9 (h : E9 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
theorem onQ_of_E10 (h : E10 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
theorem onQ_of_E11 (h : E11 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h)))))))))))
theorem onQ_of_E12 (h : E12 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h))))))))))))
theorem onQ_of_E13 (h : E13 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl h)))))))))))))
theorem onQ_of_E14 (h : E14 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl h))))))))))))))
theorem onQ_of_E15 (h : E15 m x y) : onQ m x y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr h))))))))))))))
end Members

/-- Split a hypothesis `onQ m x y` into its sixteen sides, each destructured into its three facts. -/
macro "split16 " h:ident : tactic => `(tactic|
  rcases $h:ident with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
    ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
    ⟨_, _, _⟩ | ⟨_, _, _⟩)

/-- Unfold the sides and the list (H), split every disjunction and conjunction, and close each case by linear
arithmetic. -/
macro "clover_close" : tactic => `(tactic| (
  simp only [onQ, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, onH] at *
  casesm* _ ∨ _, _ ∧ _
  all_goals linarith))

/-! ## Part B. The square formulas -/

/-- The two descriptions of a square agree: with centre `(x₁ + s/2, y₁ + s/2)` and half-diagonal
`(s/2, s/2 − t)`, the corners `c + w`, `c + iw`, `c − w`, `c − iw` are `C0, C1, C2, C3`. -/
theorem bbox_corners (x₁ y₁ s t : ℝ) :
    let cx := x₁ + s / 2; let cy := y₁ + s / 2; let p := s / 2; let q := s / 2 - t
    (cx + p, cy + q) = (x₁ + s, y₁ + s - t) ∧ (cx - q, cy + p) = (x₁ + t, y₁ + s) ∧
    (cx - p, cy - q) = (x₁, y₁ + t) ∧ (cx + q, cy - p) = (x₁ + s - t, y₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

/-- The corners `C0, …, C3` are a counterclockwise square: each side vector is the previous one turned by `90°`,
`(a, b) ↦ (−b, a)`. -/
theorem bbox_rot (x₁ y₁ s t : ℝ) :
    ((x₁ + t) - (x₁ + s), (y₁ + s) - (y₁ + s - t)) = (t - s, t) ∧
    (x₁ - (x₁ + t), (y₁ + t) - (y₁ + s)) = (-t, t - s) ∧
    ((x₁ + s - t) - x₁, y₁ - (y₁ + t)) = (-(t - s), -t) ∧
    ((x₁ + s) - (x₁ + s - t), (y₁ + s - t) - y₁) = (-(-t), -(t - s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

/-- The side of the square: `|C1 − C0|² = t² + (s − t)² ≤ s²` for `0 ≤ t ≤ s`. -/
theorem bbox_side_sq (s t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
    (t - s) ^ 2 + t ^ 2 = t ^ 2 + (s - t) ^ 2 ∧ t ^ 2 + (s - t) ^ 2 ≤ s ^ 2 := by
  constructor
  · ring
  · nlinarith [mul_nonneg ht (sub_nonneg.2 hts)]

/-- The four identities of a counterclockwise square `Cₖ = c + iᵏw`, `Cₖ = (Xₖ, Yₖ)`. -/
def SqEqs (X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : ℝ) : Prop :=
  X₃ - X₁ = Y₀ - Y₂ ∧ Y₁ - Y₃ = X₀ - X₂ ∧ X₀ + X₂ = X₁ + X₃ ∧ Y₀ + Y₂ = Y₁ + Y₃

theorem square_eqs (cx cy p q : ℝ) :
    SqEqs (cx + p) (cy + q) (cx - q) (cy + p) (cx - p) (cy - q) (cx + q) (cy - p) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Relabelling: the half-diagonal turned by `90°` describes the same four points. -/
theorem sqOnQ_rot {m cx cy p q : ℝ} (h : sqOnQ m cx cy p q) : sqOnQ m cx cy (-q) p := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using h1
  · simpa [sub_eq_add_neg] using h2
  · simpa [sub_eq_add_neg] using h3
  · simpa [sub_eq_add_neg] using h0

/-- Every half-diagonal has a quarter-turn `(p', q')` with `|q'| ≤ p'`; `p'` is `max(|p|, |q|)`. -/
theorem normal_form (p q : ℝ) :
    (|q| ≤ p ∧ max |p| |q| = p) ∨ (|p| ≤ -q ∧ max |p| |q| = -q) ∨ (|-q| ≤ -p ∧ max |p| |q| = -p) ∨
      (|-p| ≤ q ∧ max |p| |q| = q) := by
  rcases le_total |q| |p| with h | h
  · rcases le_total 0 p with hp | hp
    · left; rw [abs_of_nonneg hp] at h ⊢; exact ⟨h, max_eq_left h⟩
    · right; right; left; rw [abs_of_nonpos hp] at h ⊢; rw [abs_neg]; exact ⟨h, max_eq_left h⟩
  · rcases le_total 0 q with hq | hq
    · right; right; right; rw [abs_of_nonneg hq] at h ⊢; rw [abs_neg]; exact ⟨h, max_eq_right h⟩
    · right; left; rw [abs_of_nonpos hq] at h ⊢; exact ⟨h, max_eq_right h⟩

/-! ## Part C. Separation of non-adjacent sides (Lemma 7) -/

/-- Sides `i` and `j` are adjacent (consecutive, cyclically). -/
abbrev Adj (i j : Fin 16) : Prop := j = i + 1 ∨ i = j + 1

/-- Try the four ways of proving `d ≤ |X| ∨ d ≤ |Y|` by linear arithmetic. -/
macro "sep_tac" : tactic => `(tactic| first
  | exact Or.inl (le_abs.2 (Or.inl (by linarith)))
  | exact Or.inl (le_abs.2 (Or.inr (by linarith)))
  | exact Or.inr (le_abs.2 (Or.inl (by linarith)))
  | exact Or.inr (le_abs.2 (Or.inr (by linarith))))

/-- **Separation by `3`.** For `m ≥ 30`, two points on different, non-adjacent sides of `Q(m)` differ by at least
`3` in one coordinate (the `104` pairs). -/
theorem sep3 (m : ℝ) (hm : 30 ≤ m) (i j : Fin 16) (hij : i ≠ j) (hadj : ¬ Adj i j) (x y x' y' : ℝ)
    (h : side m i x y) (h' : side m j x' y') : 3 ≤ |x - x'| ∨ 3 ≤ |y - y'| := by
  fin_cases i <;> fin_cases j <;> simp at hij hadj <;>
    simp only [side, Matrix.cons_val, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14,
      E15] at h h' <;> obtain ⟨_, _, _⟩ := h <;> obtain ⟨_, _, _⟩ := h' <;> sep_tac

/-! ## Part D. The large disc (Proposition 5 (ii)) -/

/-- A point is at distance at least `r ≥ 0` from a centre if one coordinate differs by at least `r`. -/
theorem sq_le_of_coord {r dx dy : ℝ} (hr : 0 ≤ r) (h : r ≤ dx ∨ r ≤ -dx ∨ r ≤ dy ∨ r ≤ -dy) :
    r ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
  rcases h with h | h | h | h <;> nlinarith [sq_nonneg dx, sq_nonneg dy]

/-- Close `r² ≤ dx² + dy²` by finding a coordinate that differs by at least `r`. -/
macro "coord_tac" : tactic => `(tactic| (refine sq_le_of_coord (by linarith) ?_; first
  | exact Or.inl (by linarith)
  | exact Or.inr (Or.inl (by linarith))
  | exact Or.inr (Or.inr (Or.inl (by linarith)))
  | exact Or.inr (Or.inr (Or.inr (by linarith)))))

/-- The disc of radius `(m − 10)/2` about `(−m/2 − 1, m/2 − 4)` (the middle of `R₃`) meets no side:
every point of `Q(m)` is at distance at least `(m − 10)/2` from the centre (`m ≥ 30`). -/
theorem big_disc_misses (m : ℝ) (hm : 30 ≤ m) (x y : ℝ) (h : onQ m x y) :
    ((m - 10) / 2) ^ 2 ≤ (x - (-m / 2 - 1)) ^ 2 + (y - (m / 2 - 4)) ^ 2 := by
  simp only [onQ, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    coord_tac

/-! ## Part E. A square that exists -/

/-- The square `Q₀`: centre `(2, 0)`, half-diagonal `(16, 1)`, corners `(18, 1) ∈ E0`, `(1, 16) ∈ E3`,
`(−14, −1) ∈ E7`, `(3, −16) ∈ E11`, side² `= 2(16² + 1²) = 514`; inscribed for `m ≥ 26`. -/
theorem Q0_inscribed (m : ℝ) (hm : 26 ≤ m) : sqOnQ m 2 0 16 1 ∧ 2 * ((16 : ℝ) ^ 2 + 1 ^ 2) = 514 := by
  refine ⟨⟨onQ_of_E0 ⟨by norm_num, by norm_num, by linarith⟩, onQ_of_E3 ⟨by norm_num, by norm_num, by linarith⟩,
    onQ_of_E7 ⟨by norm_num, by norm_num, by norm_num⟩, onQ_of_E11 ⟨by norm_num, by linarith, by norm_num⟩⟩,
    by norm_num⟩

/-! ## Part F. Lemma 13 -/

/-- **Lemma 13.** For no `m` is there a counterclockwise square `C0, …, C3` with `C0 ∈ E0 ∪ E15`, `C1 ∈ E3 ∪ E4`,
`C2 ∈ E5 ∪ E6 ∪ E8 ∪ E9`, `C3 ∈ E10 ∪ E11 ∪ E13 ∪ E14`. -/
theorem lemma4 (m X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : ℝ) (h : SqEqs X₀ Y₀ X₁ Y₁ X₂ Y₂ X₃ Y₃)
    (h0 : E0 m X₀ Y₀ ∨ E15 m X₀ Y₀) (h1 : E3 m X₁ Y₁ ∨ E4 m X₁ Y₁)
    (h2 : E5 m X₂ Y₂ ∨ E6 m X₂ Y₂ ∨ E8 m X₂ Y₂ ∨ E9 m X₂ Y₂)
    (h3 : E10 m X₃ Y₃ ∨ E11 m X₃ Y₃ ∨ E13 m X₃ Y₃ ∨ E14 m X₃ Y₃) : False := by
  unfold SqEqs at h
  clover_close

/-! ## Part G. Lemma 14 -/

/-- **Lemma 14, kind (3), `R₃`.** Corners of type T on `E3` (`x₂ = 1`), `E5` (`x₁ = −m − 3`), `E4`
(`y₂ = m − 9`), `E6` or `E8` (`y₁ ∈ {1, −2}`): width `m + 4`, height `m − 10` or `m − 7`. -/
theorem lemma5a_II (m x₁ x₂ y₁ y₂ : ℝ) (hx₂ : x₂ = 1) (hx₁ : x₁ = -m - 3) (hy₂ : y₂ = m - 9)
    (hy₁ : y₁ = 1 ∨ y₁ = -2) (h : x₂ - x₁ = y₂ - y₁) : False := by
  rcases hy₁ with hy₁ | hy₁ <;> subst hx₂ hx₁ hy₂ hy₁ <;> linarith

/-- **Lemma 14, kind (3), `R₁`.** `x₂ ∈ {3, 10}` (`E11, E13`), `x₁ = −m + 7` (`E9`), `y₂ ∈ {1, −2}`
(`E6, E8`), `y₁ = −m + 10` (`E10`). -/
theorem lemma5a_III (m x₁ x₂ y₁ y₂ : ℝ) (hx₂ : x₂ = 3 ∨ x₂ = 10) (hx₁ : x₁ = -m + 7) (hy₂ : y₂ = 1 ∨ y₂ = -2)
    (hy₁ : y₁ = -m + 10) (h : x₂ - x₁ = y₂ - y₁) : False := by
  rcases hx₂ with hx₂ | hx₂ <;> rcases hy₂ with hy₂ | hy₂ <;> subst hx₂ hx₁ hy₂ hy₁ <;> linarith

/-- **Lemma 14, kind (3), `R₂`.** `x₂ = m` (`E15`), `x₁ ∈ {3, 10}` (`E11, E13`), `y₂ = 1` (`E0`),
`y₁ = −m + 1` (`E14`). -/
theorem lemma5a_IV (m x₁ x₂ y₁ y₂ : ℝ) (hx₂ : x₂ = m) (hx₁ : x₁ = 3 ∨ x₁ = 10) (hy₂ : y₂ = 1)
    (hy₁ : y₁ = -m + 1) (h : x₂ - x₁ = y₂ - y₁) : False := by
  rcases hx₁ with hx₁ | hx₁ <;> subst hx₂ hx₁ hy₂ hy₁ <;> linarith

/-- **Lemma 14, kind (4), the sliding square `[ξ, ξ + 1] × [−1, 0]`.** Corners near `(ξ, 0)` on `E6` or `E8`, near
`(ξ + 1, 0)` on `E0`, near `(ξ, −1)` on `E10`, near `(ξ + 1, −1)` on `E14`; opposite corners (the diagonals of the
bounding box) have equal sums of ordinates, which is impossible. -/
theorem lemma5b_rows (m yTL yTR yBL yBR : ℝ) (hTL : yTL = 1 ∨ yTL = -2) (hTR : yTR = 1) (hBL : yBL = -m + 10)
    (hBR : yBR = -m + 1) (h : yTL + yBR = yTR + yBL) : False := by
  rcases hTL with hTL | hTL <;> subst hTL hTR hBL hBR <;> linarith

/-- **Lemma 14, kind (4), the sliding square `[−1, 0] × [η, η + 1]`.** Abscissae: near `(−1, η)` on `E9`, near
`(−1, η + 1)` on `E5`, near `(0, η)` on `E11` or `E13`, near `(0, η + 1)` on `E3`. -/
theorem lemma5b_cols (m xTL xTR xBL xBR : ℝ) (hTL : xTL = -m - 3) (hTR : xTR = 1) (hBL : xBL = -m + 7)
    (hBR : xBR = 3 ∨ xBR = 10) (h : xTL + xBR = xTR + xBL) : False := by
  rcases hBR with hBR | hBR <;> subst hTL hTR hBL hBR <;> linarith

/-! ## Part H. Lemma 9 (c): squares with four corners of crossing type -/

/-- **Lemma 9 (c), inner sides.** A square (bounding box `[x₁, x₁ + s] × [y₁, y₁ + s]`, `0 ≤ t ≤ s`) with `C0` and
`C2` on horizontal inner sides (`E0, E2, E6, E8, E12`) and `C1`, `C3` on vertical inner sides (`E1, E3, E7, E11,
E13`) has `s ≤ 56`, for every `m`. -/
theorem lemma1c_hub (m x₁ y₁ s t : ℝ) (hs : 56 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (h0 : E0 m (x₁ + s) (y₁ + s - t) ∨ E2 m (x₁ + s) (y₁ + s - t) ∨ E6 m (x₁ + s) (y₁ + s - t) ∨
      E8 m (x₁ + s) (y₁ + s - t) ∨ E12 m (x₁ + s) (y₁ + s - t))
    (h1 : E1 m (x₁ + t) (y₁ + s) ∨ E3 m (x₁ + t) (y₁ + s) ∨ E7 m (x₁ + t) (y₁ + s) ∨
      E11 m (x₁ + t) (y₁ + s) ∨ E13 m (x₁ + t) (y₁ + s))
    (h2 : E0 m x₁ (y₁ + t) ∨ E2 m x₁ (y₁ + t) ∨ E6 m x₁ (y₁ + t) ∨ E8 m x₁ (y₁ + t) ∨ E12 m x₁ (y₁ + t))
    (h3 : E1 m (x₁ + s - t) y₁ ∨ E3 m (x₁ + s - t) y₁ ∨ E7 m (x₁ + s - t) y₁ ∨ E11 m (x₁ + s - t) y₁ ∨
      E13 m (x₁ + s - t) y₁) : False := by
  clover_close

/-! ## Part I. Lemma 15: nearly axis-parallel squares at one of the three rectangles

In each of the nine theorems, three corners lie on the sides that reach the three far vertices of the rectangle
(as the table of limit positions gives them), the fourth (the hub corner) is on the list (H), the bounding box is
in `Ω`, and `t` has the sign of the case: **(+)** `t > 0`, **(−)** `s − t > 0`, **(0)** `t = 0`. Each is
impossible. The corners are `C0 = (x₁ + s, y₁ + s − t)`, `C1 = (x₁ + t, y₁ + s)`, `C2 = (x₁, y₁ + t)`,
`C3 = (x₁ + s − t, y₁)`. -/

/-- **(H).** For `m ≥ 20` a point of `Q(m)` with `|x|, |y| < m/2` is on the list (H): the far sides are at distance
at least `m − 10 ≥ m/2`. -/
theorem hub_list (m x y : ℝ) (hm : 20 ≤ m) (h : onQ m x y) (hx : |x| < m / 2) (hy : |y| < m / 2) :
    onH x y := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  simp only [onQ, onH, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15] at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩)))
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h3⟩))))))))
  · exfalso; linarith
  · exfalso; linarith

/-- `R₃`, case (+): `C0 ∈ E3 ∪ E4`, `C1 ∈ E4 ∪ E5`, `C2 ∈ E5 ∪ E6 ∪ E8 ∪ E9`, hub corner `C3`. -/
theorem room3_plus (m x₁ y₁ s t : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (ht : 0 < t) (hts : t ≤ s)
    (h0 : E3 m (x₁ + s) (y₁ + s - t) ∨ E4 m (x₁ + s) (y₁ + s - t))
    (h1 : E4 m (x₁ + t) (y₁ + s) ∨ E5 m (x₁ + t) (y₁ + s))
    (h2 : E5 m x₁ (y₁ + t) ∨ E6 m x₁ (y₁ + t) ∨ E8 m x₁ (y₁ + t) ∨ E9 m x₁ (y₁ + t))
    (h3 : onH (x₁ + s - t) y₁) : False := by
  clover_close

/-- `R₃`, case (−): `C1 ∈ E3 ∪ E4`, `C2 ∈ E4 ∪ E5`, `C3 ∈ E5 ∪ E6 ∪ E8 ∪ E9`, hub corner `C0`. -/
theorem room3_minus (m x₁ y₁ s t : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (ht : 0 ≤ t) (hts : t < s)
    (h1 : E3 m (x₁ + t) (y₁ + s) ∨ E4 m (x₁ + t) (y₁ + s))
    (h2 : E4 m x₁ (y₁ + t) ∨ E5 m x₁ (y₁ + t))
    (h3 : E5 m (x₁ + s - t) y₁ ∨ E6 m (x₁ + s - t) y₁ ∨ E8 m (x₁ + s - t) y₁ ∨ E9 m (x₁ + s - t) y₁)
    (h0 : onH (x₁ + s) (y₁ + s - t)) : False := by
  clover_close

/-- `R₃`, case (0): the corners are the vertices of the bounding box; hub corner `(x₂, y₁)`. -/
theorem room3_zero (m x₁ y₁ s : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (hs : 0 < s)
    (h0 : E3 m (x₁ + s) (y₁ + s) ∨ E4 m (x₁ + s) (y₁ + s))
    (h1 : E4 m x₁ (y₁ + s) ∨ E5 m x₁ (y₁ + s))
    (h2 : E5 m x₁ y₁ ∨ E6 m x₁ y₁ ∨ E8 m x₁ y₁ ∨ E9 m x₁ y₁)
    (h3 : onH (x₁ + s) y₁) : False := by
  clover_close

/-- `R₂`, case (+): `C0 ∈ E0 ∪ E15`, `C2 ∈ E10 ∪ E11 ∪ E13 ∪ E14`, `C3 ∈ E14 ∪ E15`, hub corner
`C1`. -/
theorem room2_plus (m x₁ y₁ s t : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (ht : 0 < t) (hts : t ≤ s)
    (h0 : E0 m (x₁ + s) (y₁ + s - t) ∨ E15 m (x₁ + s) (y₁ + s - t))
    (h2 : E10 m x₁ (y₁ + t) ∨ E11 m x₁ (y₁ + t) ∨ E13 m x₁ (y₁ + t) ∨ E14 m x₁ (y₁ + t))
    (h3 : E14 m (x₁ + s - t) y₁ ∨ E15 m (x₁ + s - t) y₁)
    (h1 : onH (x₁ + t) (y₁ + s)) : False := by
  clover_close

/-- `R₂`, case (−): `C0 ∈ E14 ∪ E15`, `C1 ∈ E0 ∪ E15`, `C3 ∈ E10 ∪ E11 ∪ E13 ∪ E14`, hub corner
`C2`. -/
theorem room2_minus (m x₁ y₁ s t : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (ht : 0 ≤ t) (hts : t < s)
    (h0 : E14 m (x₁ + s) (y₁ + s - t) ∨ E15 m (x₁ + s) (y₁ + s - t))
    (h1 : E0 m (x₁ + t) (y₁ + s) ∨ E15 m (x₁ + t) (y₁ + s))
    (h3 : E10 m (x₁ + s - t) y₁ ∨ E11 m (x₁ + s - t) y₁ ∨ E13 m (x₁ + s - t) y₁ ∨ E14 m (x₁ + s - t) y₁)
    (h2 : onH x₁ (y₁ + t)) : False := by
  clover_close

/-- `R₂`, case (0): hub corner `(x₁, y₂)`. -/
theorem room2_zero (m x₁ y₁ s : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (hs : 0 < s)
    (h0 : E0 m (x₁ + s) (y₁ + s) ∨ E15 m (x₁ + s) (y₁ + s))
    (h2 : E10 m x₁ y₁ ∨ E11 m x₁ y₁ ∨ E13 m x₁ y₁ ∨ E14 m x₁ y₁)
    (h3 : E14 m (x₁ + s) y₁ ∨ E15 m (x₁ + s) y₁)
    (h1 : onH x₁ (y₁ + s)) : False := by
  clover_close

/-- `R₁`, case (+): `C1 ∈ E5 ∪ E6 ∪ E8 ∪ E9`, `C2 ∈ E9 ∪ E10`, `C3 ∈ E10 ∪ E11 ∪ E13 ∪ E14`, hub
corner `C0`. -/
theorem room1_plus (m x₁ y₁ s t : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (ht : 0 < t) (hts : t ≤ s)
    (h1 : E5 m (x₁ + t) (y₁ + s) ∨ E6 m (x₁ + t) (y₁ + s) ∨ E8 m (x₁ + t) (y₁ + s) ∨ E9 m (x₁ + t) (y₁ + s))
    (h2 : E9 m x₁ (y₁ + t) ∨ E10 m x₁ (y₁ + t))
    (h3 : E10 m (x₁ + s - t) y₁ ∨ E11 m (x₁ + s - t) y₁ ∨ E13 m (x₁ + s - t) y₁ ∨ E14 m (x₁ + s - t) y₁)
    (h0 : onH (x₁ + s) (y₁ + s - t)) : False := by
  clover_close

/-- `R₁`, case (−): `C0 ∈ E10 ∪ E11 ∪ E13 ∪ E14`, `C2 ∈ E5 ∪ E6 ∪ E8 ∪ E9`, `C3 ∈ E9 ∪ E10`, hub
corner `C1`. -/
theorem room1_minus (m x₁ y₁ s t : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (ht : 0 ≤ t) (hts : t < s)
    (h0 : E10 m (x₁ + s) (y₁ + s - t) ∨ E11 m (x₁ + s) (y₁ + s - t) ∨ E13 m (x₁ + s) (y₁ + s - t) ∨
      E14 m (x₁ + s) (y₁ + s - t))
    (h2 : E5 m x₁ (y₁ + t) ∨ E6 m x₁ (y₁ + t) ∨ E8 m x₁ (y₁ + t) ∨ E9 m x₁ (y₁ + t))
    (h3 : E9 m (x₁ + s - t) y₁ ∨ E10 m (x₁ + s - t) y₁)
    (h1 : onH (x₁ + t) (y₁ + s)) : False := by
  clover_close

/-- `R₁`, case (0): hub corner `(x₂, y₂)`. -/
theorem room1_zero (m x₁ y₁ s : ℝ) (hm : 57 ≤ m)
    (hΩ : -m - 3 ≤ x₁ ∧ x₁ + s ≤ m ∧ -m + 1 ≤ y₁ ∧ y₁ + s ≤ m - 9) (hs : 0 < s)
    (h1 : E5 m x₁ (y₁ + s) ∨ E6 m x₁ (y₁ + s) ∨ E8 m x₁ (y₁ + s) ∨ E9 m x₁ (y₁ + s))
    (h2 : E9 m x₁ y₁ ∨ E10 m x₁ y₁)
    (h3 : E10 m (x₁ + s) y₁ ∨ E11 m (x₁ + s) y₁ ∨ E13 m (x₁ + s) y₁ ∨ E14 m (x₁ + s) y₁)
    (h0 : onH (x₁ + s) (y₁ + s)) : False := by
  clover_close

/-! ## Part J. The theorem: every inscribed square of `Q(m)` is small

The proof in the paper gives side at most `56` for `m ≥ 1566`. The exhaustive case split below gives more: for every
real `m ≥ 35` every inscribed square has `|p|, |q| ≤ 16`, so its bounding box has side at most `32` and its side is
at most `32`; the square `Q₀` (half-diagonal `(16, 1)`) attains the bounding box. -/

/-- The case `C0 ∈ E0` of `core`. -/
theorem core_E0 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E0 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E1` of `core`. -/
theorem core_E1 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E1 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E2` of `core`. -/
theorem core_E2 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E2 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E3` of `core`. -/
theorem core_E3 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E3 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E4` of `core`. -/
theorem core_E4 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E4 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E5` of `core`. -/
theorem core_E5 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E5 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E6` of `core`. -/
theorem core_E6 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E6 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E7` of `core`. -/
theorem core_E7 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E7 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E8` of `core`. -/
theorem core_E8 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E8 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E9` of `core`. -/
theorem core_E9 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E9 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E10` of `core`. -/
theorem core_E10 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E10 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E11` of `core`. -/
theorem core_E11 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E11 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E12` of `core`. -/
theorem core_E12 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E12 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E13` of `core`. -/
theorem core_E13 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E13 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E14` of `core`. -/
theorem core_E14 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E14 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- The case `C0 ∈ E15` of `core`. -/
theorem core_E15 (m cx cy p q : ℝ) (hm : 35 ≤ m) (hp : 16 < p) (hq : |q| ≤ p)
    (h0 : E15 m (cx + p) (cy + q)) (h1 : onQ m (cx - q) (cy + p)) (h2 : onQ m (cx - p) (cy - q))
    (h3 : onQ m (cx + q) (cy - p)) : False := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨_, _, _⟩ := h0
  split16 h2 <;> first | linarith | (split16 h1 <;> first | linarith | (split16 h3 <;> linarith))

/-- **Core.** For `m ≥ 35` an inscribed square of `Q(m)` with half-diagonal `(p, q)`, `|q| ≤ p`, has `p ≤ 16`:
each of the `16⁴` choices of sides for the four corners is a linear system in `(cx, cy, p, q, m)`, without solution
when `p > 16` (the opposite corner `C2` is split first, then `C1`, then `C3`; most branches close early). -/
theorem core (m cx cy p q : ℝ) (hm : 35 ≤ m) (hq : |q| ≤ p) (h : sqOnQ m cx cy p q) : p ≤ 16 := by
  rcases le_or_gt p 16 with hp | hp
  · exact hp
  exfalso
  obtain ⟨h0, h1, h2, h3⟩ := h
  rcases h0 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact core_E0 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E1 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E2 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E3 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E4 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E5 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E6 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E7 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E8 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E9 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E10 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E11 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E12 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E13 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E14 m cx cy p q hm hp hq h0 h1 h2 h3
  · exact core_E15 m cx cy p q hm hp hq h0 h1 h2 h3

/-- **Theorem (bounding box).** For every real `m ≥ 35`, every inscribed square of `Q(m)` (centre `(cx, cy)`,
half-diagonal `(p, q)`) has `|p| ≤ 16` and `|q| ≤ 16`: its bounding box has side `2 max(|p|, |q|) ≤ 32`. -/
theorem bbox_le (m cx cy p q : ℝ) (hm : 35 ≤ m) (h : sqOnQ m cx cy p q) : |p| ≤ 16 ∧ |q| ≤ 16 := by
  have h1 := sqOnQ_rot h
  have h2 := sqOnQ_rot h1
  have h3 := sqOnQ_rot h2
  suffices hmax : max |p| |q| ≤ 16 from ⟨le_trans (le_max_left _ _) hmax, le_trans (le_max_right _ _) hmax⟩
  rcases normal_form p q with ⟨hn, e⟩ | ⟨hn, e⟩ | ⟨hn, e⟩ | ⟨hn, e⟩ <;> rw [e]
  · exact core m cx cy p q hm hn h
  · exact core m cx cy (-q) p hm hn h1
  · exact core m cx cy (-p) (-q) hm hn h2
  · exact core m cx cy q (-p) hm hn (by simpa using h3)

/-- The bound `16` is attained: `Q₀` (half-diagonal `(16, 1)`) is inscribed for every `m ≥ 26`. -/
theorem bbox_le_sharp (m : ℝ) (hm : 26 ≤ m) : ∃ cx cy p q : ℝ, sqOnQ m cx cy p q ∧ max |p| |q| = 16 :=
  ⟨2, 0, 16, 1, (Q0_inscribed m hm).1, by norm_num⟩

/-- **Theorem (side).** For every real `m ≥ 35` every inscribed square of `Q(m)` has side² `= 2(p² + q²) ≤ 32²`. -/
theorem side_sq_le (m cx cy p q : ℝ) (hm : 35 ≤ m) (h : sqOnQ m cx cy p q) : 2 * (p ^ 2 + q ^ 2) ≤ 32 ^ 2 := by
  obtain ⟨hp, hq⟩ := bbox_le m cx cy p q hm h
  have hp2 : p ^ 2 ≤ 16 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hq2 : q ^ 2 ≤ 16 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  linarith

/-- **Theorem, in `ℂ`.** For every real `m ≥ 35`: if `z + w`, `z + iw`, `z − w`, `z − iw` lie on `Q(m)`, then
`|Re w|, |Im w| ≤ 16` and the side `√2 ‖w‖` is at most `32`. -/
theorem inscribed_side_le (m : ℝ) (hm : 35 ≤ m) (z w : ℂ)
    (h0 : onQ m (z + w).re (z + w).im) (h1 : onQ m (z + Complex.I * w).re (z + Complex.I * w).im)
    (h2 : onQ m (z - w).re (z - w).im) (h3 : onQ m (z - Complex.I * w).re (z - Complex.I * w).im) :
    |w.re| ≤ 16 ∧ |w.im| ≤ 16 ∧ Real.sqrt 2 * ‖w‖ ≤ 32 := by
  have h : sqOnQ m z.re z.im w.re w.im := by
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im] at h0 h1 h2 h3
    refine ⟨h0, ?_, h2, ?_⟩
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg] using h3
  obtain ⟨hp, hq⟩ := bbox_le m _ _ _ _ hm h
  refine ⟨hp, hq, ?_⟩
  have hs := side_sq_le m _ _ _ _ hm h
  rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_mul (by norm_num)]
  calc Real.sqrt (2 * (w.re * w.re + w.im * w.im)) ≤ Real.sqrt (32 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = 32 := Real.sqrt_sq (by norm_num)

/-- **Proposition 5 (iii)**: for every real `m ≥ 1566` the bounding box of every inscribed
square of `Q(m)` has side at most `56`, and so has the square. (A corollary of `bbox_le`, which needs only
`m ≥ 35` and gives `32`.) -/
theorem handproof_iii (m cx cy p q : ℝ) (hm : 1566 ≤ m) (h : sqOnQ m cx cy p q) :
    2 * max |p| |q| ≤ 56 ∧ 2 * (p ^ 2 + q ^ 2) ≤ 56 ^ 2 := by
  obtain ⟨hp, hq⟩ := bbox_le m cx cy p q (by linarith) h
  have hs := side_sq_le m cx cy p q (by linarith) h
  exact ⟨by have := max_le hp hq; linarith, by linarith⟩

end Gap.CloverQ
