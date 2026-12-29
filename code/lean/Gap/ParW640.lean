import Mathlib
import Gap.FermatW8
import Gap.ParW303
import Gap.Round42

/-!
# ParW640: how winding forces an inscribed square

Paper: "How winding forces an inscribed square", Theorem A, Remarks 3 and 4, and the example after Proposition 5.

**In words.** A path has three consecutive parts. The middle part lies in an annulus `r₁ ≤ |z - c| ≤ r₂` of area less than the area of its hole. The first part begins, and the last part ends, on one of the two circles of radius
`r₀ < r₁`, `r₃ > r₂` that bound neighbouring annuli of the same area; it may be the same circle or two different ones. On the first and on the last part the argument about `c` stays within `τ` turns of its value at the common
point with the middle part. *If the net change of the argument along the middle part is at least `8τ + 5` turns, the path contains the four vertices of a square.* Its side is greater than `r₁`, and `c` is inside its circumscribed
circle. The path may cross itself and turn back.

* `theoremA` in terms of a lifted argument; **`theoremA_paper`** with areas and four points, in the words of the paper; `theoremA_K` with a constant `K`.
* `theoremA_ends` (Remark 3): the three parts need not be separated.
* **`no_square_spiral`** (the example after Proposition 5): for every `N ≥ 0` an arc `|z|² = 2 - 3s/2` that satisfies the other hypotheses with `τ = N`, makes `N` turns in its middle part and contains no square.

**The proof** is that of the paper, with these differences. The added ends are bounded, so the constants `M`, `δ`, `ω*` do not occur. `core` is the topological part without geometry: the corners are numbered by the order of their
angles, and `order` gives the two orders that occur. `outer`: while a corner is on an added end, one contribution is larger than the other three together. A path with decreasing argument is reversed, not reflected.

That a path which avoids `c` has a continuous argument is a hypothesis here: the argument is given together with the path.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
open scoped ComplexConjugate

namespace Gap.ParW640
open Gap.ParW303

/-! ## The signs -/

/-- One corner, seen from the first end of the path. `t` its parameter (`t < 0`: on the added end), `Y` its angle, `c` the size of its contribution to `x₀ - x₁ + x₂ - x₃` (in units of half the width of the annulus);
`α` the angle at the first point of the path, `a` the angle where the path enters the middle part, `V` the size far out on the added end. The three cases: on the added end; on the first end part; in the annulus. -/
def Pos (a α τ V t Y c : ℝ) : Prop :=
  (t < 0 ∧ Y ≤ α ∧ 3 < c ∧ c ≤ V ∧ (Y = α ∨ c = V)) ∨ (0 ≤ t ∧ a - τ ≤ Y ∧ Y ≤ a + τ ∧ 0 ≤ c ∧ c ≤ 4) ∨ (0 ≤ t ∧ 0 ≤ c ∧ c ≤ 1)

/-- **The sum is not zero while a corner is on the added end.** The angles are in the order `Y₀ < Y₁ < Y₂ < Y₃` with gaps `> 2τ`; the sizes far out are `25, 13, 7, 4`. If no contribution is larger than the sum of
the three others, no corner is on the added end. -/
lemma outer {a α τ t₀ t₁ t₂ t₃ Y₀ Y₁ Y₂ Y₃ c₀ c₁ c₂ c₃ : ℝ} (hτ : 0 ≤ τ) (l : a - τ ≤ α) (l' : α ≤ a + τ) (g1 : Y₀ + 2 * τ < Y₁) (g2 : Y₁ + 2 * τ < Y₂) (g3 : Y₂ + 2 * τ < Y₃)
    (h0 : Pos a α τ 25 t₀ Y₀ c₀) (h1 : Pos a α τ 13 t₁ Y₁ c₁) (h2 : Pos a α τ 7 t₂ Y₂ c₂) (h3 : Pos a α τ 4 t₃ Y₃ c₃)
    (s0 : c₀ ≤ c₁ + c₂ + c₃) (s1 : c₁ ≤ c₀ + c₂ + c₃) (s2 : c₂ ≤ c₀ + c₁ + c₃) (s3 : c₃ ≤ c₀ + c₁ + c₂) : 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ := by
  rcases h0 with ⟨p0, q0, r0, u0, v0 | v0⟩ | ⟨p0, q0, r0, u0, v0⟩ | ⟨p0, q0, r0⟩ <;>
  rcases h1 with ⟨p1, q1, r1, u1, v1 | v1⟩ | ⟨p1, q1, r1, u1, v1⟩ | ⟨p1, q1, r1⟩ <;>
  first
  | (exfalso; linarith)
  | (rcases h2 with ⟨p2, q2, r2, u2, v2 | v2⟩ | ⟨p2, q2, r2, u2, v2⟩ | ⟨p2, q2, r2⟩ <;>
     first
     | (exfalso; linarith)
     | (rcases h3 with ⟨p3, q3, r3, u3, v3 | v3⟩ | ⟨p3, q3, r3, u3, v3⟩ | ⟨p3, q3, r3⟩ <;>
        first
        | exact ⟨p0, p1, p2, p3⟩
        | (exfalso; linarith)))

/-! ## The prolonged path -/

/-- Projection to `[0, 1]`. -/
noncomputable def pr (s : ℝ) : ℝ := max 0 (min 1 s)
lemma pr_mem (s : ℝ) : pr s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma pr_id {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : pr s = s := by rw [pr, min_eq_right h1, max_eq_right h0]
lemma pr_neg {s : ℝ} (h : s ≤ 0) : pr s = 0 := by rw [pr, max_eq_left ((min_le_right _ _).trans h)]
lemma pr_big {s : ℝ} (h : 1 ≤ s) : pr s = 1 := by rw [pr, min_eq_left h, max_eq_right zero_le_one]
lemma pr_pos {s : ℝ} (h : 0 < s) : 0 < pr s := lt_max_of_lt_right (lt_min zero_lt_one h)
lemma cpr : Continuous pr := by unfold pr; fun_prop

/-- Values cut off at `±4`. -/
noncomputable def cl (t : ℝ) : ℝ := max (-4) (min 4 t)
lemma ccl : Continuous cl := by unfold cl; fun_prop
lemma cl_abs (t : ℝ) : |cl t| ≤ 4 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma cl_id {t : ℝ} (h : |t| ≤ 4) : cl t = t := by rw [abs_le] at h; rw [cl, min_eq_right h.2, max_eq_right h.1]
/-- A value that is cut off has size `4`. -/
lemma cl_or (t : ℝ) : cl t = t ∨ |cl t| = 4 := by
  rcases le_or_gt |t| 4 with h | h
  · exact Or.inl (cl_id h)
  · right
    rcases lt_abs.1 h with h | h
    · rw [cl, min_eq_left h.le]; norm_num
    · rw [cl, min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num

/-- The sizes far out on the first added end and on the last one, by the place of the corner in the order of the angles. -/
def V : Fin 4 → ℝ := ![25, 13, 7, 4]
def V' : Fin 4 → ℝ := ![4, 7, 13, 25]
lemma V_ge (i : Fin 4) : 4 ≤ V i ∧ V i ≤ 25 := by fin_cases i <;> norm_num [V]
lemma V'_ge (i : Fin 4) : 4 ≤ V' i ∧ V' i ≤ 25 := by fin_cases i <;> norm_num [V']

/-- The angle, prolonged: on the added ends it first rests (for one unit of the parameter) and then turns on with speed `L`. -/
noncomputable def An (A : ℝ → ℝ) (L s : ℝ) : ℝ := A (pr s) + L * (min (s + 1) 0 + max (s - 2) 0)
/-- The level, prolonged: on the added ends it moves away while the angle rests, and then stays. -/
noncomputable def Co (y : ℝ → ℝ) (e₀ e₁ : ℝ) (i : Fin 4) (s : ℝ) : ℝ := cl (y (pr s)) + e₀ * (V i - 3) * pr (-s) + e₁ * (V' i - 3) * pr (s - 1)

section
variable {A y : ℝ → ℝ} {L e₀ e₁ : ℝ}

lemma An_mid {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : An A L s = A s := by
  rw [An, pr_id h0 h1, min_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma Co_mid (i : Fin 4) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Co y e₀ e₁ i s = cl (y s) := by
  rw [Co, pr_id h0 h1, pr_neg (s := -s) (by linarith), pr_neg (s := s - 1) (by linarith)]; ring

lemma An_left {s : ℝ} (h : s < 0) : An A L s = A 0 + L * min (s + 1) 0 := by
  rw [An, pr_neg h.le, max_eq_right (by linarith), add_zero]
lemma An_right {s : ℝ} (h : 1 < s) : An A L s = A 1 + L * max (s - 2) 0 := by
  rw [An, pr_big h.le, min_eq_right (by linarith), zero_add]

lemma e_abs {e : ℝ} (h : |e| = 1) : |3 * e| ≤ 4 := by rw [abs_mul, h]; norm_num

lemma Co_left (i : Fin 4) (y0 : y 0 = 3 * e₀) (he : |e₀| = 1) {s : ℝ} (h : s < 0) : Co y e₀ e₁ i s = e₀ * (3 + (V i - 3) * pr (-s)) := by
  rw [Co, pr_neg h.le, y0, cl_id (e_abs he), pr_neg (s := s - 1) (by linarith)]; ring
lemma Co_right (i : Fin 4) (y1 : y 1 = 3 * e₁) (he : |e₁| = 1) {s : ℝ} (h : 1 < s) : Co y e₀ e₁ i s = e₁ * (3 + (V' i - 3) * pr (s - 1)) := by
  rw [Co, pr_big h.le, y1, cl_id (e_abs he), pr_neg (s := -s) (by linarith)]; ring

/-- The size on an added end: between `3` and the size far out, which is reached before the angle moves. -/
lemma size_aux {e v u : ℝ} (he : |e| = 1) (hv : 4 ≤ v) (hu : 0 < u) : 3 < |e * (3 + (v - 3) * pr u)| ∧ |e * (3 + (v - 3) * pr u)| ≤ v ∧ (1 ≤ u → |e * (3 + (v - 3) * pr u)| = v) := by
  have h1 := pr_pos hu
  have h2 := (pr_mem u).2
  have h3 : 0 < (v - 3) * pr u := mul_pos (by linarith) h1
  rw [abs_mul, he, one_mul, abs_of_pos (by linarith)]
  exact ⟨by linarith, by nlinarith, fun h => by rw [pr_big h]; ring⟩

lemma left (hL : 0 < L) (i : Fin 4) (y0 : y 0 = 3 * e₀) (he : |e₀| = 1) {s : ℝ} (h : s < 0) :
    An A L s ≤ A 0 ∧ 3 < |Co y e₀ e₁ i s| ∧ |Co y e₀ e₁ i s| ≤ V i ∧ (An A L s = A 0 ∨ |Co y e₀ e₁ i s| = V i) := by
  obtain ⟨a1, a2, a3⟩ := size_aux (u := -s) he (V_ge i).1 (by linarith)
  rw [Co_left i y0 he h, An_left h]
  refine ⟨?_, a1, a2, ?_⟩
  · have := mul_nonneg hL.le (neg_nonneg.2 (min_le_right (s + 1) 0)); linarith
  · rcases le_or_gt (-1) s with h' | h'
    · left; rw [min_eq_right (by linarith)]; ring
    · right; exact a3 (by linarith)

lemma right (hL : 0 < L) (i : Fin 4) (y1 : y 1 = 3 * e₁) (he : |e₁| = 1) {s : ℝ} (h : 1 < s) :
    A 1 ≤ An A L s ∧ 3 < |Co y e₀ e₁ i s| ∧ |Co y e₀ e₁ i s| ≤ V' i ∧ (An A L s = A 1 ∨ |Co y e₀ e₁ i s| = V' i) := by
  obtain ⟨a1, a2, a3⟩ := size_aux (u := s - 1) he (V'_ge i).1 (by linarith)
  rw [Co_right i y1 he h, An_right h]
  refine ⟨?_, a1, a2, ?_⟩
  · have := mul_nonneg hL.le (le_max_right (s - 2) 0); linarith
  · rcases le_or_gt s 2 with h' | h'
    · left; rw [max_eq_right (by linarith)]; ring
    · right; exact a3 (by linarith)

lemma Co_abs (hL : 0 < L) (i : Fin 4) (y0 : y 0 = 3 * e₀) (he₀ : |e₀| = 1) (y1 : y 1 = 3 * e₁) (he₁ : |e₁| = 1) (s : ℝ) : |Co y e₀ e₁ i s| ≤ 25 := by
  rcases lt_or_ge s 0 with h | h
  · exact (left (A := fun _ => 0) hL i y0 he₀ h).2.2.1.trans (V_ge i).2
  rcases le_or_gt s 1 with h' | h'
  · rw [Co_mid i h h']; linarith [cl_abs (y s)]
  · exact (right (A := fun _ => 0) hL i y1 he₁ h').2.2.1.trans (V'_ge i).2
end

lemma abs_sum {a b c d : ℝ} (h : a + b + c + d = 0) : |a| ≤ |b| + |c| + |d| ∧ |b| ≤ |a| + |c| + |d| ∧ |c| ≤ |a| + |b| + |d| ∧ |d| ≤ |a| + |b| + |c| := by
  have := neg_abs_le a; have := neg_abs_le b; have := neg_abs_le c; have := neg_abs_le d
  have := le_abs_self a; have := le_abs_self b; have := le_abs_self c; have := le_abs_self d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-! ## The system: five equations in five unknowns -/

/-- **The core, without geometry.** `A` the angle in turns, `y` the level, both along the path; `|y| ≤ 1` where the angle is not within `τ` of `a` or of `a'`, `y = ±3` at the two ends of the path. Four corners, numbered by the order of
their angles, with prescribed angles `ψ + N i + ω i`, gaps of `N` in `[2τ + ½, 2τ + 3/2)`, `|ω| < ¼`, and signs `sg i = ±1`; the first corner and the last one see opposite signs at the two ends.
Then for some direction `ψ` there are four parameters with these angles and with `Σ sg i · y = 0`, and at most one of them has `|y| > 1`. -/
theorem core {A y : ℝ → ℝ} (cA : ContinuousOn A (Icc 0 1)) (cy : ContinuousOn y (Icc 0 1)) {τ a a' e₀ e₁ : ℝ}
    (H : ∀ s ∈ Icc (0 : ℝ) 1, |y s| ≤ 1 ∨ |A s - a| ≤ τ ∨ |A s - a'| ≤ τ) (he₀ : |e₀| = 1) (he₁ : |e₁| = 1) (y0 : y 0 = 3 * e₀) (y1 : y 1 = 3 * e₁)
    (start : |A 0 - a| ≤ τ) (fin : |A 1 - a'| ≤ τ) (turn : 8 * τ + 5 ≤ a' - a)
    {sg : Fin 4 → ℝ} (hsg : ∀ i, |sg i| = 1) (opp : sg 3 * e₁ = -(sg 0 * e₀))
    {N : Fin 4 → ℝ} (n1 : 2 * τ + 1 / 2 ≤ N 1 - N 0 ∧ N 1 - N 0 < 2 * τ + 3 / 2) (n2 : 2 * τ + 1 / 2 ≤ N 2 - N 1 ∧ N 2 - N 1 < 2 * τ + 3 / 2) (n3 : 2 * τ + 1 / 2 ≤ N 3 - N 2 ∧ N 3 - N 2 < 2 * τ + 3 / 2)
    {ω : Fin 4 → (Fin 4 → ℝ) → ℝ} (cω : ∀ i, Continuous (ω i)) (hω : ∀ i p, |ω i p| < 1 / 4) :
    ∃ ψ : ℝ, ∃ p : Fin 4 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, A (p i) = ψ + N i + ω i p) ∧ sg 0 * y (p 0) + sg 1 * y (p 1) + sg 2 * y (p 2) + sg 3 * y (p 3) = 0 ∧
      ∀ i j, i ≠ j → |y (p i)| ≤ 1 ∨ |y (p j)| ≤ 1 := by
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans start
  have w0 := abs_le.1 start
  have w1 := abs_le.1 fin
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cA
  have hM' : ∀ s, |A (pr s)| ≤ M := fun s => by have := hM _ (pr_mem s); rwa [Real.norm_eq_abs] at this
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have a0 := abs_le.1 (hM' 0); rw [pr_neg le_rfl] at a0
  have a1 := abs_le.1 (hM' 1); rw [pr_big le_rfl] at a1
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, |N i| ≤ B := ⟨|N 0| + |N 1| + |N 2| + |N 3|, fun i => by
    have := abs_nonneg (N 0); have := abs_nonneg (N 1); have := abs_nonneg (N 2); have := abs_nonneg (N 3)
    fin_cases i <;> simp <;> linarith⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set hi5 := M + B + 2 with hhi5
  set L := 2 * M + 2 * B + 4 with hL
  have L0 : 0 < L := by positivity
  have cAn : Continuous (An A L) := by
    unfold An
    exact (cA.comp_continuous cpr pr_mem).add (by fun_prop)
  have cCo : ∀ i, Continuous (Co y e₀ e₁ i) := fun i => by
    have h1 : Continuous fun s => y (pr s) := cy.comp_continuous cpr pr_mem
    have h2 := cpr; have h3 : Continuous fun s => cl (y (pr s)) := ccl.comp h1
    unfold Co; fun_prop
  let q : (Fin 5 → ℝ) → Fin 4 → ℝ := fun p i => p i.castSucc
  have cq : Continuous q := continuous_pi fun i => continuous_apply _
  let G : Fin 4 → (Fin 5 → ℝ) → ℝ := fun i p => An A L (p i.castSucc) - (p 4 + N i + ω i (q p))
  let S : (Fin 5 → ℝ) → ℝ := fun p => sg 0 * Co y e₀ e₁ 0 (p 0) + sg 1 * Co y e₀ e₁ 1 (p 1) + sg 2 * Co y e₀ e₁ 2 (p 2) + sg 3 * Co y e₀ e₁ 3 (p 3)
  let Tot : (Fin 5 → ℝ) → ℝ := fun p => |G 0 p| + |G 1 p| + |G 2 p| + |G 3 p|
  let σ := sg 0 * e₀
  have hσ : σ * σ = 1 := by
    have : |σ| = 1 := by show |sg 0 * e₀| = 1; rw [abs_mul, hsg, he₀, one_mul]
    rw [← abs_mul_abs_self, this, one_mul]
  let F : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun p => ![G 0 p, G 1 p, G 2 p, G 3 p, σ * -S p + 200 * (p 4 / hi5) * Tot p]
  have cG : ∀ i, Continuous (G i) := fun i => (cAn.comp (continuous_apply _)).sub (((continuous_apply 4).add continuous_const).add ((cω i).comp cq))
  have cS : Continuous S := by
    have h0 := cCo 0; have h1 := cCo 1; have h2 := cCo 2; have h3 := cCo 3
    simp only [S]; fun_prop
  have cTot : Continuous Tot := (((cG 0).abs.add (cG 1).abs).add (cG 2).abs).add (cG 3).abs
  have cF : Continuous F := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact cG 0
    · exact cG 1
    · exact cG 2
    · exact cG 3
    · exact (continuous_const.mul cS.neg).add ((continuous_const.mul ((continuous_apply 4).div_const _)).mul cTot)
  have hz : ∀ i s, |sg i * Co y e₀ e₁ i s| = |Co y e₀ e₁ i s| := fun i s => by rw [abs_mul, hsg, one_mul]
  have Sb : ∀ p, |σ * -S p| ≤ 100 := fun p => by
    have h : ∀ i s, |sg i * Co y e₀ e₁ i s| ≤ 25 := fun i s => by rw [hz]; exact Co_abs L0 i y0 he₀ y1 he₁ s
    have hs : |σ| = 1 := by show |sg 0 * e₀| = 1; rw [abs_mul, hsg, he₀, one_mul]
    rw [abs_mul, hs, one_mul, abs_neg]
    have c0 := abs_le.1 (h 0 (p 0)); have c1 := abs_le.1 (h 1 (p 1)); have c2 := abs_le.1 (h 2 (p 2)); have c3 := abs_le.1 (h 3 (p 3))
    simp only [S]; rw [abs_le]; constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  have Tn : ∀ p, 0 ≤ Tot p := fun p => by simp only [Tot]; positivity
  have Tk : ∀ p, Tot p < 1 / 2 → ∀ i, |G i p| < 1 / 2 := fun p h i => by
    simp only [Tot] at h
    have g0 := abs_nonneg (G 0 p); have g1 := abs_nonneg (G 1 p); have g2 := abs_nonneg (G 2 p); have g3 := abs_nonneg (G 3 p)
    fin_cases i <;> simp <;> linarith
  have low : ∀ s, An A L s < -M → s < -1 := fun s h => by
    by_contra h'
    have h1 := (abs_le.1 (hM' s)).1
    have h2 : 0 ≤ L * (min (s + 1) 0 + max (s - 2) 0) := by
      rw [min_eq_right (by linarith), zero_add]; exact mul_nonneg L0.le (le_max_right _ _)
    unfold An at h; linarith
  have high : ∀ s, M < An A L s → 2 < s := fun s h => by
    by_contra h'
    have h1 := (abs_le.1 (hM' s)).2
    have h2 : L * (min (s + 1) 0 + max (s - 2) 0) ≤ 0 := by
      rw [max_eq_right (by linarith), add_zero]; exact mul_nonpos_of_nonneg_of_nonpos L0.le (min_le_right _ _)
    unfold An at h; linarith
  have bN := fun i => abs_le.1 (hB i)
  have bω := fun i p => abs_lt.1 (hω i p)
  have sgle : ∀ (i : Fin 4) (e v : ℝ), |e| = 1 → 0 ≤ v → |σ * (sg i * (e * v))| ≤ v := fun i e v he hv => by
    have hs : |σ| = 1 := by show |sg 0 * e₀| = 1; rw [abs_mul, hsg, he₀, one_mul]
    rw [abs_mul σ, hs, abs_mul (sg i), hsg, abs_mul e, he, abs_of_nonneg hv]; simp
  -- a zero of the system
  obtain ⟨p, hp, hF⟩ := Gap.Round42.poincareMiranda 5 ![-2, -2, -2, -2, -hi5] ![3, 3, 3, 3, hi5] (by
      intro i; fin_cases i <;> simp <;> linarith) F cF.continuousOn
    (fun p hp i hi => by
      have p4 : -hi5 ≤ p 4 := hp.1 4
      have face : ∀ i : Fin 4, p i.castSucc = -2 → G i p ≤ 0 := fun i h => by
        show An A L _ - _ ≤ 0
        rw [h, An_left (by norm_num)]; norm_num; linarith [(bN i).1, (bω i (q p)).1]
      fin_cases i
      · exact face 0 hi
      · exact face 1 hi
      · exact face 2 hi
      · exact face 3 hi
      · have h4 : p 4 = -hi5 := hi
        show σ * -S p + 200 * (p 4 / hi5) * Tot p ≤ 0
        rw [h4, neg_div, div_self (by positivity)]
        rcases lt_or_ge (Tot p) (1 / 2) with h | h
        · have far : ∀ i : Fin 4, Co y e₀ e₁ i (p i.castSucc) = e₀ * V i := fun i => by
            have g1 : An A L (p i.castSucc) - (p 4 + N i + ω i (q p)) < 1 / 2 := (abs_lt.1 (Tk p h i)).2
            have g2 := low (p i.castSucc) (by linarith [(bN i).2, (bω i (q p)).2])
            rw [Co_left i y0 he₀ (by linarith), pr_big (by linarith)]; ring
          have c0 : Co y e₀ e₁ 0 (p 0) = _ := far 0
          have c1 : Co y e₀ e₁ 1 (p 1) = _ := far 1
          have c2 : Co y e₀ e₁ 2 (p 2) = _ := far 2
          have c3 : Co y e₀ e₁ 3 (p 3) = _ := far 3
          have e : σ * -S p = -(25 * (σ * σ)) - σ * (sg 1 * (e₀ * 13)) - σ * (sg 2 * (e₀ * 7)) - σ * (sg 3 * (e₀ * 4)) := by
            simp only [S]; rw [c0, c1, c2, c3]; simp [V, σ]; ring
          have h1 := (abs_le.1 (sgle 1 e₀ 13 he₀ (by norm_num))).1
          have h2 := (abs_le.1 (sgle 2 e₀ 7 he₀ (by norm_num))).1
          have h3 := (abs_le.1 (sgle 3 e₀ 4 he₀ (by norm_num))).1
          rw [e, hσ]; linarith [Tn p]
        · linarith [(abs_le.1 (Sb p)).2])
    (fun p hp i hi => by
      have face : ∀ i : Fin 4, p i.castSucc = 3 → 0 ≤ G i p := fun i h => by
        have p4 : p 4 ≤ hi5 := hp.2 4
        show 0 ≤ An A L _ - _
        rw [h, An_right (by norm_num)]; norm_num; linarith [(bN i).2, (bω i (q p)).2]
      fin_cases i
      · exact face 0 hi
      · exact face 1 hi
      · exact face 2 hi
      · exact face 3 hi
      · have h4 : p 4 = hi5 := hi
        show 0 ≤ σ * -S p + 200 * (p 4 / hi5) * Tot p
        rw [h4, div_self (by positivity)]
        rcases lt_or_ge (Tot p) (1 / 2) with h | h
        · have far : ∀ i : Fin 4, Co y e₀ e₁ i (p i.castSucc) = e₁ * V' i := fun i => by
            have g1 : -(1 / 2) < An A L (p i.castSucc) - (p 4 + N i + ω i (q p)) := (abs_lt.1 (Tk p h i)).1
            have g2 := high (p i.castSucc) (by linarith [(bN i).1, (bω i (q p)).1])
            rw [Co_right i y1 he₁ (by linarith), pr_big (by linarith)]; ring
          have c0 : Co y e₀ e₁ 0 (p 0) = _ := far 0
          have c1 : Co y e₀ e₁ 1 (p 1) = _ := far 1
          have c2 : Co y e₀ e₁ 2 (p 2) = _ := far 2
          have c3 : Co y e₀ e₁ 3 (p 3) = _ := far 3
          have opp' : sg 3 * e₁ = -σ := opp
          have e : σ * -S p = 25 * (σ * σ) - σ * (sg 0 * (e₁ * 4)) - σ * (sg 1 * (e₁ * 7)) - σ * (sg 2 * (e₁ * 13)) := by
            simp only [S]; rw [c0, c1, c2, c3]; simp [V']; linear_combination (-25 * σ) * opp'
          have h1 := (abs_le.1 (sgle 0 e₁ 4 he₁ (by norm_num))).2
          have h2 := (abs_le.1 (sgle 1 e₁ 7 he₁ (by norm_num))).2
          have h3 := (abs_le.1 (sgle 2 e₁ 13 he₁ (by norm_num))).2
          rw [e, hσ]; linarith [Tn p]
        · linarith [(abs_le.1 (Sb p)).1])
  have z : ∀ i : Fin 4, G i p = 0 := fun i => by
    fin_cases i
    exacts [congrFun hF 0, congrFun hF 1, congrFun hF 2, congrFun hF 3]
  have zS : S p = 0 := by
    have h : σ * -S p + 200 * (p 4 / hi5) * Tot p = 0 := congrFun hF 4
    have h' : Tot p = 0 := by simp only [Tot]; rw [z, z, z, z]; simp
    rw [h', mul_zero, add_zero] at h
    calc S p = σ * σ * S p := by rw [hσ, one_mul]
      _ = 0 := by linear_combination (-σ) * h
  have Z : ∀ i : Fin 4, An A L (q p i) = p 4 + N i + ω i (q p) := fun i => sub_eq_zero.1 (z i)
  -- the gaps
  have o0 := bω 0 (q p); have o1 := bω 1 (q p); have o2 := bω 2 (q p); have o3 := bω 3 (q p)
  have g1 : An A L (q p 0) + 2 * τ < An A L (q p 1) := by rw [Z, Z]; linarith [o0.2, o1.1]
  have g2 : An A L (q p 1) + 2 * τ < An A L (q p 2) := by rw [Z, Z]; linarith [o1.2, o2.1]
  have g3 : An A L (q p 2) + 2 * τ < An A L (q p 3) := by rw [Z, Z]; linarith [o2.2, o3.1]
  have g4 : An A L (q p 3) < An A L (q p 0) + 6 * τ + 5 := by rw [Z, Z]; linarith [o0.1, o3.2]
  have ab := abs_sum (show sg 0 * Co y e₀ e₁ 0 (q p 0) + sg 1 * Co y e₀ e₁ 1 (q p 1) + sg 2 * Co y e₀ e₁ 2 (q p 2) + sg 3 * Co y e₀ e₁ 3 (q p 3) = 0 from zS)
  rw [hz, hz, hz, hz] at ab
  have posL : ∀ i s, An A L s < a' - τ → Pos (a) (A 0) τ (V i) s (An A L s) |Co y e₀ e₁ i s| := fun i s h => by
    rcases lt_or_ge s 0 with h0 | h0
    · obtain ⟨b1, b2, b3, b4⟩ := left (A := A) (e₁ := e₁) L0 i y0 he₀ h0
      exact Or.inl ⟨h0, b1, b2, b3, b4⟩
    rcases le_or_gt s 1 with h1 | h1
    · rw [An_mid h0 h1] at h ⊢; rw [Co_mid i h0 h1]
      rcases H s ⟨h0, h1⟩ with g | g | g
      · exact Or.inr (Or.inr ⟨h0, abs_nonneg _, by rwa [cl_id (by linarith)]⟩)
      · have := abs_le.1 g
        exact Or.inr (Or.inl ⟨h0, by linarith [this.1], by linarith [this.2], abs_nonneg _, cl_abs _⟩)
      · exfalso; linarith [(abs_le.1 g).1]
    · exfalso; linarith [(right (A := A) (e₀ := e₀) L0 i y1 he₁ h1).1, w1.1]
  have posR : ∀ i s, a + τ < An A L s → Pos (-a') (-A 1) τ (V' i) (1 - s) (-An A L s) |Co y e₀ e₁ i s| := fun i s h => by
    rcases lt_or_ge 1 s with h1 | h1
    · obtain ⟨b1, b2, b3, b4⟩ := right (A := A) (e₀ := e₀) L0 i y1 he₁ h1
      exact Or.inl ⟨by linarith, by linarith, b2, b3, b4.imp (fun h => by rw [h]) id⟩
    rcases lt_or_ge s 0 with h0 | h0
    · exfalso; linarith [(left (A := A) (e₁ := e₁) L0 i y0 he₀ h0).1, w0.2]
    · rw [An_mid h0 h1] at h ⊢; rw [Co_mid i h0 h1]
      rcases H s ⟨h0, h1⟩ with g | g | g
      · exact Or.inr (Or.inr ⟨by linarith, abs_nonneg _, by rwa [cl_id (by linarith)]⟩)
      · exfalso; linarith [(abs_le.1 g).2]
      · have := abs_le.1 g
        exact Or.inr (Or.inl ⟨by linarith, by linarith [this.2], by linarith [this.1], abs_nonneg _, cl_abs _⟩)
  have noout : 0 ≤ q p 0 ∧ 0 ≤ q p 1 ∧ 0 ≤ q p 2 ∧ 0 ≤ q p 3 := by
    by_contra hc
    have ex : An A L (q p 0) ≤ A 0 := by
      have neg : ∀ s, s < 0 → An A L s ≤ A 0 := fun s h => (left (A := A) (e₁ := e₁) L0 0 y0 he₀ h).1
      by_contra h2
      refine hc ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h <;> have := neg _ (not_le.1 h) <;> linarith
    exact hc (outer τ0 (by linarith [w0.1]) (by linarith [w0.2]) g1 g2 g3 (posL 0 _ (by linarith [w0.2])) (posL 1 _ (by linarith [w0.2])) (posL 2 _ (by linarith [w0.2])) (posL 3 _ (by linarith [w0.2]))
      ab.1 ab.2.1 ab.2.2.1 ab.2.2.2)
  have noinn : q p 0 ≤ 1 ∧ q p 1 ≤ 1 ∧ q p 2 ≤ 1 ∧ q p 3 ≤ 1 := by
    by_contra hc
    have ex : A 1 ≤ An A L (q p 3) := by
      have big : ∀ s, 1 < s → A 1 ≤ An A L s := fun s h => (right (A := A) (e₀ := e₀) L0 0 y1 he₁ h).1
      by_contra h2
      refine hc ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h <;> have := big _ (not_le.1 h) <;> linarith
    have := outer τ0 (a := -a') (α := -A 1) (by linarith [w1.2]) (by linarith [w1.1]) (by linarith) (by linarith) (by linarith)
      (posR 3 (q p 3) (by linarith [w1.1])) (posR 2 (q p 2) (by linarith [w1.1])) (posR 1 (q p 1) (by linarith [w1.1])) (posR 0 (q p 0) (by linarith [w1.1]))
      (by linarith [ab.2.2.2]) (by linarith [ab.2.2.1]) (by linarith [ab.2.1]) (by linarith [ab.1])
    exact hc ⟨by linarith [this.2.2.2], by linarith [this.2.2.1], by linarith [this.2.1], by linarith [this.1]⟩
  have I : ∀ i, q p i ∈ Icc (0 : ℝ) 1 := fun i => by
    fin_cases i
    exacts [⟨noout.1, noinn.1⟩, ⟨noout.2.1, noinn.2.1⟩, ⟨noout.2.2.1, noinn.2.2.1⟩, ⟨noout.2.2.2, noinn.2.2.2⟩]
  have eA : ∀ i, An A L (q p i) = A (q p i) := fun i => An_mid (I i).1 (I i).2
  -- at most one corner outside the annulus
  have sep : ∀ i j, i ≠ j → (A (q p i) + 2 * τ < A (q p j) ∨ A (q p j) + 2 * τ < A (q p i)) ∧ A (q p i) < A (q p j) + 6 * τ + 5 := fun i j h => by
    rw [eA, eA] at g1 g2 g3 g4
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | exact ⟨Or.inl (by simp; linarith), by simp; linarith⟩
      | exact ⟨Or.inr (by simp; linarith), by simp; linarith⟩
  have one : ∀ i j, i ≠ j → |y (q p i)| ≤ 1 ∨ |y (q p j)| ≤ 1 := fun i j h => by
    by_contra hc
    rw [not_or] at hc
    have away : ∀ i, ¬ |y (q p i)| ≤ 1 → |A (q p i) - a| ≤ τ ∨ |A (q p i) - a'| ≤ τ := fun i h => (H _ (I i)).resolve_left h
    obtain ⟨s1, s2⟩ := sep i j h
    have s3 := (sep j i h.symm).2
    rcases away i hc.1 with h1 | h1 <;> rcases away j hc.2 with h2 | h2 <;> rw [abs_le] at h1 h2 <;> rcases s1 with s1 | s1 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- no level is cut off
  have eC : ∀ i, Co y e₀ e₁ i (q p i) = cl (y (q p i)) := fun i => Co_mid i (I i).1 (I i).2
  rw [eC, eC, eC, eC] at ab
  have le1 : ∀ i, |y (q p i)| ≤ 1 → |cl (y (q p i))| ≤ 1 := fun i h => by rwa [cl_id (by linarith)]
  have nocut : ∀ i, cl (y (q p i)) = y (q p i) := fun i => by
    rcases cl_or (y (q p i)) with h | h
    · exact h
    exfalso
    have ho : ∀ j, j ≠ i → |cl (y (q p j))| ≤ 1 := fun j hj => le1 j ((one j i hj).resolve_right fun h' => by linarith [le1 i h'])
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ho
    · linarith [ho 1 (by decide), ho 2 (by decide), ho 3 (by decide), ab.1]
    · linarith [ho 0 (by decide), ho 2 (by decide), ho 3 (by decide), ab.2.1]
    · linarith [ho 0 (by decide), ho 1 (by decide), ho 3 (by decide), ab.2.2.1]
    · linarith [ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ab.2.2.2]
  refine ⟨p 4, q p, I, fun i => by rw [← eA, Z], ?_, one⟩
  have h : sg 0 * Co y e₀ e₁ 0 (q p 0) + sg 1 * Co y e₀ e₁ 1 (q p 1) + sg 2 * Co y e₀ e₁ 2 (q p 2) + sg 3 * Co y e₀ e₁ 3 (q p 3) = 0 := zS
  rwa [eC, eC, eC, eC, nocut, nocut, nocut, nocut] at h

/-! ## The four angles of a square with given levels, and the order of the corners -/

/-- The set `Z`: the fourth level is given by the others (`X x 0 = x₁ - x₂ + x₃`), and at least three of the four levels lie in `[R, R + h]`. -/
def Zs (R h : ℝ) : Set (Fin 4 → ℝ) := ⋃ k : Fin 4, {x | ∀ l, l ≠ k → X x l ∈ Icc R (R + h)}

lemma cX (l : Fin 4) : Continuous fun x : Fin 4 → ℝ => X x l := by fin_cases l <;> simp [X] <;> fun_prop

lemma closed_Zs (R h : ℝ) : IsClosed (Zs R h) := by
  refine isClosed_iUnion_of_finite fun k => ?_
  simp only [setOf_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_Icc.preimage (cX l)

/-- One pair of opposite corners `p, r` and the other pair `q, s`, with `p + r = q + s`; `q, r, s` in the annulus. -/
lemma sq_aux {R h p q r s : ℝ} (hR : h < R) (e : p + r = q + s) (hq : q ∈ Icc R (R + h)) (hr : r ∈ Icc R (R + h)) (hs : s ∈ Icc R (R + h)) : 0 < p ∧ (q - s) ^ 2 < 4 * p * r := by
  obtain ⟨q1, q2⟩ := hq; obtain ⟨r1, r2⟩ := hr; obtain ⟨s1, s2⟩ := hs
  have p0 : |q - s| < p := by rw [abs_lt]; constructor <;> linarith
  have a0 := abs_nonneg (q - s)
  have a1 : |q - s| ≤ R := by rw [abs_le]; constructor <;> linarith
  refine ⟨by linarith, ?_⟩
  rw [← sq_abs]; nlinarith

/-- **The condition holds on `Z`** when the annulus has less area than its hole (`h < R`). -/
lemma good_Zs {R h : ℝ} (hR : h < R) (h0 : 0 < h) {x : Fin 4 → ℝ} (hx : x ∈ Zs R h) : Good x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have hk : ∀ l, l ≠ k → X x l ∈ Icc R (R + h) := hk
  have e0 : X x 0 = x 1 - x 2 + x 3 := rfl
  have H : ∀ l, l ≠ k → R ≤ X x l := fun l h => (hk l h).1
  fin_cases k
  · obtain ⟨a, b⟩ := sq_aux (p := X x 0) hR (show X x 0 + x 2 = x 1 + x 3 by rw [e0]; ring) (hk 1 (by decide)) (hk 2 (by decide)) (hk 3 (by decide))
    exact ⟨a, b⟩
  · obtain ⟨a, b⟩ := sq_aux (p := x 1) hR (show x 1 + x 3 = x 2 + X x 0 by rw [e0]; ring) (hk 2 (by decide)) (hk 3 (by decide)) (hk 0 (by decide))
    have := H 0 (by decide)
    rw [e0] at b this
    exact ⟨by linarith, by nlinarith⟩
  · obtain ⟨a, b⟩ := sq_aux (p := x 2) hR (show x 2 + X x 0 = x 1 + x 3 by rw [e0]; ring) (hk 1 (by decide)) (hk 0 (by decide)) (hk 3 (by decide))
    have := H 0 (by decide)
    rw [e0] at b this
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨a, b⟩ := sq_aux (p := x 3) hR (show x 3 + x 1 = x 2 + X x 0 by rw [e0]; ring) (hk 2 (by decide)) (hk 1 (by decide)) (hk 0 (by decide))
    have := H 0 (by decide)
    rw [e0] at b this
    exact ⟨by linarith, by nlinarith⟩

/-- The angles `ω_k`, in turns, continued from `Z` to all levels (Tietze). -/
lemma omega {R h : ℝ} (hR : h < R) (h0 : 0 < h) (k : Fin 4) :
    ∃ g : C(Fin 4 → ℝ, ℝ), (∀ x, |g x| < 1 / 4) ∧ ∀ x ∈ Zs R h, g x = arg (uu k x) / (2 * Real.pi) := by
  have hG : ∀ x ∈ Zs R h, Good x := fun x hx => good_Zs hR h0 hx
  have h1 : ContinuousOn (fun x : Fin 4 → ℝ => arg (uu k x) / (2 * Real.pi)) (Zs R h) := by
    have := ((continuousOn_th hG k).sub ((continuous_apply 0).continuousOn.add (continuousOn_const (c := (k : ℕ) * (Real.pi / 2))))).div_const (2 * Real.pi)
    refine this.congr fun y _ => ?_
    simp only [th, Pi.sub_apply, Pi.add_apply]; congr 1; ring
  obtain ⟨g, g1, g2⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed (s := Zs R h) ⟨_, h1.restrict⟩ (t := Ioo (-(1 / 4) : ℝ) (1 / 4)) (fun x => by
    have := (hG x x.2).arg_uu k
    show arg (uu k x) / (2 * Real.pi) ∈ _
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]; linarith) ⟨0, by norm_num⟩ (closed_Zs R h)
  exact ⟨g, fun x => abs_lt.2 (g1 x), fun x hx => congrArg (fun f : C(Zs R h, ℝ) => f ⟨x, hx⟩) g2⟩

/-- The signs of the corners in `x₀ - x₁ + x₂ - x₃`. -/
def sn : Fin 4 → ℝ := ![1, -1, 1, -1]
lemma sn_abs (k : Fin 4) : |sn k| = 1 := by fin_cases k <;> simp [sn]

lemma eq_or {e : ℝ} (h : |e| = 1) : e = 1 ∨ e = -1 := eq_or_eq_neg_of_abs_eq h

/-- **The order of the corners.** `π i` is the corner in place `i` of the order of the angles, `ρ` the inverse. *Different sides* (`e₁ = -e₀`): order `2, 1, 3, 0`. *Same side* (`e₁ = e₀`): order `2, 3, 0, 1`. -/
lemma order {e₀ e₁ : ℝ} (h0 : |e₀| = 1) (h1 : |e₁| = 1) : ∃ π ρ : Fin 4 → Fin 4, (∀ i, ρ (π i) = i) ∧ (∀ k, π (ρ k) = k) ∧ sn (π 3) * e₁ = -(sn (π 0) * e₀) ∧
    ∀ f : Fin 4 → ℝ, sn (π 0) * f 0 + sn (π 1) * f 1 + sn (π 2) * f 2 + sn (π 3) * f 3 = f (ρ 0) - f (ρ 1) + f (ρ 2) - f (ρ 3) := by
  have key : e₁ = -e₀ ∨ e₁ = e₀ := by
    rcases eq_or h0 with h | h <;> rcases eq_or h1 with h' | h' <;> rw [h, h'] <;> norm_num
  rcases key with h | h
  · refine ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide, ?_, fun f => ?_⟩
    · simp [sn, h]
    · simp [sn]; ring
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide, ?_, fun f => ?_⟩
    · simp [sn, h]
    · simp [sn]; ring

/-- A whole number of turns that puts the next angle into the wanted window. -/
lemma gap (τ a b : ℝ) : ∃ n : ℤ, 2 * τ + 1 / 2 ≤ b + n - a ∧ b + n - a < 2 * τ + 3 / 2 :=
  ⟨⌈2 * τ + 1 / 2 - b + a⌉, by linarith [Int.le_ceil (2 * τ + 1 / 2 - b + a)], by linarith [Int.ceil_lt_add_one (2 * τ + 1 / 2 - b + a)]⟩

/-- **Theorem A in polar coordinates, the angle increases.** `x = |z|²`, `A` the lifted angle in turns; the annulus is `R ≤ x ≤ R + h`, `h < R`. -/
theorem polar {A x : ℝ → ℝ} (cA : ContinuousOn A (Icc 0 1)) (cx : ContinuousOn x (Icc 0 1)) {R h τ a a' : ℝ} (h0 : 0 < h) (hR : h < R)
    (H : ∀ s ∈ Icc (0 : ℝ) 1, x s ∈ Icc R (R + h) ∨ |A s - a| ≤ τ ∨ |A s - a'| ≤ τ) (x0 : x 0 = R - h ∨ x 0 = R + 2 * h) (x1 : x 1 = R - h ∨ x 1 = R + 2 * h)
    (start : |A 0 - a| ≤ τ) (fin : |A 1 - a'| ≤ τ) (turn : 8 * τ + 5 ≤ a' - a) :
    ∃ s : Fin 4 → ℝ, (∀ k, s k ∈ Icc (0 : ℝ) 1) ∧ ∃ m d : ℂ, (∀ k : Fin 4, dp (2 * Real.pi * A (s k), x (s k)) = m + I ^ (k : ℕ) * d) ∧ ‖m‖ < ‖d‖ ∧ R < 2 * ‖d‖ ^ 2 := by
  have side : ∀ t, x t = R - h ∨ x t = R + 2 * h → ∃ e : ℝ, |e| = 1 ∧ (x t - R - h / 2) / (h / 2) = 3 * e := fun t ht => by
    rcases ht with ht | ht
    · exact ⟨-1, by norm_num, by rw [ht]; field_simp; ring⟩
    · exact ⟨1, by norm_num, by rw [ht]; field_simp; ring⟩
  obtain ⟨e₀, he₀, y0⟩ := side 0 x0
  obtain ⟨e₁, he₁, y1⟩ := side 1 x1
  obtain ⟨π, ρ, ρπ, πρ, opp, re⟩ := order he₀ he₁
  choose g g1 g2 using omega hR h0
  let b : Fin 4 → ℝ := fun i => ((π i : ℕ) : ℝ) / 4
  obtain ⟨n1, hn1⟩ := gap τ (b 0) (b 1)
  obtain ⟨n2, hn2⟩ := gap τ (b 1 + n1) (b 2)
  obtain ⟨n3, hn3⟩ := gap τ (b 2 + n2) (b 3)
  let n : Fin 4 → ℤ := ![0, n1, n2, n3]
  let W : (Fin 4 → ℝ) → Fin 4 → ℝ := fun q k => x (pr (q (ρ k)))
  have cW : Continuous W := continuous_pi fun k => (cx.comp_continuous cpr pr_mem).comp (continuous_apply _)
  obtain ⟨ψ, p, I₁, ang, sum, one⟩ := core (y := fun s => (x s - R - h / 2) / (h / 2)) (sg := fun i => sn (π i)) (N := fun i => b i + n i) (ω := fun i q => g (π i) (W q)) cA
    (((cx.sub continuousOn_const).sub continuousOn_const).div_const _)
    (fun s hs => (H s hs).imp_left fun this => by
      rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]; constructor <;> linarith [this.1, this.2])
    he₀ he₁ y0 y1 start fin turn (fun i => sn_abs _) opp (by simpa [n] using hn1) (by simpa [n] using hn2) (by simpa [n] using hn3)
    (fun i => (g (π i)).continuous.comp cW) (fun i q => g1 _ _)
  set w : Fin 4 → ℝ := fun k => x (p (ρ k)) with hw
  have eW : W p = w := funext fun k => by show x (pr (p (ρ k))) = x (p (ρ k)); rw [pr_id (I₁ _).1 (I₁ _).2]
  have flag : w 0 = w 1 - w 2 + w 3 := by
    have h1 := re fun i => (x (p i) - R - h / 2) / (h / 2)
    beta_reduce at sum h1
    rw [sum] at h1
    show x (p (ρ 0)) = x (p (ρ 1)) - x (p (ρ 2)) + x (p (ρ 3))
    field_simp at h1; linarith
  have inj : ∀ k l, k ≠ l → ρ k ≠ ρ l := fun k l h h' => h (by rw [← πρ k, h', πρ])
  have back : ∀ t, |(x t - R - h / 2) / (h / 2)| ≤ 1 → x t ∈ Icc R (R + h) := fun t ht => by
    rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)] at ht; constructor <;> linarith [ht.1, ht.2]
  have two : ∃ k, ∀ l, l ≠ k → w l ∈ Icc R (R + h) := by
    by_cases hc : ∃ k, ¬ |(x (p (ρ k)) - R - h / 2) / (h / 2)| ≤ 1
    · obtain ⟨k, hk⟩ := hc
      exact ⟨k, fun l hl => back _ ((one _ _ (inj l k hl)).resolve_right hk)⟩
    · push Not at hc
      exact ⟨0, fun l _ => back _ (hc l)⟩
  have eX : ∀ k, X w k = w k := fun k => by
    fin_cases k
    exacts [flag.symm, rfl, rfl, rfl]
  have wZ : w ∈ Zs R h := by
    obtain ⟨k, hk⟩ := two
    exact mem_iUnion.2 ⟨k, fun l hl => by rw [eX]; exact hk l hl⟩
  -- the square
  set v : Fin 4 → ℝ := ![2 * Real.pi * ψ, w 1, w 2, w 3] with hv
  have gv : Good v := (good_Zs hR h0 wZ : Good w)
  have eXv : ∀ k, X v k = w k := fun k => by rw [← eX k]; rfl
  have eu : ∀ k, uu k v = uu k w := fun k => rfl
  set d : ℂ := √(DD v) * exp (v 0 * I) with hd
  have nd : ‖d‖ ^ 2 = DD v := by rw [hd, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt gv.DD_pos.le]
  have d0 : 0 < ‖d‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have := gv.DD_pos; rw [← nd, ← h] at this; norm_num at this
  refine ⟨fun k => p (ρ k), fun k => I₁ _, qq v * d, d, fun k => ?_, ?_, ?_⟩
  · have h1 := dp_th gv k (-n (ρ k))
    rw [← hd, eXv k] at h1
    rw [← h1]
    congr 2
    have h2 := ang (ρ k)
    simp only [b] at h2
    rw [h2, eW, πρ, g2 k w wZ]
    have h3 : v 0 = 2 * Real.pi * ψ := rfl
    simp only [th]; rw [h3, eu]
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  · rw [norm_mul]
    have h1 := gv.qq_lt; rw [normSq_eq_norm_sq] at h1
    have h2 : ‖qq v‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).1 h1
    calc ‖qq v‖ * ‖d‖ < 1 * ‖d‖ := mul_lt_mul_of_pos_right h2 d0
      _ = ‖d‖ := one_mul _
  · rw [nd]
    have hD := gv.DD_pos
    have key : DD v * (1 + normSq (qq v)) = (v 1 + v 3) / 2 := by
      have hq := gv.quad; have hD' := hD.ne'
      rw [qq, normSq_add_mul_I]; field_simp; linear_combination 32 * hq
    have h1 : DD v * normSq (qq v) < DD v := by have := mul_lt_mul_of_pos_left gv.qq_lt hD; rwa [mul_one] at this
    have h2 : v 1 + v 3 = w 1 + w 3 := rfl
    have h3 : 2 * R ≤ w 1 + w 3 := by
      obtain ⟨k, hk⟩ := two
      by_cases c : k = 1 ∨ k = 3
      · have a := (hk 0 (by rcases c with c | c <;> rw [c] <;> decide)).1
        have b := (hk 2 (by rcases c with c | c <;> rw [c] <;> decide)).1
        linarith
      · rw [not_or] at c
        linarith [(hk 1 (Ne.symm c.1)).1, (hk 3 (Ne.symm c.2)).1]
    linarith

/-! ## The theorem -/

/-- **What the proof uses** (Remark 3 of the paper): the parts need not be separated. `a`, `a'` are two values of the argument. The path begins at an argument within `τ` of `a`, on one of the circles of radius `r₀`, `r₃`, and
ends at an argument within `τ` of `a'`, on one of them. Each of its points is in the annulus `r₁ ≤ |z - c| ≤ r₂` or has an argument within `τ` of `a` or of `a'`. If `a' - a ≥ 8τ + 5`, `P` contains a square. -/
theorem theoremA_ends_up {P : ℝ → ℂ} {c : ℂ} {A : ℝ → ℝ} {r₀ r₁ r₂ r₃ τ a a' : ℝ} (cP : ContinuousOn P (Icc 0 1)) (cA : ContinuousOn A (Icc 0 1))
    (lift : ∀ s ∈ Icc (0 : ℝ) 1, P s = c + ‖P s - c‖ * exp ((2 * Real.pi * A s : ℝ) * I))
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (area : r₂ ^ 2 - r₁ ^ 2 < r₁ ^ 2) (outer : r₃ ^ 2 - r₂ ^ 2 = r₂ ^ 2 - r₁ ^ 2) (inner : r₁ ^ 2 - r₀ ^ 2 = r₂ ^ 2 - r₁ ^ 2)
    (H : ∀ s ∈ Icc (0 : ℝ) 1, (r₁ ≤ ‖P s - c‖ ∧ ‖P s - c‖ ≤ r₂) ∨ |A s - a| ≤ τ ∨ |A s - a'| ≤ τ)
    (first : ‖P 0 - c‖ = r₀ ∨ ‖P 0 - c‖ = r₃) (last : ‖P 1 - c‖ = r₀ ∨ ‖P 1 - c‖ = r₃) (start : |A 0 - a| ≤ τ) (fin : |A 1 - a'| ≤ τ) (turn : 8 * τ + 5 ≤ a' - a) :
    ∃ m d : ℂ, (∀ k : Fin 4, m + I ^ (k : ℕ) * d ∈ P '' Icc 0 1) ∧ r₁ < √2 * ‖d‖ ∧ ‖c - m‖ < ‖d‖ := by
  have ends : ∀ t, ‖P t - c‖ = r₀ ∨ ‖P t - c‖ = r₃ → ‖P t - c‖ ^ 2 = r₁ ^ 2 - (r₂ ^ 2 - r₁ ^ 2) ∨ ‖P t - c‖ ^ 2 = r₁ ^ 2 + 2 * (r₂ ^ 2 - r₁ ^ 2) := fun t h => by
    rcases h with h | h
    · left; rw [h]; linarith
    · right; rw [h]; linarith
  obtain ⟨s, hsI, m, d, h1, h2, h3⟩ := polar (x := fun s => ‖P s - c‖ ^ 2) cA ((cP.sub continuousOn_const).norm.pow 2) (R := r₁ ^ 2) (h := r₂ ^ 2 - r₁ ^ 2) (by nlinarith) area
    (fun s hs => (H s hs).imp_left fun ⟨a, b⟩ => ⟨pow_le_pow_left₀ h₁.le a 2, by have := pow_le_pow_left₀ (norm_nonneg _) b 2; linarith⟩) (ends 0 first) (ends 1 last) start fin turn
  refine ⟨c + m, d, fun k => ⟨s k, hsI k, ?_⟩, ?_, by rwa [show c - (c + m) = -m by ring, norm_neg]⟩
  · have := h1 k
    simp only [dp, Real.sqrt_sq (norm_nonneg _)] at this
    rw [lift _ (hsI k), this]; ring
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact h3

/-- The same for both senses of turning: the net change `|a' - a|` counts. -/
theorem theoremA_ends {P : ℝ → ℂ} {c : ℂ} {A : ℝ → ℝ} {r₀ r₁ r₂ r₃ τ a a' : ℝ} (cP : ContinuousOn P (Icc 0 1)) (cA : ContinuousOn A (Icc 0 1))
    (lift : ∀ s ∈ Icc (0 : ℝ) 1, P s = c + ‖P s - c‖ * exp ((2 * Real.pi * A s : ℝ) * I))
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (area : r₂ ^ 2 - r₁ ^ 2 < r₁ ^ 2) (outer : r₃ ^ 2 - r₂ ^ 2 = r₂ ^ 2 - r₁ ^ 2) (inner : r₁ ^ 2 - r₀ ^ 2 = r₂ ^ 2 - r₁ ^ 2)
    (H : ∀ s ∈ Icc (0 : ℝ) 1, (r₁ ≤ ‖P s - c‖ ∧ ‖P s - c‖ ≤ r₂) ∨ |A s - a| ≤ τ ∨ |A s - a'| ≤ τ)
    (first : ‖P 0 - c‖ = r₀ ∨ ‖P 0 - c‖ = r₃) (last : ‖P 1 - c‖ = r₀ ∨ ‖P 1 - c‖ = r₃) (start : |A 0 - a| ≤ τ) (fin : |A 1 - a'| ≤ τ) (turn : 8 * τ + 5 ≤ |a' - a|) :
    ∃ m d : ℂ, (∀ k : Fin 4, m + I ^ (k : ℕ) * d ∈ P '' Icc 0 1) ∧ r₁ < √2 * ‖d‖ ∧ ‖c - m‖ < ‖d‖ := by
  rcases le_abs.1 turn with h | h
  · exact theoremA_ends_up cP cA lift h₁ h₂ area outer inner H first last start fin h
  · -- run through the path backwards
    have hI : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
    have cr : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 1) := by fun_prop
    obtain ⟨m, d, h1, h2⟩ := theoremA_ends_up (P := fun s => P (1 - s)) (A := fun s => A (1 - s)) (τ := τ) (a := a') (a' := a) (c := c) (cP.comp cr fun _ => hI) (cA.comp cr fun _ => hI)
      (fun s hs => lift _ (hI hs)) h₁ h₂ area outer inner (fun s hs => (H _ (hI hs)).imp_right Or.symm) (by simpa using last) (by simpa using first) (by simpa using fin) (by simpa using start) (by linarith)
    exact ⟨m, d, fun k => by obtain ⟨s, a, b⟩ := h1 k; exact ⟨1 - s, hI a, b⟩, h2⟩

/-- **Theorem A** ("How winding forces an inscribed square"). `P` is a path in the plane, `A` its argument about `c`, lifted continuously, in turns. The middle part `[s₁, s₂]` lies in the annulus
`r₁ ≤ |z - c| ≤ r₂`, whose area is less than the area of its hole. `r₀ < r₁ < r₂ < r₃` bound neighbouring annuli of the same area. The path begins on one of the circles of radius `r₀`, `r₃` and ends on
one of them, *the same one or the other one*. On the two end parts the argument stays within `τ` turns of its value at the end of the middle part. If the net change of the argument along the middle part is at
least `8τ + 5` turns, `P` contains the four corners `m + iᵏd` of a square of side `√2 |d| > r₁`, and `c` is inside its circumcircle. `P` may cross itself and turn back. -/
theorem theoremA {P : ℝ → ℂ} {c : ℂ} {A : ℝ → ℝ} {r₀ r₁ r₂ r₃ τ s₁ s₂ : ℝ} (cP : ContinuousOn P (Icc 0 1)) (cA : ContinuousOn A (Icc 0 1))
    (lift : ∀ s ∈ Icc (0 : ℝ) 1, P s = c + ‖P s - c‖ * exp ((2 * Real.pi * A s : ℝ) * I))
    (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (area : r₂ ^ 2 - r₁ ^ 2 < r₁ ^ 2) (outer : r₃ ^ 2 - r₂ ^ 2 = r₂ ^ 2 - r₁ ^ 2) (inner : r₁ ^ 2 - r₀ ^ 2 = r₂ ^ 2 - r₁ ^ 2)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) (middle : ∀ s ∈ Icc s₁ s₂, r₁ ≤ ‖P s - c‖ ∧ ‖P s - c‖ ≤ r₂)
    (first : ‖P 0 - c‖ = r₀ ∨ ‖P 0 - c‖ = r₃) (last : ‖P 1 - c‖ = r₀ ∨ ‖P 1 - c‖ = r₃)
    (way₁ : ∀ s ∈ Icc 0 s₁, |A s - A s₁| ≤ τ) (way₂ : ∀ s ∈ Icc s₂ 1, |A s - A s₂| ≤ τ) (turn : 8 * τ + 5 ≤ |A s₂ - A s₁|) :
    ∃ m d : ℂ, (∀ k : Fin 4, m + I ^ (k : ℕ) * d ∈ P '' Icc 0 1) ∧ r₁ < √2 * ‖d‖ ∧ ‖c - m‖ < ‖d‖ := by
  refine theoremA_ends cP cA lift h₁ h₂ area outer inner (fun s hsI => ?_) first last (way₁ 0 ⟨le_rfl, hs₁⟩) (way₂ 1 ⟨hs₂, le_rfl⟩) turn
  rcases le_or_gt s s₁ with h | h
  · exact Or.inr (Or.inl (way₁ s ⟨hsI.1, h⟩))
  rcases le_or_gt s s₂ with h' | h'
  · exact Or.inl (middle s ⟨h.le, h'⟩)
  · exact Or.inr (Or.inr (way₂ s ⟨h'.le, hsI.2⟩))

/-! ## The words of the paper: areas, `K(1 + τ)` turns, four points -/

/-- The closed annulus `a ≤ |z - c| ≤ b`. -/
def Ann (c : ℂ) (a b : ℝ) : Set ℂ := {z | a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b}

/-- The area of an annulus. -/
lemma area_Ann (c : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : MeasureTheory.volume (Ann c a b) = ENNReal.ofReal (Real.pi * (b ^ 2 - a ^ 2)) := by
  have e : Ann c a b = Metric.closedBall c b \ Metric.ball c a := by
    ext z; simp only [Ann, mem_setOf_eq, mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_eq, not_lt]; exact and_comm
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [e, MeasureTheory.measure_diff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hab)) measurableSet_ball.nullMeasurableSet (by rw [Complex.volume_ball, hpi]; finiteness),
    Complex.volume_closedBall, Complex.volume_ball, hpi, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow (ha.trans hab), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

/-- Four points are the vertices, in this order, of a square of side `a`: four sides `a` and two diagonals `√2 a`. -/
def SquareOf (z : Fin 4 → ℂ) (a : ℝ) : Prop :=
  ‖z 1 - z 0‖ = a ∧ ‖z 2 - z 1‖ = a ∧ ‖z 3 - z 2‖ = a ∧ ‖z 0 - z 3‖ = a ∧ ‖z 2 - z 0‖ = √2 * a ∧ ‖z 3 - z 1‖ = √2 * a

lemma squareOf (m d : ℂ) : SquareOf (fun k : Fin 4 => m + I ^ (k : ℕ) * d) (√2 * ‖d‖) := by
  have n1 : ∀ u : ℂ, u.re ^ 2 + u.im ^ 2 = 2 → ‖u * d‖ = √2 * ‖d‖ := fun u hu => by
    rw [norm_mul]; congr 1
    rw [← Real.sqrt_sq (norm_nonneg u), ← normSq_eq_norm_sq, normSq_apply, ← hu]; congr 1; ring
  have n2 : ∀ u : ℂ, u.re ^ 2 + u.im ^ 2 = 4 → ‖u * d‖ = √2 * (√2 * ‖d‖) := fun u hu => by
    rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]; congr 1
    rw [← Real.sqrt_sq (norm_nonneg u), ← normSq_eq_norm_sq, normSq_apply, show u.re * u.re + u.im * u.im = 2 ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
  have i3 : I ^ 3 = -I := I_pow_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, I_sq, i3]
  · rw [← n1 (I - 1) (by norm_num)]; congr 1; ring
  · rw [← n1 (-1 - I) (by norm_num)]; congr 1; ring
  · rw [← n1 (-I + 1) (by norm_num)]; congr 1; ring
  · rw [← n1 (1 + I) (by norm_num)]; congr 1; ring
  · rw [← n2 (-2) (by norm_num)]; congr 1; ring
  · rw [← n2 (-2 * I) (by norm_num)]; congr 1; ring

/-- The hypotheses of Theorem A in the words of the paper, without the one on the net change. `P` the path, `A` a continuous argument of `P` about `c` in turns, `[0, s₁]`, `[s₁, s₂]`, `[s₂, 1]` the three parts. -/
structure Setting (P : ℝ → ℂ) (A : ℝ → ℝ) (c : ℂ) (r₀ r₁ r₂ r₃ τ s₁ s₂ : ℝ) : Prop where
  contP : ContinuousOn P (Icc 0 1)
  avoids : ∀ s ∈ Icc (0 : ℝ) 1, P s ≠ c
  contA : ContinuousOn A (Icc 0 1)
  argument : ∀ s ∈ Icc (0 : ℝ) 1, P s = c + ‖P s - c‖ * exp ((2 * Real.pi * A s : ℝ) * I)
  radii : 0 < r₀ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃
  area : MeasureTheory.volume (Ann c r₁ r₂) < MeasureTheory.volume (Metric.ball c r₁)
  area_inner : MeasureTheory.volume (Ann c r₀ r₁) = MeasureTheory.volume (Ann c r₁ r₂)
  area_outer : MeasureTheory.volume (Ann c r₂ r₃) = MeasureTheory.volume (Ann c r₁ r₂)
  parts : 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 1
  middle : ∀ s ∈ Icc s₁ s₂, P s ∈ Ann c r₁ r₂
  first : ‖P 0 - c‖ = r₀ ∨ ‖P 0 - c‖ = r₃
  last : ‖P 1 - c‖ = r₀ ∨ ‖P 1 - c‖ = r₃
  first_arg : ∀ s ∈ Icc 0 s₁, |A s - A s₁| ≤ τ
  last_arg : ∀ s ∈ Icc s₂ 1, |A s - A s₂| ≤ τ

/-- **Theorem A in the words of the paper**, with `K = 8`: if the net change of the argument along the middle part is at least `8(1 + τ)` turns (`8τ + 5` are enough), the path contains the four vertices `z₀, z₁, z₂, z₃`
of a square of side `a > r₁`, and `c` lies inside its circumscribed circle (centre `(z₀ + z₂)/2`, radius `a/√2`). -/
theorem theoremA_paper {P : ℝ → ℂ} {A : ℝ → ℝ} {c : ℂ} {r₀ r₁ r₂ r₃ τ s₁ s₂ : ℝ} (S : Setting P A c r₀ r₁ r₂ r₃ τ s₁ s₂) (turn : 8 * τ + 5 ≤ |A s₂ - A s₁|) :
    ∃ z : Fin 4 → ℂ, ∃ a : ℝ, (∀ k, z k ∈ P '' Icc 0 1) ∧ SquareOf z a ∧ r₁ < a ∧ ‖c - (z 0 + z 2) / 2‖ < a / √2 := by
  obtain ⟨p0, p1, p2, p3⟩ := S.radii
  have q1 : 0 < r₁ := p0.trans p1
  have q2 : 0 < r₂ := q1.trans p2
  have sq : ∀ {a b : ℝ}, 0 < a → a < b → 0 < b ^ 2 - a ^ 2 := fun h h' => by nlinarith
  have hpi := Real.pi_pos
  have e1 := S.area; have e2 := S.area_inner; have e3 := S.area_outer
  have hb : MeasureTheory.volume (Metric.ball c r₁) = ENNReal.ofReal (Real.pi * r₁ ^ 2) := by
    have hpi' : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [Complex.volume_ball, hpi', ← ENNReal.ofReal_pow q1.le, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [area_Ann c q1.le p2.le, hb, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at e1
  rw [area_Ann c q1.le p2.le, area_Ann c p0.le p1.le, ENNReal.ofReal_eq_ofReal_iff (mul_pos hpi (sq p0 p1)).le (mul_pos hpi (sq q1 p2)).le] at e2
  rw [area_Ann c q1.le p2.le, area_Ann c q2.le p3.le, ENNReal.ofReal_eq_ofReal_iff (mul_pos hpi (sq q2 p3)).le (mul_pos hpi (sq q1 p2)).le] at e3
  obtain ⟨m, d, h1, h2, h3⟩ := theoremA S.contP S.contA S.argument q1 p2 (lt_of_mul_lt_mul_left e1 hpi.le) (mul_left_cancel₀ hpi.ne' e3) (mul_left_cancel₀ hpi.ne' e2) S.parts.1 S.parts.2.1 S.parts.2.2 S.middle S.first S.last
    S.first_arg S.last_arg turn
  refine ⟨fun k => m + I ^ (k : ℕ) * d, √2 * ‖d‖, h1, squareOf m d, h2, ?_⟩
  have e : (m + I ^ ((0 : Fin 4) : ℕ) * d + (m + I ^ ((2 : Fin 4) : ℕ) * d)) / 2 = m := by simp; ring
  show ‖c - (m + I ^ ((0 : Fin 4) : ℕ) * d + (m + I ^ ((2 : Fin 4) : ℕ) * d)) / 2‖ < _
  rw [e, mul_div_cancel_left₀ _ (by positivity)]; exact h3

/-- The absolute constant of the paper. -/
theorem theoremA_K : ∃ K : ℝ, ∀ (P : ℝ → ℂ) (A : ℝ → ℝ) (c : ℂ) (r₀ r₁ r₂ r₃ τ s₁ s₂ : ℝ), Setting P A c r₀ r₁ r₂ r₃ τ s₁ s₂ → K * (1 + τ) ≤ |A s₂ - A s₁| →
    ∃ z : Fin 4 → ℂ, ∃ a : ℝ, (∀ k, z k ∈ P '' Icc 0 1) ∧ SquareOf z a ∧ r₁ < a ∧ ‖c - (z 0 + z 2) / 2‖ < a / √2 :=
  ⟨8, fun _ _ _ _ _ _ _ _ _ _ S h => theoremA_paper S (by linarith)⟩

/-! ## Negative check: the bound has to grow with `τ` -/

/-- **The bound has to grow with `τ`.** The hypothesis on the net change cannot be dropped, and no bound that is independent of `τ` (or smaller than `τ`) can replace it. For every `N ≥ 0` the arc `|z|² = 2 - 3s/2`, argument `3Ns` turns, of the spiral
`r² = α - βθ` satisfies all other hypotheses with `τ = N`, its middle part makes `N` turns, and it contains no square at all (`Gap.FermatW8.fermat_no_square`; for `N = 0` it is a segment). -/
theorem no_square_spiral {N : ℝ} (hN : 0 ≤ N) : ∃ (P : ℝ → ℂ) (A : ℝ → ℝ) (r₀ r₁ r₂ r₃ : ℝ), Setting P A 0 r₀ r₁ r₂ r₃ N (1 / 3) (2 / 3) ∧ |A (2 / 3) - A (1 / 3)| = N ∧
    ∀ m d : ℂ, (∀ k : Fin 4, m + I ^ (k : ℕ) * d ∈ P '' Icc 0 1) → d = 0 := by
  let x : ℝ → ℝ := fun s => 2 - 3 / 2 * s
  let P : ℝ → ℂ := fun s => (√(x s) : ℂ) * exp ((2 * Real.pi * (3 * N * s) : ℝ) * I)
  have nP : ∀ s, ‖P s‖ = √(x s) := fun s => by
    show ‖(√(x s) : ℂ) * exp ((2 * Real.pi * (3 * N * s) : ℝ) * I)‖ = _
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have xp : ∀ s ∈ Icc (0 : ℝ) 1, 0 < x s := fun s hs => by show 0 < 2 - 3 / 2 * s; linarith [hs.2]
  have ar : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → MeasureTheory.volume (Ann 0 (√u) (√v)) = ENNReal.ofReal (Real.pi * (v - u)) := fun hu huv => by
    rw [area_Ann 0 (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt huv), Real.sq_sqrt hu, Real.sq_sqrt (hu.trans huv)]
  refine ⟨P, fun s => 3 * N * s, √(1 / 2), √1, √(3 / 2), √2, ⟨?_, ?_, by fun_prop, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have : Continuous x := by show Continuous fun s : ℝ => 2 - 3 / 2 * s; fun_prop
    refine Continuous.continuousOn ?_
    exact (continuous_ofReal.comp this.sqrt).mul (by fun_prop)
  · intro s hs h
    have := nP s; rw [h, norm_zero] at this
    exact (Real.sqrt_pos.2 (xp s hs)).ne this
  · intro s hs; rw [sub_zero, nP, zero_add]
  · refine ⟨by positivity, ?_, ?_, ?_⟩ <;> exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have hpi' : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [ar (by norm_num) (by norm_num), Complex.volume_ball, hpi', Real.sqrt_one, ENNReal.ofReal_one, one_pow, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 (by linarith [Real.pi_pos])
  · rw [ar (by norm_num) (by norm_num), ar (by norm_num) (by norm_num)]; norm_num
  · rw [ar (by norm_num) (by norm_num), ar (by norm_num) (by norm_num)]; norm_num
  · intro s hs
    show √1 ≤ ‖P s - 0‖ ∧ ‖P s - 0‖ ≤ √(3 / 2)
    rw [sub_zero, nP]
    exact ⟨Real.sqrt_le_sqrt (by show 1 ≤ 2 - 3 / 2 * s; linarith [hs.2]), Real.sqrt_le_sqrt (by show 2 - 3 / 2 * s ≤ 3 / 2; linarith [hs.1])⟩
  · right; rw [sub_zero, nP]; congr 1; show 2 - 3 / 2 * (0 : ℝ) = 2; norm_num
  · left; rw [sub_zero, nP]; congr 1; show 2 - 3 / 2 * (1 : ℝ) = 1 / 2; norm_num
  · intro s hs; show |3 * N * s - 3 * N * (1 / 3)| ≤ N; rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  · intro s hs; show |3 * N * s - 3 * N * (2 / 3)| ≤ N; rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  · show |3 * N * (2 / 3) - 3 * N * (1 / 3)| = N; rw [show 3 * N * (2 / 3) - 3 * N * (1 / 3) = N by ring, abs_of_nonneg hN]
  · intro m d h
    by_contra hd
    have on : ∀ z ∈ P '' Icc 0 1, Gap.FermatW8.OnF (-(4 * Real.pi * N)) (8 * Real.pi * N) 0 z := fun z hz => by
      obtain ⟨s, hs, rfl⟩ := hz
      refine ⟨√(x s), ?_⟩
      have h1 : normSq (P s - 0) = 2 - 3 / 2 * s := by rw [sub_zero, normSq_eq_norm_sq, nP, Real.sq_sqrt (xp s hs).le]
      rw [h1, sub_zero]
      show (√(x s) : ℂ) * exp ((2 * Real.pi * (3 * N * s) : ℝ) * I) = _
      congr 4; ring
    have h0 := on _ (h 0); have h1 := on _ (h 1); have h2 := on _ (h 2); have h3 := on _ (h 3)
    refine Gap.FermatW8.fermat_no_square (q := m) (v := d) hd (by simpa using h0) (by simpa using h1) ?_ ?_
    · have e : m + I ^ ((2 : Fin 4) : ℕ) * d = m - d := by simp; ring
      rwa [e] at h2
    · have e : m + I ^ ((3 : Fin 4) : ℕ) * d = m - I * d := by
        rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, I_pow_three]; ring
      rwa [e] at h3

end Gap.ParW640
