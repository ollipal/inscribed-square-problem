import Mathlib
import Gap.CoilW8

/-!
# FermatW8: double spirals of Fermat contain no square

Papers: "How winding forces an inscribed square", Proposition 5; "Arcs and spirals without inscribed squares".

A square has the centre `q`, half a diagonal `v ≠ 0` and the vertices `q + v, q + iv, q − v, q − iv`. `RealDir θ z`: `z` is a real multiple of `e^{iθ}`. `OnF`: the point lies on the double spiral `Γ_{c,d}` about `0`, where the angle is a
linear function of `|z|²`, modulo half turns; the point `0` is included.

* `realDir_same`, `onF_same`: two points of one line through `0` at the same distance are equal or opposite.
* `flag_diff13`, `flag_diff24`, `prod_diag`: identities for the vertices.
* **`fermat_no_square`**: no square has all its four vertices on `Γ_{c,d}`.
-/

namespace Gap.FermatW8

open Complex

/-! ## The position law -/

section law

/-- `z` lies on the line through `0` with direction `e^{iθ}`: `z = t e^{iθ}` with `t` real (`z = 0` included). -/
def RealDir (θ : ℝ) (z : ℂ) : Prop := ∃ t : ℝ, z = (t : ℂ) * exp ((θ : ℂ) * I)

/-- The **Fermat double spiral** `Γ_{c,d}` about `o`: `{z ≠ o : arg(z − o) ≡ c|z − o|² + d (mod π)} ∪ {o}`
(see `onF_iff_arg`). -/
def OnF (c d : ℝ) (o z : ℂ) : Prop := RealDir (c * normSq (z - o) + d) (z - o)

theorem norm_dir (t θ : ℝ) : ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ = |t| := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem normSq_dir (t θ : ℝ) : normSq ((t : ℂ) * exp ((θ : ℂ) * I)) = t ^ 2 := by
  rw [← Complex.sq_norm, norm_dir, sq_abs]

/-- Two points of one line through `0` at equal radius are equal or antipodal. -/
theorem realDir_same {θ : ℝ} {z w : ℂ} (hz : RealDir θ z) (hw : RealDir θ w) (h : normSq z = normSq w) :
    z = w ∨ z = -w := by
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨s, rfl⟩ := hw
  rw [normSq_dir, normSq_dir] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
  · left; rw [h']
  · right; rw [h']; push_cast; ring

/-- Two points of `Γ_{c,d}` (about `0`) at equal radius are equal or antipodal. -/
theorem onF_same {c d : ℝ} {z w : ℂ} (hz : OnF c d 0 z) (hw : OnF c d 0 w) (h : normSq z = normSq w) :
    z = w ∨ z = -w := by
  simp only [OnF, sub_zero] at hz hw
  rw [h] at hz
  exact realDir_same hz hw h

end law

/-! ## Identities -/

section ident

/-- `α = Re(v q̄)`. -/
def al (q v : ℂ) : ℝ := v.re * q.re + v.im * q.im

/-- `b = Im(v q̄)`. -/
def be (q v : ℂ) : ℝ := v.im * q.re - v.re * q.im

/-- (PS): `(q² − v²)·conj(q² + v²) = (r⁴ − R⁴) − 4iαb`, written with the corners `r₁r₃ = q² − v²`, `r₂r₄ = q² + v²`. -/
theorem prod_diag (q v : ℂ) :
    ((q + v) * (q - v) * (starRingEnd ℂ) ((q + I * v) * (q - I * v))).re = normSq q ^ 2 - normSq v ^ 2 ∧
      ((q + v) * (q - v) * (starRingEnd ℂ) ((q + I * v) * (q - I * v))).im = -4 * al q v * be q v := by
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im, normSq_apply, al, be, I_re, I_im]
  constructor <;> ring

/-- `s₁ − s₃ = 4α`. -/
theorem flag_diff13 (q v : ℂ) : normSq (q + v) - normSq (q - v) = 4 * al q v := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, al]; ring

/-- `s₂ − s₄ = −4b`. -/
theorem flag_diff24 (q v : ℂ) : normSq (q + I * v) - normSq (q - I * v) = -4 * be q v := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, be]; ring

/-- The British flag about `0` (`Gap.CoilW8.british_flag`). -/
theorem flag0 (q v : ℂ) :
    normSq (q + v) + normSq (q - v) = 2 * (normSq q + normSq v) ∧
      normSq (q + I * v) + normSq (q - I * v) = 2 * (normSq q + normSq v) := by
  have h1 := Gap.CoilW8.british_flag q v 0
  have h2 := Gap.CoilW8.british_flag_I q v 0
  simp only [sub_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- Product of two points given in polar form. -/
theorem dir_mul (t t' φ φ' : ℝ) :
    (t : ℂ) * exp ((φ : ℂ) * I) * ((t' : ℂ) * exp ((φ' : ℂ) * I)) =
      ((t * t' : ℝ) : ℂ) * exp (((φ + φ' : ℝ) : ℂ) * I) := by
  push_cast
  rw [add_mul, exp_add]
  ring

/-- `z·conj z'` for two points in polar form. -/
theorem dir_conj (t t' φ φ' : ℝ) :
    ((t : ℂ) * exp ((φ : ℂ) * I) * (starRingEnd ℂ) ((t' : ℂ) * exp ((φ' : ℂ) * I))).re =
        t * t' * Real.cos (φ - φ') ∧
      ((t : ℂ) * exp ((φ : ℂ) * I) * (starRingEnd ℂ) ((t' : ℂ) * exp ((φ' : ℂ) * I))).im =
        t * t' * Real.sin (φ - φ') := by
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    Real.cos_sub, Real.sin_sub]
  constructor <;> ring

/-- `z₁z₃·conj(z₂z₄)` for four points in polar form. -/
theorem dir_prod4 {z₁ z₂ z₃ z₄ : ℂ} {t₁ t₂ t₃ t₄ φ₁ φ₂ φ₃ φ₄ : ℝ}
    (h₁ : z₁ = (t₁ : ℂ) * exp ((φ₁ : ℂ) * I)) (h₂ : z₂ = (t₂ : ℂ) * exp ((φ₂ : ℂ) * I))
    (h₃ : z₃ = (t₃ : ℂ) * exp ((φ₃ : ℂ) * I)) (h₄ : z₄ = (t₄ : ℂ) * exp ((φ₄ : ℂ) * I)) :
    (z₁ * z₃ * (starRingEnd ℂ) (z₂ * z₄)).re = t₁ * t₃ * (t₂ * t₄) * Real.cos (φ₁ + φ₃ - (φ₂ + φ₄)) ∧
      (z₁ * z₃ * (starRingEnd ℂ) (z₂ * z₄)).im = t₁ * t₃ * (t₂ * t₄) * Real.sin (φ₁ + φ₃ - (φ₂ + φ₄)) := by
  rw [h₁, h₂, h₃, h₄, dir_mul t₁ t₃, dir_mul t₂ t₄]
  exact dir_conj _ _ _ _

end ident

/-! ## No square on a double spiral of Fermat -/

section thm11

theorem one_sub_I_ne : (1 : ℂ) - I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem one_add_I_ne : (1 : ℂ) + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

/-- Step (2): a square centred at `o` is not on `Γ` (its corners `v`, `iv` have equal radius, neither equal nor antipodal). -/
theorem centre_not_on {c d : ℝ} {v : ℂ} (hv : v ≠ 0) (h₁ : OnF c d 0 v) (h₂ : OnF c d 0 (I * v)) : False := by
  have hn : normSq v = normSq (I * v) := by rw [normSq_mul, normSq_I, one_mul]
  rcases onF_same h₁ h₂ hn with h | h
  · exact hv (by
      have : (1 - I) * v = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left one_sub_I_ne)
  · exact hv (by
      have : (1 + I) * v = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left one_add_I_ne)

/-- **No square on a double spiral of Fermat.** For every `c, d` (any sign of `c`, also `c = 0`), no
non-degenerate square has its four corners on the Fermat double spiral `Γ_{c,d}` about `0`. The proof:
diagonal sums of the position law and the British flag give `Im(r₁r₃·conj(r₂r₄)) = −4αb = 0`, so `v ∥ q` (`b = 0`) or
`v ⊥ q` (`α = 0`); then one diagonal has its corners at equal radius (`s₁ − s₃ = 4α`, `s₂ − s₄ = −4b`), so they are
antipodal, so `q = 0`, which `centre_not_on` excludes. Corners at `o` need no separate case (`RealDir` allows `t = 0`). -/
theorem fermat_no_square {c d : ℝ} {q v : ℂ} (hv : v ≠ 0) (h₁ : OnF c d 0 (q + v)) (h₂ : OnF c d 0 (q + I * v))
    (h₃ : OnF c d 0 (q - v)) (h₄ : OnF c d 0 (q - I * v)) : False := by
  have hq : q = 0 := by
    -- the diagonal sums
    have h₁' := h₁; have h₂' := h₂; have h₃' := h₃; have h₄' := h₄
    simp only [OnF, sub_zero] at h₁' h₂' h₃' h₄'
    obtain ⟨t₁, e₁⟩ := h₁'
    obtain ⟨t₂, e₂⟩ := h₂'
    obtain ⟨t₃, e₃⟩ := h₃'
    obtain ⟨t₄, e₄⟩ := h₄'
    have hP := (dir_prod4 e₁ e₂ e₃ e₄).2
    obtain ⟨f13, f24⟩ := flag0 q v
    have hE : c * normSq (q + v) + d + (c * normSq (q - v) + d) -
        (c * normSq (q + I * v) + d + (c * normSq (q - I * v) + d)) = 0 := by
      linear_combination c * f13 - c * f24
    rw [hE, Real.sin_zero, mul_zero, (prod_diag q v).2] at hP
    have hab : al q v * be q v = 0 := by linarith
    rcases mul_eq_zero.mp hab with ha | hb
    · -- `v ⊥ q`: `r₁`, `r₃` at equal radius
      have hn : normSq (q + v) = normSq (q - v) := by linarith [flag_diff13 q v]
      rcases onF_same h₁ h₃ hn with h | h
      · exact absurd (by linear_combination h / 2 : v = 0) hv
      · linear_combination h / 2
    · -- `v ∥ q`: `r₂`, `r₄` at equal radius
      have hn : normSq (q + I * v) = normSq (q - I * v) := by linarith [flag_diff24 q v]
      rcases onF_same h₂ h₄ hn with h | h
      · have : I * v = 0 := by linear_combination h / 2
        exact absurd ((mul_eq_zero.mp this).resolve_left I_ne_zero) hv
      · linear_combination h / 2
  subst hq
  simp only [zero_add] at h₁ h₂
  exact centre_not_on hv h₁ h₂

end thm11

end Gap.FermatW8
