import Mathlib
import Gap.ParW95

/-!
# ParW96: the functional equation of the squares of a class `(0, y₂, y₃)`

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Chart and map `G` are those of `Gap.ParW95`: corners at the abscissae `p + u, p − v, p − u, p + v`, `G(p,u,v) = (S_v − S_u, 2v − D_u, 2u + D_v)`. The squares of the *class* `(0, y₂, y₃)` are the points with this value of `G`.

* (A) `classEq_iff`: with `a = p − v`, `b = p + u`, `s = v − u`, `Y = (y₂+y₃)/2`, `d = (y₃−y₂)/2`, `G f (p,u,v) = (0, y₂, y₃)` iff `f b − f a = d + s`, `f (a+s) − f a = Y − (b−a)`, `f (b+s) − f b = Y − (b−a)`.
* (B) The mirror model: an explicit family solves the equations for the tilt `s = 2t ≥ 0` (`mirror_family`); it fails for `t < 0` (`mirror_family_neg_fails`), and for `φ = id` there is no square of the class with tilt `s < 0` near the two points (`mirror_id_no_neg_side`).
* (C) An orbit along which `g` is constant is an arithmetic progression, and a function has only countably many levels of positive measure.
-/

namespace Gap.ParW96

open Set MeasureTheory

/-! ## (A) The functional equation of a class `(0, y′)` -/

/-- The three equations in the variables `a, b, s, Y, d`. -/
def FE (f : ℝ → ℝ) (a b s Y d : ℝ) : Prop :=
  f b - f a = d + s ∧ f (a + s) - f a = Y - (b - a) ∧ f (b + s) - f b = Y - (b - a)

theorem G_eq_iff (f : ℝ → ℝ) (p u v y₂ y₃ : ℝ) :
    Gap.ParW95.G f ![p, u, v] = ![0, y₂, y₃] ↔
      (f (p + v) + f (p - v) - f (p + u) - f (p - u) = 0 ∧
        2 * v - (f (p + u) - f (p - u)) = y₂ ∧ 2 * u + (f (p + v) - f (p - v)) = y₃) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Gap.ParW95.G] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [Gap.ParW95.G, h0, h1, h2]

/-- The squares of the class `(0, y′)` are the solutions of the functional equation. -/
theorem classEq_iff (f : ℝ → ℝ) (p u v y₂ y₃ : ℝ) :
    Gap.ParW95.G f ![p, u, v] = ![0, y₂, y₃] ↔
      FE f (p - v) (p + u) (v - u) ((y₂ + y₃) / 2) ((y₃ - y₂) / 2) := by
  rw [G_eq_iff]
  have e1 : p - v + (v - u) = p - u := by ring
  have e2 : p + u + (v - u) = p + v := by ring
  unfold FE
  rw [e1, e2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨by linarith, by linarith, by linarith⟩

/-- The same in the coordinates `(a, b, s)`: chart point `p = (a+b+s)/2`, `u = (b−a−s)/2`, `v = (b−a+s)/2`,
values `y₂ = Y − d`, `y₃ = Y + d`. -/
theorem classEq_iff_abs (f : ℝ → ℝ) (a b s Y d : ℝ) :
    Gap.ParW95.G f ![(a + b + s) / 2, (b - a - s) / 2, (b - a + s) / 2] = ![0, Y - d, Y + d] ↔
      FE f a b s Y d := by
  rw [classEq_iff]
  have e1 : (a + b + s) / 2 - (b - a + s) / 2 = a := by ring
  have e2 : (a + b + s) / 2 + (b - a - s) / 2 = b := by ring
  have e3 : (b - a + s) / 2 - (b - a - s) / 2 = s := by ring
  have e4 : (Y - d + (Y + d)) / 2 = Y := by ring
  have e5 : (Y + d - (Y - d)) / 2 = d := by ring
  rw [e1, e2, e3, e4, e5]

/-- Known answer: the parabola `f = x²` and the square with a side along `e` of centre abscissa `p`, half
diagonal `(u, u)`: `G = (0, 2u − 4pu, 2u + 4pu)`. -/
theorem G_parabola (p u : ℝ) :
    Gap.ParW95.G (fun x => x ^ 2) ![p, u, u] = ![0, 2 * u - 4 * p * u, 2 * u + 4 * p * u] := by
  rw [G_eq_iff]; refine ⟨by ring, by ring, by ring⟩

/-- Negative case: `G` of the parabola at a tilted point does not have first component 0. -/
theorem G_parabola_tilt : Gap.ParW95.G (fun x => x ^ 2) ![0, 1, 2] 0 ≠ 0 := by
  simp [Gap.ParW95.G]; norm_num

/-! ## (B) The mirror model: a one-sided sliding continuum -/

/-- Hypotheses of the mirror model: `f = φ(|x − a₀|)` within `δ` of `a₀` and
`f = φ(|x − b₀|) + 2|x − b₀| + d` within `δ` of `b₀`. (`φ` arbitrary; continuity is not used.) -/
structure Mirror (f φ : ℝ → ℝ) (a₀ b₀ d δ : ℝ) : Prop where
  near_a : ∀ x, |x - a₀| ≤ δ → f x = φ |x - a₀|
  near_b : ∀ x, |x - b₀| ≤ δ → f x = φ |x - b₀| + 2 * |x - b₀| + d

/-- The explicit chart point of the family: `p = (a₀+b₀)/2`, `u = (b₀−a₀)/2 − t`, `v = (b₀−a₀)/2 + t`
(corners at `b₀ − t, a₀ − t, a₀ + t, b₀ + t`; tilt `s = 2t`). -/
noncomputable def famPt (a₀ b₀ t : ℝ) : Fin 3 → ℝ := ![(a₀ + b₀) / 2, (b₀ - a₀) / 2 - t, (b₀ - a₀) / 2 + t]

theorem famPt_injective (a₀ b₀ : ℝ) : Function.Injective (famPt a₀ b₀) := by
  intro t t' h
  have := congrFun h 2
  simp [famPt] at this
  exact this

theorem famPt_continuous (a₀ b₀ : ℝ) : Continuous (famPt a₀ b₀) := by
  apply continuous_pi; intro i; fin_cases i <;> simp [famPt] <;> fun_prop

/-- **The family**: for `0 ≤ t ≤ δ` the family solves the class
`y′ = (y₂, y₃) = (Y − d, Y + d)`, `Y = b₀ − a₀`. -/
theorem mirror_family {f φ : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f φ a₀ b₀ d δ) {t : ℝ}
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) :
    Gap.ParW95.G f (famPt a₀ b₀ t) = ![0, (b₀ - a₀) - d, (b₀ - a₀) + d] := by
  have q1 : (a₀ + b₀) / 2 + ((b₀ - a₀) / 2 - t) = b₀ - t := by ring
  have q2 : (a₀ + b₀) / 2 - ((b₀ - a₀) / 2 - t) = a₀ + t := by ring
  have q3 : (a₀ + b₀) / 2 + ((b₀ - a₀) / 2 + t) = b₀ + t := by ring
  have q4 : (a₀ + b₀) / 2 - ((b₀ - a₀) / 2 + t) = a₀ - t := by ring
  have hat : |t| = t := abs_of_nonneg ht0
  have h1 := hM.near_b (b₀ - t) (by rw [show b₀ - t - b₀ = -t by ring, abs_neg, hat]; exact htδ)
  have h2 := hM.near_a (a₀ + t) (by rw [show a₀ + t - a₀ = t by ring, hat]; exact htδ)
  have h3 := hM.near_b (b₀ + t) (by rw [show b₀ + t - b₀ = t by ring, hat]; exact htδ)
  have h4 := hM.near_a (a₀ - t) (by rw [show a₀ - t - a₀ = -t by ring, abs_neg, hat]; exact htδ)
  rw [show b₀ - t - b₀ = -t by ring, abs_neg, hat] at h1
  rw [show a₀ + t - a₀ = t by ring, hat] at h2
  rw [show b₀ + t - b₀ = t by ring, hat] at h3
  rw [show a₀ - t - a₀ = -t by ring, abs_neg, hat] at h4
  unfold famPt
  rw [G_eq_iff, q1, q2, q3, q4, h1, h2, h3, h4]
  refine ⟨by ring, by ring, by ring⟩

/-- The same as an instance of the functional equation (A): `a = a₀ − t`, `b = b₀ − t`, `s = 2t`. -/
theorem mirror_family_FE {f φ : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f φ a₀ b₀ d δ) {t : ℝ}
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) : FE f (a₀ - t) (b₀ - t) (2 * t) (b₀ - a₀) d := by
  have h := mirror_family hM ht0 htδ
  rw [← classEq_iff_abs]
  have e : famPt a₀ b₀ t = ![(a₀ - t + (b₀ - t) + 2 * t) / 2, (b₀ - t - (a₀ - t) - 2 * t) / 2,
      (b₀ - t - (a₀ - t) + 2 * t) / 2] := by
    unfold famPt; funext i; fin_cases i <;> simp <;> ring
  rw [← e]; exact h

/-- The same family does NOT solve the class for `t < 0` (`|t| ≤ δ`). -/
theorem mirror_family_neg_fails {f φ : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f φ a₀ b₀ d δ) {t : ℝ}
    (ht0 : t < 0) (htδ : -t ≤ δ) :
    Gap.ParW95.G f (famPt a₀ b₀ t) ≠ ![0, (b₀ - a₀) - d, (b₀ - a₀) + d] := by
  intro h
  have q1 : (a₀ + b₀) / 2 + ((b₀ - a₀) / 2 - t) = b₀ - t := by ring
  have q2 : (a₀ + b₀) / 2 - ((b₀ - a₀) / 2 - t) = a₀ + t := by ring
  have hat : |t| = -t := abs_of_neg ht0
  have h1 := hM.near_b (b₀ - t) (by rw [show b₀ - t - b₀ = -t by ring, abs_neg, hat]; exact htδ)
  have h2 := hM.near_a (a₀ + t) (by rw [show a₀ + t - a₀ = t by ring, hat]; exact htδ)
  rw [show b₀ - t - b₀ = -t by ring, abs_neg, hat] at h1
  rw [show a₀ + t - a₀ = t by ring, hat] at h2
  unfold famPt at h
  rw [G_eq_iff, q1, q2, h1, h2] at h
  obtain ⟨-, h2', -⟩ := h
  linarith

/-- Negative case (perturb `d`): for `d' ≠ d` the family does not solve the class `(Y − d', Y + d')`. -/
theorem mirror_family_perturb {f φ : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f φ a₀ b₀ d δ) {t d' : ℝ}
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) (hd : d' ≠ d) :
    Gap.ParW95.G f (famPt a₀ b₀ t) ≠ ![0, (b₀ - a₀) - d', (b₀ - a₀) + d'] := by
  intro h
  rw [mirror_family hM ht0 htδ] at h
  have := congrFun h 2
  simp at this
  exact hd this.symm

/-- The core case analysis for `φ = id`: in the shifted variables `x = a − a₀`, `y = b − b₀`, the three
equations force `s ≥ 0`. -/
theorem mirror_id_core (x y s : ℝ) (h1 : 3 * |y| - |x| = s) (h2 : |x + s| - |x| = x - y)
    (h3 : 3 * |y + s| - 3 * |y| = x - y) : 0 ≤ s := by
  by_contra hs
  push_neg at hs
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases (x + s) with ⟨hxs, _⟩ | ⟨hxs, _⟩ <;>
    rcases abs_cases (y + s) with ⟨hys, _⟩ | ⟨hys, _⟩ <;>
    simp only [hx, hy, hxs, hys] at h1 h2 h3 <;> linarith

/-- **The mirror model is one-sided**: for `φ = id`, i.e. `f = |x − a₀|` near `a₀` and
`f = 3|x − b₀| + d` near `b₀`, every square of the class `y′ = (Y − d, Y + d)`, `Y = b₀ − a₀`, whose corners lie
within `δ` of `a₀` (left pair) and of `b₀` (right pair) has tilt `s ≥ 0`. So `K⁻` is the slice only, `¬(C⁻)`. -/
theorem mirror_id_no_neg_side {f : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f id a₀ b₀ d δ) {a b s : ℝ}
    (ha : |a - a₀| ≤ δ) (has : |a + s - a₀| ≤ δ) (hb : |b - b₀| ≤ δ) (hbs : |b + s - b₀| ≤ δ)
    (hFE : FE f a b s (b₀ - a₀) d) : 0 ≤ s := by
  obtain ⟨e1, e2, e3⟩ := hFE
  rw [hM.near_a a ha, hM.near_b b hb] at e1
  rw [hM.near_a a ha, hM.near_a _ has] at e2
  rw [hM.near_b b hb, hM.near_b _ hbs] at e3
  simp only [id] at e1 e2 e3
  apply mirror_id_core (a - a₀) (b - b₀) s
  · linarith
  · rw [show a - a₀ + s = a + s - a₀ by ring]; linarith
  · rw [show b - b₀ + s = b + s - b₀ by ring]; linarith

/-- The same in the chart: no point `(p, u, v)` with `v < u` (tilt `< 0`) and corners in the two windows maps to
`(0, Y − d, Y + d)`. -/
theorem mirror_id_no_neg_side_chart {f : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f id a₀ b₀ d δ) {p u v : ℝ}
    (ha : |p - v - a₀| ≤ δ) (has : |p - u - a₀| ≤ δ) (hb : |p + u - b₀| ≤ δ) (hbs : |p + v - b₀| ≤ δ)
    (hvu : v < u) : Gap.ParW95.G f ![p, u, v] ≠ ![0, (b₀ - a₀) - d, (b₀ - a₀) + d] := by
  intro h
  rw [classEq_iff] at h
  have eY : ((b₀ - a₀) - d + ((b₀ - a₀) + d)) / 2 = b₀ - a₀ := by ring
  have ed : ((b₀ - a₀) + d - ((b₀ - a₀) - d)) / 2 = d := by ring
  rw [eY, ed] at h
  have := mirror_id_no_neg_side hM ha (by rw [show p - v + (v - u) - a₀ = p - u - a₀ by ring]; exact has) hb
    (by rw [show p + u + (v - u) - b₀ = p + v - b₀ by ring]; exact hbs) h
  linarith

/-- Concrete instance of the mirror model: `a₀ = 0`, `b₀ = 3`, `δ = 1`, `d = 0`, `φ = id`. -/
noncomputable def fMir (x : ℝ) : ℝ := if x < 3 / 2 then |x| else 3 * |x - 3|

theorem fMir_mirror : Mirror fMir id 0 3 0 1 where
  near_a x hx := by
    have : x < 3 / 2 := by rw [sub_zero] at hx; linarith [le_abs_self x]
    simp [fMir, this]
  near_b x hx := by
    have : ¬ x < 3 / 2 := by push_neg; linarith [neg_abs_le (x - 3)]
    simp [fMir, this]; ring

/-- Known answer: the concrete model has the square `t = 1/2` of the class `(3, 3)` … -/
theorem fMir_square : Gap.ParW95.G fMir (famPt 0 3 (1 / 2)) = ![0, 3, 3] := by
  have := mirror_family fMir_mirror (t := 1 / 2) (by norm_num) (by norm_num)
  rw [this]; norm_num

/-- … and none of tilt `< 0` near the two points (negative case). -/
theorem fMir_no_neg : Gap.ParW95.G fMir (famPt 0 3 (-1 / 2)) ≠ ![0, 3, 3] := by
  have := mirror_family_neg_fails fMir_mirror (t := -1 / 2) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-! ## (C) Theorem A: the progression lemma and the fat levels -/

/-- **Progression lemma**: an orbit `x_{k+1} = x_k + g(x_k) − d` along which `g` is constant `= c` is the
arithmetic progression `x_k = x_0 + k (c − d)`. -/
theorem orbit_progression (g : ℝ → ℝ) (d c : ℝ) (x : ℕ → ℝ) (hx : ∀ k, x (k + 1) = x k + g (x k) - d)
    (hc : ∀ k, g (x k) = c) (k : ℕ) : x k = x 0 + k * (c - d) := by
  induction k with
  | zero => simp
  | succ n ih => rw [hx, hc, ih]; push_cast; ring

/-- The orbit of the functional equation `g(x + g(x) − d) = g(x)` on a set `J` invariant under
`x ↦ x + g(x) − d`. -/
def orb (g : ℝ → ℝ) (d x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => orb g d x₀ k + g (orb g d x₀ k) - d

/-- Along the orbit of a point of `J` the orbit stays in `J` and `g` is constant. -/
theorem orb_mem_const {g : ℝ → ℝ} {d : ℝ} {J : Set ℝ}
    (hJ : ∀ x ∈ J, x + g x - d ∈ J ∧ g (x + g x - d) = g x) {x₀ : ℝ} (h0 : x₀ ∈ J) (k : ℕ) :
    orb g d x₀ k ∈ J ∧ g (orb g d x₀ k) = g x₀ := by
  induction k with
  | zero => exact ⟨h0, rfl⟩
  | succ n ih =>
    obtain ⟨hm, hg⟩ := ih
    obtain ⟨hm', hg'⟩ := hJ _ hm
    exact ⟨hm', by simp only [orb]; rw [hg', hg]⟩

theorem orb_eq {g : ℝ → ℝ} {d : ℝ} {J : Set ℝ}
    (hJ : ∀ x ∈ J, x + g x - d ∈ J ∧ g (x + g x - d) = g x) {x₀ : ℝ} (h0 : x₀ ∈ J) (k : ℕ) :
    orb g d x₀ k = x₀ + k * (g x₀ - d) :=
  orbit_progression g d (g x₀) (orb g d x₀) (fun _ => rfl) (fun k => (orb_mem_const hJ h0 k).2) k

/-- **Theorem A, progression step**: on a bounded set `J` invariant under `x ↦ x + g(x) − d` with
`g(x + g(x) − d) = g(x)`, `g ≡ d`. -/
theorem fe_bounded_const {g : ℝ → ℝ} {d : ℝ} {J : Set ℝ} (hb : Bornology.IsBounded J)
    (hJ : ∀ x ∈ J, x + g x - d ∈ J ∧ g (x + g x - d) = g x) {x₀ : ℝ} (h0 : x₀ ∈ J) : g x₀ = d := by
  by_contra hne
  have hpos : 0 < |g x₀ - d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * R + 1) / |g x₀ - d|)
  have m0 := hR h0
  have mn := hR (orb_mem_const hJ h0 n).1
  rw [orb_eq hJ h0 n] at mn
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at m0 mn
  have key : (n : ℝ) * |g x₀ - d| ≤ 2 * R := by
    have : |(n : ℝ) * (g x₀ - d)| ≤ 2 * R := by
      have := abs_sub (x₀ + n * (g x₀ - d)) x₀
      rw [show x₀ + n * (g x₀ - d) - x₀ = n * (g x₀ - d) by ring] at this
      linarith
    rwa [abs_mul, Nat.abs_cast] at this
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- Quantitative form: if `n` steps of the orbit stay in an interval of length `L`, then `n |c − d| ≤ L`. -/
theorem orbit_steps_le (g : ℝ → ℝ) (d c : ℝ) (x : ℕ → ℝ) (hx : ∀ k, x (k + 1) = x k + g (x k) - d)
    (hc : ∀ k, g (x k) = c) (lo L : ℝ) (n : ℕ) (h0 : x 0 ∈ Icc lo (lo + L)) (hn : x n ∈ Icc lo (lo + L)) :
    (n : ℝ) * |c - d| ≤ L := by
  have e := orbit_progression g d c x hx hc n
  have : |(n : ℝ) * (c - d)| ≤ L := by
    rw [abs_le]; constructor <;> nlinarith [h0.1, h0.2, hn.1, hn.2]
  rwa [abs_mul, Nat.abs_cast] at this

/-- Known answer: `g ≡ d` on `[0,1]` satisfies the functional equation (every point is fixed). -/
theorem fe_known (d : ℝ) : ∀ x ∈ Icc (0 : ℝ) 1, x + (fun _ => d) x - d ∈ Icc (0 : ℝ) 1 ∧
    (fun _ : ℝ => d) (x + (fun _ => d) x - d) = (fun _ => d) x := by
  intro x hx; exact ⟨by simpa using hx, rfl⟩

/-- Negative case: on the unbounded `J = ℝ`, `g ≡ c ≠ d` satisfies the functional equation; boundedness is
needed. -/
theorem fe_unbounded_counter (c d : ℝ) (_h : c ≠ d) : ∀ x ∈ (univ : Set ℝ), x + (fun _ => c) x - d ∈ univ ∧
    (fun _ : ℝ => c) (x + (fun _ => c) x - d) = (fun _ => c) x := fun _ _ => ⟨trivial, rfl⟩

/-- **Fat levels**: pairwise disjoint measurable sets of positive measure in a σ-finite (s-finite) space are
countably many (Mathlib). -/
theorem fat_disjoint_countable {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    {i | 0 < μ (A i)}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion hA hd

/-- The levels of a measurable `g` on a measurable `J ⊆ ℝ` of positive length form a countable, hence
Lebesgue-null, set. -/
theorem fat_levels_countable {g : ℝ → ℝ} (hg : Measurable g) {J : Set ℝ} (hJ : MeasurableSet J) :
    {c : ℝ | 0 < volume (J ∩ g ⁻¹' {c})}.Countable := by
  have := Measure.countable_meas_level_set_pos (μ := volume.restrict J) hg
  have e : {c : ℝ | 0 < volume (J ∩ g ⁻¹' {c})} = {t | 0 < volume.restrict J {a | g a = t}} := by
    ext c; simp only [Set.mem_setOf_eq]; rw [Measure.restrict_apply' hJ, inter_comm]; rfl
  rw [e]; exact this

theorem fat_levels_null {g : ℝ → ℝ} (hg : Measurable g) {J : Set ℝ} (hJ : MeasurableSet J) :
    volume {c : ℝ | 0 < volume (J ∩ g ⁻¹' {c})} = 0 :=
  (fat_levels_countable hg hJ).measure_zero volume

/-- **Theorem A, measure step**: the parameters `d` for which `g ≡ d` on a subset of `J` of positive length are
a null set. -/
theorem fat_params_null {g : ℝ → ℝ} (hg : Measurable g) {J : Set ℝ} (hJ : MeasurableSet J) (S : Set ℝ)
    (hS : ∀ d ∈ S, ∃ A ⊆ J, (∀ x ∈ A, g x = d) ∧ 0 < volume A) : volume S = 0 := by
  apply measure_mono_null _ (fat_levels_null hg hJ)
  intro d hd
  obtain ⟨A, hAJ, hAg, hA⟩ := hS d hd
  exact lt_of_lt_of_le hA (measure_mono fun x hx => ⟨hAJ hx, hAg x hx⟩)

/-- Known answers and negative case (exact level count): `g = id` has no fat level,
`g ≡ 0` has exactly the fat level `0` on `[0,1]`. -/
theorem fat_level_const : {c : ℝ | 0 < volume (Icc (0 : ℝ) 1 ∩ (fun _ => (0 : ℝ)) ⁻¹' {c})} = {0} := by
  ext c
  simp only [mem_setOf_eq, mem_singleton_iff]
  by_cases hc : c = 0
  · subst hc; simp
  · have : (fun _ : ℝ => (0 : ℝ)) ⁻¹' {c} = ∅ := by
      ext x; simp [Ne.symm hc]
    simp [this, hc]

theorem fat_level_id (c : ℝ) : ¬ 0 < volume (Icc (0 : ℝ) 1 ∩ id ⁻¹' {c}) := by
  rw [not_lt, nonpos_iff_eq_zero, preimage_id]
  exact measure_mono_null inter_subset_right (measure_singleton c)

/-! ## Axioms -/

#print axioms G_eq_iff
#print axioms classEq_iff
#print axioms classEq_iff_abs
#print axioms G_parabola
#print axioms G_parabola_tilt
#print axioms famPt_injective
#print axioms famPt_continuous
#print axioms mirror_family
#print axioms mirror_family_FE
#print axioms mirror_family_neg_fails
#print axioms mirror_family_perturb
#print axioms mirror_id_core
#print axioms mirror_id_no_neg_side
#print axioms mirror_id_no_neg_side_chart
#print axioms fMir_mirror
#print axioms fMir_square
#print axioms fMir_no_neg
#print axioms orbit_progression
#print axioms orb_mem_const
#print axioms orb_eq
#print axioms fe_bounded_const
#print axioms orbit_steps_le
#print axioms fe_known
#print axioms fe_unbounded_counter
#print axioms fat_disjoint_countable
#print axioms fat_levels_countable
#print axioms fat_levels_null
#print axioms fat_params_null
#print axioms fat_level_const
#print axioms fat_level_id

end Gap.ParW96
