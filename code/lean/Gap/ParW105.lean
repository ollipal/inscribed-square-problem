import Mathlib
import Gap.ParW95
import Gap.ParW96
import Gap.ParW98
import Gap.ParW99
import Gap.Round40

/-!
# ParW105: a valley and a hill of one graph: squares with prescribed differences

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Uses `Gap.ParW95.G` (chart `(p,u,v)`), `Gap.ParW96.FE`, `Gap.ParW99.tri4`, `Gap.ParW99.fA`.

* Part A: the coordinates `𝔊(a,b,s) = (f b − f a − s, L + Q(a;s), L + Q(b;s))` and the invertible linear relation with `G`; a bound for the tilt; a planar map without the value `T` on the boundary of a rectangle.
* Part B: a mirror margin is at most `2·dist(g, constants) = osc g`; monotone functions have no even reference with a margin; at a maximum the odd part is at most the drop of the even part.
* Part C: the rescaling `f(x) = aⁿ F_n(3ⁿx)` on `|x| ≤ 3^{1−n}` of `f_a = Σ aⁿ tri₄(3ⁿx)`, `F_n = f_a + κ_n·id`, `κ_n → 1/(3a−1)`; `F_∞(2/3) = 8/7 < 496/315 = F_∞(5/9)` at `a = 4/5`, with the closed form for all `a`.
* Part D, *Theorem L*: hypotheses (L1), (L2) on a valley window and a hill window, bounds for the fibres, the homotopy without zeros on the boundary; in the plane a solution for every tilt; a square with the given differences for every `d` of the interval (L2), given `PoincareMiranda 3` (proved in `Round42`). The degree is not formalised. An example `fM`; affine functions and functions of small slope do not satisfy (L1).
-/

namespace Gap.ParW105

open Set Gap.ParW95

/-! ## Part A: coordinates, bubble bound, pinned planar boundary -/

/-- `𝔊(a, b, s) = (d′, Y′, Y″)`. -/
def GG (f : ℝ → ℝ) (a b s : ℝ) : Fin 3 → ℝ :=
  ![f b - f a - s, (b - a) + (f (a + s) - f a), (b - a) + (f (b + s) - f b)]

/-- The chart point of `(a, b, s)`: `p = (a+b+s)/2`, `u = (b−a−s)/2`, `v = (b−a+s)/2`. -/
noncomputable def chartPt (a b s : ℝ) : Fin 3 → ℝ := ![(a + b + s) / 2, (b - a - s) / 2, (b - a + s) / 2]

/-- `c₁ = Y″ − Y′`, `c₂ + c₃ = 2Y′ + c₁`, `c₃ − c₂ = 2d′ + c₁`. -/
theorem G_of_GG (f : ℝ → ℝ) (a b s : ℝ) :
    G f (chartPt a b s) 0 = GG f a b s 2 - GG f a b s 1 ∧
      G f (chartPt a b s) 1 + G f (chartPt a b s) 2 = 2 * GG f a b s 1 + G f (chartPt a b s) 0 ∧
      G f (chartPt a b s) 2 - G f (chartPt a b s) 1 = 2 * GG f a b s 0 + G f (chartPt a b s) 0 := by
  simp only [G, GG, chartPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have e1 : (a + b + s) / 2 + (b - a + s) / 2 = b + s := by ring
  have e2 : (a + b + s) / 2 - (b - a + s) / 2 = a := by ring
  have e3 : (a + b + s) / 2 + (b - a - s) / 2 = b := by ring
  have e4 : (a + b + s) / 2 - (b - a - s) / 2 = a + s := by ring
  rw [e1, e2, e3, e4]
  refine ⟨by ring, by ring, by ring⟩

/-- The inverse relation: `𝔊` is a linear function of `G` (so the relation is invertible). -/
theorem GG_of_G (f : ℝ → ℝ) (a b s : ℝ) :
    GG f a b s = ![(G f (chartPt a b s) 2 - G f (chartPt a b s) 1 - G f (chartPt a b s) 0) / 2,
      (G f (chartPt a b s) 1 + G f (chartPt a b s) 2 - G f (chartPt a b s) 0) / 2,
      (G f (chartPt a b s) 1 + G f (chartPt a b s) 2 + G f (chartPt a b s) 0) / 2] := by
  obtain ⟨h1, h2, h3⟩ := G_of_GG f a b s
  funext i
  fin_cases i <;> simp <;> linarith

/-- The squares of the class `(0; Y, d)` are `𝔊 = (d, Y, Y)`. -/
theorem GG_class_iff (f : ℝ → ℝ) (a b s Y d : ℝ) :
    GG f a b s = ![d, Y, Y] ↔ Gap.ParW96.FE f a b s Y d := by
  unfold Gap.ParW96.FE
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp [GG] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [GG] <;> linarith

/-- On the slice `s = 0`: `𝔊 = (f b − f a, b − a, b − a)`. -/
theorem GG_slice (f : ℝ → ℝ) (a b : ℝ) : GG f a b 0 = ![f b - f a, b - a, b - a] := by
  funext i; fin_cases i <;> simp [GG]

/-- A valley window `[l, r]`: minimum `m` (attained), `f ≥ m + μ` at both ends. -/
structure Valley (f : ℝ → ℝ) (l r m μ : ℝ) : Prop where
  le : l ≤ r
  lo : ∀ x ∈ Icc l r, m ≤ f x
  att : ∃ x ∈ Icc l r, f x = m
  endl : m + μ ≤ f l
  endr : m + μ ≤ f r

/-- A hill window `[l, r]`: maximum `M` (attained), `f ≤ M − μ` at both ends. -/
structure Hill (f : ℝ → ℝ) (l r M μ : ℝ) : Prop where
  le : l ≤ r
  hi : ∀ x ∈ Icc l r, f x ≤ M
  att : ∃ x ∈ Icc l r, f x = M
  endl : f l ≤ M - μ
  endr : f r ≤ M - μ

/-- **Lemma 3.1 (bubble bound)**, interior form: `d′ ≤ d₀ − s`, `d₀ = M_B − m_A`. -/
theorem bubble_bound {f : ℝ → ℝ} {lA rA m lB rB M μ : ℝ} (hA : Valley f lA rA m μ) (hB : Hill f lB rB M μ)
    {a b : ℝ} (ha : a ∈ Icc lA rA) (hb : b ∈ Icc lB rB) (s : ℝ) : GG f a b s 0 ≤ (M - m) - s := by
  have := hA.lo a ha; have := hB.hi b hb
  simp [GG]; linarith

/-- **Lemma 3.1**, boundary form: `d′ ≤ d₀ − μ − s` if `a` or `b` is an end of its window. -/
theorem bubble_bound_end {f : ℝ → ℝ} {lA rA m lB rB M μ : ℝ} (hA : Valley f lA rA m μ) (hB : Hill f lB rB M μ)
    {a b : ℝ} (ha : a ∈ Icc lA rA) (hb : b ∈ Icc lB rB) (hend : a = lA ∨ a = rA ∨ b = lB ∨ b = rB) (s : ℝ) :
    GG f a b s 0 ≤ (M - m) - μ - s := by
  have := hA.lo a ha; have := hB.hi b hb
  simp only [GG, Matrix.cons_val_zero]
  rcases hend with rfl | rfl | rfl | rfl
  · have := hA.endl; linarith
  · have := hA.endr; linarith
  · have := hB.endl; linarith
  · have := hB.endr; linarith

/-- **Prop 3.2 (a)**: a square with `d′ = d` in the bubble box has tilt `≤ d₀ − d` (every class, every `c₁`). -/
theorem bubble_tilt {f : ℝ → ℝ} {lA rA m lB rB M μ : ℝ} (hA : Valley f lA rA m μ) (hB : Hill f lB rB M μ)
    {a b s d : ℝ} (ha : a ∈ Icc lA rA) (hb : b ∈ Icc lB rB) (hd : GG f a b s 0 = d) : s ≤ (M - m) - d := by
  have := bubble_bound hA hB ha hb s; linarith

/-- And for `d > d₀ − μ` no square with `d′ = d` has `a` or `b` at an end of its window (any `s ≥ 0`). -/
theorem bubble_no_lateral {f : ℝ → ℝ} {lA rA m lB rB M μ : ℝ} (hA : Valley f lA rA m μ) (hB : Hill f lB rB M μ)
    {a b s d : ℝ} (ha : a ∈ Icc lA rA) (hb : b ∈ Icc lB rB) (hs : 0 ≤ s) (hdμ : (M - m) - μ < d)
    (hend : a = lA ∨ a = rA ∨ b = lB ∨ b = rB) : GG f a b s 0 ≠ d := by
  have := bubble_bound_end hA hB ha hb hend s; intro h; linarith

/-- The pinned planar map of Prop 3.3: `M(b, s) = (b + Q(a_w; s), f b − s)`. -/
def Mpin (f : ℝ → ℝ) (aw : ℝ) (b s : ℝ) : ℝ × ℝ := (b + (f (aw + s) - f aw), f b - s)

/-- `M = B + R(A′ − A)`, `R` the rotation by `−90°`, `(x, y) ↦ (y, −x)`. -/
theorem Mpin_rot (f : ℝ → ℝ) (aw b s : ℝ) :
    Mpin f aw b s = (b + ((f (aw + s) - f aw)), f b + -((aw + s) - aw)) := by
  simp [Mpin]; ring

/-- On the slice the pinned map is the graph point `B = (b, f b)`. -/
theorem Mpin_slice (f : ℝ → ℝ) (aw b : ℝ) : Mpin f aw b 0 = (b, f b) := by simp [Mpin]

/-- **Prop 3.3, boundary**: with `a_w ∈ I_A`, `h_Y(a_w) = f(a_w + Y) − f(a_w) > d`, `d > d₀ − μ`, `δ > d₀ − d`, the map
`M` does not take `T = (a_w + Y, f(a_w) + d)` on the boundary of `[l_B, r_B] × [0, δ]`. -/
theorem Mpin_boundary {f : ℝ → ℝ} {lA rA m lB rB M μ aw Y d δ : ℝ} (hA : Valley f lA rA m μ)
    (hB : Hill f lB rB M μ) (haw : aw ∈ Icc lA rA) (hwall : d < f (aw + Y) - f aw) (hdμ : (M - m) - μ < d)
    (hδ : (M - m) - d < δ) {b s : ℝ} (hb : b ∈ Icc lB rB) (hs : s ∈ Icc 0 δ)
    (hbd : b = lB ∨ b = rB ∨ s = 0 ∨ s = δ) : Mpin f aw b s ≠ (aw + Y, f aw + d) := by
  intro h
  simp only [Mpin, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hm := hA.lo aw haw
  have hM := hB.hi b hb
  rcases hbd with rfl | rfl | rfl | rfl
  · have := hB.endl; linarith [hs.1]
  · have := hB.endr; linarith [hs.1]
  · have hb' : b = aw + Y := by simpa using h1
    subst hb'; simp at h2; linarith
  · linarith


/-! ## Part B: the near-mirror negative -/

/-- For a constant leaf `G_k(p, u, v) = (0, 2v, 2u)`. -/
theorem G_const (k : ℝ) (P : Fin 3 → ℝ) : G (fun _ => k) P = ![0, 2 * P 2, 2 * P 1] := by
  funext i; fin_cases i <;> simp [G]

/-- `y* = (0, 2u*, 2u*)`. -/
def ystar (us : ℝ) : Fin 3 → ℝ := ![0, 2 * us, 2 * us]

/-- Known answer: for a constant leaf `G_k = y*` on the whole line `{(p, u*, u*)}` (margin `0`). -/
theorem G_const_line (k p us : ℝ) : G (fun _ => k) ![p, us, us] = ystar us := by
  rw [G_const]; funext i; fin_cases i <;> simp [ystar]

/-- **Lemma 2.1 (a mirror margin is at most the oscillation)**: if `|g − k| ≤ η` on a set `I` containing the
abscissae of `cl Ω`, `Ω` bounded, `P* = (c, u*, u*) ∈ Ω`, then some `P ∈ ∂Ω` (on the line `u = v = u*`) has
`|G_g(P) − y*|_i ≤ 2η` for `i = 0, 1, 2` (component `0` is exactly `0` there). So `m_Ω(g) ≤ 2·dist(g, constants)
= osc(g)`. -/
theorem margin_le_osc {g : ℝ → ℝ} {k η c us : ℝ} {I : Set ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hΩ : Bornology.IsBounded Ω) (hP : ![c, us, us] ∈ Ω)
    (hI : ∀ P ∈ closure Ω, P 0 + P 1 ∈ I ∧ P 0 - P 1 ∈ I ∧ P 0 + P 2 ∈ I ∧ P 0 - P 2 ∈ I)
    (hg : ∀ x ∈ I, |g x - k| ≤ η) :
    ∃ P ∈ frontier Ω, P 1 = us ∧ P 2 = us ∧ G g P 0 - ystar us 0 = 0 ∧
      |G g P 1 - ystar us 1| ≤ 2 * η ∧ |G g P 2 - ystar us 2| ≤ 2 * η := by
  set ℓ : ℝ → (Fin 3 → ℝ) := fun p => ![p, us, us] with hℓ
  have hcont : Continuous ℓ := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [hℓ] <;> fun_prop
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  have hout : ¬ (ℓ (|R| + 1) ∈ Ω) := by
    intro h
    have h1 := hR _ h
    have h2 : ‖(ℓ (|R| + 1)) 0‖ ≤ ‖ℓ (|R| + 1)‖ := norm_le_pi_norm _ 0
    simp [hℓ, Real.norm_eq_abs] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    linarith [le_abs_self R]
  have hne : (frontier (ℓ ⁻¹' Ω)).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨c, hP⟩, fun h => hout (by rw [← mem_preimage, h]; trivial)⟩
  obtain ⟨p, hp⟩ := hne
  have hPf : ℓ p ∈ frontier Ω := hcont.frontier_preimage_subset Ω hp
  refine ⟨ℓ p, hPf, by simp [hℓ], by simp [hℓ], by simp [G, ystar, hℓ], ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := hI _ (frontier_subset_closure hPf)
    simp only [hℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    have e1 := abs_le.1 (hg _ h1); have e2 := abs_le.1 (hg _ h2)
    simp only [G, ystar, hℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, -, h1, h2⟩ := hI _ (frontier_subset_closure hPf)
    simp only [hℓ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 h2
    have e1 := abs_le.1 (hg _ h1); have e2 := abs_le.1 (hg _ h2)
    simp only [G, ystar, hℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Prop 2.2, core**: a non-decreasing `f` on `[c − R, c + R]` and an even `g` about `c` with `|f − g| ≤ η` there:
then `|g − f(c)| ≤ η` on the window, so `dist(g, constants) ≤ η` and `osc(g) ≤ 2η`. -/
theorem mono_even_close {f g : ℝ → ℝ} {c R η : ℝ} (hf : MonotoneOn f (Icc (c - R) (c + R)))
    (hg : ∀ x ∈ Icc 0 R, g (c + x) = g (c - x)) (hfg : ∀ y ∈ Icc (c - R) (c + R), |f y - g y| ≤ η) :
    ∀ y ∈ Icc (c - R) (c + R), |g y - f c| ≤ η := by
  have key : ∀ x ∈ Icc 0 R, |g (c + x) - f c| ≤ η := by
    intro x hx
    have hp : c + x ∈ Icc (c - R) (c + R) := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
    have hm : c - x ∈ Icc (c - R) (c + R) := ⟨by linarith [hx.2], by linarith [hx.1, hx.2]⟩
    have hc : c ∈ Icc (c - R) (c + R) := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have m1 := hf hc hp (by linarith [hx.1])
    have m2 := hf hm hc (by linarith [hx.1])
    have e1 := abs_le.1 (hfg _ hp); have e2 := abs_le.1 (hfg _ hm)
    have := hg x hx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  intro y hy
  rcases le_total c y with h | h
  · have := key (y - c) ⟨by linarith, by linarith [hy.2]⟩
    rwa [show c + (y - c) = y by ring] at this
  · have := key (c - y) ⟨by linarith, by linarith [hy.1]⟩
    rwa [hg (c - y) ⟨by linarith, by linarith [hy.1]⟩, show c - (c - y) = y by ring] at this

/-- **Prop 2.2**: monotone leaves have no admissible even reference. With `η = ‖f − g‖` on the window and every
bounded `Ω ∋ (c, u*, u*)` whose abscissae lie in the window, `m_Ω(g) ≤ 2η < 4η` unless `η = 0`; precisely, it is
impossible that every boundary point has some component of `G_g − y*` exceeding `4η` in modulus. -/
theorem mono_no_admissible {f g : ℝ → ℝ} {c R η us : ℝ} {Ω : Set (Fin 3 → ℝ)}
    (hf : MonotoneOn f (Icc (c - R) (c + R))) (hg : ∀ x ∈ Icc 0 R, g (c + x) = g (c - x))
    (hfg : ∀ y ∈ Icc (c - R) (c + R), |f y - g y| ≤ η) (hΩ : Bornology.IsBounded Ω) (hP : ![c, us, us] ∈ Ω)
    (hI : ∀ P ∈ closure Ω, P 0 + P 1 ∈ Icc (c - R) (c + R) ∧ P 0 - P 1 ∈ Icc (c - R) (c + R) ∧
      P 0 + P 2 ∈ Icc (c - R) (c + R) ∧ P 0 - P 2 ∈ Icc (c - R) (c + R)) :
    ¬ ∀ P ∈ frontier Ω, ∃ i, 4 * η < |G g P i - ystar us i| := by
  intro hadm
  obtain ⟨P, hPf, -, -, h0, h1, h2⟩ := margin_le_osc hΩ hP hI (mono_even_close hf hg hfg)
  have hw := (hI _ (frontier_subset_closure hPf)).1
  have hR : 0 ≤ R := by linarith [hw.1, hw.2]
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hfg c ⟨by linarith, by linarith⟩)
  obtain ⟨i, hi⟩ := hadm P hPf
  have hall : ∀ j : Fin 3, |G g P j - ystar us j| ≤ 4 * η := by
    intro j; fin_cases j
    · show |G g P 0 - ystar us 0| ≤ 4 * η; rw [h0, abs_zero]; linarith
    · show |G g P 1 - ystar us 1| ≤ 4 * η; linarith
    · show |G g P 2 - ystar us 2| ≤ 4 * η; linarith
  exact absurd hi (not_lt.2 (hall i))

/-- **Prop 2.3**: at a maximum point `c` of `f`, `|o_c(x)| ≤ e_c(0) − e_c(x)`. -/
theorem odd_le_drop {f : ℝ → ℝ} {c x : ℝ} (h1 : f (c + x) ≤ f c) (h2 : f (c - x) ≤ f c) :
    |(f (c + x) - f (c - x)) / 2| ≤ f c - (f (c + x) + f (c - x)) / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- Negative case for Prop 2.2 (monotonicity is needed): `tri₄` is even about `1` and equal to its own even
reference (`η = 0`) on `[0, 2]`, but `|tri₄(0) − tri₄(1)| = 1 > 0`. -/
theorem mono_needed :
    (∀ x, Gap.ParW99.tri4 (1 + x) = Gap.ParW99.tri4 (1 - x)) ∧
      |Gap.ParW99.tri4 0 - Gap.ParW99.tri4 1| = 1 := by
  refine ⟨Gap.ParW99.tri4_even_one, ?_⟩
  obtain ⟨h0, h1, -⟩ := Gap.ParW99.tri4_values
  rw [h0, h1]; norm_num

/-! ## Part C: the `f_a` rescaling and the hill chord -/

section FA
open Gap.ParW99

theorem tri4_abs_le (t : ℝ) : |tri4 t| ≤ 1 := by
  unfold tri4
  have h0 := Int.fract_nonneg ((t - 1) / 4); have h1 := Int.fract_lt_one ((t - 1) / 4)
  have : |4 * Int.fract ((t - 1) / 4) - 2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_le]; constructor
  · have := abs_nonneg (4 * Int.fract ((t - 1) / 4) - 2); linarith
  · linarith

theorem tri4_add_four (t : ℝ) : tri4 (t + 4) = tri4 t := by
  have := tri4_periodic t 1; norm_num at this; exact this

/-- `tri₄(t) = t` on `[−1, 1]`. -/
theorem tri4_id {t : ℝ} (h : |t| ≤ 1) : tri4 t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 t with h0 | h0
  · exact tri4_piece1 h0 h2
  · rw [← tri4_add_four, tri4_piece3 (by linarith) (by linarith)]; ring

/-- `tri₄` is odd. -/
theorem tri4_neg (t : ℝ) : tri4 (-t) = -tri4 t := by
  set k := ⌊(t + 1) / 4⌋ with hk
  have hk1 : (k : ℝ) ≤ (t + 1) / 4 := Int.floor_le _
  have hk2 : (t + 1) / 4 < k + 1 := Int.lt_floor_add_one _
  have ht : tri4 t = tri4 (t - 4 * k) := by
    rw [← tri4_periodic (t - 4 * k) k]; congr 1; ring
  rcases le_total (t - 4 * k) 1 with h | h
  · have hm : tri4 (-t) = tri4 (-(t - 4 * k)) := by
      rw [← tri4_periodic (-(t - 4 * k)) (-k)]; congr 1; push_cast; ring
    rw [hm, ht, tri4_id (abs_le.2 ⟨by linarith, h⟩), tri4_id (abs_le.2 ⟨by linarith, by linarith⟩)]
  · have hm : tri4 (-t) = tri4 (4 - (t - 4 * k)) := by
      rw [← tri4_periodic (4 - (t - 4 * k)) (-k - 1)]; congr 1; push_cast; ring
    rw [hm, ht, tri4_piece2 (by linarith) (by linarith), tri4_piece2 h (by linarith)]; ring

/-- `tri₄(y + 2) = −tri₄(y)`. -/
theorem tri4_add_two (y : ℝ) : tri4 (y + 2) = -tri4 y := by
  have := tri4_even_one (1 + y)
  rw [show 1 + (1 + y) = y + 2 by ring, show 1 - (1 + y) = -y by ring] at this
  rw [this, tri4_neg]

theorem three_pow_odd (j : ℕ) : ∃ m : ℤ, (3 : ℝ) ^ j = 2 * m + 1 := by
  obtain ⟨m, hm⟩ := (by decide : Odd (3 : ℤ)).pow (n := j)
  exact ⟨m, by exact_mod_cast hm⟩

/-- `tri₄(y + 2·3ʲ) = −tri₄(y)`. -/
theorem tri4_add_two_pow (y : ℝ) (j : ℕ) : tri4 (y + 2 * 3 ^ j) = -tri4 y := by
  obtain ⟨m, hm⟩ := three_pow_odd j
  rw [hm, ← tri4_add_two, ← tri4_periodic (y + 2) m]; congr 1; ring

theorem fA_summable {a : ℝ} (ha : |a| < 1) (x : ℝ) : Summable (fun n : ℕ => a ^ n * tri4 (3 ^ n * x)) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg a) ha) (fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (tri4_abs_le _))

/-- **(F1)** `f_a` is odd. -/
theorem fA_neg (a x : ℝ) : fA a (-x) = -fA a x := by
  unfold fA; rw [← tsum_neg]; congr 1; funext n; rw [mul_neg, tri4_neg, mul_neg]

/-- **(F1)** `f_a(x + 2) = −f_a(x)`. -/
theorem fA_add_two (a x : ℝ) : fA a (x + 2) = -fA a x := by
  unfold fA; rw [← tsum_neg]; congr 1; funext n
  rw [mul_add, show (3 : ℝ) ^ n * 2 = 2 * 3 ^ n by ring, tri4_add_two_pow, mul_neg]

/-- **(F1)** `f_a(2/3) = 2/3` (the terms `n ≥ 1` vanish), every `a`. -/
theorem fA_two_thirds (a : ℝ) : fA a (2 / 3) = 2 / 3 := by
  unfold fA
  rw [tsum_eq_single 0]
  · rw [pow_zero, pow_zero, one_mul, one_mul, tri4_id (by rw [abs_le]; constructor <;> norm_num)]
  · intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have : (3 : ℝ) ^ (j + 1) * (2 / 3) = 0 + 2 * 3 ^ j := by ring
    rw [this, tri4_add_two_pow, (tri4_values).1, neg_zero, mul_zero]

/-- The split `f_a(x) = Σ_{k<n} aᵏ tri₄(3ᵏx) + aⁿ f_a(3ⁿx)`. -/
theorem fA_split {a : ℝ} (ha : |a| < 1) (n : ℕ) (x : ℝ) :
    fA a x = ∑ k ∈ Finset.range n, a ^ k * tri4 (3 ^ k * x) + a ^ n * fA a (3 ^ n * x) := by
  unfold fA
  rw [← (fA_summable ha x).sum_add_tsum_nat_add n]
  congr 1
  rw [← tsum_mul_left]; congr 1; funext i
  rw [pow_add, pow_add, mul_assoc ((3 : ℝ) ^ i)]; ring

/-- `k_n = Σ_{k<n} (3a)ᵏ` (the slope of the first `n` terms at `0`). -/
def kn (a : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, (3 * a) ^ k

theorem kn_closed (a : ℝ) (n : ℕ) : kn a n * (3 * a - 1) = (3 * a) ^ n - 1 := geom_sum_mul _ _

/-- **(F2)** `f_a(x) = k_n x + aⁿ f_a(3ⁿx)` for `3ⁿ|x| ≤ 3` (i.e. `|x| ≤ 3^{1−n}`). -/
theorem fA_rescale {a : ℝ} (ha : |a| < 1) (n : ℕ) {x : ℝ} (hx : 3 ^ n * |x| ≤ 3) :
    fA a x = kn a n * x + a ^ n * fA a (3 ^ n * x) := by
  rw [fA_split ha n x]; congr 1
  unfold kn; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k + 1 ≤ n := Finset.mem_range.1 hk
  have hp : (3 : ℝ) ^ (k + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hkn
  have hlin : |(3 : ℝ) ^ k * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have : (3 : ℝ) ^ (k + 1) * |x| ≤ 3 ^ n * |x| := mul_le_mul_of_nonneg_right hp (abs_nonneg x)
    rw [pow_succ] at this; nlinarith [abs_nonneg x]
  rw [tri4_id hlin, mul_pow]; ring

/-- `κ_n = k_n/(3a)ⁿ`, `F_n(ξ) = f_a(ξ) + κ_n ξ`, `κ_∞ = 1/(3a − 1)`, `F_∞ = f_a + κ_∞ ξ`. -/
noncomputable def kap (a : ℝ) (n : ℕ) : ℝ := kn a n / (3 * a) ^ n
noncomputable def Fn (a : ℝ) (n : ℕ) (ξ : ℝ) : ℝ := fA a ξ + kap a n * ξ
noncomputable def kapInf (a : ℝ) : ℝ := 1 / (3 * a - 1)
noncomputable def Finf (a ξ : ℝ) : ℝ := fA a ξ + kapInf a * ξ

/-- **(F2)** `f_a(x) = aⁿ F_n(3ⁿx)` on `|x| ≤ 3^{1−n}`. -/
theorem fA_eq_Fn {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0) (n : ℕ) {x : ℝ} (hx : 3 ^ n * |x| ≤ 3) :
    fA a x = a ^ n * Fn a n (3 ^ n * x) := by
  rw [fA_rescale ha n hx, Fn, kap]
  have : (3 * a) ^ n ≠ 0 := pow_ne_zero _ (by positivity)
  rw [mul_pow] at this ⊢
  field_simp; ring

theorem kap_sub {a : ℝ} (h3 : 1 < 3 * a) (n : ℕ) :
    kap a n - kapInf a = -(1 / ((3 * a - 1) * (3 * a) ^ n)) := by
  have hn : (3 * a) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have h1 : 3 * a - 1 ≠ 0 := by linarith
  have hk : kn a n = ((3 * a) ^ n - 1) / (3 * a - 1) := by
    rw [← kn_closed]; field_simp
  rw [kap, kapInf, hk]; field_simp; ring

/-- `κ_n → κ_∞ = 1/(3a − 1)` for `3a > 1`. -/
theorem kap_tendsto {a : ℝ} (h3 : 1 < 3 * a) :
    Filter.Tendsto (kap a) Filter.atTop (nhds (kapInf a)) := by
  have hr0 : 0 ≤ (3 * a)⁻¹ := by positivity
  have hr1 : (3 * a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (1 / (3 * a - 1)))
  have hlim2 := hlim.const_sub (kapInf a)
  rw [mul_zero, sub_zero] at hlim2
  refine hlim2.congr fun n => ?_
  have := kap_sub h3 n
  rw [inv_pow]
  have hn : (3 * a) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp at this ⊢; linarith

/-- `‖F_n − F_∞‖ ≤ 3(3a)⁻ⁿ/(3a − 1)` on `[−3, 3]`. -/
theorem Fn_close {a : ℝ} (h3 : 1 < 3 * a) (n : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ 3) :
    |Fn a n ξ - Finf a ξ| ≤ 3 / ((3 * a - 1) * (3 * a) ^ n) := by
  have hd : 0 < (3 * a - 1) * (3 * a) ^ n := mul_pos (by linarith) (pow_pos (by linarith) n)
  have e : Fn a n ξ - Finf a ξ = (kap a n - kapInf a) * ξ := by unfold Fn Finf; ring
  rw [e, kap_sub h3, abs_mul, abs_neg, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right hξ hd.le

/-- **`F_∞` is odd** and `F_∞(0) = 0`. -/
theorem Finf_neg (a ξ : ℝ) : Finf a (-ξ) = -Finf a ξ := by unfold Finf; rw [fA_neg]; ring

theorem Finf_zero (a : ℝ) : Finf a 0 = 0 := by
  have := Finf_neg a 0; rw [neg_zero] at this; linarith

theorem five_three_pow (i : ℕ) : ∃ m : ℤ, (5 : ℝ) * 3 ^ i = (-1) ^ i + 4 * m := by
  induction i with
  | zero => exact ⟨1, by norm_num⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨3 * m + (-1) ^ i, ?_⟩
    push_cast
    rw [pow_succ, pow_succ, ← mul_assoc, hm]; ring

theorem tri4_five_three_pow (i : ℕ) : tri4 (5 * 3 ^ i) = (-1) ^ i := by
  obtain ⟨m, hm⟩ := five_three_pow i
  rw [hm, tri4_periodic, tri4_id]
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-- `f_a(5/9) = 5/9 + a/3 + a²/(1 + a)` for `|a| < 1` (terms `n ≥ 2` are `aⁿ(−1)ⁿ`). -/
theorem fA_five_ninths {a : ℝ} (ha : |a| < 1) : fA a (5 / 9) = 5 / 9 + a / 3 + a ^ 2 / (1 + a) := by
  have h1a : 0 < 1 + a := by linarith [neg_abs_le a]
  unfold fA
  rw [← (fA_summable ha (5 / 9)).sum_add_tsum_nat_add 2]
  have ht : ∀ i : ℕ, a ^ (i + 2) * tri4 (3 ^ (i + 2) * (5 / 9)) = a ^ 2 * (-a) ^ i := by
    intro i
    rw [show (3 : ℝ) ^ (i + 2) * (5 / 9) = 5 * 3 ^ i by rw [pow_add]; ring, tri4_five_three_pow, neg_pow]
    ring
  have h1a' : 1 + a ≠ 0 := h1a.ne'
  rw [tsum_congr ht, tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_neg]), sub_neg_eq_add]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [show (3 : ℝ) ^ 0 * (5 / 9) = 5 / 9 by norm_num, show (3 : ℝ) ^ 1 * (5 / 9) = 5 / 3 by norm_num,
    tri4_id (by rw [abs_le]; constructor <;> norm_num), tri4_piece2 (by norm_num) (by norm_num)]
  field_simp; ring

/-- **The hill chord, closed form**: for `|a| < 1`, `3a ≠ 1`,
`F_∞(5/9) − F_∞(2/3) = 2a(3a + 1)(2a − 1) / (3(3a − 1)(1 + a))`. -/
theorem hill_gap {a : ℝ} (ha : |a| < 1) (h3 : 3 * a - 1 ≠ 0) :
    Finf a (5 / 9) - Finf a (2 / 3) = 2 * a * (3 * a + 1) * (2 * a - 1) / (3 * (3 * a - 1) * (1 + a)) := by
  have h1a : 1 + a ≠ 0 := by intro h; have := neg_abs_le a; rw [abs_lt] at ha; linarith
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) h3) h1a)]
  unfold Finf kapInf; rw [fA_five_ninths ha, fA_two_thirds]
  have e1 : a ^ 2 / (1 + a) * (1 + a) = a ^ 2 := div_mul_cancel₀ _ h1a
  have e2 : 1 / (3 * a - 1) * (3 * a - 1) = 1 := one_div_mul_cancel h3
  linear_combination (3 * (3 * a - 1)) * e1 + (-(1 + a) / 3) * e2

/-- Another form: `F_∞(5/9) − F_∞(2/3) = −1/9 + a/3 + a²/(1 + a) − κ_∞/9`. -/
theorem hill_gap_note {a : ℝ} (ha : |a| < 1) :
    Finf a (5 / 9) - Finf a (2 / 3) = -1 / 9 + a / 3 + a ^ 2 / (1 + a) - kapInf a / 9 := by
  unfold Finf; rw [fA_five_ninths ha, fA_two_thirds]; ring

/-- **Known answer at `a = 4/5`**: `F_∞(2/3) = 8/7 < 496/315 = F_∞(5/9)`, and `F_∞(0) = 0`. -/
theorem hill_four_fifths :
    Finf (4 / 5) (2 / 3) = 8 / 7 ∧ Finf (4 / 5) (5 / 9) = 496 / 315 ∧ (8 / 7 : ℝ) < 496 / 315 ∧
      Finf (4 / 5) 0 = 0 := by
  have ha : |(4 / 5 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  refine ⟨?_, ?_, by norm_num, Finf_zero _⟩
  · unfold Finf kapInf; rw [fA_two_thirds]; norm_num
  · unfold Finf kapInf; rw [fA_five_ninths ha]; norm_num

/-- **Hill chord in `(0, 2/3)` for `a ∈ (1/2, 1)`**: `0 = F_∞(0) < F_∞(2/3) < F_∞(5/9)`, `5/9 ∈ (0, 2/3)`. -/
theorem hill_chord {a : ℝ} (h1 : 1 / 2 < a) (h2 : a < 1) :
    Finf a 0 = 0 ∧ 0 < Finf a (2 / 3) ∧ Finf a (2 / 3) < Finf a (5 / 9) := by
  have ha : |a| < 1 := by rw [abs_of_pos (by linarith)]; exact h2
  refine ⟨Finf_zero a, ?_, ?_⟩
  · unfold Finf kapInf; rw [fA_two_thirds]
    have : 0 < 1 / (3 * a - 1) := by apply div_pos one_pos; linarith
    positivity
  · have := hill_gap ha (by linarith)
    have hp : 0 < 2 * a * (3 * a + 1) * (2 * a - 1) / (3 * (3 * a - 1) * (1 + a)) := by
      apply div_pos
      · have : 0 < 2 * a - 1 := by linarith
        positivity
      · have : 0 < 3 * a - 1 := by linarith
        positivity
    linarith

/-- **Negative case** (`a ≤ 1/2`): the short hill-chord inequality is an equality at `a = 1/2` and fails strictly
on `(1/3, 1/2)` (there `F_∞(5/9) < F_∞(2/3)`). -/
theorem hill_chord_fails {a : ℝ} (h1 : 1 / 3 < a) (h2 : a ≤ 1 / 2) : Finf a (5 / 9) ≤ Finf a (2 / 3) ∧
    (a < 1 / 2 → Finf a (5 / 9) < Finf a (2 / 3)) := by
  have ha : |a| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have := hill_gap ha (by linarith)
  have hd : 0 < 3 * (3 * a - 1) * (1 + a) := by
    have : 0 < 3 * a - 1 := by linarith
    have : 0 < 1 + a := by linarith
    positivity
  have hn : 0 ≤ 2 * a * (3 * a + 1) * (1 - 2 * a) := by
    have : 0 ≤ 1 - 2 * a := by linarith
    have : 0 < a := by linarith
    positivity
  constructor
  · have : 2 * a * (3 * a + 1) * (2 * a - 1) / (3 * (3 * a - 1) * (1 + a)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le
    linarith
  · intro hlt
    have hn' : 0 < 2 * a * (3 * a + 1) * (1 - 2 * a) := by
      have : 0 < 1 - 2 * a := by linarith
      have : 0 < a := by linarith
      positivity
    have : 2 * a * (3 * a + 1) * (2 * a - 1) / (3 * (3 * a - 1) * (1 + a)) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) hd
    linarith

theorem hill_chord_half : Finf (1 / 2) (5 / 9) = Finf (1 / 2) (2 / 3) := by
  have ha : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have := hill_gap ha (by norm_num); norm_num at this; linarith

/-- **(F3), general hill chord**: with `ζ = (2/3)·3⁻ᵐ` and `(3a)ᵐ > 2`, `a ∈ (1/3, 1)`:
`F_∞(2 ± ζ) = 2κ_∞ ∓ (f_a(ζ) − κ_∞ζ)` and `f_a(ζ) − κ_∞ζ = (k_m − κ_∞)ζ + aᵐ·(2/3) > 0`; hence
`F_∞(2 + ζ) < F_∞(2 − ζ)` and `F_∞(0) = 0 < F_∞(2 − ζ)`. -/
theorem hill_chord_general {a : ℝ} (h1 : 1 / 3 < a) (h2 : a < 1) (m : ℕ) (hm : 2 < (3 * a) ^ m) :
    let ζ := (2 / 3) / 3 ^ m
    Finf a (2 + ζ) = 2 * kapInf a - (fA a ζ - kapInf a * ζ) ∧
      Finf a (2 - ζ) = 2 * kapInf a + (fA a ζ - kapInf a * ζ) ∧
      fA a ζ - kapInf a * ζ = (kn a m - kapInf a) * ζ + a ^ m * (2 / 3) ∧
      0 < fA a ζ - kapInf a * ζ ∧ Finf a (2 + ζ) < Finf a (2 - ζ) ∧ Finf a 0 < Finf a (2 - ζ) := by
  intro ζ
  have ha : |a| < 1 := by rw [abs_of_pos (by linarith)]; exact h2
  have h3 : 0 < 3 * a - 1 := by linarith
  have hκ : 0 < kapInf a := by unfold kapInf; positivity
  have hζ : 0 < ζ := by positivity
  have e1 : Finf a (2 + ζ) = 2 * kapInf a - (fA a ζ - kapInf a * ζ) := by
    unfold Finf; rw [show 2 + ζ = ζ + 2 by ring, fA_add_two]; ring
  have e2 : Finf a (2 - ζ) = 2 * kapInf a + (fA a ζ - kapInf a * ζ) := by
    unfold Finf; rw [show 2 - ζ = -ζ + 2 by ring, fA_add_two, fA_neg]; ring
  have h3m : (3 : ℝ) ^ m * ζ = 2 / 3 := by
    show (3 : ℝ) ^ m * ((2 / 3) / 3 ^ m) = 2 / 3
    field_simp
  have e3 : fA a ζ - kapInf a * ζ = (kn a m - kapInf a) * ζ + a ^ m * (2 / 3) := by
    rw [fA_rescale ha m (by rw [abs_of_pos hζ, h3m]; norm_num), h3m, fA_two_thirds]; ring
  have hk : kn a m - kapInf a = ((3 * a) ^ m - 2) / (3 * a - 1) := by
    have := kn_closed a m
    unfold kapInf; field_simp; linarith
  have hpos : 0 < fA a ζ - kapInf a * ζ := by
    rw [e3, hk]
    have : 0 < ((3 * a) ^ m - 2) / (3 * a - 1) := div_pos (by linarith) h3
    have : 0 < a ^ m := pow_pos (by linarith) m
    positivity
  refine ⟨e1, e2, e3, hpos, by rw [e1, e2]; linarith, ?_⟩
  rw [Finf_zero, e2]; linarith
end FA

/-! ## Part D: Theorem L -/

section TheoremL

/-- `lo_X(s) = min over x ∈ [x₁, x₂ − s] of max(f x, f(x + s))`. -/
noncomputable def loX (f : ℝ → ℝ) (x₁ x₂ s : ℝ) : ℝ :=
  sInf ((fun x => max (f x) (f (x + s))) '' Icc x₁ (x₂ - s))

/-- `hi_X(s) = max over x ∈ [x₁, x₂ − s] of min(f x, f(x + s))`. -/
noncomputable def hiX (f : ℝ → ℝ) (x₁ x₂ s : ℝ) : ℝ :=
  sSup ((fun x => min (f x) (f (x + s))) '' Icc x₁ (x₂ - s))

theorem loX_le {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ s x : ℝ} (hx : x ∈ Icc x₁ (x₂ - s)) :
    loX f x₁ x₂ s ≤ max (f x) (f (x + s)) :=
  csInf_le ((isCompact_Icc.image (by fun_prop)).bddBelow) (mem_image_of_mem _ hx)

theorem le_hiX {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ s x : ℝ} (hx : x ∈ Icc x₁ (x₂ - s)) :
    min (f x) (f (x + s)) ≤ hiX f x₁ x₂ s :=
  le_csSup ((isCompact_Icc.image (by fun_prop)).bddAbove) (mem_image_of_mem _ hx)

/-- **Fibre pinning** (abstract bound): `lo ≤ max(f x, f(x+s))` and `|q_s(x)| ≤ λ` give `lo − λ ≤ f x`. -/
theorem pin_lo {f : ℝ → ℝ} {lo lam x s : ℝ} (hlo : lo ≤ max (f x) (f (x + s)))
    (hq : |f (x + s) - f x| ≤ lam) : lo - lam ≤ f x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  rcases max_cases (f x) (f (x + s)) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

theorem pin_hi {f : ℝ → ℝ} {hi lam x s : ℝ} (hhi : min (f x) (f (x + s)) ≤ hi)
    (hq : |f (x + s) - f x| ≤ lam) : f x ≤ hi + lam := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  rcases min_cases (f x) (f (x + s)) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- **Fibre pinning** with `lo_X`, `hi_X`: `|q_s(x)| ≤ λ ⟹ lo_X(s) − λ ≤ f x ≤ hi_X(s) + λ`. -/
theorem pin_X {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ s x lam : ℝ} (hx : x ∈ Icc x₁ (x₂ - s))
    (hq : |f (x + s) - f x| ≤ lam) : loX f x₁ x₂ s - lam ≤ f x ∧ f x ≤ hiX f x₁ x₂ s + lam :=
  ⟨pin_lo (loX_le hf hx) hq, pin_hi (le_hiX hf hx) hq⟩

/-- **Step (1)**: on `cl 𝒟`, `|L − Y| ≤ (w_A + w_B)/2 − s`, `Y = b₁ − a₁ + (w_B − w_A)/2`. -/
theorem LY_bound {a₁ wA b₁ wB s a b : ℝ} (ha : a ∈ Icc a₁ (a₁ + wA - s)) (hb : b ∈ Icc b₁ (b₁ + wB - s)) :
    |(b - a) - (b₁ - a₁ + (wB - wA) / 2)| ≤ (wA + wB) / 2 - s :=
  abs_le.2 ⟨by linarith [ha.1, ha.2, hb.1, hb.2], by linarith [ha.1, ha.2, hb.1, hb.2]⟩

/-- **(L1)**, pointwise form (for continuous `f` equivalent to the form with maxima and minima on compact intervals). -/
structure HypL1 (f : ℝ → ℝ) (a₁ wA b₁ wB s₁ s₂ lam : ℝ) : Prop where
  A1 : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), f x < f a₁ - lam
  A2 : ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x < f (a₁ + wA) - lam
  B1 : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), f b₁ + lam < f x
  B2 : ∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), f (b₁ + wB) + lam < f x

/-- **Step (2), face signs** of the homotopy `(q_s(a) + t(L − Y), q_s(b) + t(L − Y))`, `0 ≤ t ≤ 1`, on `∂R_s`:
`< 0` on `a = a₁`, `> 0` on `a = c₁ − s`, `> 0` on `b = b₁`, `< 0` on `b = c₂ − s` (opposite end signs:
the product map has degree `(+1)·(−1) = −1`). -/
theorem faces {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam : ℝ} (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam)
    (hlam : lam = (wA + wB) / 2 - s₁) {s t a b : ℝ} (hs : s ∈ Icc s₁ s₂) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc a₁ (a₁ + wA - s)) (hb : b ∈ Icc b₁ (b₁ + wB - s)) :
    (a = a₁ → f (a + s) - f a + t * ((b - a) - (b₁ - a₁ + (wB - wA) / 2)) < 0) ∧
      (a = a₁ + wA - s → 0 < f (a + s) - f a + t * ((b - a) - (b₁ - a₁ + (wB - wA) / 2))) ∧
      (b = b₁ → 0 < f (b + s) - f b + t * ((b - a) - (b₁ - a₁ + (wB - wA) / 2))) ∧
      (b = b₁ + wB - s → f (b + s) - f b + t * ((b - a) - (b₁ - a₁ + (wB - wA) / 2)) < 0) := by
  have hE := LY_bound ha hb
  have htE : |t * ((b - a) - (b₁ - a₁ + (wB - wA) / 2))| ≤ lam := by
    rw [abs_mul, abs_of_nonneg ht.1]
    calc t * |(b - a) - (b₁ - a₁ + (wB - wA) / 2)| ≤ 1 * ((wA + wB) / 2 - s) :=
          mul_le_mul ht.2 hE (abs_nonneg _) zero_le_one
      _ ≤ lam := by rw [hlam]; linarith [hs.1]
  obtain ⟨e1, e2⟩ := abs_le.1 htE
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [h1] at e1 e2 ⊢; have := h.A1 (a₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
  · rw [h1] at e1 e2 ⊢
    have := h.A2 (a₁ + wA - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [show a₁ + wA - s + s = a₁ + wA by ring]; linarith
  · rw [h1] at e1 e2 ⊢; have := h.B1 (b₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩; linarith
  · rw [h1] at e1 e2 ⊢
    have := h.B2 (b₁ + wB - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [show b₁ + wB - s + s = b₁ + wB by ring]; linarith

/-- **Step (3), the fibres**: if `P_s(a, b) = (Y, Y)` then `|q_s(a)|, |q_s(b)| ≤ λ`. -/
theorem fibre_q {f : ℝ → ℝ} {a₁ wA b₁ wB s a b lam : ℝ} (hlam : (wA + wB) / 2 - s ≤ lam)
    (ha : a ∈ Icc a₁ (a₁ + wA - s)) (hb : b ∈ Icc b₁ (b₁ + wB - s))
    (h1 : GG f a b s 1 = b₁ - a₁ + (wB - wA) / 2) (h2 : GG f a b s 2 = b₁ - a₁ + (wB - wA) / 2) :
    |f (a + s) - f a| ≤ lam ∧ |f (b + s) - f b| ≤ lam := by
  have hE := LY_bound ha hb
  simp [GG] at h1 h2
  obtain ⟨e1, e2⟩ := abs_le.1 hE
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Step (3)** at `s₁`: on the fibre `d′ ≥ lo_B(s₁) − hi_A(s₁) − 2λ − s₁` (abstract bounds `loB`, `hiA`). -/
theorem fibre_s1 {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ a b lam loB hiA : ℝ} (hlam : lam = (wA + wB) / 2 - s₁)
    (hhiA : ∀ x ∈ Icc a₁ (a₁ + wA - s₁), min (f x) (f (x + s₁)) ≤ hiA)
    (hloB : ∀ x ∈ Icc b₁ (b₁ + wB - s₁), loB ≤ max (f x) (f (x + s₁)))
    (ha : a ∈ Icc a₁ (a₁ + wA - s₁)) (hb : b ∈ Icc b₁ (b₁ + wB - s₁))
    (h1 : GG f a b s₁ 1 = b₁ - a₁ + (wB - wA) / 2) (h2 : GG f a b s₁ 2 = b₁ - a₁ + (wB - wA) / 2) :
    loB - hiA - 2 * lam - s₁ ≤ GG f a b s₁ 0 := by
  obtain ⟨qa, qb⟩ := fibre_q (le_of_eq hlam.symm) ha hb h1 h2
  have := pin_hi (hhiA a ha) qa; have := pin_lo (hloB b hb) qb
  simp only [GG, Matrix.cons_val_zero]; linarith

/-- **Step (3)** at `s₂`: on the fibre `d′ ≤ hi_B(s₂) − lo_A(s₂) + 2λ − s₂`. -/
theorem fibre_s2 {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ a b lam loA hiB : ℝ} (hlam : lam = (wA + wB) / 2 - s₁)
    (hs : s₁ ≤ s₂)
    (hloA : ∀ x ∈ Icc a₁ (a₁ + wA - s₂), loA ≤ max (f x) (f (x + s₂)))
    (hhiB : ∀ x ∈ Icc b₁ (b₁ + wB - s₂), min (f x) (f (x + s₂)) ≤ hiB)
    (ha : a ∈ Icc a₁ (a₁ + wA - s₂)) (hb : b ∈ Icc b₁ (b₁ + wB - s₂))
    (h1 : GG f a b s₂ 1 = b₁ - a₁ + (wB - wA) / 2) (h2 : GG f a b s₂ 2 = b₁ - a₁ + (wB - wA) / 2) :
    GG f a b s₂ 0 ≤ hiB - loA + 2 * lam - s₂ := by
  obtain ⟨qa, qb⟩ := fibre_q (lam := lam) (by rw [hlam]; linarith) ha hb h1 h2
  have := pin_lo (hloA a ha) qa; have := pin_hi (hhiB b hb) qb
  simp only [GG, Matrix.cons_val_zero]; linarith

/-- The interval of `d` is non-empty iff **(L2)** `Δ_A + Δ_B + (s₂ − s₁) > 4λ`. -/
theorem d_interval_iff (loA hiA loB hiB lam s₁ s₂ : ℝ) :
    hiB - loA + 2 * lam - s₂ < loB - hiA - 2 * lam - s₁ ↔ 4 * lam < (loA - hiA) + (loB - hiB) + (s₂ - s₁) := by
  constructor <;> intro h <;> linarith

/-- **Step (4), splitting**: on the boundary of `cl 𝒟` the homotopy
`((1 − t)(d′ − d) − t(s − (s₁+s₂)/2), P_s − (Y, Y))` has no zero, `0 ≤ t ≤ 1`. -/
theorem split_boundary {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam loA hiA loB hiB d : ℝ}
    (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam) (hlam : lam = (wA + wB) / 2 - s₁) (hs12 : s₁ < s₂)
    (hhiA : ∀ x ∈ Icc a₁ (a₁ + wA - s₁), min (f x) (f (x + s₁)) ≤ hiA)
    (hloB : ∀ x ∈ Icc b₁ (b₁ + wB - s₁), loB ≤ max (f x) (f (x + s₁)))
    (hloA : ∀ x ∈ Icc a₁ (a₁ + wA - s₂), loA ≤ max (f x) (f (x + s₂)))
    (hhiB : ∀ x ∈ Icc b₁ (b₁ + wB - s₂), min (f x) (f (x + s₂)) ≤ hiB)
    (hd1 : hiB - loA + 2 * lam - s₂ < d) (hd2 : d < loB - hiA - 2 * lam - s₁)
    {a b s t : ℝ} (hs : s ∈ Icc s₁ s₂) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc a₁ (a₁ + wA - s)) (hb : b ∈ Icc b₁ (b₁ + wB - s))
    (hbd : s = s₁ ∨ s = s₂ ∨ a = a₁ ∨ a = a₁ + wA - s ∨ b = b₁ ∨ b = b₁ + wB - s) :
    ¬ ((1 - t) * (GG f a b s 0 - d) - t * (s - (s₁ + s₂) / 2) = 0 ∧
        GG f a b s 1 = b₁ - a₁ + (wB - wA) / 2 ∧ GG f a b s 2 = b₁ - a₁ + (wB - wA) / 2) := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨fa, fa', fb, fb'⟩ := faces h hlam hs ⟨zero_le_one, le_rfl⟩ ha hb
  have h1' := h1; have h2' := h2
  simp [GG] at h1' h2'
  have key : ∀ D : ℝ, (0 < D ∧ (1 - t) * D - t * (s₁ - (s₁ + s₂) / 2) = 0) ∨
      (D < 0 ∧ (1 - t) * D - t * (s₂ - (s₁ + s₂) / 2) = 0) → False := by
    intro D hD
    rcases eq_or_lt_of_le ht.2 with e | e
    · subst e; rcases hD with ⟨-, hD⟩ | ⟨-, hD⟩ <;> linarith
    · have h1t : 0 < 1 - t := by linarith
      rcases hD with ⟨hD, hE⟩ | ⟨hD, hE⟩
      · have := mul_pos h1t hD; have := mul_nonneg ht.1 (sub_nonneg.2 hs12.le); linarith
      · have := mul_neg_of_pos_of_neg h1t hD; have := mul_nonneg ht.1 (sub_nonneg.2 hs12.le); linarith
  rcases hbd with rfl | rfl | e | e | e | e
  · have := fibre_s1 hlam hhiA hloB ha hb h1 h2
    exact key (GG f a b s 0 - d) (Or.inl ⟨by linarith, h0⟩)
  · have := fibre_s2 hlam hs12.le hloA hhiB ha hb h1 h2
    exact key (GG f a b s 0 - d) (Or.inr ⟨by linarith, h0⟩)
  · have := fa e; linarith
  · have := fa' e; linarith
  · have := fb e; linarith
  · have := fb' e; linarith

/-- **Planar product problem, existence** (unconditional; `PoincareMiranda 2` from the vendored planar Brouwer
theorem): for every tilt `s ∈ [s₁, s₂]` the three-corner problem `P_s(a, b) = (Y, Y)` has a solution in `R_s`. -/
theorem planar_exists {f : ℝ → ℝ} (hf : Continuous f) {a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam) (hlam : lam = (wA + wB) / 2 - s₁) (hsA : s₂ ≤ wA) (hsB : s₂ ≤ wB)
    {s : ℝ} (hs : s ∈ Icc s₁ s₂) :
    ∃ a ∈ Icc a₁ (a₁ + wA - s), ∃ b ∈ Icc b₁ (b₁ + wB - s),
      GG f a b s 1 = b₁ - a₁ + (wB - wA) / 2 ∧ GG f a b s 2 = b₁ - a₁ + (wB - wA) / 2 := by
  set Y := b₁ - a₁ + (wB - wA) / 2 with hY
  have hPM := Gap.Round40.poincareMiranda_of_brouwer Gap.Round40.brouwerBox_two
  have hle : (![a₁, b₁] : Fin 2 → ℝ) ≤ ![a₁ + wA - s, b₁ + wB - s] := by
    intro i; fin_cases i <;> simp <;> linarith [hs.2]
  obtain ⟨x, hx, hx0⟩ := hPM ![a₁, b₁] ![a₁ + wA - s, b₁ + wB - s] hle
    (fun x => ![(x 1 - x 0) + (f (x 0 + s) - f (x 0)) - Y, -((x 1 - x 0) + (f (x 1 + s) - f (x 1)) - Y)])
    (by
      apply Continuous.continuousOn
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop)
    (by
      intro x hx i hi
      have ha : x 0 ∈ Icc a₁ (a₁ + wA - s) := ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩
      have hb : x 1 ∈ Icc b₁ (b₁ + wB - s) := ⟨by simpa using hx.1 1, by simpa using hx.2 1⟩
      obtain ⟨fa, -, fb, -⟩ := faces h hlam hs ⟨zero_le_one, le_rfl⟩ ha hb
      fin_cases i
      · have := fa (by simpa using hi); simp; linarith
      · have := fb (by simpa using hi); simp; linarith)
    (by
      intro x hx i hi
      have ha : x 0 ∈ Icc a₁ (a₁ + wA - s) := ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩
      have hb : x 1 ∈ Icc b₁ (b₁ + wB - s) := ⟨by simpa using hx.1 1, by simpa using hx.2 1⟩
      obtain ⟨-, fa, -, fb⟩ := faces h hlam hs ⟨zero_le_one, le_rfl⟩ ha hb
      fin_cases i
      · have := fa (by simpa using hi); simp; linarith
      · have := fb (by simpa using hi); simp; linarith)
  have ha : x 0 ∈ Icc a₁ (a₁ + wA - s) := ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩
  have hb : x 1 ∈ Icc b₁ (b₁ + wB - s) := ⟨by simpa using hx.1 1, by simpa using hx.2 1⟩
  have e0 := congrFun hx0 0; have e1 := congrFun hx0 1
  simp at e0 e1
  refine ⟨x 0, ha, x 1, hb, ?_, ?_⟩ <;> simp [GG] <;> linarith

/-- **Theorem L, existence of the class square** (given the named `PoincareMiranda 3`, ⟸ `BrouwerBox 3`, not in
Mathlib). Instead of degree theory: if the fibre `Z = {P_s = (Y, Y)}` missed `{d′ = d}`, Urysohn's function `ψ` for
the disjoint closed sets `Z₊ ∪ {s = s₁}` and `Z₋ ∪ {s = s₂}` would make `(1 − 2ψ, P_s − (Y,Y))` (with the sign of the
second component flipped) a Poincaré–Miranda map on the box `(s, θ, θ′)`, `a = a₁ + θ(w_A − s)`,
`b = b₁ + θ′(w_B − s)`, whose zero lies in `Z` with `ψ = 1/2`: impossible. The square is interior (step (4), `t = 0`).
This gives existence only; the degree `±1` (essentiality) is not formalised. -/
theorem theoremL_exists (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {a₁ wA b₁ wB s₁ s₂ lam loA hiA loB hiB d : ℝ}
    (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam) (hlam : lam = (wA + wB) / 2 - s₁) (hs12 : s₁ < s₂)
    (hsA : s₂ ≤ wA) (hsB : s₂ ≤ wB)
    (hhiA : ∀ x ∈ Icc a₁ (a₁ + wA - s₁), min (f x) (f (x + s₁)) ≤ hiA)
    (hloB : ∀ x ∈ Icc b₁ (b₁ + wB - s₁), loB ≤ max (f x) (f (x + s₁)))
    (hloA : ∀ x ∈ Icc a₁ (a₁ + wA - s₂), loA ≤ max (f x) (f (x + s₂)))
    (hhiB : ∀ x ∈ Icc b₁ (b₁ + wB - s₂), min (f x) (f (x + s₂)) ≤ hiB)
    (hd1 : hiB - loA + 2 * lam - s₂ < d) (hd2 : d < loB - hiA - 2 * lam - s₁) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ (a₁ + wA - s) ∧ b ∈ Ioo b₁ (b₁ + wB - s) ∧
      GG f a b s = ![d, b₁ - a₁ + (wB - wA) / 2, b₁ - a₁ + (wB - wA) / 2] := by
  set Y := b₁ - a₁ + (wB - wA) / 2 with hY
  set aO : (Fin 3 → ℝ) → ℝ := fun x => a₁ + x 1 * (wA - x 0) with haO
  set bO : (Fin 3 → ℝ) → ℝ := fun x => b₁ + x 2 * (wB - x 0) with hbO
  set g1 : (Fin 3 → ℝ) → ℝ := fun x => (bO x - aO x) + (f (aO x + x 0) - f (aO x)) - Y with hg1
  set g2 : (Fin 3 → ℝ) → ℝ := fun x => (bO x - aO x) + (f (bO x + x 0) - f (bO x)) - Y with hg2
  set φ : (Fin 3 → ℝ) → ℝ := fun x => f (bO x) - f (aO x) - x 0 - d with hφ
  have hcA : Continuous aO := by rw [haO]; fun_prop
  have hcB : Continuous bO := by rw [hbO]; fun_prop
  have hc1 : Continuous g1 := by rw [hg1]; fun_prop
  have hc2 : Continuous g2 := by rw [hg2]; fun_prop
  have hcφ : Continuous φ := by rw [hφ]; fun_prop
  set lo : Fin 3 → ℝ := ![s₁, 0, 0] with hlo
  set hi : Fin 3 → ℝ := ![s₂, 1, 1] with hhi
  have hle : lo ≤ hi := by intro i; fin_cases i <;> simp [hlo, hhi] <;> linarith
  have memK : ∀ x ∈ Icc lo hi, x 0 ∈ Icc s₁ s₂ ∧ aO x ∈ Icc a₁ (a₁ + wA - x 0) ∧
      bO x ∈ Icc b₁ (b₁ + wB - x 0) := by
    intro x hx
    have h0 : x 0 ∈ Icc s₁ s₂ := ⟨by simpa [hlo] using hx.1 0, by simpa [hhi] using hx.2 0⟩
    have h1 : x 1 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [hlo] using hx.1 1, by simpa [hhi] using hx.2 1⟩
    have h2 : x 2 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [hlo] using hx.1 2, by simpa [hhi] using hx.2 2⟩
    have wa : 0 ≤ wA - x 0 := by linarith [h0.2]
    have wb : 0 ≤ wB - x 0 := by linarith [h0.2]
    refine ⟨h0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [haO]; nlinarith [h1.1]
    · simp only [haO]; nlinarith [h1.2]
    · simp only [hbO]; nlinarith [h2.1]
    · simp only [hbO]; nlinarith [h2.2]
  have hG : ∀ x, GG f (aO x) (bO x) (x 0) = ![φ x + d, g1 x + Y, g2 x + Y] := by
    intro x; funext i; fin_cases i <;> simp [GG, hg1, hg2, hφ]
  -- boundary facts at `t = 0`
  have bdry : ∀ x ∈ Icc lo hi, (x 0 = s₁ ∨ x 0 = s₂ ∨ aO x = a₁ ∨ aO x = a₁ + wA - x 0 ∨ bO x = b₁ ∨
      bO x = b₁ + wB - x 0) → ¬ (φ x = 0 ∧ g1 x = 0 ∧ g2 x = 0) := by
    intro x hx hb ⟨e0, e1, e2⟩
    obtain ⟨hs, ha, hb'⟩ := memK x hx
    refine split_boundary h hlam hs12 hhiA hloB hloA hhiB hd1 hd2 hs ⟨le_rfl, zero_le_one⟩ ha hb' hb ?_
    rw [hG x]; simp; refine ⟨by linarith, by linarith, by linarith⟩
  have fib1 : ∀ x ∈ Icc lo hi, x 0 = s₁ → g1 x = 0 → g2 x = 0 → 0 < φ x := by
    intro x hx e e1 e2
    obtain ⟨-, ha, hb⟩ := memK x hx
    rw [e] at ha hb
    have k1 := congrFun (hG x) 1; have k2 := congrFun (hG x) 2; have k0 := congrFun (hG x) 0
    rw [e] at k0 k1 k2; simp at k0 k1 k2
    have := fibre_s1 hlam hhiA hloB ha hb (by rw [k1, e1]; ring) (by rw [k2, e2]; ring)
    rw [k0] at this; linarith
  have fib2 : ∀ x ∈ Icc lo hi, x 0 = s₂ → g1 x = 0 → g2 x = 0 → φ x < 0 := by
    intro x hx e e1 e2
    obtain ⟨-, ha, hb⟩ := memK x hx
    rw [e] at ha hb
    have k1 := congrFun (hG x) 1; have k2 := congrFun (hG x) 2; have k0 := congrFun (hG x) 0
    rw [e] at k0 k1 k2; simp at k0 k1 k2
    have := fibre_s2 hlam hs12.le hloA hhiB ha hb (by rw [k1, e1]; ring) (by rw [k2, e2]; ring)
    rw [k0] at this; linarith
  have hZ : ∃ x ∈ Icc lo hi, g1 x = 0 ∧ g2 x = 0 ∧ φ x = 0 := by
    by_contra H
    push_neg at H
    set A := (Icc lo hi ∩ {x | g1 x = 0} ∩ {x | g2 x = 0} ∩ {x | 0 ≤ φ x}) ∪ (Icc lo hi ∩ {x | x 0 = s₁})
      with hA
    set B := (Icc lo hi ∩ {x | g1 x = 0} ∩ {x | g2 x = 0} ∩ {x | φ x ≤ 0}) ∪ (Icc lo hi ∩ {x | x 0 = s₂})
      with hB
    have hAc : IsClosed A :=
      (((isClosed_Icc.inter (isClosed_eq hc1 continuous_const)).inter (isClosed_eq hc2 continuous_const)).inter
        (isClosed_le continuous_const hcφ)).union (isClosed_Icc.inter (isClosed_eq (continuous_apply 0)
          continuous_const))
    have hBc : IsClosed B :=
      (((isClosed_Icc.inter (isClosed_eq hc1 continuous_const)).inter (isClosed_eq hc2 continuous_const)).inter
        (isClosed_le hcφ continuous_const)).union (isClosed_Icc.inter (isClosed_eq (continuous_apply 0)
          continuous_const))
    have hdisj : Disjoint B A := by
      rw [Set.disjoint_left]
      rintro x (⟨⟨⟨hK, e1⟩, e2⟩, hp⟩ | ⟨hK, es⟩) (⟨⟨⟨-, e1'⟩, e2'⟩, hq⟩ | ⟨-, es'⟩)
      · exact H x hK e1 e2 (le_antisymm hp hq)
      · have := fib1 x hK es' e1 e2; simp only [mem_setOf_eq] at hp; linarith
      · have := fib2 x hK es e1' e2'; simp only [mem_setOf_eq] at hq; linarith
      · simp only [mem_setOf_eq] at es es'; linarith
    obtain ⟨ψ, hψB, hψA, -⟩ := exists_continuous_zero_one_of_isClosed hBc hAc hdisj
    obtain ⟨x, hx, hx0⟩ := hPM lo hi hle (fun x => ![1 - 2 * ψ x, g1 x, -g2 x])
      (by
        apply Continuous.continuousOn
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp
        · exact continuous_const.sub (continuous_const.mul ψ.continuous)
        · exact hc1
        · exact hc2.neg)
      (by
        intro x hx i hi'
        obtain ⟨hs, ha, hb⟩ := memK x hx
        obtain ⟨fa, -, fb, -⟩ := faces h hlam hs ⟨zero_le_one, le_rfl⟩ ha hb
        fin_cases i
        · have hxA : x ∈ A := Or.inr ⟨hx, by simpa [hlo] using hi'⟩
          have := hψA hxA; simp at this ⊢; rw [this]; norm_num
        · have e : x 1 = 0 := by simpa [hlo] using hi'
          have := fa (by simp only [haO, e]; ring)
          simp only [hg1] at this ⊢; simp; linarith
        · have e : x 2 = 0 := by simpa [hlo] using hi'
          have := fb (by simp only [hbO, e]; ring)
          simp only [hg2] at this ⊢; simp; linarith)
      (by
        intro x hx i hi'
        obtain ⟨hs, ha, hb⟩ := memK x hx
        obtain ⟨-, fa, -, fb⟩ := faces h hlam hs ⟨zero_le_one, le_rfl⟩ ha hb
        fin_cases i
        · have hxB : x ∈ B := Or.inr ⟨hx, by simpa [hhi] using hi'⟩
          have := hψB hxB; simp at this ⊢; rw [this]; norm_num
        · have e : x 1 = 1 := by simpa [hhi] using hi'
          have := fa (by simp only [haO, e]; ring)
          simp only [hg1] at this ⊢; simp; linarith
        · have e : x 2 = 1 := by simpa [hhi] using hi'
          have := fb (by simp only [hbO, e]; ring)
          simp only [hg2] at this ⊢; simp; linarith)
    have k0 := congrFun hx0 0; have k1 := congrFun hx0 1; have k2 := congrFun hx0 2
    simp at k0 k1 k2
    have hne := H x hx k1 k2
    rcases lt_or_gt_of_ne hne with hn | hp
    · have := hψB (Or.inl ⟨⟨⟨hx, k1⟩, k2⟩, hn.le⟩); simp at this; rw [this] at k0; norm_num at k0
    · have := hψA (Or.inl ⟨⟨⟨hx, k1⟩, k2⟩, hp.le⟩); simp at this; rw [this] at k0; norm_num at k0
  obtain ⟨x, hx, e1, e2, e0⟩ := hZ
  obtain ⟨hs, ha, hb⟩ := memK x hx
  have nb := fun hb => bdry x hx hb ⟨e0, e1, e2⟩
  refine ⟨aO x, bO x, x 0, ⟨lt_of_le_of_ne hs.1 fun e => nb (Or.inl e.symm),
    lt_of_le_of_ne hs.2 fun e => nb (Or.inr (Or.inl e))⟩,
    ⟨lt_of_le_of_ne ha.1 fun e => nb (Or.inr (Or.inr (Or.inl e.symm))),
      lt_of_le_of_ne ha.2 fun e => nb (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩,
    ⟨lt_of_le_of_ne hb.1 fun e => nb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e.symm))))),
      lt_of_le_of_ne hb.2 fun e => nb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))⟩, ?_⟩
  rw [hG x, e0, e1, e2]; simp

/-- **Theorem L with `lo_X`, `hi_X`** (existence form, given `PoincareMiranda 3`): for every `d` with
`hi_B(s₂) − lo_A(s₂) + 2λ − s₂ < d < lo_B(s₁) − hi_A(s₁) − 2λ − s₁` there is a class square `(0; Y, d)` with
`a ∈ (a₁, c₁ − s)`, `b ∈ (b₁, c₂ − s)`, tilt `s ∈ (s₁, s₂)`. -/
theorem theoremL_exists_X (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {a₁ wA b₁ wB s₁ s₂ lam d : ℝ}
    (h : HypL1 f a₁ wA b₁ wB s₁ s₂ lam) (hlam : lam = (wA + wB) / 2 - s₁) (hs12 : s₁ < s₂)
    (hsA : s₂ ≤ wA) (hsB : s₂ ≤ wB)
    (hd1 : hiX f b₁ (b₁ + wB) s₂ - loX f a₁ (a₁ + wA) s₂ + 2 * lam - s₂ < d)
    (hd2 : d < loX f b₁ (b₁ + wB) s₁ - hiX f a₁ (a₁ + wA) s₁ - 2 * lam - s₁) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ (a₁ + wA - s) ∧ b ∈ Ioo b₁ (b₁ + wB - s) ∧
      GG f a b s = ![d, b₁ - a₁ + (wB - wA) / 2, b₁ - a₁ + (wB - wA) / 2] :=
  theoremL_exists hPM hf h hlam hs12 hsA hsB (fun _ hx => le_hiX hf hx) (fun _ hx => loX_le hf hx)
    (fun _ hx => loX_le hf hx) (fun _ hx => le_hiX hf hx) hd1 hd2

/-! ### Known answer: the model valley `10|x|` on `[−1, 1]` against the hill `20 − 10|x − 2|` on `[1, 3]`
(`α = 10`, `t₁ = 2/5`, `t₂ = 1/10`: `s₁ = 8/5`, `s₂ = 19/10`, `λ = 2/5`, `Y = 2`, `d = 0`). -/

noncomputable def fM (x : ℝ) : ℝ := if x ≤ 1 then 10 * |x| else 20 - 10 * |x - 2|

theorem fM_continuous : Continuous fM := by
  unfold fM
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx; have e : x = 1 := hx; subst e; norm_num

theorem fM_neg {x : ℝ} (h0 : x ≤ 0) : fM x = -10 * x := by
  unfold fM; rw [if_pos (by linarith), abs_of_nonpos h0]; ring
theorem fM_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2) : fM x = 10 * x := by
  unfold fM; split_ifs with h
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos (by linarith)]; ring
theorem fM_hill {x : ℝ} (h2 : 2 ≤ x) : fM x = 40 - 10 * x := by
  unfold fM; rw [if_neg (by linarith), abs_of_nonneg (by linarith)]; ring

theorem fM_L1 : HypL1 fM (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) where
  A1 x hx := by
    rw [fM_pos (by linarith [hx.1]) (by linarith [hx.2]), fM_neg (by norm_num)]; linarith [hx.2]
  A2 x hx := by
    rw [fM_neg (by linarith [hx.2]), show (-1 : ℝ) + 2 = 1 by norm_num, fM_pos (by norm_num) (by norm_num)]
    linarith [hx.1]
  B1 x hx := by
    rw [fM_hill (x := x) (by linarith [hx.1]), fM_pos (x := 1) (by norm_num) (by norm_num)]; linarith [hx.2]
  B2 x hx := by
    rw [fM_pos (x := x) (by linarith [hx.1]) (by linarith [hx.2]), show (1 : ℝ) + 2 = 3 by norm_num,
      fM_hill (x := 3) (by norm_num)]
    linarith [hx.1]

theorem fM_bounds :
    (∀ x ∈ Icc (-1 : ℝ) (-1 + 2 - 8 / 5), min (fM x) (fM (x + 8 / 5)) ≤ 8) ∧
      (∀ x ∈ Icc (1 : ℝ) (1 + 2 - 8 / 5), 12 ≤ max (fM x) (fM (x + 8 / 5))) ∧
      (∀ x ∈ Icc (-1 : ℝ) (-1 + 2 - 19 / 10), 19 / 2 ≤ max (fM x) (fM (x + 19 / 10))) ∧
      (∀ x ∈ Icc (1 : ℝ) (1 + 2 - 19 / 10), min (fM x) (fM (x + 19 / 10)) ≤ 21 / 2) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hx
    rw [fM_neg (by linarith), fM_pos (by linarith) (by linarith)]
    rcases le_total (-10 * x) (10 * (x + 8 / 5)) with e | e
    · rw [min_eq_left e]; linarith
    · rw [min_eq_right e]; linarith
  · obtain ⟨h1, h2⟩ := hx
    rw [fM_pos (by linarith) (by linarith), fM_hill (by linarith)]
    rcases le_total (10 * x) (40 - 10 * (x + 8 / 5)) with e | e
    · rw [max_eq_right e]; linarith
    · rw [max_eq_left e]; linarith
  · obtain ⟨h1, h2⟩ := hx
    rw [fM_neg (by linarith), fM_pos (by linarith) (by linarith)]
    rcases le_total (-10 * x) (10 * (x + 19 / 10)) with e | e
    · rw [max_eq_right e]; linarith
    · rw [max_eq_left e]; linarith
  · obtain ⟨h1, h2⟩ := hx
    rw [fM_pos (by linarith) (by linarith), fM_hill (by linarith)]
    rcases le_total (10 * x) (40 - 10 * (x + 19 / 10)) with e | e
    · rw [min_eq_left e]; linarith
    · rw [min_eq_right e]; linarith

/-- **Known answer**: the `d`-interval is `(−1/10, 8/5)` and contains `0`; given
`PoincareMiranda 3`, `fM` has a class square `(0; 2, 0)` with tilt in `(8/5, 19/10)`. -/
theorem fM_square (hPM : Gap.Round40.PoincareMiranda 3) :
    ∃ a b s, s ∈ Ioo (8 / 5 : ℝ) (19 / 10) ∧ a ∈ Ioo (-1 : ℝ) (-1 + 2 - s) ∧ b ∈ Ioo (1 : ℝ) (1 + 2 - s) ∧
      GG fM a b s = ![0, 1 - -1 + (2 - 2) / 2, 1 - -1 + (2 - 2) / 2] := by
  obtain ⟨b1, b2, b3, b4⟩ := fM_bounds
  exact theoremL_exists hPM fM_continuous fM_L1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b1 b2 b3 b4 (by norm_num) (by norm_num)

theorem fM_interval : (21 / 2 : ℝ) - 19 / 2 + 2 * (2 / 5) - 19 / 10 = -1 / 10 ∧
    (12 : ℝ) - 8 - 2 * (2 / 5) - 8 / 5 = 8 / 5 ∧ 4 * (2 / 5 : ℝ) < (19 / 2 - 8) + (12 - 21 / 2) + (19 / 10 - 8 / 5) := by
  norm_num

/-! ### Negative cases -/

/-- **Affine leaves: (L1) fails** (`q_s` is constant), for every window and `λ ≥ 0`. -/
theorem affine_no_L1 {m β a₁ wA b₁ wB s₁ s₂ lam : ℝ} (hlam : 0 ≤ lam) (hs : s₁ ≤ s₂) :
    ¬ HypL1 (fun x => m * x + β) a₁ wA b₁ wB s₁ s₂ lam := by
  intro h
  have h1 := h.A1 (a₁ + s₁) ⟨le_rfl, by linarith⟩
  have h2 := h.A2 (a₁ + wA - s₁) ⟨by linarith, le_rfl⟩
  linarith

/-- **The gentle pair (slopes `±1`)**: for the valley `|x|` on `[−1, 1]` against any hill window of the same
width `2`, (L1) fails at every `s₁ ∈ [0, 2]` (`λ = 2 − s₁`). -/
theorem gentle_no_L1 {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (-1 : ℝ) 1, f x = |x|) {b₁ s₁ s₂ : ℝ} (h0 : 0 ≤ s₁)
    (h2 : s₁ ≤ 2) (hs : s₁ ≤ s₂) : ¬ HypL1 f (-1) 2 b₁ 2 s₁ s₂ (2 - s₁) := by
  intro h
  have h1 := h.A1 (-1 + s₁) ⟨le_rfl, by linarith⟩
  rw [hf _ ⟨by linarith, by linarith⟩, hf _ ⟨le_rfl, by norm_num⟩] at h1
  rcases le_total (-1 + s₁) 0 with e | e
  · rw [abs_of_nonpos e] at h1; norm_num at h1; linarith
  · rw [abs_of_nonneg e] at h1; norm_num at h1; linarith

end TheoremL


/-! ## Axioms -/

#print axioms G_of_GG
#print axioms GG_of_G
#print axioms GG_class_iff
#print axioms GG_slice
#print axioms bubble_bound
#print axioms bubble_bound_end
#print axioms bubble_tilt
#print axioms bubble_no_lateral
#print axioms Mpin_rot
#print axioms Mpin_slice
#print axioms Mpin_boundary
#print axioms G_const
#print axioms G_const_line
#print axioms margin_le_osc
#print axioms mono_even_close
#print axioms mono_no_admissible
#print axioms odd_le_drop
#print axioms mono_needed
#print axioms tri4_abs_le
#print axioms tri4_add_four
#print axioms tri4_id
#print axioms tri4_neg
#print axioms tri4_add_two
#print axioms three_pow_odd
#print axioms tri4_add_two_pow
#print axioms fA_summable
#print axioms fA_neg
#print axioms fA_add_two
#print axioms fA_two_thirds
#print axioms fA_split
#print axioms kn_closed
#print axioms fA_rescale
#print axioms fA_eq_Fn
#print axioms kap_sub
#print axioms kap_tendsto
#print axioms Fn_close
#print axioms Finf_neg
#print axioms Finf_zero
#print axioms five_three_pow
#print axioms tri4_five_three_pow
#print axioms fA_five_ninths
#print axioms hill_gap
#print axioms hill_gap_note
#print axioms hill_four_fifths
#print axioms hill_chord
#print axioms hill_chord_fails
#print axioms hill_chord_half
#print axioms hill_chord_general
#print axioms loX_le
#print axioms le_hiX
#print axioms pin_lo
#print axioms pin_hi
#print axioms pin_X
#print axioms LY_bound
#print axioms faces
#print axioms fibre_q
#print axioms fibre_s1
#print axioms fibre_s2
#print axioms d_interval_iff
#print axioms split_boundary
#print axioms planar_exists
#print axioms theoremL_exists
#print axioms theoremL_exists_X
#print axioms fM_continuous
#print axioms fM_neg
#print axioms fM_pos
#print axioms fM_hill
#print axioms fM_L1
#print axioms fM_bounds
#print axioms fM_square
#print axioms fM_interval
#print axioms affine_no_L1
#print axioms gentle_no_L1

end Gap.ParW105
