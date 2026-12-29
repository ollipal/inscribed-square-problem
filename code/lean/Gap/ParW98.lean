import Mathlib
import Gap.ParW96

/-!
# ParW98: chords of a function that satisfies `g(x + g(x) − d) = g(x)`; null sets of classes

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Builds on `Gap.ParW96` (class equations `FE`, mirror model, progression, levels of positive measure).

* (A) With `f = m x + β` at `a, a + s`, the class equations are equivalent to `g(b) = g(b + s) = d̃ + s`, `a = b − Y + m s`, `g = (f − m x)/(1 + m²)`, `d̃ = (d + β − m Y)/(1 + m²)`; hence `g(b + g(b) − d̃) = g(b)`. The duality `(L, Y) ↔ (s, −d)`, `f ↔ −f`. The constants `4τ`, `2τ` for a change of `f` by `τ`.
* (B) The chord lemma: the zeros of `σ = g − d` form a final segment of `J`; the set `D_C` of the levels `d` with such an interval is a Lebesgue null set, for continuous `g : ℝ → ℝ`.
* (C) `Theorem A`: for `f` affine on `I₋`, the classes `d` (fixed `Y`) that carry a connected set of squares of the class from the tilt `0` to the tilt `δ` (or `−δ`) with the left pair in `I₋` form a null set. The connected set is a hypothesis.
* (D) `G ∘ ρ = σ ∘ G` for even `f`; `f_a = Σ aⁿ tri₄(3ⁿ x)` is even about `1`; bounds for `γ₁(λ)`, for a difference of arctangents and for `e^w − 1 − w`.
-/

namespace Gap.ParW98

open Set MeasureTheory Gap.ParW96

/-! ## (A) Theorem A's algebra and the Euler-type equation -/

/-- The function `g := (f − m x)/(1 + m²)` of Theorem A. -/
noncomputable def gA (f : ℝ → ℝ) (m : ℝ) (x : ℝ) : ℝ := (f x - m * x) / (1 + m ^ 2)

/-- The class parameter `d̃ := (d + β − m Y)/(1 + m²)` of Theorem A. -/
noncomputable def dA (m β Y d : ℝ) : ℝ := (d + β - m * Y) / (1 + m ^ 2)

theorem one_add_sq_pos (m : ℝ) : 0 < 1 + m ^ 2 := by positivity

/-- **Theorem A, algebra**: if `f = m x + β` at `a` and `a + s`, the class equations
`FE f a b s Y d` are equivalent to `a = b − Y + m s` and `g(b) = d̃ + s = g(b + s)`. -/
theorem FE_affine_iff {f : ℝ → ℝ} {m β a b s Y d : ℝ} (ha : f a = m * a + β)
    (has : f (a + s) = m * (a + s) + β) :
    FE f a b s Y d ↔
      (a = b - Y + m * s ∧ gA f m b = dA m β Y d + s ∧ gA f m (b + s) = dA m β Y d + s) := by
  have hm := one_add_sq_pos m
  unfold FE gA dA
  rw [ha, has]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have ea : a = b - Y + m * s := by linarith
    refine ⟨ea, ?_, ?_⟩
    · rw [div_eq_iff hm.ne']; subst ea; field_simp; nlinarith
    · rw [div_eq_iff hm.ne']; subst ea; field_simp; nlinarith
  · rintro ⟨ea, h2, h3⟩
    rw [div_eq_iff hm.ne'] at h2 h3
    field_simp at h2 h3
    subst ea
    refine ⟨by nlinarith, by ring, by nlinarith⟩

/-- **The Euler-type equation of Lemma 3.1**: under the hypotheses of `FE_affine_iff`, a square of
the class gives `g(b + g(b) − d̃) = g(b)` with `g(b) − d̃ = s`. -/
theorem euler_of_FE {f : ℝ → ℝ} {m β a b s Y d : ℝ} (ha : f a = m * a + β)
    (has : f (a + s) = m * (a + s) + β) (h : FE f a b s Y d) :
    gA f m b - dA m β Y d = s ∧ gA f m (b + gA f m b - dA m β Y d) = gA f m b := by
  obtain ⟨-, h2, h3⟩ := (FE_affine_iff ha has).1 h
  have e : b + gA f m b - dA m β Y d = b + s := by rw [h2]; ring
  exact ⟨by rw [h2]; ring, by rw [e, h3, h2]⟩

/-- The lower side: `b′ = b + s`, `s′ = −s`, `−g` at level `−d̃`. -/
theorem euler_lower {f : ℝ → ℝ} {m β a b s Y d : ℝ} (ha : f a = m * a + β)
    (has : f (a + s) = m * (a + s) + β) (h : FE f a b s Y d) :
    -gA f m (b + s) = -dA m β Y d + -s ∧ -gA f m (b + s + -s) = -dA m β Y d + -s := by
  obtain ⟨-, h2, h3⟩ := (FE_affine_iff ha has).1 h
  rw [show b + s + -s = b by ring, h2, h3]; constructor <;> ring

/-- Known answer: the mirror model with `φ = 0` (`f = 0` near `a₀`, `f = 2|x − b₀| + d` near `b₀`) has slope `m = 0`,
`β = 0`, so `g = f`, `d̃ = d`, and the family `a = a₀ − t, b = b₀ − t, s = 2t` satisfies the Euler equation. -/
theorem euler_mirror_known {f : ℝ → ℝ} {a₀ b₀ d δ t : ℝ} (hM : Mirror f (fun _ => 0) a₀ b₀ d δ)
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) :
    gA f 0 (b₀ - t) - dA 0 0 (b₀ - a₀) d = 2 * t ∧
      gA f 0 (b₀ - t + gA f 0 (b₀ - t) - dA 0 0 (b₀ - a₀) d) = gA f 0 (b₀ - t) := by
  have hF := mirror_family_FE hM ht0 htδ
  have hat : |t| = t := abs_of_nonneg ht0
  have ha : f (a₀ - t) = 0 * (a₀ - t) + 0 := by
    rw [hM.near_a _ (by rw [show a₀ - t - a₀ = -t by ring, abs_neg, hat]; exact htδ)]; ring
  have has : f (a₀ - t + 2 * t) = 0 * (a₀ - t + 2 * t) + 0 := by
    rw [hM.near_a _ (by rw [show a₀ - t + 2 * t - a₀ = t by ring, hat]; exact htδ)]; ring
  exact euler_of_FE ha has hF

/-- Negative case: the hypothesis at `a + s` is needed. For `f = x²`, `a = b = 0`, `s = 1`, `Y = 1`, `d = −1` the class
equations hold and `f(a) = 0·a + 0` (tangent line at `a`), but `f(a + s) ≠ 0·(a + s) + 0` and the conclusion
`a = b − Y + m s` fails. (Note: the equivalence only uses `f` at `a`, `a + s`; Theorem A's content is that `m, β`
are the same for the whole continuum, i.e. one fixed `g`.) -/
theorem FE_parabola_example : FE (fun x => x ^ 2) 0 0 1 1 (-1) := by
  unfold FE; norm_num

theorem FE_parabola_not_affine : (fun x : ℝ => x ^ 2) (0 + 1) ≠ 0 * (0 + 1) + 0 ∧
    ¬ ((0 : ℝ) = 0 - 1 + 0 * 1) := by norm_num

/-- **Duality**: `(L, Y) ↔ (s, −d)`, `f ↔ −f`. `FE f a b s Y d` holds iff
`FE (−f) a (a + s) (b − a) (−d) (−Y)` holds. -/
theorem FE_dual (f : ℝ → ℝ) (a b s Y d : ℝ) :
    FE f a b s Y d ↔ FE (fun x => -f x) a (a + s) (b - a) (-d) (-Y) := by
  unfold FE
  rw [show a + (b - a) = b by ring, show a + s + (b - a) = b + s by ring]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩

/-- (I′) follows from (I)–(III): `Q(a + s; L) = d + s`. -/
theorem FE_I' {f : ℝ → ℝ} {a b s Y d : ℝ} (h : FE f a b s Y d) : f (b + s) - f (a + s) = d + s := by
  obtain ⟨h1, h2, h3⟩ := h; linarith

/-- **Prop 4.2's constants**: if `|f − f_K| ≤ τ` everywhere then `|c₁ − c₁^K| ≤ 4τ` and `|c_i − c_i^K| ≤ 2τ`, `i = 2, 3`. -/
theorem G_perturb {f fK : ℝ → ℝ} {τ : ℝ} (h : ∀ x, |f x - fK x| ≤ τ) (X : Fin 3 → ℝ) :
    |Gap.ParW95.G f X 0 - Gap.ParW95.G fK X 0| ≤ 4 * τ ∧
      |Gap.ParW95.G f X 1 - Gap.ParW95.G fK X 1| ≤ 2 * τ ∧
      |Gap.ParW95.G f X 2 - Gap.ParW95.G fK X 2| ≤ 2 * τ := by
  simp only [Gap.ParW95.G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := abs_le.1 (h (X 0 + X 2)); have h2 := abs_le.1 (h (X 0 - X 2))
  have h3 := abs_le.1 (h (X 0 + X 1)); have h4 := abs_le.1 (h (X 0 - X 1))
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Sharpness of the constant `4` (`τ = 1`): `f = 1` at the corners `p ± v = 4, 0`, `f = −1` elsewhere (in
particular at `p ± u = 3, 1`), `fK = 0`, chart point `(2, 1, 2)`. -/
theorem G_perturb_sharp :
    |Gap.ParW95.G (fun x => if x = 4 ∨ x = 0 then 1 else -1) ![2, 1, 2] 0 -
      Gap.ParW95.G (fun _ => 0) ![2, 1, 2] 0| = 4 * 1 := by
  simp [Gap.ParW95.G]; norm_num

/-! ## (B) Lemma 3.1: the chord lemma -/

/-- The hypotheses of Lemma 3.1 at one level `d` (the projection `J` of a component of `𝒞_d` joining `s = 0` to
`s = δ`): `J` is an interval, `σ = g − d ≥ 0` on `J`, the Euler-type equation `g(x + σ(x)) = g(x)` holds on `J`, and
`σ` takes the values `δ` and `0` on `J`. -/
structure Chord (g : ℝ → ℝ) (d δ : ℝ) (J : Set ℝ) : Prop where
  oc : J.OrdConnected
  nonneg : ∀ x ∈ J, d ≤ g x
  eq : ∀ x ∈ J, g (x + (g x - d)) = g x
  top : ∃ y ∈ J, g y = d + δ
  bot : ∃ z ∈ J, g z = d

/-- **Lemma 3.1 (a), the topological input made explicit**: a preconnected set `K` of horizontal chords
`(x, s)`, `s ≥ 0`, `g(x) = g(x + s) = d + s`, meeting `s = 0` and `s = δ`, projects to a `Chord` interval. -/
theorem chord_of_preconnected {g : ℝ → ℝ} {d δ : ℝ} {K : Set (ℝ × ℝ)} (hK : IsPreconnected K)
    (hmem : ∀ P ∈ K, 0 ≤ P.2 ∧ g P.1 = d + P.2 ∧ g (P.1 + P.2) = d + P.2)
    (h0 : ∃ P ∈ K, P.2 = 0) (hδ : ∃ P ∈ K, P.2 = δ) : Chord g d δ (Prod.fst '' K) where
  oc := isPreconnected_iff_ordConnected.1 (hK.image _ continuous_fst.continuousOn)
  nonneg := by
    rintro _ ⟨P, hP, rfl⟩; obtain ⟨h1, h2, -⟩ := hmem P hP; linarith
  eq := by
    rintro _ ⟨P, hP, rfl⟩; obtain ⟨-, h2, h3⟩ := hmem P hP
    rw [h2, show d + P.2 - d = P.2 by ring, h3]
  top := by
    obtain ⟨P, hP, e⟩ := hδ; exact ⟨P.1, ⟨P, hP, rfl⟩, by rw [(hmem P hP).2.1, e]⟩
  bot := by
    obtain ⟨P, hP, e⟩ := h0; exact ⟨P.1, ⟨P, hP, rfl⟩, by rw [(hmem P hP).2.1, e, add_zero]⟩

/-- **Progression (Lemma 3.1 (a))**: if the Euler-type equation holds on `J` and `x, x + σ, …, x + kσ ∈ J`
(`σ = g x − d`), then `g(x + kσ) = g(x)`. -/
theorem chord_prog {g : ℝ → ℝ} {d : ℝ} {J : Set ℝ} (heq : ∀ x ∈ J, g (x + (g x - d)) = g x) {x : ℝ} :
    ∀ k : ℕ, (∀ j : ℕ, j ≤ k → x + j * (g x - d) ∈ J) → g (x + k * (g x - d)) = g x := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ n ih =>
    intro hk
    have hn := ih (fun j hj => hk j (by omega))
    have hm := hk n (by omega)
    have e := heq _ hm
    rw [hn] at e
    rw [show x + ((n + 1 : ℕ) : ℝ) * (g x - d) = x + n * (g x - d) + (g x - d) by push_cast; ring, e]

/-- **Lemma 3.1 (a), the limit step**: for continuous `g`, no point of `J` with `σ > 0` lies to the right of a zero
of `σ`: the zeros of `σ` form a final segment of `J`. -/
theorem chord_final {g : ℝ → ℝ} (hg : Continuous g) {d : ℝ} {J : Set ℝ} (hoc : J.OrdConnected)
    (hnn : ∀ x ∈ J, d ≤ g x) (heq : ∀ x ∈ J, g (x + (g x - d)) = g x) {z y : ℝ} (hz : z ∈ J) (hy : y ∈ J)
    (hzy : z ≤ y) (hz0 : g z = d) : g y = d := by
  by_contra hne
  have hc : 0 < g y - d := by have := hnn y hy; rcases this.lt_or_eq with h | h <;> [linarith; exact absurd h.symm hne]
  set c := g y - d with hcdef
  obtain ⟨η, hη, hcont⟩ := Metric.continuous_iff.1 hg y (c / 2) (by linarith)
  set ε := min η (c / 2) / 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεη : ε < η := by have := min_le_left η (c / 2); linarith
  have hεc : ε < c / 2 := by have := min_le_right η (c / 2); linarith
  -- intermediate value: a point `x ∈ [z, y]` with `σ(x) = ε`
  obtain ⟨x, hx, hgx⟩ : ∃ x ∈ Icc z y, g x = d + ε := by
    have := intermediate_value_Icc hzy hg.continuousOn
    exact this ⟨by rw [hz0]; linarith, by linarith⟩
  have hσ : g x - d = ε := by linarith
  set n := ⌊(y - x) / ε⌋₊ with hn
  have hn1 : (n : ℝ) * ε ≤ y - x := by
    have := Nat.floor_le (div_nonneg (by linarith [hx.2]) hε0.le) (a := (y - x) / ε)
    rw [← hn, le_div_iff₀ hε0] at this; exact this
  have hn2 : y - x < ((n : ℝ) + 1) * ε := by
    have := Nat.lt_floor_add_one ((y - x) / ε)
    rw [← hn, div_lt_iff₀ hε0] at this; exact this
  have hprog := chord_prog heq (x := x) n (by
    intro j hj
    rw [hσ]
    apply hoc.out hz hy
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    constructor
    · nlinarith [hx.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · nlinarith)
  rw [hσ, hgx] at hprog
  have hd := hcont (x + n * ε) (by rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith)
  rw [Real.dist_eq, hprog, abs_lt] at hd
  linarith [hd.1]

/-- In a `Chord` interval the point with `σ = δ > 0` lies strictly left of every zero. -/
theorem chord_top_lt_bot {g : ℝ → ℝ} (hg : Continuous g) {d δ : ℝ} (hδ : 0 < δ) {J : Set ℝ}
    (hC : Chord g d δ J) {y z : ℝ} (hy : y ∈ J) (hz : z ∈ J) (hgy : g y = d + δ) (hgz : g z = d) : y < z := by
  by_contra h; push_neg at h
  have := chord_final hg hC.oc hC.nonneg hC.eq hz hy h hgz
  linarith

/-- **Lemma 3.1 (a), shape**: there are `α < x*` in `J` with `g α = d + δ`, `g x* = d`, and `g > d` on `[α, x*)`. -/
theorem chord_shape {g : ℝ → ℝ} (hg : Continuous g) {d δ : ℝ} (hδ : 0 < δ) {J : Set ℝ} (hC : Chord g d δ J) :
    ∃ α ∈ J, ∃ xs ∈ J, α < xs ∧ g α = d + δ ∧ g xs = d ∧ ∀ w ∈ Ico α xs, d < g w := by
  obtain ⟨y, hy, hgy⟩ := hC.top
  obtain ⟨z, hz, hgz⟩ := hC.bot
  have hyz := chord_top_lt_bot hg hδ hC hy hz hgy hgz
  set Z := {x ∈ Icc y z | g x = d} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_eq hg continuous_const)
  have hZn : Z.Nonempty := ⟨z, ⟨hyz.le, le_rfl⟩, hgz⟩
  have hZb : BddBelow Z := ⟨y, fun x hx => hx.1.1⟩
  have hmem := hZc.csInf_mem hZn hZb
  set xs := sInf Z
  have hxsJ : xs ∈ J := hC.oc.out hy hz hmem.1
  have hyxs : y < xs := by
    rcases hmem.1.1.lt_or_eq with h | h
    · exact h
    · exfalso; have := hmem.2; rw [← h] at this; linarith
  refine ⟨y, hy, xs, hxsJ, hyxs, hgy, hmem.2, ?_⟩
  intro w hw
  have hwJ : w ∈ J := hC.oc.out hy hxsJ ⟨hw.1, hw.2.le⟩
  rcases (hC.nonneg w hwJ).lt_or_eq with h | h
  · exact h
  · exfalso
    have hwZ : w ∈ Z := ⟨⟨hw.1, hw.2.le.trans hmem.1.2⟩, h.symm⟩
    exact absurd (csInf_le hZb hwZ) (not_le.2 hw.2)

/-- A countable preconnected subset of `ℝ` has at most one point. -/
theorem countable_preconnected_subsingleton {S : Set ℝ} (hc : S.Countable) (hp : IsPreconnected S) :
    S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hsub := hp.Icc_subset ha hb
    have h0 := measure_mono_null hsub (hc.measure_zero volume)
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0; linarith
  · have hsub := hp.Icc_subset hb ha
    have h0 := measure_mono_null hsub (hc.measure_zero volume)
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0; linarith

/-- The data used in Lemma 3.1 (b) for one level `d`, localised at scale `ℓ` and position `ξ`. -/
def Good (g : ℝ → ℝ) (ℓ ξ d : ℝ) : Prop :=
  ∃ J : Set ℝ, J.OrdConnected ∧ (∀ x ∈ J, d ≤ g x ∧ g (x + (g x - d)) = g x) ∧
    ∃ y ∈ J, ∃ xs ∈ J, y ≤ xs - ℓ ∧ xs ∈ Icc ξ (ξ + ℓ / 4) ∧ g xs = d ∧ ∀ w ∈ Ico y xs, d < g w

/-- **Lemma 3.1 (b), localised**: the levels `d` with `Good g ℓ ξ d` form a null set (fat levels, then the
progression contradiction). -/
theorem good_null {g : ℝ → ℝ} (hg : Continuous g) {ℓ ξ : ℝ} (hℓ : 0 < ℓ) (D : Set ℝ)
    (hD : ∀ d ∈ D, Good g ℓ ξ d) : volume D = 0 := by
  by_contra hne
  have hpos : 0 < volume D := pos_iff_ne_zero.2 hne
  have hDne : D.Nonempty := nonempty_of_measure_ne_zero hne
  choose! J hoc hJ y hy xs hxs hyxs hxsI hgxs hlt using hD
  set A := ξ - 3 * ℓ / 4 with hA
  set xb := sInf (xs '' D) with hxb
  have hbdd : BddBelow (xs '' D) := ⟨ξ, by rintro _ ⟨d, hd, rfl⟩; exact (hxsI d hd).1⟩
  have hxbξ : ξ ≤ xb := le_csInf (hDne.image xs) (by rintro _ ⟨d, hd, rfl⟩; exact (hxsI d hd).1)
  have hxb_le : ∀ d ∈ D, xb ≤ xs d := fun d hd => csInf_le hbdd ⟨d, hd, rfl⟩
  have hAxb : A < xb := by linarith
  have hyA : ∀ d ∈ D, y d ≤ A := fun d hd => by linarith [hyxs d hd, (hxsI d hd).2]
  -- `[A, xs d] ⊆ J d`
  have hsub : ∀ d ∈ D, Icc A (xs d) ⊆ J d := fun d hd =>
    (Icc_subset_Icc_left (hyA d hd)).trans ((hoc d hd).out (hy d hd) (hxs d hd))
  -- fat levels: every value of `g` on `[A, xb)` is a fat level
  have hfat : ∀ x ∈ Ico A xb, g x ∈ {c : ℝ | 0 < volume (univ ∩ g ⁻¹' {c})} := by
    intro x hx
    have hsubD : D ⊆ (fun d => (x + g x) - d) ⁻¹' (g ⁻¹' {g x}) := by
      intro d hd
      have hxJ : x ∈ J d := hsub d hd ⟨hx.1, hx.2.le.trans (hxb_le d hd)⟩
      have := ((hJ d hd) x hxJ).2
      simp only [mem_preimage, mem_singleton_iff]
      rw [show x + g x - d = x + (g x - d) by ring]; exact this
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) (x + g x)
    have hmeas : MeasurableSet (g ⁻¹' {g x}) := (isClosed_singleton.preimage hg).measurableSet
    have := measure_mono (μ := volume) hsubD
    rw [hmp.measure_preimage hmeas.nullMeasurableSet] at this
    simp only [mem_setOf_eq, univ_inter]
    exact lt_of_lt_of_le hpos this
  have hcount := fat_levels_countable hg.measurable MeasurableSet.univ
  have himg : (g '' Ico A xb).Subsingleton :=
    countable_preconnected_subsingleton (hcount.mono (by rintro _ ⟨x, hx, rfl⟩; exact hfat x hx))
      (isPreconnected_Ico.image g hg.continuousOn)
  have hAI : A ∈ Ico A xb := ⟨le_rfl, hAxb⟩
  set c := g A with hc
  have hconst : ∀ x ∈ Ico A xb, g x = c := fun x hx => himg ⟨x, hx, rfl⟩ ⟨A, hAI, rfl⟩
  -- a level `d ∈ D` with `c − d` small
  obtain ⟨η, hη, hcont⟩ := Metric.continuous_iff.1 hg xb ((xb - A) / 2) (by linarith)
  obtain ⟨_, ⟨d, hd, rfl⟩, hdlt⟩ := exists_lt_of_csInf_lt (hDne.image xs) (show xb < xb + η by linarith)
  set w := max A (xb - η / 2) with hw
  have hwI : w ∈ Ico A xb := ⟨le_max_left _ _, max_lt hAxb (by linarith)⟩
  have h1 := hcont w (by
    rw [Real.dist_eq, abs_lt]; constructor
    · have := le_max_right A (xb - η / 2); linarith
    · linarith [hwI.2])
  have h2 := hcont (xs d) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hxb_le d hd])
  rw [Real.dist_eq, hconst w hwI] at h1
  rw [Real.dist_eq, hgxs d hd] at h2
  have hcd : d < c := hlt d hd A ⟨hyA d hd, lt_of_lt_of_le hAxb (hxb_le d hd)⟩
  set ε := c - d with hε
  have hε0 : 0 < ε := by linarith
  have hεA : ε < xb - A := by
    have := abs_lt.1 h1; have := abs_lt.1 h2; linarith
  -- the progression from `x0 = xs d − k ε ∈ [xb − ε, xb)` ends at `xs d` with value `c ≠ d`
  set k := ⌊(xs d - xb) / ε⌋₊ + 1 with hk
  have hk1 : xs d - xb < (k : ℝ) * ε := by
    have := Nat.lt_floor_add_one ((xs d - xb) / ε)
    rw [div_lt_iff₀ hε0] at this; rw [hk]; push_cast; linarith
  have hk2 : (k : ℝ) * ε ≤ xs d - xb + ε := by
    have := Nat.floor_le (div_nonneg (by linarith [hxb_le d hd]) hε0.le) (a := (xs d - xb) / ε)
    rw [le_div_iff₀ hε0] at this; rw [hk]; push_cast; linarith
  set x0 := xs d - k * ε with hx0
  have hx0I : x0 ∈ Ico A xb := ⟨by linarith, by linarith⟩
  have hσ : g x0 - d = ε := by rw [hconst x0 hx0I]
  have hprog := chord_prog (fun x hx => ((hJ d hd) x hx).2) (x := x0) k (by
    intro j hj
    rw [hσ]
    apply hsub d hd
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    constructor
    · nlinarith [hx0I.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · nlinarith)
  rw [hσ, show x0 + k * ε = xs d by ring, hgxs d hd, hconst x0 hx0I] at hprog
  linarith

/-- **Lemma 3.1 (b)**: for continuous `g` and `δ > 0`, the set `D_C` of levels `d` admitting a `Chord` interval is
Lebesgue null. -/
theorem chord_levels_null {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) (D : Set ℝ)
    (hD : ∀ d ∈ D, ∃ J, Chord g d δ J) : volume D = 0 := by
  have hcover : D ⊆ ⋃ n : ℕ, ⋃ k : ℤ,
      {d | Good g (1 / ((n : ℝ) + 1)) (k * (1 / ((n : ℝ) + 1)) / 4) d} := by
    intro d hd
    obtain ⟨J, hC⟩ := hD d hd
    obtain ⟨α, hα, xs, hxs, hαxs, -, hgxs, hlt⟩ := chord_shape hg hδ hC
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < xs - α by linarith)
    set ℓ := 1 / ((n : ℝ) + 1) with hℓ
    have hℓ0 : 0 < ℓ := by positivity
    set k := ⌊xs / (ℓ / 4)⌋ with hk
    have hk1 : (k : ℝ) * (ℓ / 4) ≤ xs := by
      have := Int.floor_le (xs / (ℓ / 4)); rw [le_div_iff₀ (by positivity)] at this; exact this
    have hk2 : xs < ((k : ℝ) + 1) * (ℓ / 4) := by
      have := Int.lt_floor_add_one (xs / (ℓ / 4)); rw [div_lt_iff₀ (by positivity)] at this; exact this
    simp only [mem_iUnion, mem_setOf_eq]
    refine ⟨n, k, J, hC.oc, fun x hx => ⟨hC.nonneg x hx, hC.eq x hx⟩, α, hα, xs, hxs, by linarith,
      ⟨by linarith, by linarith⟩, hgxs, hlt⟩
  apply measure_mono_null hcover
  apply measure_iUnion_null; intro n
  apply measure_iUnion_null; intro k
  exact good_null hg (by positivity) _ (fun d hd => hd)

/-- Known answer: `D_C` can be non-empty. `g = 2|x|` has the `Chord` interval `[−1/2, 0]` at level `0`, `δ = 1`
(the mirror model with `φ = 0`). -/
theorem chord_known : Chord (fun x => 2 * |x|) 0 1 (Icc (-1 / 2) 0) where
  oc := ordConnected_Icc
  nonneg x _ := by positivity
  eq x hx := by
    have h1 : |x| = -x := abs_of_nonpos hx.2
    have h2 : |x + (2 * -x - 0)| = -x := by rw [show x + (2 * -x - 0) = -x by ring]; exact abs_of_nonneg (by linarith [hx.2])
    show 2 * |x + (2 * |x| - 0)| = 2 * |x|; rw [h1, h2]
  top := ⟨-1 / 2, ⟨le_rfl, by norm_num⟩, by norm_num [abs_of_neg]⟩
  bot := ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩

/-- Negative case (continuity is needed in the limit step): the step function `g = 0` on `(−∞, 0]`, `1` on
`(0, ∞)` has a `Chord` interval `[0, 1]` at level `0`, `δ = 1`, with `σ(0) = 0 < σ(1)`: the zeros are not a final
segment. -/
noncomputable def gStep (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1

theorem chord_step : Chord gStep 0 1 (Icc 0 1) where
  oc := ordConnected_Icc
  nonneg x _ := by unfold gStep; split_ifs <;> norm_num
  eq x hx := by
    unfold gStep
    by_cases h : x ≤ 0
    · simp [h]
    · have : ¬ (x + (1 - 0) ≤ 0) := by linarith
      simp [h]; linarith
  top := ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num [gStep]⟩
  bot := ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num [gStep]⟩

theorem chord_step_not_final : gStep 0 = 0 ∧ gStep 1 ≠ 0 := by norm_num [gStep]

/-- Negative case (`δ > 0` is needed): at `δ = 0` every level of `g = id` admits a `Chord` interval (a point), so
`D_C = ℝ` is not null. -/
theorem chord_delta_zero (d : ℝ) : Chord id d 0 {d} where
  oc := ordConnected_singleton
  nonneg x hx := by rw [mem_singleton_iff] at hx; simp [hx]
  eq x hx := by rw [mem_singleton_iff] at hx; simp [hx]
  top := ⟨d, rfl, by simp⟩
  bot := ⟨d, rfl, rfl⟩

theorem chord_delta_zero_not_null : volume {d : ℝ | ∃ J, Chord id d 0 J} ≠ 0 := by
  have : {d : ℝ | ∃ J, Chord id d 0 J} = univ := eq_univ_of_forall fun d => ⟨{d}, chord_delta_zero d⟩
  rw [this, Real.volume_univ]; exact ENNReal.top_ne_zero

/-! ## (C) Theorem A assembled -/

/-- Preimages of null sets under non-degenerate affine maps of `ℝ` are null. -/
theorem affine_preimage_null {c k : ℝ} (hc : c ≠ 0) {S : Set ℝ} (hS : volume S = 0) :
    volume {d : ℝ | c * d + k ∈ S} = 0 := by
  have e : {d : ℝ | c * d + k ∈ S} = (c * ·) ⁻¹' ((· + k) ⁻¹' S) := by ext d; simp
  rw [e, Real.volume_preimage_mul_left hc, measure_preimage_add_right, hS, mul_zero]

/-- **(C⁺) at the class `(Y, d)`**, in the coordinates `(a, b, s)`, with the left pair `a, a + s` in `I₋`:
a preconnected set of squares of the class with tilt `s ≥ 0` meeting `s = 0` and `s = δ`. (The topological input
of Theorem A — the component of the fibre — is this hypothesis.) -/
def CPlus (f : ℝ → ℝ) (Im : Set ℝ) (Y d δ : ℝ) : Prop :=
  ∃ K : Set (ℝ × ℝ × ℝ), IsPreconnected K ∧
    (∀ P ∈ K, FE f P.1 P.2.1 P.2.2 Y d ∧ 0 ≤ P.2.2 ∧ P.1 ∈ Im ∧ P.1 + P.2.2 ∈ Im) ∧
    (∃ P ∈ K, P.2.2 = 0) ∧ (∃ P ∈ K, P.2.2 = δ)

/-- **(C⁻)**: the same below the slice (tilt `s ≤ 0`, meeting `s = 0` and `s = −δ`). -/
def CMinus (f : ℝ → ℝ) (Im : Set ℝ) (Y d δ : ℝ) : Prop :=
  ∃ K : Set (ℝ × ℝ × ℝ), IsPreconnected K ∧
    (∀ P ∈ K, FE f P.1 P.2.1 P.2.2 Y d ∧ P.2.2 ≤ 0 ∧ P.1 ∈ Im ∧ P.1 + P.2.2 ∈ Im) ∧
    (∃ P ∈ K, P.2.2 = 0) ∧ (∃ P ∈ K, P.2.2 = -δ)

theorem gA_continuous {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) : Continuous (gA f m) := by
  unfold gA; fun_prop

/-- (C⁺) gives a `Chord` interval of `g` at level `d̃`. -/
theorem chord_of_CPlus {f : ℝ → ℝ} {Im : Set ℝ} {m β Y d δ : ℝ} (haff : ∀ x ∈ Im, f x = m * x + β)
    (h : CPlus f Im Y d δ) : ∃ J, Chord (gA f m) (dA m β Y d) δ J := by
  obtain ⟨K, hK, hmem, h0, hδ⟩ := h
  refine ⟨_, chord_of_preconnected (K := (fun P : ℝ × ℝ × ℝ => (P.2.1, P.2.2)) '' K)
    (hK.image _ (by fun_prop : Continuous fun P : ℝ × ℝ × ℝ => (P.2.1, P.2.2)).continuousOn) ?_ ?_ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hF, hs, ha, has⟩ := hmem P hP
    obtain ⟨-, h2, h3⟩ := (FE_affine_iff (haff _ ha) (haff _ has)).1 hF
    exact ⟨hs, h2, h3⟩
  · obtain ⟨P, hP, e⟩ := h0; exact ⟨_, ⟨P, hP, rfl⟩, e⟩
  · obtain ⟨P, hP, e⟩ := hδ; exact ⟨_, ⟨P, hP, rfl⟩, e⟩

/-- (C⁻) gives a `Chord` interval of `−g` at level `−d̃` (variables `b + s`, `−s`). -/
theorem chord_of_CMinus {f : ℝ → ℝ} {Im : Set ℝ} {m β Y d δ : ℝ} (haff : ∀ x ∈ Im, f x = m * x + β)
    (h : CMinus f Im Y d δ) : ∃ J, Chord (fun x => -gA f m x) (-dA m β Y d) δ J := by
  obtain ⟨K, hK, hmem, h0, hδ⟩ := h
  refine ⟨_, chord_of_preconnected (K := (fun P : ℝ × ℝ × ℝ => (P.2.1 + P.2.2, -P.2.2)) '' K)
    (hK.image _ (by fun_prop : Continuous fun P : ℝ × ℝ × ℝ => (P.2.1 + P.2.2, -P.2.2)).continuousOn)
    ?_ ?_ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hF, hs, ha, has⟩ := hmem P hP
    obtain ⟨h2, h3⟩ := euler_lower (haff _ ha) (haff _ has) hF
    exact ⟨by simp only; linarith, h2, h3⟩
  · obtain ⟨P, hP, e⟩ := h0; exact ⟨_, ⟨P, hP, rfl⟩, by simp [e]⟩
  · obtain ⟨P, hP, e⟩ := hδ; exact ⟨_, ⟨P, hP, rfl⟩, by simp [e]⟩

theorem dA_affine (m β Y d : ℝ) :
    dA m β Y d = (1 + m ^ 2)⁻¹ * d + (β - m * Y) / (1 + m ^ 2) := by
  unfold dA; field_simp; ring

/-- **Theorem A, assembled**: let `f` be continuous and affine (`f = m x + β`) on `I₋`, `δ > 0`, and `Y`
fixed. The classes `d` for which (C⁺) or (C⁻) holds with the left pair in `I₋` form a Lebesgue null set. -/
theorem theoremA {f : ℝ → ℝ} (hf : Continuous f) {Im : Set ℝ} {m β : ℝ} (haff : ∀ x ∈ Im, f x = m * x + β)
    {δ : ℝ} (hδ : 0 < δ) (Y : ℝ) :
    volume {d : ℝ | CPlus f Im Y d δ ∨ CMinus f Im Y d δ} = 0 := by
  have hm := (one_add_sq_pos m).ne'
  have hp : volume {d : ℝ | CPlus f Im Y d δ} = 0 := by
    have h0 := chord_levels_null (gA_continuous hf m) hδ {e | ∃ J, Chord (gA f m) e δ J} (fun _ h => h)
    apply measure_mono_null _ (affine_preimage_null (inv_ne_zero hm) (k := (β - m * Y) / (1 + m ^ 2)) h0)
    intro d hd
    simp only [mem_setOf_eq]
    rw [← dA_affine]; exact chord_of_CPlus haff hd
  have hn : volume {d : ℝ | CMinus f Im Y d δ} = 0 := by
    have h0 := chord_levels_null ((gA_continuous hf m).neg) hδ
      {e | ∃ J, Chord (fun x => -gA f m x) e δ J} (fun _ h => h)
    apply measure_mono_null _
      (affine_preimage_null (neg_ne_zero.2 (inv_ne_zero hm)) (k := -((β - m * Y) / (1 + m ^ 2))) h0)
    intro d hd
    simp only [mem_setOf_eq]
    rw [show -(1 + m ^ 2)⁻¹ * d + -((β - m * Y) / (1 + m ^ 2)) = -dA m β Y d by rw [dA_affine]; ring]
    exact chord_of_CMinus haff hd
  rw [setOf_or]; exact measure_union_null hp hn

/-- **Theorem A, chart form**: the continuum given in the chart `(p, u, v)` (`G f ![p,u,v] = (0, Y−d, Y+d)`,
tilt `v − u`, left pair `p − v, p − u ∈ I₋`) yields (C⁺) in the coordinates `(a, b, s) = (p − v, p + u, v − u)`. -/
theorem CPlus_of_chart {f : ℝ → ℝ} {Im : Set ℝ} {Y d δ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hK : IsPreconnected K)
    (hmem : ∀ P ∈ K, Gap.ParW95.G f ![P.1, P.2.1, P.2.2] = ![0, Y - d, Y + d] ∧ P.2.1 ≤ P.2.2 ∧
      P.1 - P.2.2 ∈ Im ∧ P.1 - P.2.1 ∈ Im)
    (h0 : ∃ P ∈ K, P.2.2 - P.2.1 = 0) (hδ : ∃ P ∈ K, P.2.2 - P.2.1 = δ) : CPlus f Im Y d δ := by
  refine ⟨(fun P : ℝ × ℝ × ℝ => (P.1 - P.2.2, P.1 + P.2.1, P.2.2 - P.2.1)) '' K,
    hK.image _ (by fun_prop : Continuous fun P : ℝ × ℝ × ℝ => (P.1 - P.2.2, P.1 + P.2.1, P.2.2 - P.2.1)).continuousOn,
    ?_, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hG, hle, ha, has⟩ := hmem P hP
    rw [classEq_iff, show (Y - d + (Y + d)) / 2 = Y by ring, show (Y + d - (Y - d)) / 2 = d by ring] at hG
    refine ⟨hG, by simp only; linarith, ha, ?_⟩
    simp only; rw [show P.1 - P.2.2 + (P.2.2 - P.2.1) = P.1 - P.2.1 by ring]; exact has
  · obtain ⟨P, hP, e⟩ := h0; exact ⟨_, ⟨P, hP, rfl⟩, e⟩
  · obtain ⟨P, hP, e⟩ := hδ; exact ⟨_, ⟨P, hP, rfl⟩, e⟩

/-- Known answer (the null set is not empty; "almost every" cannot be "every"): the mirror model with `φ = 0`
is affine (slope `0`) on `[a₀ − δ, a₀ + δ]` and has (C⁺) at its class `(b₀ − a₀, d)` with top tilt `2δ`. -/
theorem mirror_CPlus {f : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f (fun _ => 0) a₀ b₀ d δ) (hδ : 0 ≤ δ) :
    CPlus f (Icc (a₀ - δ) (a₀ + δ)) (b₀ - a₀) d (2 * δ) := by
  refine ⟨(fun t : ℝ => (a₀ - t, b₀ - t, 2 * t)) '' Icc 0 δ,
    isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => (a₀ - t, b₀ - t, 2 * t)).continuousOn,
    ?_, ⟨_, ⟨0, ⟨le_rfl, hδ⟩, rfl⟩, by simp⟩, ⟨_, ⟨δ, ⟨hδ, le_rfl⟩, rfl⟩, rfl⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨mirror_family_FE hM ht.1 ht.2, by simp only; linarith [ht.1], ⟨by simp only; linarith [ht.2],
    by simp only; linarith [ht.1]⟩, ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩⟩

theorem mirror_affine {f : ℝ → ℝ} {a₀ b₀ d δ : ℝ} (hM : Mirror f (fun _ => 0) a₀ b₀ d δ) :
    ∀ x ∈ Icc (a₀ - δ) (a₀ + δ), f x = 0 * x + 0 := by
  intro x hx
  rw [hM.near_a x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)]; ring

/-- A concrete continuous leaf: `f₀ = min (2|x − 3|) (max 0 (2x − 2))`, equal to `0` on `[−1, 1]` and to `2|x − 3|`
on `[2, 4]` (mirror model, `φ = 0`, `a₀ = 0`, `b₀ = 3`, `d = 0`, `δ = 1`). -/
noncomputable def f0 (x : ℝ) : ℝ := min (2 * |x - 3|) (max 0 (2 * x - 2))

theorem f0_continuous : Continuous f0 := by unfold f0; fun_prop

theorem f0_mirror : Mirror f0 (fun _ => 0) 0 3 0 1 where
  near_a x hx := by
    rw [sub_zero] at hx
    have h1 := abs_le.1 hx
    unfold f0
    rw [max_eq_left (by linarith), min_eq_right (by positivity)]
  near_b x hx := by
    have h1 := abs_le.1 hx
    unfold f0
    rw [max_eq_right (by linarith), min_eq_left (by
      rcases abs_cases (x - 3) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith)]
    ring

/-- Known answer for Theorem A on `f₀`: the class `(Y, d) = (3, 0)` has (C⁺) (top tilt `2`) with the left pair in
`[−1, 1]`, where `f₀` is affine; Theorem A says the set of such `d` is null — it contains `0`. -/
theorem f0_theoremA :
    CPlus f0 (Icc (-1) 1) 3 0 2 ∧ volume {d : ℝ | CPlus f0 (Icc (-1) 1) 3 d 2 ∨ CMinus f0 (Icc (-1) 1) 3 d 2} = 0 := by
  have h := mirror_CPlus f0_mirror (by norm_num)
  norm_num at h
  refine ⟨h, theoremA f0_continuous (m := 0) (β := 0) ?_ (by norm_num) 3⟩
  have := mirror_affine f0_mirror; norm_num at this; intro x hx; rw [this x (by linarith [hx.1]) hx.2]; ring

/-! ## (D) Mirror points -/

/-- If `f` is even about `x₀`, then `G ∘ ρ = σ ∘ G` with `ρ(p,u,v) = (2x₀ − p, v, u)`,
`σ(c₁,c₂,c₃) = (−c₁, c₃, c₂)`. -/
theorem G_mirror_equivariant {f : ℝ → ℝ} {x₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = f x) (p u v : ℝ) :
    Gap.ParW95.G f ![2 * x₀ - p, v, u] =
      ![-(Gap.ParW95.G f ![p, u, v] 0), Gap.ParW95.G f ![p, u, v] 2, Gap.ParW95.G f ![p, u, v] 1] := by
  have e : ∀ y, f (2 * x₀ - p + y) = f (p - y) := fun y => by
    rw [← hf (p - y)]; congr 1; ring
  have e' : ∀ y, f (2 * x₀ - p - y) = f (p + y) := fun y => by
    rw [← hf (p + y)]; congr 1; ring
  funext i
  fin_cases i <;> simp [Gap.ParW95.G, e, e'] <;> ring

/-- `G(x₀, u, u) = (0, 2u, 2u)` for `f` even about `x₀` (the symmetric squares; whatever `f` is otherwise). -/
theorem G_mirror_symmetric {f : ℝ → ℝ} {x₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = f x) (u : ℝ) :
    Gap.ParW95.G f ![x₀, u, u] = ![0, 2 * u, 2 * u] := by
  have e : f (x₀ - u) = f (x₀ + u) := by rw [← hf (x₀ + u)]; congr 1; ring
  rw [G_eq_iff, e]; refine ⟨by ring, by ring, by ring⟩

/-- `det ρ = det σ = 1` (linear parts; both are the matrix `diag(−1) ⊕ swap`). -/
theorem det_rho_sigma : Matrix.det !![(-1 : ℝ), 0, 0; 0, 0, 1; 0, 1, 0] = 1 := by
  simp [Matrix.det_fin_three]

/-- Negative case: for `f = x` (not even about any point) `G(0, u, u)` has `c₂ ≠ 2u` when `u ≠ 0`. -/
theorem G_symmetric_needs_even (u : ℝ) (hu : u ≠ 0) : Gap.ParW95.G (fun x => x) ![0, u, u] 1 ≠ 2 * u := by
  simp [Gap.ParW95.G]; intro h; apply hu; linarith

/-- **`f_a` is even about `1`**: if `h` is even about every odd integer, then each `x ↦ h(3ⁿ x)` is even
about `1`, hence so is every (formal) sum `Σ cₙ h(3ⁿ x)` (no summability is needed for the symmetry of `tsum`). -/
theorem pow3_even_about_one {h : ℝ → ℝ} (hh : ∀ k : ℤ, Odd k → ∀ x, h (k + x) = h (k - x)) (n : ℕ) (x : ℝ) :
    h (3 ^ n * (1 + x)) = h (3 ^ n * (1 - x)) := by
  have hodd : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide)
  have := hh (3 ^ n) hodd (3 ^ n * x)
  push_cast at this
  rw [mul_add, mul_sub, mul_one]; exact this

theorem tsum_even_about_one {h : ℝ → ℝ} (hh : ∀ k : ℤ, Odd k → ∀ x, h (k + x) = h (k - x)) (c : ℕ → ℝ) (x : ℝ) :
    ∑' n, c n * h (3 ^ n * (1 + x)) = ∑' n, c n * h (3 ^ n * (1 - x)) :=
  tsum_congr fun n => by rw [pow3_even_about_one hh n x]

/-- Known answer: `cos(π x)` is even about every integer, in particular every odd one. -/
theorem cos_even_about_int (k : ℤ) (x : ℝ) :
    Real.cos (Real.pi * (k + x)) = Real.cos (Real.pi * (k - x)) := by
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]; ring

/-- `tri₄` (period 4, slopes `±1`, `tri₄(0) = 0`, peak `1` at `x = 1`): `tri₄(x) = (2/π) arcsin(sin(πx/2))`. -/
noncomputable def tri4 (x : ℝ) : ℝ := 2 / Real.pi * Real.arcsin (Real.sin (Real.pi * x / 2))

/-- `tri₄` is even about every odd integer. -/
theorem tri4_even_odd (k : ℤ) (hk : Odd k) (x : ℝ) : tri4 (k + x) = tri4 (k - x) := by
  obtain ⟨j, rfl⟩ := hk
  unfold tri4
  have hc : Real.cos (Real.pi * ((2 * j + 1 : ℤ) : ℝ) / 2) = 0 := by
    rw [show Real.pi * ((2 * j + 1 : ℤ) : ℝ) / 2 = (j : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
      Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  rw [show Real.pi * (((2 * j + 1 : ℤ) : ℝ) + x) / 2 = Real.pi * ((2 * j + 1 : ℤ) : ℝ) / 2 + Real.pi * x / 2 by ring,
    show Real.pi * (((2 * j + 1 : ℤ) : ℝ) - x) / 2 = Real.pi * ((2 * j + 1 : ℤ) : ℝ) / 2 - Real.pi * x / 2 by ring,
    Real.sin_add, Real.sin_sub, hc]
  ring_nf

theorem tri4_known : tri4 0 = 0 ∧ tri4 1 = 1 := by
  unfold tri4
  refine ⟨by simp, ?_⟩
  rw [show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.arcsin_one]
  field_simp [Real.pi_ne_zero]

/-- **`f_a = Σ aⁿ tri₄(3ⁿ x)` is even about `1`**, for every `a`. -/
theorem fa_even_about_one (a x : ℝ) :
    ∑' n : ℕ, a ^ n * tri4 (3 ^ n * (1 + x)) = ∑' n : ℕ, a ^ n * tri4 (3 ^ n * (1 - x)) :=
  tsum_even_about_one tri4_even_odd (fun n => a ^ n) x

/-- Negative case: `tri₄` is not even about `0` (it is odd there): `tri₄(1) = 1 ≠ −1 = tri₄(−1)`. -/
theorem tri4_not_even_zero : tri4 (0 + 1) ≠ tri4 (0 - 1) := by
  have h1 : tri4 (0 - 1) = -tri4 1 := by
    unfold tri4; rw [show Real.pi * (0 - 1) / 2 = -(Real.pi * 1 / 2) by ring, Real.sin_neg, Real.arcsin_neg]; ring
  rw [zero_add, h1, tri4_known.2]; norm_num

/-! ## (D) The constants of Prop 6.1 and Prop 6.2 -/

/-- `γ₁(λ) := ½ log[(1+λ)²(1+λ²)/((1+λ)²+λ²)]`. -/
noncomputable def gamma1 (l : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + l) ^ 2 * (1 + l ^ 2) / ((1 + l) ^ 2 + l ^ 2))

/-- The ratio inside `γ₁` is `1 + λ³(2+λ)/((1+λ)²+λ²)`. -/
theorem gamma1_ratio (l : ℝ) (hl : 0 ≤ l) :
    (1 + l) ^ 2 * (1 + l ^ 2) / ((1 + l) ^ 2 + l ^ 2) = 1 + l ^ 3 * (2 + l) / ((1 + l) ^ 2 + l ^ 2) := by
  have : 0 < (1 + l) ^ 2 + l ^ 2 := by positivity
  field_simp; ring

/-- **Prop 6.2: `0 < γ₁(λ) ≤ λ³` for `λ > 0`.** -/
theorem gamma1_bounds {l : ℝ} (hl : 0 < l) : 0 < gamma1 l ∧ gamma1 l ≤ l ^ 3 := by
  have hD : 0 < (1 + l) ^ 2 + l ^ 2 := by positivity
  have hq : 0 < l ^ 3 * (2 + l) / ((1 + l) ^ 2 + l ^ 2) := by positivity
  unfold gamma1
  rw [gamma1_ratio l hl.le]
  constructor
  · have := Real.log_pos (show (1 : ℝ) < 1 + l ^ 3 * (2 + l) / ((1 + l) ^ 2 + l ^ 2) by linarith)
    positivity
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + l ^ 3 * (2 + l) / ((1 + l) ^ 2 + l ^ 2) by linarith)
    have h2 : l ^ 3 * (2 + l) / ((1 + l) ^ 2 + l ^ 2) ≤ 2 * l ^ 3 := by
      rw [div_le_iff₀ hD]; nlinarith [pow_pos hl 3, pow_pos hl 4, pow_pos hl 5]
    linarith

/-- Known answer: `γ₁(1) = ½ log(8/5)`. -/
theorem gamma1_one : gamma1 1 = (1 / 2) * Real.log (8 / 5) := by
  unfold gamma1; norm_num

/-- **`arctan λ − arctan(λ/(1+λ)) = arctan(λ²/(1+λ+λ²))`** for `λ ≥ 0`. -/
theorem arctan_gap_eq {l : ℝ} (hl : 0 ≤ l) :
    Real.arctan l - Real.arctan (l / (1 + l)) = Real.arctan (l ^ 2 / (1 + l + l ^ 2)) := by
  have h1 : 0 < 1 + l := by linarith
  have h2 : 0 < 1 + l + l ^ 2 := by positivity
  have hxy : l / (1 + l) * (l ^ 2 / (1 + l + l ^ 2)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]; nlinarith [sq_nonneg l, pow_nonneg hl 3]
  have := Real.arctan_add hxy
  have e : (l / (1 + l) + l ^ 2 / (1 + l + l ^ 2)) / (1 - l / (1 + l) * (l ^ 2 / (1 + l + l ^ 2))) = l := by
    have h3 : (1 + l) * (1 + l + l ^ 2) - l * l ^ 2 ≠ 0 := by nlinarith
    rw [div_eq_iff (sub_pos.2 hxy).ne']
    field_simp; ring
  rw [e] at this; linarith

/-- **`0 < ψ − ψ′ ≤ λ²`** (`ψ = arctan λ`, `ψ′ = arctan(λ/(1+λ))`, `λ > 0`). -/
theorem arctan_gap_bounds {l : ℝ} (hl : 0 < l) :
    0 < Real.arctan l - Real.arctan (l / (1 + l)) ∧ Real.arctan l - Real.arctan (l / (1 + l)) ≤ l ^ 2 := by
  rw [arctan_gap_eq hl.le]
  have h2 : 0 < 1 + l + l ^ 2 := by positivity
  have hy : 0 < l ^ 2 / (1 + l + l ^ 2) := by positivity
  refine ⟨Real.arctan_pos.2 hy, (Real.arctan_le_self hy.le).trans ?_⟩
  rw [div_le_iff₀ h2]; nlinarith [pow_pos hl 3, pow_pos hl 4]

/-- **`κ_Σ(λ) = λ³ + ω_p(λ²)`**: with `c₁ = γ₁(λ) − [P(θ; ψ) − P(θ; ψ′)]`, `P(θ; t) = p(θ+t) − p(θ)`, and
`ω` a monotone modulus of continuity of `p`, `|c₁| ≤ λ³ + ω(λ²)`. -/
theorem kappaSigma_bound {p ω : ℝ → ℝ} (hω : Monotone ω) (hp : ∀ x y, |p x - p y| ≤ ω |x - y|)
    {l θ : ℝ} (hl : 0 < l) :
    |gamma1 l - ((p (θ + Real.arctan l) - p θ) - (p (θ + Real.arctan (l / (1 + l))) - p θ))| ≤
      l ^ 3 + ω (l ^ 2) := by
  obtain ⟨g0, g1⟩ := gamma1_bounds hl
  obtain ⟨a0, a1⟩ := arctan_gap_bounds hl
  have hP := hp (θ + Real.arctan l) (θ + Real.arctan (l / (1 + l)))
  rw [show θ + Real.arctan l - (θ + Real.arctan (l / (1 + l))) = Real.arctan l - Real.arctan (l / (1 + l)) by ring,
    abs_of_pos a0] at hP
  have hm := hω a1
  rw [show (p (θ + Real.arctan l) - p θ) - (p (θ + Real.arctan (l / (1 + l))) - p θ) =
    p (θ + Real.arctan l) - p (θ + Real.arctan (l / (1 + l))) by ring]
  calc _ ≤ |gamma1 l| + |p (θ + Real.arctan l) - p (θ + Real.arctan (l / (1 + l)))| := abs_sub _ _
    _ ≤ l ^ 3 + ω (l ^ 2) := by rw [abs_of_pos g0]; linarith

/-- **Prop 6.1, the displacement**: for `‖w‖ ≤ λ ≤ 1`, `‖z₀ e^w − z₀ (1 + w)‖ ≤ ‖z₀‖ λ²` (Mathlib's
`‖e^w − 1 − w‖ ≤ ‖w‖²`). -/
theorem coil_displacement (z₀ w : ℂ) {l : ℝ} (hw : ‖w‖ ≤ l) (hl : l ≤ 1) :
    ‖z₀ * Complex.exp w - z₀ * (1 + w)‖ ≤ ‖z₀‖ * l ^ 2 := by
  rw [show z₀ * Complex.exp w - z₀ * (1 + w) = z₀ * (Complex.exp w - 1 - w) by ring, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (hw.trans hl)
    _ ≤ l ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2

/-- **Prop 6.1, the margin**: the comparison of the corner maps loses `8 ×` the displacement. With the similarity margin `‖z₀‖ m` and
displacement `‖z₀‖ λ²`, the remaining margin is `(m − 8λ²)‖z₀‖`, positive iff `m > 8λ²` (`z₀ ≠ 0`). -/
theorem coil_margin {m l : ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) :
    ‖z₀‖ * m - 8 * (‖z₀‖ * l ^ 2) = (m - 8 * l ^ 2) * ‖z₀‖ ∧
      (0 < (m - 8 * l ^ 2) * ‖z₀‖ ↔ 8 * l ^ 2 < m) := by
  have hn : 0 < ‖z₀‖ := norm_pos_iff.2 hz
  refine ⟨by ring, ⟨fun h => ?_, fun h => mul_pos (by linarith) hn⟩⟩
  have := (pos_iff_pos_of_mul_pos h).2 hn; linarith

/-- Negative case (`λ ≤ 1` is needed for the quadratic bound): at `w = 4`, `|e⁴ − 1 − 4| > 4²`. -/
theorem exp_quadratic_fails : (4 : ℝ) ^ 2 < Real.exp 4 - 1 - 4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith : (2.7 : ℝ) ≤ Real.exp 1) 4]

/-- Negative case (the `λ³` term of `κ_Σ` cannot be dropped): for constant `p` (`ω = 0`) `c₁ = γ₁(λ) > 0`. -/
theorem kappaSigma_needs_cube {l : ℝ} (hl : 0 < l) (θ : ℝ) :
    ¬ |gamma1 l - (((fun _ : ℝ => (0 : ℝ)) (θ + Real.arctan l) - 0) -
        ((fun _ : ℝ => (0 : ℝ)) (θ + Real.arctan (l / (1 + l))) - 0))| ≤ 0 := by
  have := (gamma1_bounds hl).1
  simp only [sub_zero, abs_of_pos this]; linarith

/-! ## Axioms -/

#print axioms FE_affine_iff
#print axioms euler_of_FE
#print axioms euler_lower
#print axioms euler_mirror_known
#print axioms FE_parabola_example
#print axioms FE_parabola_not_affine
#print axioms FE_dual
#print axioms FE_I'
#print axioms G_perturb
#print axioms G_perturb_sharp
#print axioms chord_of_preconnected
#print axioms chord_prog
#print axioms chord_final
#print axioms chord_top_lt_bot
#print axioms chord_shape
#print axioms countable_preconnected_subsingleton
#print axioms good_null
#print axioms chord_levels_null
#print axioms chord_known
#print axioms chord_step
#print axioms chord_step_not_final
#print axioms chord_delta_zero
#print axioms chord_delta_zero_not_null
#print axioms affine_preimage_null
#print axioms gA_continuous
#print axioms chord_of_CPlus
#print axioms chord_of_CMinus
#print axioms dA_affine
#print axioms theoremA
#print axioms CPlus_of_chart
#print axioms mirror_CPlus
#print axioms mirror_affine
#print axioms f0_continuous
#print axioms f0_mirror
#print axioms f0_theoremA
#print axioms G_mirror_equivariant
#print axioms G_mirror_symmetric
#print axioms det_rho_sigma
#print axioms G_symmetric_needs_even
#print axioms pow3_even_about_one
#print axioms tsum_even_about_one
#print axioms cos_even_about_int
#print axioms gamma1_ratio
#print axioms gamma1_bounds
#print axioms gamma1_one
#print axioms arctan_gap_eq
#print axioms arctan_gap_bounds
#print axioms kappaSigma_bound
#print axioms coil_displacement
#print axioms coil_margin
#print axioms exp_quadratic_fails
#print axioms kappaSigma_needs_cube
#print axioms tri4_even_odd
#print axioms tri4_known
#print axioms fa_even_about_one
#print axioms tri4_not_even_zero

end Gap.ParW98
