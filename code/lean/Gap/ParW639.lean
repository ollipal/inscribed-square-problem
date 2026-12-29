import Gap.ParW618
import Gap.ParW632
import Gap.ParW633
import Gap.ParW638

/-!
# ParW639: no crossed rectangle of one kind ⟹ one-sided slopes at one corner

Paper: "Foliations of the plane without stable squares", Section 10, theorem `theorem3`; compare Proposition 7.1.

**In plain words** (`theorem3`). `O` is a non-empty open set of squares, and near each corner of each of them there is a `C⁰` foliation, given by a label (`IsLabel`); the four need not come from one foliation. If `O` contains no crossed rectangle of ONE kind `{jk}` (`ParW618.Crossed`), then there is a corner `i` of a square of `O` and a disc about it on which the leaves are graphs over one direction, with chord slopes bounded on one side (`OneSidedAt`). No hypothesis on inscribed squares, no regularity.

**The steps.** Suppose no corner has one-sided slopes.
* `Reg`: the setting in the coordinates `x`, `y`: the corners are multiples of `x`, `y`, `x - y`, `μx + νy`. Sides: `μ = 2`, `ν = -1`; diagonals: `μ = ν = 1/2`.
* `two_frames`: with bundles at the corners `x`, `y`: on two fixed leaves the labels at the two other corners are equal at the same pairs of points.
* **`step`**, `four_bundles`: bundles in one direction at all four corners of one square.
* **`finish`**: either one sign vector does not occur for squares with one common corner (`OneCorner`; then `ParW633` gives Lipschitz leaves), or `μ = 2` and `ParW632.bundle_side` gives one-sided slopes.
* **`chain`**: `ParW636.lemma1`, `ParW637.lemma3`, `ParW638.lemma5`, `lemma6`, then the above. `squares`, `theorem3`: back to squares.

**The third corner.** By `two_frames` equal labels at the third corner stay equal when the two bundles are shifted against each other with the fourth corner fixed; by `ParW635.lemma2` the third corner fills a disc; so `ParW637.bun_of_shift` applies there.


`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW639

open Set Filter Topology Metric Complex
open Gap.ParW615 (UpAlong cr cr_le cr_dec cr_cont cr_cont')
open Gap.ParW613 (LipAt NoExt)
open Gap.ParW617 (IsLabel)
open Gap.ParW591 (sq)
open Gap.ParW616 (sq_cont tietze)
open Gap.ParW618 (G Gc G1 G2 G3 L kind Crossed)
open Gap.ParW630 (SlopeLe SlopeGe OneSided)
open Gap.ParW635 Gap.ParW636 Gap.ParW637 Gap.ParW638
open scoped RealInnerProductSpace Pointwise

variable {F A B D C : ℂ → ℝ} {n : ℂ} {α β μ ν σ : ℝ} {UA UB : Set ℂ}

/-- **The setting:** four labels, the corners are `x`, `y`, `αx + βy`, `μx + νy`; no crossed rectangle; at none of the corners one-sided slopes. -/
structure Reg (A B D C : ℂ → ℝ) (α β μ ν σ : ℝ) (UA UB : Set ℂ) : Prop where
  oA : IsOpen UA
  oB : IsOpen UB
  cA : Continuous A
  cB : Continuous B
  cD : Continuous D
  cC : Continuous C
  lA : ∀ x ∈ UA, IsLabel A x
  lB : ∀ y ∈ UB, IsLabel B y
  eD : ∀ x ∈ UA, ∀ y ∈ UB, ¬ IsLocalExtr D (α * x + β * y)
  eC : ∀ x ∈ UA, ∀ y ∈ UB, ¬ IsLocalExtr C (μ * x + ν * y)
  sA : ∀ x ∈ UA, ¬ OneSidedAt A x
  sB : ∀ y ∈ UB, ¬ OneSidedAt B y
  sD : ∀ x ∈ UA, ∀ y ∈ UB, ¬ OneSidedAt D (α * x + β * y)
  sC : ∀ x ∈ UA, ∀ y ∈ UB, ¬ OneSidedAt C (μ * x + ν * y)
  σ0 : σ ≠ 0
  nc : NC A B D C α β μ ν σ UA UB

lemma Reg.symm (h : Reg A B D C α β μ ν σ UA UB) : Reg A B C D μ ν α β σ UA UB :=
  ⟨h.oA, h.oB, h.cA, h.cB, h.cC, h.cD, h.lA, h.lB, h.eC, h.eD, h.sA, h.sB, h.sC, h.sD, h.σ0, h.nc.symm⟩

/-- A bundle near the point `x`. -/
def BunAt (F : ℂ → ℝ) (n x : ℂ) : Prop := ∃ δ ε f, Bun F n ⟪x, n⟫ ⟪x, I * n⟫ δ ε f

lemma BunAt.near (n1 : ‖n‖ = 1) {x : ℂ} (h : BunAt F n x) : ∀ᶠ z in 𝓝 x, BunAt F n z := by
  obtain ⟨δ, ε, f, h⟩ := h
  have hn : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  have := h.pos
  filter_upwards [ball_mem_nhds x (show 0 < δ / 2 by positivity)] with z hz
  have h1 := (le_unit (x := z - x) n1).trans_lt (mem_ball_iff_norm.1 hz)
  have h2 := (le_unit (x := z - x) hn).trans_lt (mem_ball_iff_norm.1 hz)
  rw [inner_sub_left] at h1 h2
  exact ⟨δ / 2, ε, f, h.sub (by positivity) (by linarith) (by linarith)⟩

/-- A bundle inside a given neighbourhood. -/
lemma BunAt.shrink (n1 : ‖n‖ = 1) {x : ℂ} (h : BunAt F n x) {U : Set ℂ} (hU : U ∈ 𝓝 x) :
    ∃ δ ε f, Bun F n ⟪x, n⟫ ⟪x, I * n⟫ δ ε f ∧ ∀ u v, |u - ⟪x, n⟫| < δ → |v - ⟪x, I * n⟫| < δ → pt n u v ∈ U := by
  obtain ⟨δ, ε, f, h⟩ := h
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hU
  have := h.pos
  refine ⟨min δ (r / 2), ε, f, h.sub (by positivity) (by simp) (by simp), fun u v hu hv => hr ?_⟩
  rw [mem_ball_iff_norm]
  conv_lhs => rw [← pt_self n1 x, pt_sub]
  linarith [pt_norm n1 (u - ⟪x, n⟫) (v - ⟪x, I * n⟫), hu.trans_le (min_le_right _ _), hv.trans_le (min_le_right _ _)]

/-- The point over `s` on the leaf `a`. -/
noncomputable def xx (n : ℂ) (f : ℝ → ℝ) (c s a : ℝ) : ℂ := pt n s (f s + c + a)

lemma xx_shift (f : ℝ → ℝ) (c s a b : ℝ) : xx n f c s (a + b) = xx n f c s a + b • (I * n) := by unfold xx; rw [pt_shift]; ring_nf

section frame
variable {s₀ v₀ δ ε : ℝ} {f : ℝ → ℝ}

lemma xx_near (h : Bun F n s₀ v₀ δ ε f) {U : Set ℂ} (hU : U ∈ 𝓝 (pt n s₀ v₀)) : ∃ d > 0, d ≤ δ ∧ ∀ s a, |s - s₀| < d → |a| < d → xx n f (v₀ - f s₀) s a ∈ U := by
  have cf : ContinuousAt f s₀ := h.cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h.pos))
  have c : ContinuousAt (fun p : ℝ × ℝ => xx n f (v₀ - f s₀) p.1 p.2) (s₀, 0) := by
    have c1 : ContinuousAt (fun p : ℝ × ℝ => f p.1) (s₀, 0) := cf.comp (f := Prod.fst) continuousAt_fst
    exact ContinuousAt.comp (g := fun p : ℝ × ℝ => pt n p.1 p.2) (f := fun p : ℝ × ℝ => (p.1, f p.1 + (v₀ - f s₀) + p.2)) (pt_cont n).continuousAt (continuousAt_fst.prodMk ((c1.add continuousAt_const).add continuousAt_snd))
  have e : xx n f (v₀ - f s₀) s₀ 0 = pt n s₀ v₀ := by unfold xx; ring_nf
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 (c.eventually (show ∀ᶠ z in 𝓝 (xx n f (v₀ - f s₀) s₀ 0), z ∈ U by rw [e]; exact hU))
  have := h.pos
  refine ⟨min d δ, by positivity, min_le_right _ _, fun s a hs ha => hd (y := (s, a)) ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  exact max_lt (hs.trans_le (min_le_left _ _)) (ha.trans_le (min_le_left _ _))

lemma xx_onto (h : Bun F n s₀ v₀ δ ε f) (n1 : ‖n‖ = 1) {d : ℝ} (d0 : 0 < d) : ∃ O, IsOpen O ∧ pt n s₀ v₀ ∈ O ∧ ∀ x ∈ O, ∃ s a, |s - s₀| < d ∧ |a| < d ∧ x = xx n f (v₀ - f s₀) s a := by
  have cf : ContinuousAt f s₀ := h.cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h.pos))
  have i1 : Tendsto (fun x : ℂ => ⟪x, n⟫) (𝓝 (pt n s₀ v₀)) (𝓝 s₀) := Continuous.tendsto' (by fun_prop) _ _ (pt_n n1 _ _)
  have i2 : Tendsto (fun x : ℂ => ⟪x, I * n⟫) (𝓝 (pt n s₀ v₀)) (𝓝 v₀) := Continuous.tendsto' (by fun_prop) _ _ (pt_h n1 _ _)
  have t1 : Tendsto (fun x : ℂ => |⟪x, n⟫ - s₀|) (𝓝 (pt n s₀ v₀)) (𝓝 0) := by simpa using (i1.sub_const s₀).abs
  have t2 : Tendsto (fun x : ℂ => |⟪x, I * n⟫ - (f ⟪x, n⟫ + (v₀ - f s₀))|) (𝓝 (pt n s₀ v₀)) (𝓝 0) := by
    have := (i2.sub ((cf.tendsto.comp i1).add_const (v₀ - f s₀))).abs
    simpa using this
  obtain ⟨O, hO, oO, xO⟩ := _root_.mem_nhds_iff.1 ((t1.eventually (gt_mem_nhds d0)).and (t2.eventually (gt_mem_nhds d0)))
  exact ⟨O, oO, xO, fun x hx => ⟨_, _, (hO hx).1, (hO hx).2, by unfold xx; rw [add_sub_cancel, pt_self n1]⟩⟩

lemma xx_mem (n1 : ‖n‖ = 1) {c s a : ℝ} (h : ∀ x, x = xx n f c s a → |⟪x, n⟫ - s₀| < δ ∧ |⟪x, I * n⟫ - v₀| < δ) : |s - s₀| < δ ∧ |f s + c + a - v₀| < δ := by
  have := h _ rfl; unfold xx at this; rwa [pt_n n1, pt_h n1] at this

/-- `f` has chords of one slope. -/
lemma slope_of_par (n1 : ‖n‖ = 1) {a b : ℝ} (ab : a < b) {d : ℂ} (d0 : d ≠ 0) (h : ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, cr (pt n (u' - u) (f u' - f u)) d = 0) : ∃ C, SlopeLe f C a b := by
  have e : ∀ x y : ℝ, cr (pt n x y) d = x * ⟪d, I * n⟫ - y * ⟪d, n⟫ := fun x y => by simp [pt, cr, Complex.inner]; ring
  simp only [e] at h
  have dn : ⟪d, n⟫ ≠ 0 := fun h0 => by
    have h1 := h a ⟨le_rfl, ab.le⟩ b ⟨ab.le, le_rfl⟩
    rw [h0, mul_zero, sub_zero] at h1
    have h2 : ⟪d, I * n⟫ = 0 := (mul_eq_zero.1 h1).resolve_left (by linarith)
    exact d0 (by rw [← pt_self n1 d, h0, h2]; simp [pt])
  refine ⟨⟪d, I * n⟫ / ⟪d, n⟫, fun x hx y hy _ => le_of_eq ?_⟩
  have := h x hx y hy
  field_simp; linarith

/-- No straight piece of a plaque parallel to a segment `d`, if `f` has no one-sided slopes. -/
lemma no_par (n1 : ‖n‖ = 1) (h : Bun F n s₀ v₀ δ ε f) (nO : ∀ a b, a < b → s₀ - δ ≤ a → b ≤ s₀ + δ → ¬ OneSided f a b) {q : ℝ → ℝ → ℂ} {k : ℂ → ℝ} {U : Set ℂ} {a₀ ρ c : ℝ} (hA : Chart F q k U a₀ ρ)
    (hU : ∀ x ∈ U, |⟪x, n⟫ - s₀| < δ ∧ |⟪x, I * n⟫ - v₀| < δ) (hc : |c - a₀| < ρ) {s₁ s₂ : ℝ} (h1 : |s₁| < 1) (h2 : |s₂| < 1) (l : s₁ < s₂) {d : ℂ} (d0 : d ≠ 0)
    (H : ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, cr (q s' c - q s c) d = 0) : False := by
  have cq : Continuous fun s => q s c := hA.cont.comp (by fun_prop : Continuous fun s : ℝ => (s, c))
  have m : ∀ s ∈ Icc s₁ s₂, |s| < 1 := fun s hs => by rw [abs_lt] at *; constructor <;> linarith [hs.1, hs.2]
  have g : ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, ⟪q s c, I * n⟫ - f ⟪q s c, n⟫ = ⟪q s' c, I * n⟫ - f ⟪q s' c, n⟫ := fun s hs s' hs' => by
    obtain ⟨a1, -, a3⟩ := hA.lab s c (m s hs) hc
    obtain ⟨b1, -, b3⟩ := hA.lab s' c (m s' hs') hc
    exact (h.eq (hU _ a3).1 (hU _ a3).2 (hU _ b3).1 (hU _ b3).2).1 (by rw [pt_self n1, pt_self n1, a1, b1])
  have e1 : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, l.le⟩
  have e2 : s₂ ∈ Icc s₁ s₂ := ⟨l.le, le_rfl⟩
  have une : ⟪q s₁ c, n⟫ ≠ ⟪q s₂ c, n⟫ := fun e => by
    have := g _ e1 _ e2; rw [e] at this
    refine l.ne (hA.inj h1 h2 hc ?_)
    rw [← pt_self n1 (q s₁ c), ← pt_self n1 (q s₂ c), e, show ⟪q s₁ c, I * n⟫ = ⟪q s₂ c, I * n⟫ by linarith]
  have ab : min ⟪q s₁ c, n⟫ ⟪q s₂ c, n⟫ < max ⟪q s₁ c, n⟫ ⟪q s₂ c, n⟫ := min_lt_max.2 une
  have onto : ∀ u ∈ Icc (min ⟪q s₁ c, n⟫ ⟪q s₂ c, n⟫) (max ⟪q s₁ c, n⟫ ⟪q s₂ c, n⟫), ∃ s ∈ Icc s₁ s₂, ⟪q s c, n⟫ = u := fun u hu => by
    have := intermediate_value_uIcc (a := s₁) (b := s₂) (f := fun s => ⟪q s c, n⟫) (by fun_prop) hu
    rwa [uIcc_of_le l.le] at this
  have b1 := abs_lt.1 (hU _ (hA.lab s₁ c h1 hc).2.2).1
  have b2 := abs_lt.1 (hU _ (hA.lab s₂ c h2 hc).2.2).1
  refine nO _ _ ab (le_min (by linarith) (by linarith)) (max_le (by linarith) (by linarith)) (.inl (slope_of_par n1 ab d0 fun u hu u' hu' => ?_))
  obtain ⟨s, hs, rfl⟩ := onto u hu
  obtain ⟨s', hs', rfl⟩ := onto u' hu'
  have := H s hs s' hs'
  rw [← pt_self n1 (q s c), ← pt_self n1 (q s' c), pt_sub] at this
  rwa [show f ⟪q s' c, n⟫ - f ⟪q s c, n⟫ = ⟪q s' c, I * n⟫ - ⟪q s c, I * n⟫ by linarith [g s hs s' hs']]
end frame

/-- One corner in bundle coordinates about `x₁`: the points are `xx n f c s a`, `a` the leaf, `s` the place. -/
structure Fr (F : ℂ → ℝ) (n x₁ : ℂ) (U : Set ℂ) (f : ℝ → ℝ) (c d ε : ℝ) : Prop where
  pos : 0 < d
  sgn : ε = 1 ∨ ε = -1
  cont : ContinuousOn f (ball ⟪x₁, n⟫ d)
  base : f ⟪x₁, n⟫ + c = ⟪x₁, I * n⟫
  mem : ∀ s a, |s - ⟪x₁, n⟫| < d → |a| < d → xx n f c s a ∈ U
  lt : ∀ s a s' a', |s - ⟪x₁, n⟫| < d → |a| < d → |s' - ⟪x₁, n⟫| < d → |a'| < d → (a < a' ↔ ε * F (xx n f c s a) < ε * F (xx n f c s' a'))
  onto : ∃ O, IsOpen O ∧ x₁ ∈ O ∧ ∀ x ∈ O, ∃ s a, |s - ⟪x₁, n⟫| < d ∧ |a| < d ∧ x = xx n f c s a
  slope : ∀ a b, a < b → ⟪x₁, n⟫ - d ≤ a → b ≤ ⟪x₁, n⟫ + d → ¬ OneSided f a b

lemma Fr.eq {x₁ : ℂ} {U : Set ℂ} {f : ℝ → ℝ} {c d ε : ℝ} (h : Fr F n x₁ U f c d ε) {s s' a : ℝ} (hs : |s - ⟪x₁, n⟫| < d) (ha : |a| < d) (hs' : |s' - ⟪x₁, n⟫| < d) : F (xx n f c s a) = F (xx n f c s' a) := by
  have e0 : ε ≠ 0 := by rcases h.sgn with h | h <;> rw [h] <;> norm_num
  exact mul_left_cancel₀ e0 (le_antisymm (not_lt.1 fun k => ((h.lt _ _ _ _ hs' ha hs ha).2 k).false) (not_lt.1 fun k => ((h.lt _ _ _ _ hs ha hs' ha).2 k).false))

lemma Fr.small {x₁ : ℂ} {U : Set ℂ} {f : ℝ → ℝ} {c d ε d' : ℝ} (h : Fr F n x₁ U f c d ε) (n1 : ‖n‖ = 1) (d0 : 0 < d') (dd : d' ≤ d) : Fr F n x₁ U f c d' ε := by
  refine ⟨d0, h.sgn, h.cont.mono (ball_subset_ball dd), h.base, fun s a hs ha => h.mem s a (by linarith) (by linarith), fun s a s' a' h1 h2 h3 h4 => h.lt s a s' a' (by linarith) (by linarith) (by linarith) (by linarith), ?_,
    fun a b ab h1 h2 => h.slope a b ab (by linarith) (by linarith)⟩
  obtain ⟨O, oO, xO, hO⟩ := h.onto
  have cf : ContinuousAt f ⟪x₁, n⟫ := h.cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h.pos))
  have i1 : Tendsto (fun x : ℂ => ⟪x, n⟫) (𝓝 x₁) (𝓝 ⟪x₁, n⟫) := Continuous.tendsto (by fun_prop) _
  have i2 : Tendsto (fun x : ℂ => ⟪x, I * n⟫) (𝓝 x₁) (𝓝 ⟪x₁, I * n⟫) := Continuous.tendsto (by fun_prop) _
  have t1 : Tendsto (fun x : ℂ => |⟪x, n⟫ - ⟪x₁, n⟫|) (𝓝 x₁) (𝓝 0) := by simpa using (i1.sub_const ⟪x₁, n⟫).abs
  have t2 : Tendsto (fun x : ℂ => |⟪x, I * n⟫ - (f ⟪x, n⟫ + c)|) (𝓝 x₁) (𝓝 0) := by
    have := (i2.sub ((cf.tendsto.comp i1).add_const c)).abs
    rwa [h.base, sub_self, abs_zero] at this
  obtain ⟨O', hO', oO', xO'⟩ := _root_.mem_nhds_iff.1 ((t1.eventually (gt_mem_nhds d0)).and (t2.eventually (gt_mem_nhds d0)))
  exact ⟨O', oO', xO', fun x hx => ⟨_, _, (hO' hx).1, (hO' hx).2, by unfold xx; rw [add_sub_cancel, pt_self n1]⟩⟩

/-- **Two corners in bundle coordinates.** On two fixed leaves the labels at the two other corners are equal at the same pairs. -/
theorem two_frames (R : Reg A B D C α β μ ν σ UA UB) (n1 : ‖n‖ = 1) (α0 : α ≠ 0) (β0 : β ≠ 0) (μ0 : μ ≠ 0) (ν0 : ν ≠ 0) {x₁ y₁ : ℂ} (hx : x₁ ∈ UA) (hy : y₁ ∈ UB) (bA : BunAt A n x₁) (bB : BunAt B n y₁)
    {UA' UB' : Set ℂ} (hA' : UA' ∈ 𝓝 x₁) (hB' : UB' ∈ 𝓝 y₁) : ∃ f g c c' d ε ε', Fr A n x₁ (UA ∩ UA') f c d ε ∧ Fr B n y₁ (UB ∩ UB') g c' d ε' ∧
      ∀ s s' r r' a b, |s - ⟪x₁, n⟫| < d → |s' - ⟪x₁, n⟫| < d → |r - ⟪y₁, n⟫| < d → |r' - ⟪y₁, n⟫| < d → |a| < d → |b| < d →
        (D (α * xx n f c s a + β * xx n g c' r b) = D (α * xx n f c s' a + β * xx n g c' r' b) ↔ C (μ * xx n f c s a + ν * xx n g c' r b) = C (μ * xx n f c s' a + ν * xx n g c' r' b)) := by
  have hn : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  -- one corner
  have one : ∀ {F : ℂ → ℝ} {U U' : Set ℂ} {x : ℂ}, IsOpen U → x ∈ U → U' ∈ 𝓝 x → IsLabel F x → (∀ z ∈ U, ¬ OneSidedAt F z) → BunAt F n x → ∃ f c d ε, Fr F n x (U ∩ U') f c d ε ∧
      ∃ q k V a₀ ρ, Chart F q k V a₀ ρ ∧ V ⊆ U ∧ (∀ s a, |s - ⟪x, n⟫| < d → |a| < d → xx n f c s a ∈ V) ∧ ∀ c, |c - a₀| < ρ → ∀ s₁ s₂, |s₁| < 1 → |s₂| < 1 → s₁ < s₂ → ∀ z : ℂ, z ≠ 0 → (∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, cr (q s' c - q s c) z = 0) → False := by
    intro F U U' x oU hx hU' l s b
    obtain ⟨δ, ε, f, b, hb⟩ := b.shrink n1 (oU.mem_nhds hx)
    have nO : ∀ a b, a < b → ⟪x, n⟫ - δ ≤ a → b ≤ ⟪x, n⟫ + δ → ¬ OneSided f a b := fun a a' h1 h2 h3 h4 => by
      obtain ⟨u, u1, u2⟩ := b.oneSided n1 h1 h2 h3 h4
      exact s _ (hb _ _ u1 (by rw [sub_self, abs_zero]; exact b.pos)) u2
    have bx : {z : ℂ | |⟪z, n⟫ - ⟪x, n⟫| < δ ∧ |⟪z, I * n⟫ - ⟪x, I * n⟫| < δ} ∈ 𝓝 x := by
      have := b.pos
      exact (evlt (by fun_prop) continuous_const (by simpa using b.pos)).and (evlt (by fun_prop) continuous_const (by simpa using b.pos))
    obtain ⟨q, k, V, ρ, hC, xV, hV⟩ := l.chart (inter_mem (inter_mem (oU.mem_nhds hx) hU') bx)
    obtain ⟨d, d0, dδ, hd⟩ := xx_near b (U := V) (by rw [pt_self n1]; exact hC.op.mem_nhds xV)
    refine ⟨f, _, d, ε, ⟨d0, b.sgn, b.cont.mono (ball_subset_ball dδ), by ring, fun s a hs ha => (hV (hd s a hs ha)).1, fun s a s' a' h1 h2 h3 h4 => ?_, ?_, fun a b' h1 h2 h3 => nO a b' h1 (by linarith) (by linarith)⟩, q, k, V, _, ρ, hC, fun z hz => (hV hz).1.1, hd, fun c hc s₁ s₂ h1 h2 h3 z z0 H => ?_⟩
    · have k1 := (hV (hd s a h1 h2)).2
      have k2 := (hV (hd s' a' h3 h4)).2
      unfold xx at k1 k2 ⊢
      rw [mem_ofPred_eq, pt_n n1, pt_h n1] at k1 k2
      rw [← b.lt _ k1.1 _ k1.2 _ k2.1 _ k2.2]
      constructor <;> intro h <;> linarith
    · have := xx_onto b n1 d0; rwa [pt_self n1] at this
    · exact no_par n1 b nO hC (fun z hz => (hV hz).2) hc h1 h2 h3 z0 H
  obtain ⟨f, c, d₁, ε, fA, qA, kA, V, a₀, ρ, chA, VU, mA, noA⟩ := one R.oA hx hA' (R.lA _ hx) R.sA bA
  obtain ⟨g, c', d₂, ε', fB, qB, kB, V', b₀, ρ', chB, VU', mB, -⟩ := one R.oB hy hB' (R.lB _ hy) R.sB bB
  have d0 : 0 < min d₁ d₂ := lt_min fA.pos fB.pos
  refine ⟨f, g, c, c', min d₁ d₂, ε, ε', fA.small n1 d0 (min_le_left _ _), fB.small n1 d0 (min_le_right _ _), fun s s' r r' a b hs hs' hr hr' ha hb => ?_⟩
  rw [lt_min_iff] at hs hs' hr hr' ha hb
  have np : ∀ x ∈ V, ∀ y ∈ V', ¬ ParArcs (fun s => qA s (A x)) (fun t => qB t (B y)) := by
    rintro x hx y hy ⟨s₁, s₂, t₁, t₂, i1, i2, i3, i4, i5, i6, H⟩
    refine noA _ (chA.inv x hx).2.1 s₁ s₂ i1 i2 i3 (qB t₂ (B y) - qB t₁ (B y)) (sub_ne_zero.2 fun e => i6.ne' (chB.inj i5 i4 (chB.inv y hy).2.1 e)) fun s hs s' hs' => H s hs s' hs' t₁ ⟨le_rfl, i6.le⟩ t₂ ⟨i6.le, le_rfl⟩
  have x1 := mA s a hs.1 ha.1
  have x2 := mA s' a hs'.1 ha.1
  have y1 := mB r b hr.2 hb.2
  have y2 := mB r' b hr'.2 hb.2
  have ea := fA.eq hs.1 ha.1 hs'.1
  have eb := fB.eq hr.2 hb.2 hr'.2
  have nc : NC A B D C α β μ ν σ V V' := fun x hx x' hx' y hy y' hy' => R.nc x (VU hx) x' (VU hx') y (VU' hy) y' (VU' hy')
  constructor <;> intro h <;> by_contra ne
  · exact np _ x1 _ y1 (bad chA chB R.cC α0 β0 R.σ0 (fun x hx y hy => R.eD x (VU hx) y (VU' hy)) nc x1 x2 y1 y2 ea eb h ne)
  · exact np _ x1 _ y1 (bad chA chB R.cD μ0 ν0 R.σ0 (fun x hx y hy => R.eC x (VU hx) y (VU' hy)) nc.symm x1 x2 y1 y2 ea eb h ne)

/-- **The third corner.** Bundles at the corners `x`, `y` ⟹ a bundle, in the same direction, at the corner `αx + βy` of some square nearby. -/
theorem step (R : Reg A B D C α β μ ν σ UA UB) (n1 : ‖n‖ = 1) (α0 : α ≠ 0) (β0 : β ≠ 0) (μ0 : μ ≠ 0) (ν0 : ν ≠ 0) (det : α * ν - β * μ ≠ 0) {x₁ y₁ : ℂ} (hx : x₁ ∈ UA) (hy : y₁ ∈ UB) (bA : BunAt A n x₁) (bB : BunAt B n y₁)
    {UA' UB' : Set ℂ} (hA' : UA' ∈ 𝓝 x₁) (hB' : UB' ∈ 𝓝 y₁) : ∃ x ∈ UA ∩ UA', ∃ y ∈ UB ∩ UB', BunAt D n (α * x + β * y) := by
  obtain ⟨f, g, c, c', d, ε, ε', fA, fB, E⟩ := two_frames R n1 α0 β0 μ0 ν0 hx hy bA bB hA' hB'
  have d0 := fA.pos
  have hn : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  set s₀ := ⟪x₁, n⟫
  set r₀ := ⟪y₁, n⟫
  have sm : ∀ {t t₀ : ℝ}, t ∈ Icc t₀ (t₀ + d / 2) → |t - t₀| < d := fun {t t₀} h => abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have z0 : |(0 : ℝ)| < d := by rwa [abs_zero]
  let K := (fun s => (α : ℂ) * xx n f c s 0) '' Icc s₀ (s₀ + d / 2)
  let K' := (fun r => (β : ℂ) * xx n g c' r 0) '' Icc r₀ (r₀ + d / 2)
  have ct : ∀ {γ : ℝ} {f : ℝ → ℝ} {c t₀ : ℝ}, ContinuousOn f (ball t₀ d) → ContinuousOn (fun s => (γ : ℂ) * xx n f c s 0) (Icc t₀ (t₀ + d / 2)) := fun {γ f c t₀} h => by
    refine continuousOn_const.mul ((pt_cont n).comp_continuousOn (continuousOn_id.prodMk (((h.mono fun t ht => ?_).add continuousOn_const).add continuousOn_const)))
    rw [mem_ball, Real.dist_eq]; exact sm ht
  have dif : ∀ (γ : ℝ) (f : ℝ → ℝ) (c s s' : ℝ), (γ : ℂ) * xx n f c s' 0 - γ * xx n f c s 0 = (γ : ℂ) * pt n (s' - s) (f s' - f s) := fun γ f c s s' => by
    unfold xx; rw [← mul_sub, pt_sub]; congr 2; ring
  have inn : (interior (K + K')).Nonempty := by
    by_contra em
    rw [not_nonempty_iff_eq_empty] at em
    have e1 : r₀ ∈ Icc r₀ (r₀ + d / 2) := ⟨le_rfl, by linarith⟩
    have e2 : r₀ + d / 2 ∈ Icc r₀ (r₀ + d / 2) := ⟨by linarith, le_rfl⟩
    refine fA.slope s₀ (s₀ + d / 2) (by linarith) (by linarith) (by linarith) (.inl (slope_of_par n1 (by linarith) (d := (β : ℂ) * pt n (r₀ + d / 2 - r₀) (g (r₀ + d / 2) - g r₀)) (mul_ne_zero (by exact_mod_cast β0) fun e => ?_) fun s hs s' hs' => ?_))
    · have := pt_n n1 (r₀ + d / 2 - r₀) (g (r₀ + d / 2) - g r₀)
      rw [e, inner_zero_left] at this; linarith
    · have := lemma2 (isCompact_Icc.image_of_continuousOn (ct (γ := α) fA.cont)) (isCompact_Icc.image_of_continuousOn (ct (γ := β) fB.cont)) (isPreconnected_Icc.image _ (ct fA.cont)) (isPreconnected_Icc.image _ (ct fB.cont)) em
        ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩ ⟨_, e1, rfl⟩ ⟨_, e2, rfl⟩
      simp only at this
      rw [dif, dif, cr_smul] at this
      exact (mul_eq_zero.1 this).resolve_left α0
  obtain ⟨z₀, hz₀⟩ := inn
  obtain ⟨r, rp, hr⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  have sub : ball z₀ r ⊆ K + K' := hr.trans interior_subset
  set M := |ν / (α * ν - β * μ)| + |μ / (α * ν - β * μ)| + 1 with hM
  have M0 : 0 < M := by positivity
  have sh : Shift D (I * n) (ball z₀ r) (d / M) := by
    intro p hp p' hp' e τ hτ
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩ := sub hp
    obtain ⟨_, ⟨s', hs', rfl⟩, _, ⟨t', ht', rfl⟩, rfl⟩ := sub hp'
    simp only at e ⊢
    rw [lt_div_iff₀ M0] at hτ
    have h1 := (E s s' t t' 0 0 (sm hs) (sm hs') (sm ht) (sm ht') z0 z0).1 e
    set a := τ * (ν / (α * ν - β * μ)) with ha
    set b := -(τ * (μ / (α * ν - β * μ))) with hb
    have a1 : |a| < d := by
      rw [ha, abs_mul]; refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)) hτ
      rw [hM]; linarith [abs_nonneg (μ / (α * ν - β * μ))]
    have b1 : |b| < d := by
      rw [hb, abs_neg, abs_mul]; refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)) hτ
      rw [hM]; linarith [abs_nonneg (ν / (α * ν - β * μ))]
    have mv : ∀ (γ γ' : ℝ) (s t : ℝ), (γ : ℂ) * xx n f c s a + γ' * xx n g c' t b = γ * xx n f c s 0 + γ' * xx n g c' t 0 + (γ * a + γ' * b) • (I * n) := fun γ γ' s t => by
      unfold xx; rw [pt_comb, pt_comb, pt_shift]; congr 1; ring
    have c1 : μ * a + ν * b = 0 := by rw [ha, hb]; ring
    have c2 : α * a + β * b = τ := by rw [ha, hb]; field_simp; ring
    have := (E s s' t t' a b (sm hs) (sm hs') (sm ht) (sm ht') a1 b1).2 (by rw [mv, mv, c1, zero_smul, add_zero, add_zero]; exact h1)
    rwa [mv, mv, c2] at this
  have pts : ∀ z ∈ ball z₀ r, ∃ x ∈ UA ∩ UA', ∃ y ∈ UB ∩ UB', z = α * x + β * y := fun z hz => by
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, e⟩ := sub hz
    exact ⟨_, fA.mem s 0 (sm hs) z0, _, fB.mem t 0 (sm ht) z0, e.symm⟩
  obtain ⟨u, v, δ, ε₁, f₁, h1, h2⟩ := bun_of_shift R.cD n1 rp (div_pos d0 M0) sh (fun z hz => by
    obtain ⟨x, hx, y, hy, rfl⟩ := pts z hz; exact R.eD x hx.1 y hy.1) (by
    obtain ⟨x, hx, y, hy, e⟩ := pts z₀ (mem_ball_self rp)
    rw [e]; exact fun h => R.sD x hx.1 y hy.1 (of_lip h))
  obtain ⟨x, hx, y, hy, e⟩ := pts _ h1
  refine ⟨x, hx, y, hy, δ, ε₁, f₁, ?_⟩
  rw [← e, pt_n n1, pt_h n1]; exact h2

/-- Bundles at all four corners of one square. -/
theorem four_bundles (R : Reg A B D C α β μ ν σ UA UB) (n1 : ‖n‖ = 1) (α0 : α ≠ 0) (β0 : β ≠ 0) (μ0 : μ ≠ 0) (ν0 : ν ≠ 0) (det : α * ν - β * μ ≠ 0) {x₁ y₁ : ℂ} (hx : x₁ ∈ UA) (hy : y₁ ∈ UB) (bA : BunAt A n x₁) (bB : BunAt B n y₁) :
    ∃ x ∈ UA, ∃ y ∈ UB, BunAt A n x ∧ BunAt B n y ∧ BunAt D n (α * x + β * y) ∧ BunAt C n (μ * x + ν * y) := by
  obtain ⟨x₂, ⟨hx₂, a₂⟩, y₂, ⟨hy₂, b₂⟩, d₂⟩ := step R n1 α0 β0 μ0 ν0 det hx hy bA bB (bA.near n1) (bB.near n1)
  have c : Tendsto (fun p : ℂ × ℂ => (α : ℂ) * p.1 + β * p.2) (𝓝 (x₂, y₂)) (𝓝 (α * x₂ + β * y₂)) := Continuous.tendsto (by fun_prop) (x₂, y₂)
  obtain ⟨U, hU, V, hV, UV⟩ := mem_nhds_prod_iff.1 (c.eventually (d₂.near n1))
  have a₂ : BunAt A n x₂ := a₂
  have b₂ : BunAt B n y₂ := b₂
  obtain ⟨x, ⟨hx₃, a₃, xU⟩, y, ⟨hy₃, b₃, yV⟩, c₃⟩ := step R.symm n1 μ0 ν0 α0 β0 (fun h => det (by linarith)) hx₂ hy₂ a₂ b₂ (inter_mem (a₂.near n1) hU) (inter_mem (b₂.near n1) hV)
  exact ⟨x, hx₃, y, hy₃, a₃, b₃, UV (mk_mem_prod xU yV), c₃⟩

lemma factor {ι : Type*} {T G : ι → ℝ} {J : Set ι} (h : ∀ i ∈ J, ∀ j ∈ J, T i < T j → G i < G j) (he : ∀ i ∈ J, ∀ j ∈ J, T i = T j → G i = G j) : ∃ P : ℝ → ℝ, StrictMonoOn P (T '' J) ∧ ∀ i ∈ J, P (T i) = G i := by
  classical
  let P : ℝ → ℝ := fun t => if h : ∃ i ∈ J, T i = t then G h.choose else 0
  have hP : ∀ i ∈ J, P (T i) = G i := fun i hi => by
    have ex : ∃ j ∈ J, T j = T i := ⟨i, hi, rfl⟩
    simp only [P]; rw [dite_eq_left ex]
    exact he _ ex.choose_spec.1 _ hi ex.choose_spec.2
  refine ⟨P, ?_, hP⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ lt
  rw [hP i hi, hP j hj]; exact h i hi j hj lt

/-- One sign vector does not occur for squares with a common corner `y` (first form) or `x` (second form). -/
def OneCorner (A B D C : ℂ → ℝ) (μ ν : ℝ) (UA UB : Set ℂ) : Prop := ∃ O : Set (ℂ × ℂ), O ⊆ UA ×ˢ UB ∧ IsOpen O ∧ O.Nonempty ∧ ∃ e₁ e₂ e₃ : ℝ, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧
  ((∀ x x' y, (x, y) ∈ O → (x', y) ∈ O → 0 < e₁ * (A x' - A x) → 0 < e₂ * (D (x' - y) - D (x - y)) → 0 < e₃ * (C (μ * x' + ν * y) - C (μ * x + ν * y)) → False) ∨
   ∀ x y y', (x, y) ∈ O → (x, y') ∈ O → 0 < e₁ * (B y' - B y) → 0 < e₂ * (D (x - y') - D (x - y)) → 0 < e₃ * (C (μ * x + ν * y') - C (μ * x + ν * y)) → False)

/-- **The last step**, with bundles at all four corners. -/
theorem finish (R : Reg A B D C 1 (-1) μ ν σ UA UB) (n1 : ‖n‖ = 1) (μν : μ + ν = 1) (μ0 : 0 < μ) (ν0 : 0 < ν ∨ μ = 2) {x₁ y₁ : ℂ} (hx : x₁ ∈ UA) (hy : y₁ ∈ UB) (bA : BunAt A n x₁) (bB : BunAt B n y₁)
    (bD : BunAt D n ((1 : ℝ) * x₁ + (-1 : ℝ) * y₁)) (bC : BunAt C n (μ * x₁ + ν * y₁)) : OneCorner A B D C μ ν UA UB := by
  have hn : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  have ν' : ν ≠ 0 := by rcases ν0 with h | h; exacts [h.ne', by linarith]
  have reach : {z | ∃ x ∈ UA, ∃ y ∈ UB, z = μ * x + ν * y} ∈ 𝓝 ((μ : ℂ) * x₁ + ν * y₁) := by
    have t : Tendsto (fun z : ℂ => x₁ + (z - (μ * x₁ + ν * y₁)) / μ) (𝓝 (μ * x₁ + ν * y₁)) (𝓝 x₁) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have m0 : (μ : ℂ) ≠ 0 := by exact_mod_cast μ0.ne'
    filter_upwards [t.eventually (evo R.oA hx)] with z hz
    exact ⟨_, hz, y₁, hy, by field_simp; ring⟩
  obtain ⟨δD, εD, fD, bD⟩ := bD
  obtain ⟨δC, εC, fC, bC, inC⟩ := bC.shrink n1 reach
  set PD := (((1 : ℝ) : ℂ) * x₁ + ((-1 : ℝ) : ℂ) * y₁) with hPD
  set PC := ((μ : ℂ) * x₁ + ν * y₁) with hPC
  have box : ∀ {P : ℂ} {δ : ℝ}, 0 < δ → ∀ᶠ z in 𝓝 P, |⟪z, n⟫ - ⟪P, n⟫| < δ ∧ |⟪z, I * n⟫ - ⟪P, I * n⟫| < δ := fun {P δ} h =>
    (evlt (by fun_prop) continuous_const (by simpa using h)).and (evlt (by fun_prop) continuous_const (by simpa using h))
  have cc : ∀ α β : ℝ, Tendsto (fun p : ℂ × ℂ => (α : ℂ) * p.1 + β * p.2) (𝓝 (x₁, y₁)) (𝓝 (α * x₁ + β * y₁)) := fun α β => Continuous.tendsto (by fun_prop) (x₁, y₁)
  obtain ⟨U, hU, V, hV, UV⟩ := mem_nhds_prod_iff.1 (((cc 1 (-1)).eventually (box bD.pos)).and ((cc μ ν).eventually (box bC.pos)))
  obtain ⟨f, g, c, c', d, ε, ε', fA, fB, E⟩ := two_frames R n1 one_ne_zero (by norm_num) μ0.ne' ν' hx hy bA bB hU hV
  have d0 := fA.pos
  have z0 : |(0 : ℝ)| < d := by rwa [abs_zero]
  set s₀ := ⟪x₁, n⟫ with hs₀
  set r₀ := ⟪y₁, n⟫ with hr₀
  let θ : ℝ → ℝ → ℝ := fun s r => 1 * (f s + c) + (-1) * (g r + c') - fD (1 * s + (-1) * r)
  let φ : ℝ → ℝ → ℝ := fun s r => μ * (f s + c) + ν * (g r + c') - fC (μ * s + ν * r)
  -- labels in terms of `θ`, `φ`
  have pD : ∀ s r a b, (((1 : ℝ) : ℂ) * xx n f c s a + ((-1 : ℝ) : ℂ) * xx n g c' r b) = pt n (1 * s + (-1) * r) (1 * (f s + c + a) + (-1) * (g r + c' + b)) := fun s r a b => pt_comb _ _ _ _ _ _
  have pC : ∀ s r a b, ((μ : ℂ) * xx n f c s a + ν * xx n g c' r b) = pt n (μ * s + ν * r) (μ * (f s + c + a) + ν * (g r + c' + b)) := fun s r a b => pt_comb _ _ _ _ _ _
  have mem : ∀ s r a b, |s - s₀| < d → |r - r₀| < d → |a| < d → |b| < d → (|1 * s + (-1) * r - ⟪PD, n⟫| < δD ∧ |1 * (f s + c + a) + (-1) * (g r + c' + b) - ⟪PD, I * n⟫| < δD) ∧
      |μ * s + ν * r - ⟪PC, n⟫| < δC ∧ |μ * (f s + c + a) + ν * (g r + c' + b) - ⟪PC, I * n⟫| < δC := fun s r a b h1 h2 h3 h4 => by
    have := UV (mk_mem_prod (fA.mem s a h1 h3).2 (fB.mem r b h2 h4).2)
    simp only [mem_ofPred_eq] at this
    rwa [pD, pC, pt_n n1, pt_h n1, pt_n n1, pt_h n1] at this
  have oD : ∀ s r a b s' r' a' b', |s - s₀| < d → |r - r₀| < d → |a| < d → |b| < d → |s' - s₀| < d → |r' - r₀| < d → |a'| < d → |b'| < d →
      (θ s r + a - b < θ s' r' + a' - b' ↔ εD * D (((1 : ℝ) : ℂ) * xx n f c s a + ((-1 : ℝ) : ℂ) * xx n g c' r b) < εD * D (((1 : ℝ) : ℂ) * xx n f c s' a' + ((-1 : ℝ) : ℂ) * xx n g c' r' b')) := by
    intro s r a b s' r' a' b' h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨⟨k1, k2⟩, -⟩ := mem s r a b h1 h2 h3 h4
    obtain ⟨⟨l1, l2⟩, -⟩ := mem s' r' a' b' h5 h6 h7 h8
    rw [pD, pD, ← bD.lt _ k1 _ k2 _ l1 _ l2]
    simp only [θ]; constructor <;> intro h <;> linarith
  have oC : ∀ s r a b s' r' a' b', |s - s₀| < d → |r - r₀| < d → |a| < d → |b| < d → |s' - s₀| < d → |r' - r₀| < d → |a'| < d → |b'| < d →
      (φ s r + μ * a + ν * b < φ s' r' + μ * a' + ν * b' ↔ εC * C (μ * xx n f c s a + ν * xx n g c' r b) < εC * C (μ * xx n f c s' a' + ν * xx n g c' r' b')) := by
    intro s r a b s' r' a' b' h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨-, k1, k2⟩ := mem s r a b h1 h2 h3 h4
    obtain ⟨-, l1, l2⟩ := mem s' r' a' b' h5 h6 h7 h8
    rw [pC, pC, ← bC.lt _ k1 _ k2 _ l1 _ l2]
    simp only [φ]; constructor <;> intro h <;> linarith
  have eDC : ∀ s r s' r', |s - s₀| < d → |r - r₀| < d → |s' - s₀| < d → |r' - r₀| < d → (θ s r = θ s' r' ↔ φ s r = φ s' r') := by
    intro s r s' r' h1 h2 h5 h6
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := mem s r 0 0 h1 h2 z0 z0
    obtain ⟨⟨l1, l2⟩, l3, l4⟩ := mem s' r' 0 0 h5 h6 z0 z0
    have := E s s' r r' 0 0 h1 h5 h2 h6 z0 z0
    rw [pD, pD, pC, pC, bD.eq k1 k2 l1 l2, bC.eq k3 k4 l3 l4] at this
    simp only [add_zero] at this
    exact this
  -- the sign
  have sD : εD ≠ 0 := by rcases bD.sgn with h | h <;> rw [h] <;> norm_num
  have sC : εC ≠ 0 := by rcases bC.sgn with h | h <;> rw [h] <;> norm_num
  have sB : ε' ≠ 0 := by rcases fB.sgn with h | h <;> rw [h] <;> norm_num
  have sA : ε ≠ 0 := by rcases fA.sgn with h | h <;> rw [h] <;> norm_num
  have qD : εD * εD = 1 := by rcases bD.sgn with h | h <;> rw [h] <;> norm_num
  have qC : εC * εC = 1 := by rcases bC.sgn with h | h <;> rw [h] <;> norm_num
  have nc : ∀ s r s' r', |s - s₀| < d → |r - r₀| < d → |s' - s₀| < d → |r' - r₀| < d → ∃ p q : ℝ, 0 ≤ σ * εD * εC * (p * q) ∧ (θ s r < θ s' r' ↔ 0 < p) ∧ (φ s r < φ s' r' ↔ 0 < q) ∧ (φ s' r' < φ s r ↔ q < 0) := by
    intro s r s' r' h1 h2 h5 h6
    have k := R.nc _ (fA.mem s 0 h1 z0).1 _ (fA.mem s' 0 h5 z0).1 _ (fB.mem r 0 h2 z0).1 _ (fB.mem r' 0 h6 z0).1 (fA.eq h1 z0 h5) (fB.eq h2 z0 h6)
    have k1 := oD s r 0 0 s' r' 0 0 h1 h2 z0 z0 h5 h6 z0 z0
    have k2 := oC s r 0 0 s' r' 0 0 h1 h2 z0 z0 h5 h6 z0 z0
    have k3 := oC s' r' 0 0 s r 0 0 h5 h6 z0 z0 h1 h2 z0 z0
    simp only [add_zero, sub_zero, mul_zero] at k1 k2 k3
    refine ⟨_, _, le_of_le_of_eq k (?_ : _ = σ * εD * εC * ((εD * D (((1 : ℝ) : ℂ) * xx n f c s' 0 + ((-1 : ℝ) : ℂ) * xx n g c' r' 0) - εD * D (((1 : ℝ) : ℂ) * xx n f c s 0 + ((-1 : ℝ) : ℂ) * xx n g c' r 0)) *
      (εC * C (μ * xx n f c s' 0 + ν * xx n g c' r' 0) - εC * C (μ * xx n f c s 0 + ν * xx n g c' r 0)))), k1.trans sub_pos.symm, k2.trans sub_pos.symm, k3.trans sub_neg.symm⟩
    generalize D (((1 : ℝ) : ℂ) * xx n f c s' 0 + ((-1 : ℝ) : ℂ) * xx n g c' r' 0) = D'
    generalize D (((1 : ℝ) : ℂ) * xx n f c s 0 + ((-1 : ℝ) : ℂ) * xx n g c' r 0) = D₀
    generalize C (μ * xx n f c s' 0 + ν * xx n g c' r' 0) = C'
    generalize C (μ * xx n f c s 0 + ν * xx n g c' r 0) = C₀
    linear_combination (-(σ * (D' - D₀) * (C' - C₀) * (εC * εC))) * qD - σ * (D' - D₀) * (C' - C₀) * qC
  have κ0 : σ * εD * εC ≠ 0 := mul_ne_zero (mul_ne_zero R.σ0 sD) sC
  obtain ⟨OA, oA, xA, hOA⟩ := fA.onto
  obtain ⟨OB, oB, yB, hOB⟩ := fB.onto
  have e1D : ∀ x y : ℂ, x - y = ((1 : ℝ) : ℂ) * x + ((-1 : ℝ) : ℂ) * y := fun x y => by push_cast; ring
  have Osub : (UA ∩ OA) ×ˢ (UB ∩ OB) ⊆ UA ×ˢ UB := prod_mono inter_subset_left inter_subset_left
  rcases lt_or_gt_of_ne κ0 with κ | κ
  · -- `φ` decreases when `θ` increases
    have an : ∀ s r s' r', |s - s₀| < d → |r - r₀| < d → |s' - s₀| < d → |r' - r₀| < d → θ s r < θ s' r' → φ s' r' < φ s r := by
      intro s r s' r' h1 h2 h5 h6 h
      obtain ⟨p, q, k, a1, a2, -⟩ := nc s r s' r' h1 h2 h5 h6
      refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => h.ne ((eDC s r s' r' h1 h2 h5 h6).2 e.symm)
      exact absurd k (not_le.2 (mul_neg_of_neg_of_pos κ (mul_pos (a1.1 h) (a2.1 h'))))
    refine ⟨_, Osub, (R.oA.inter oA).prod (R.oB.inter oB), ⟨(x₁, y₁), ⟨hx, xA⟩, hy, yB⟩, ε, -εD, -εC, sA, neg_ne_zero.2 sD, neg_ne_zero.2 sC, .inl fun x x' y hp hp' q1 q2 q3 => ?_⟩
    obtain ⟨s, a, h1, h2, rfl⟩ := hOA x hp.1.2
    obtain ⟨s', a', h3, h4, rfl⟩ := hOA x' hp'.1.2
    obtain ⟨r, b, h5, h6, rfl⟩ := hOB y hp.2.2
    have w1 := (fA.lt s a s' a' h1 h2 h3 h4).2 (by linarith)
    rw [e1D, e1D] at q2
    have w2 := (oD s' r a' b s r a b h3 h5 h4 h6 h1 h5 h2 h6).2 (by linarith)
    have w3 := (oC s' r a' b s r a b h3 h5 h4 h6 h1 h5 h2 h6).2 (by linarith)
    have w4 := an s' r s r h3 h5 h1 h5 (by linarith)
    linarith [mul_lt_mul_of_pos_left w1 μ0]
  · have mo : ∀ s r s' r', |s - s₀| < d → |r - r₀| < d → |s' - s₀| < d → |r' - r₀| < d → θ s r < θ s' r' → φ s r < φ s' r' := by
      intro s r s' r' h1 h2 h5 h6 h
      obtain ⟨p, q, k, a1, -, a3⟩ := nc s r s' r' h1 h2 h5 h6
      refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => h.ne ((eDC s r s' r' h1 h2 h5 h6).2 e)
      exact absurd k (not_le.2 (mul_neg_of_pos_of_neg κ (mul_neg_of_pos_of_neg (a1.1 h) (a3.1 h'))))
    rcases ν0 with ν0 | μ2
    · refine ⟨_, Osub, (R.oA.inter oA).prod (R.oB.inter oB), ⟨(x₁, y₁), ⟨hx, xA⟩, hy, yB⟩, ε', εD, -εC, sB, sD, neg_ne_zero.2 sC, .inr fun x y y' hp hp' q1 q2 q3 => ?_⟩
      obtain ⟨s, a, h1, h2, rfl⟩ := hOA x hp.1.2
      obtain ⟨r, b, h5, h6, rfl⟩ := hOB y hp.2.2
      obtain ⟨r', b', h7, h8, rfl⟩ := hOB y' hp'.2.2
      have w1 := (fB.lt r b r' b' h5 h6 h7 h8).2 (by linarith)
      rw [e1D, e1D] at q2
      have w2 := (oD s r a b s r' a b' h1 h5 h2 h6 h1 h7 h2 h8).2 (by linarith)
      have w3 := (oC s r' a b' s r a b h1 h7 h2 h8 h1 h5 h2 h6).2 (by linarith)
      have w4 := mo s r s r' h1 h5 h1 h7 (by linarith)
      linarith [mul_lt_mul_of_pos_left w1 ν0]
    · -- `μ = 2`: one function
      exfalso
      subst μ2
      have ν1 : ν = -1 := by linarith
      subst ν1
      have dC := bC.pos
      set δ := min (d / 4) δC with hδ
      have δ0 : 0 < δ := by positivity
      have δ1 : δ ≤ d / 4 := min_le_left _ _
      have δ2 : δ ≤ δC := min_le_right _ _
      have uC : ⟪PC, n⟫ = 2 * s₀ - r₀ := by
        have h1 := pt_comb (n := n) 2 (-1) s₀ ⟪x₁, I * n⟫ r₀ ⟪y₁, I * n⟫
        rw [pt_self n1, pt_self n1] at h1
        rw [hPC, h1, pt_n n1]; ring
      let J : Set (ℝ × ℝ) := {p | |p.1 - s₀| ≤ δ ∧ |p.2 - (r₀ - s₀)| ≤ δ}
      have hJ : ∀ p ∈ J, |p.1 - s₀| < d ∧ |p.1 + p.2 - r₀| < d := fun p hp => by
        have h1 := abs_le.1 hp.1; have h2 := abs_le.1 hp.2
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      have tθ : ∀ p : ℝ × ℝ, g (p.1 + p.2) - f p.1 - -fD (-p.2) = -θ p.1 (p.1 + p.2) - (c' - c) := fun p => by
        simp only [θ]; rw [show 1 * p.1 + -1 * (p.1 + p.2) = -p.2 by ring]; ring
      have tφ : ∀ p : ℝ × ℝ, g (p.1 + p.2) - 2 * f p.1 + fC (p.1 - p.2) = -φ p.1 (p.1 + p.2) - (c' - 2 * c) := fun p => by
        simp only [φ]; rw [show 2 * p.1 + -1 * (p.1 + p.2) = p.1 - p.2 by ring]; ring
      obtain ⟨P, P1, P2⟩ := factor (T := fun p : ℝ × ℝ => g (p.1 + p.2) - f p.1 - -fD (-p.2)) (G := fun p : ℝ × ℝ => g (p.1 + p.2) - 2 * f p.1 + fC (p.1 - p.2)) (J := J)
        (fun p hp q hq h => by
          simp only [tθ, tφ] at h ⊢
          linarith [mo _ _ _ _ (hJ q hq).1 (hJ q hq).2 (hJ p hp).1 (hJ p hp).2 (by linarith)])
        (fun p hp q hq h => by
          simp only [tθ, tφ] at h ⊢
          linarith [(eDC _ _ _ _ (hJ q hq).1 (hJ q hq).2 (hJ p hp).1 (hJ p hp).2).1 (by linarith)])
      have cg : ContinuousOn g (Icc (s₀ + (r₀ - s₀) - δ) (s₀ + (r₀ - s₀) + δ)) := fB.cont.mono fun t ht => by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have cC : ContinuousOn fC (Icc (s₀ - (r₀ - s₀) - δ / 2) (s₀ - (r₀ - s₀) + δ / 2)) := bC.cont.mono fun t ht => by
        rw [mem_ball, Real.dist_eq, abs_lt, uC]; constructor <;> linarith [ht.1, ht.2]
      have half : ∀ {x : ℝ}, |x| ≤ δ / 2 → |x| ≤ δ := fun h => h.trans (by linarith)
      rcases ParW632.bundle_side (f₁ := g) (f₀ := f) (f₂ := fun q => -fD (-q)) (f₃ := fC) (δ := δ / 2) (by positivity) P1 (cg.mono (Icc_subset_Icc (by linarith) (by linarith))) cC
        (fun s q hs hq => ⟨⟨(s, q), ⟨half hs, half hq⟩, rfl⟩, P2 (s, q) ⟨half hs, half hq⟩⟩) with ⟨a, b, h1, h2, h3, h4⟩ | ⟨M, h⟩
      · exact fB.slope a b h2 (by linarith) (by linarith) h4
      · obtain ⟨u, u1, u2⟩ := bC.oneSided n1 (a := s₀ - (r₀ - s₀) - δ / 2 / 2) (b := s₀ - (r₀ - s₀) + δ / 2 / 2) (by linarith) (by rw [uC]; linarith) (by rw [uC]; linarith) (.inl ⟨M, h⟩)
        obtain ⟨x, hx, y, hy, e⟩ := inC u _ u1 (by rw [sub_self, abs_zero]; exact dC)
        rw [e] at u2; exact R.sC x hx y hy u2

/-- **The whole chain in the coordinates `x`, `y`.** -/
theorem chain (R : Reg A B D C 1 (-1) μ ν σ UA UB) (μν : μ + ν = 1) (μ0 : 0 < μ) (ν0 : 0 < ν ∨ μ = 2) {x₁ y₁ : ℂ} (hx : x₁ ∈ UA) (hy : y₁ ∈ UB) : OneCorner A B D C μ ν UA UB := by
  have ν' : ν ≠ 0 := by rcases ν0 with h | h; exacts [h.ne', by linarith]
  have nA : ∀ x ∈ UA, ¬ IsLocalExtr A x := fun x hx => (R.lA x hx).noext.2
  have nB : ∀ x ∈ UB, ¬ IsLocalExtr B x := fun x hx => (R.lB x hx).noext.2
  have LA : ∀ x ∈ UA, ¬ LipAt A x := fun x hx h => R.sA x hx (of_lip h)
  have LB : ∀ x ∈ UB, ¬ LipAt B x := fun x hx h => R.sB x hx (of_lip h)
  obtain ⟨qA, kA, U, ρA, chA, xU, UU⟩ := (R.lA x₁ hx).chart (R.oA.mem_nhds hx)
  obtain ⟨qB, kB, V, ρB, chB, yV, VV⟩ := (R.lB y₁ hy).chart (R.oB.mem_nhds hy)
  set c₁ := (μ : ℂ) * x₁ + ν * y₁ with hc₁
  have reach : {z | ∃ x ∈ UA, ∃ y ∈ UB, z = μ * x + ν * y} ∈ 𝓝 c₁ := by
    have t : Tendsto (fun z : ℂ => x₁ + (z - c₁) / μ) (𝓝 c₁) (𝓝 x₁) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have m0 : (μ : ℂ) ≠ 0 := by exact_mod_cast μ0.ne'
    filter_upwards [t.eventually (evo R.oA hx)] with z hz
    exact ⟨_, hz, y₁, hy, by rw [hc₁]; field_simp; ring⟩
  obtain ⟨r₁, r10, h1⟩ := Metric.isOpen_iff.1 chA.op x₁ xU
  obtain ⟨r₂, r20, h2⟩ := Metric.isOpen_iff.1 chB.op y₁ yV
  obtain ⟨r₃, r30, h3⟩ := Metric.mem_nhds_iff.1 reach
  set M := 2 * |μ| + 2 * |ν| + 2 with hM
  have M0 : 0 < M := by positivity
  obtain ⟨τ, τ0, t1, t2, t3⟩ : ∃ τ > 0, 4 * τ ≤ r₁ ∧ 4 * τ ≤ r₂ ∧ M * τ ≤ r₃ := by
    refine ⟨min (r₁ / 4) (min (r₂ / 4) (r₃ / M)), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (r₁ / 4) (min (r₂ / 4) (r₃ / M))]
    · linarith [min_le_right (r₁ / 4) (min (r₂ / 4) (r₃ / M)), min_le_left (r₂ / 4) (r₃ / M)]
    · rw [← le_div_iff₀' M0]; exact (min_le_right _ _).trans (min_le_right _ _)
  have bU : ball x₁ (4 * τ) ⊆ U := (ball_subset_ball t1).trans h1
  have bV : ball y₁ (4 * τ) ⊆ V := (ball_subset_ball t2).trans h2
  have gA := generic R.cA (p := x₁) (R := 3 * τ) (r := τ) (fun x hx => nA x (UU (bU (ball_subset_ball (by linarith) hx)))) 0
  have gB := generic R.cB (p := y₁) (R := 3 * τ) (r := τ) (fun x hx => nB x (VV (bV (ball_subset_ball (by linarith) hx)))) 0
  have gC := generic R.cC (p := c₁) (R := (M - 1) * τ) (r := τ) (fun z hz => by
    obtain ⟨x, hx, y, hy, e⟩ := h3 (ball_subset_ball (by linarith) hz)
    rw [e]; exact R.eC x hx y hy) 0
  have gen : ∀ᶠ w in residual ℂ, ‖w‖ < τ → NP A w (ball x₁ (τ + τ)) ∧ (Mix A w (ball x₁ τ) → Mix B w (ball y₁ τ) → ∃ n : ℂ, ‖n‖ = 1 ∧ Dir A w (ball x₁ (τ + τ)) n ∧ Dir B w (ball y₁ τ) n) := by
    filter_upwards [gA, gB, gC] with w a b c hw
    rw [zero_add] at a b c
    have a := a hw; have b := b hw; have c := c hw
    refine ⟨a.mono (ball_subset_ball (by linarith)), fun mA mB => ?_⟩
    have sum : ∀ {p x : ℂ} {r : ℝ}, x ∈ closedBall p r → r ≤ 2 * τ → x ∈ ball p (4 * τ) ∧ x + w ∈ ball p (4 * τ) := fun {p x r} h hr => by
      have h := mem_closedBall_iff_norm.1 h
      refine ⟨mem_ball_iff_norm.2 (by linarith), mem_ball_iff_norm.2 ?_⟩
      rw [show x + w - p = x - p + w by ring]; linarith [norm_add_le (x - p) w]
    obtain ⟨n, n1, d1, d2⟩ := lemma3 (C := C) R.cA R.cB μ0.ne' ν' (p := x₁) (p' := y₁) (R := τ + τ) (R' := τ) (by positivity) τ0
      (fun x hx y hy bx by' => lemma1 chA chB R.cA R.cB R.cC μν R.σ0 (fun x hx => nA x (UU hx)) (fun x hx y hy => by
          have := R.eD x (UU hx) y (VV hy)
          rwa [show ((1 : ℝ) : ℂ) * x + ((-1 : ℝ) : ℂ) * y = x - y by push_cast; ring] at this) (fun x hx => LA x (UU hx))
        (fun x hx x' hx' y hy y' hy' => R.nc x (UU hx) x' (UU hx') y (VV hy) y' (VV hy')) (bU (sum hx (by linarith)).1) (bU (sum hx (by linarith)).2) (bV (sum hy (by linarith)).1) (bV (sum hy (by linarith)).2) bx by')
      (a.mono (closedBall_subset_ball (by linarith))) (b.mono (closedBall_subset_ball (by linarith))) (fun x hx y hy => c _ (by
        have hx := mem_closedBall_iff_norm.1 hx; have hy := mem_closedBall_iff_norm.1 hy
        rw [mem_ball_iff_norm, hc₁, show (μ : ℂ) * x + ν * y - (μ * x₁ + ν * y₁) = μ * (x - x₁) + ν * (y - y₁) by ring]
        have k := norm_add_le ((μ : ℂ) * (x - x₁)) (ν * (y - y₁))
        rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at k
        have k1 := mul_le_mul_of_nonneg_left hx (abs_nonneg μ)
        have k2 := mul_le_mul_of_nonneg_left hy (abs_nonneg ν)
        have k3 := mul_nonneg (abs_nonneg ν) τ0.le
        rw [hM]; linarith))
      (mA.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))) (mB.mono ball_subset_closedBall)
    exact ⟨n, n1, d1.mono ball_subset_closedBall, d2.mono ball_subset_closedBall⟩
  have iA : ∀ x ∈ ball x₁ (τ + τ), x ∈ UA := fun x hx => UU (bU (ball_subset_ball (by linarith) hx))
  have iB : ∀ x ∈ ball y₁ τ, x ∈ UB := fun x hx => VV (bV (ball_subset_ball (by linarith) hx))
  have s1 : ball x₁ τ ⊆ ball x₁ (τ + τ) := ball_subset_ball (by linarith)
  obtain ⟨n, n1, h5⟩ := lemma5 R.cA R.cB τ0 τ0 τ0 (fun x hx => nA x (iA x hx)) (fun x hx => nB x (iB x hx)) (fun x hx => LA x (iA x hx)) (fun x hx => LB x (iB x hx)) gen
  -- bundles at two corners
  have bun : ∀ {F : ℂ → ℝ} {W : Set ℂ} {p x₀ : ℂ} {ε : ℝ}, Continuous F → ball p τ ⊆ W → (∀ x ∈ W, ¬ IsLocalExtr F x) → (∀ x ∈ W, ¬ LipAt F x) → x₀ ∈ ball p τ → 0 < ε → Shift F (I * n) (ball x₀ ε) (τ / 4) → ∃ x ∈ W, BunAt F n x := by
    intro F W p x₀ ε cF s e l h0 ε0 sh
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 isOpen_ball x₀ h0
    obtain ⟨u, v, δ, ε', f, k1, k2⟩ := bun_of_shift (r := min ε r) (s := τ / 4) cF n1 (lt_min ε0 r0) (by positivity)
      (fun x hx y hy => sh x (ball_subset_ball (min_le_left _ _) hx) y (ball_subset_ball (min_le_left _ _) hy)) (fun x hx => e x (s (hr (ball_subset_ball (min_le_right _ _) hx)))) (l x₀ (s h0))
    exact ⟨_, s (hr (ball_subset_ball (min_le_right _ _) k1)), δ, ε', f, by rw [pt_n n1, pt_h n1]; exact k2⟩
  obtain ⟨xa, hxa, εa, εa0, shA⟩ := lemma6 R.cA R.cB (a := x₁) (b := y₁) (n := n) τ0 τ0 τ0 n1 (fun x hx => nA x (iA x (s1 hx))) (fun x hx => nB x (iB x hx)) (fun x hx => LA x (iA x (s1 hx))) (fun x hx => LB x (iB x hx))
    (h5.mono fun w h h1 h2 h3 => (h h1 h2 h3).1.mono s1)
  obtain ⟨xb, hxb, εb, εb0, shB⟩ := lemma6 R.cB R.cA (a := y₁) (b := x₁) (n := n) τ0 τ0 τ0 n1 (fun x hx => nB x (iB x hx)) (fun x hx => nA x (iA x (s1 hx))) (fun x hx => LB x (iB x hx)) (fun x hx => LA x (iA x (s1 hx)))
    (h5.mono fun w h h1 h2 h3 => (h h1 h3 h2).2)
  obtain ⟨x₂, hx₂, bA⟩ := bun R.cA (fun x hx => iA x (s1 hx)) nA LA hxa εa0 shA
  obtain ⟨y₂, hy₂, bB⟩ := bun R.cB iB nB LB hxb εb0 shB
  obtain ⟨x₃, hx₃, y₃, hy₃, b1, b2, b3, b4⟩ := four_bundles R n1 one_ne_zero (by norm_num) μ0.ne' ν' (by intro h; linarith) hx₂ hy₂ bA bB
  exact finish R n1 μν μ0 ν0 hx₃ hy₃ b1 b2 b3 b4

/-! ## From labels at the corners to the coordinates -/

lemma label_congr {F G : ℂ → ℝ} {p : ℂ} (h : IsLabel F p) (e : G =ᶠ[𝓝 p] F) : IsLabel G p := by
  obtain ⟨φ, hp, hφ⟩ := h
  obtain ⟨V, hV, oV, pV⟩ := _root_.mem_nhds_iff.1 e
  exact ⟨φ.restrOpen V oV, ⟨hp, pV⟩, fun x hx => (hV hx.2).trans (hφ x hx.1)⟩

lemma oneSided_congr {F G : ℂ → ℝ} {p : ℂ} (h : OneSidedAt F p) (e : G =ᶠ[𝓝 p] F) : OneSidedAt G p := by
  obtain ⟨a, a', a0, a0', aa, C, r, r0, H⟩ := h
  obtain ⟨r', r0', h'⟩ := Metric.eventually_nhds_iff.1 e
  exact ⟨a, a', a0, a0', aa, C, min r r', lt_min r0 r0', fun x hx y hy exy => H x (ball_subset_ball (min_le_left _ _) hx) y (ball_subset_ball (min_le_left _ _) hy)
    (by rw [← h' (lt_of_lt_of_le hx (min_le_right _ _)), ← h' (lt_of_lt_of_le hy (min_le_right _ _))]; exact exy)⟩

lemma label_scale {F : ℂ → ℝ} {κ x : ℂ} (κ0 : κ ≠ 0) (h : IsLabel F (κ * x)) : IsLabel (fun z => F (κ * z)) x := by
  obtain ⟨φ, hp, hφ⟩ := h
  exact ⟨(Homeomorph.mulLeft₀ κ κ0).toOpenPartialHomeomorph.trans φ, ⟨mem_univ _, hp⟩, fun z hz => hφ _ hz.2⟩

lemma oneSided_scale {F : ℂ → ℝ} {κ x : ℂ} (κ0 : κ ≠ 0) (h : OneSidedAt (fun z => F (κ * z)) x) : OneSidedAt F (κ * x) := by
  obtain ⟨a, a', a0, a0', aa, C, r, r0, H⟩ := h
  have n0 : 0 < ‖κ‖ := norm_pos_iff.2 κ0
  have inn : ∀ u v : ℂ, ⟪κ * u, κ * v⟫ = ‖κ‖ ^ 2 * ⟪u, v⟫ := fun u v => by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp [Complex.inner]; ring
  have back : ∀ y ∈ ball (κ * x) (r * ‖κ‖), ∃ z ∈ ball x r, y = κ * z := fun y hy => ⟨y / κ, by
    rw [mem_ball_iff_norm] at hy ⊢
    rw [show y / κ - x = (y - κ * x) / κ by field_simp, norm_div, div_lt_iff₀ n0]; exact hy, by field_simp⟩
  refine ⟨κ * a, κ * a', mul_ne_zero κ0 a0, mul_ne_zero κ0 a0', by rw [inn, aa, mul_zero], C, r * ‖κ‖, by positivity, fun y hy y' hy' e p => ?_⟩
  obtain ⟨z, hz, rfl⟩ := back y hy
  obtain ⟨z', hz', rfl⟩ := back y' hy'
  rw [← mul_sub, inn] at p ⊢
  rw [inn]
  have := mul_le_mul_of_nonneg_left (H z hz z' hz' e (nonneg_of_mul_nonneg_right p (by positivity))) (show 0 ≤ ‖κ‖ ^ 2 by positivity)
  linarith

/-- A label is near `p` a continuous function on the plane. -/
lemma glob {F : ℂ → ℝ} {p : ℂ} (h : IsLabel F p) : ∃ g : ℂ → ℝ, Continuous g ∧ ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ x ∈ V, g =ᶠ[𝓝 x] F := by
  obtain ⟨φ, hp, hφ⟩ := h
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 φ.open_source p hp
  have c : ContinuousOn F φ.source := (continuous_snd.comp_continuousOn φ.continuousOn).congr hφ
  obtain ⟨g, cg, hg⟩ := tietze (f := fun x => F (p + x)) (r := r / 2) (c.comp (by fun_prop) fun x hx => hr (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; have := mem_closedBall_zero_iff.1 hx; linarith))
  refine ⟨fun x => g (x - p), by fun_prop, ball p (r / 2), isOpen_ball, mem_ball_self (by positivity), fun x hx => ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [hg _ (mem_closedBall_zero_iff.2 (mem_ball_iff_norm.1 hy).le), add_sub_cancel]

/-- **`theorem3` for one position of the corners.** `z_j = κ_j x`, `z_k = κ_k y`, `z_l = κ_l (x - y)`, `z_m = κ_m (μx + νy)`. -/
theorem squares {t : Fin 4 → ℂ → ℝ} {O : Set (ℂ × ℂ)} {j k l m : Fin 4} (jk : j ≠ k) (jl : j ≠ l) (jm : j ≠ m) (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m)
    {κj κk κl κm : ℂ} (hj : κj ≠ 0) (hk : κk ≠ 0) (hl : κl ≠ 0) (hm : κm ≠ 0) (μν : μ + ν = 1) (μ0 : 0 < μ) (ν0 : 0 < ν ∨ μ = 2)
    (el : ∀ M u : ℂ, sq M u l = κl * (sq M u j / κj - sq M u k / κk)) (em : ∀ M u : ℂ, sq M u m = κm * (μ * (sq M u j / κj) + ν * (sq M u k / κk)))
    (oO : IsOpen O) (nO : O.Nonempty) (ht : ∀ Q ∈ O, ∀ i, IsLabel (t i) (sq Q.1 Q.2 i)) (σ0 : σ ≠ 0)
    (H : ∀ Q ∈ O, ∀ Q' ∈ O, L t j Q = L t j Q' → L t k Q = L t k Q' → 0 ≤ σ * ((L t l Q' - L t l Q) * (L t m Q' - L t m Q))) :
    ∃ Q ∈ O, ∃ i, OneSidedAt (t i) (sq Q.1 Q.2 i) := by
  by_contra! no
  obtain ⟨Q₀, hQ₀⟩ := nO
  choose F cF V oV pV eF using fun i => glob (ht Q₀ hQ₀ i)
  let N : Set (ℂ × ℂ) := O ∩ ⋂ i, {Q | sq Q.1 Q.2 i ∈ V i}
  have oN : IsOpen N := oO.inter (isOpen_iInter_of_finite fun i => (oV i).preimage (sq_cont i))
  have N₀ : Q₀ ∈ N := ⟨hQ₀, mem_iInter.2 pV⟩
  have inV : ∀ Q ∈ N, ∀ i, sq Q.1 Q.2 i ∈ V i := fun Q hQ i => mem_iInter.1 hQ.2 i
  have val : ∀ Q ∈ N, ∀ i, F i (sq Q.1 Q.2 i) = L t i Q := fun Q hQ i => (eF i _ (inV Q hQ i)).self_of_nhds
  have lab : ∀ Q ∈ N, ∀ i, IsLabel (F i) (sq Q.1 Q.2 i) := fun Q hQ i => label_congr (ht Q hQ.1 i) (eF i _ (inV Q hQ i))
  have one : ∀ Q ∈ N, ∀ i, ¬ OneSidedAt (F i) (sq Q.1 Q.2 i) := fun Q hQ i h => no Q hQ.1 i (oneSided_congr h (eF i _ (inV Q hQ i)).symm)
  -- the squares in the coordinates `x`, `y`
  let q : ℂ × ℂ → ℂ × ℂ := fun p => G j k (κj * p.1, κk * p.2)
  have cq : Continuous q := Gc.comp (by fun_prop)
  have qj : ∀ p, sq (q p).1 (q p).2 j = κj * p.1 := fun p => G1 _
  have qk : ∀ p, sq (q p).1 (q p).2 k = κk * p.2 := fun p => G2 jk _
  have ql : ∀ p, sq (q p).1 (q p).2 l = κl * (p.1 - p.2) := fun p => by rw [el, qj, qk, mul_div_cancel_left₀ _ hj, mul_div_cancel_left₀ _ hk]
  have qm : ∀ p, sq (q p).1 (q p).2 m = κm * (μ * p.1 + ν * p.2) := fun p => by rw [em, qj, qk, mul_div_cancel_left₀ _ hj, mul_div_cancel_left₀ _ hk]
  let co : ℂ × ℂ → ℂ × ℂ := fun Q => (sq Q.1 Q.2 j / κj, sq Q.1 Q.2 k / κk)
  have qco : ∀ Q, q (co Q) = Q := fun Q => by simp only [q, co]; rw [mul_div_cancel₀ _ hj, mul_div_cancel₀ _ hk]; exact G3 jk Q
  have cco : Continuous co := ((sq_cont j).div_const _).prodMk ((sq_cont k).div_const _)
  obtain ⟨UA, UB, oA, oB, xA, yB, hN⟩ := isOpen_prod_iff.1 (oN.preimage cq) (co Q₀).1 (co Q₀).2 (by rw [mem_preimage, Prod.mk.eta, qco]; exact N₀)
  have hN : ∀ x ∈ UA, ∀ y ∈ UB, q (x, y) ∈ N := fun x hx y hy => hN (mk_mem_prod hx hy)
  have e1 : ∀ x y : ℂ, ((1 : ℝ) : ℂ) * x + ((-1 : ℝ) : ℂ) * y = x - y := fun x y => by push_cast; ring
  have labl : ∀ x ∈ UA, ∀ y ∈ UB, IsLabel (fun z => F l (κl * z)) (((1 : ℝ) : ℂ) * x + ((-1 : ℝ) : ℂ) * y) := fun x hx y hy => label_scale hl (by
    have := lab _ (hN x hx y hy) l; rwa [ql, ← e1] at this)
  have labm : ∀ x ∈ UA, ∀ y ∈ UB, IsLabel (fun z => F m (κm * z)) (μ * x + ν * y) := fun x hx y hy => label_scale hm (by
    have := lab _ (hN x hx y hy) m; rwa [qm] at this)
  have R : Reg (fun z => F j (κj * z)) (fun z => F k (κk * z)) (fun z => F l (κl * z)) (fun z => F m (κm * z)) 1 (-1) μ ν σ UA UB :=
    { oA := oA, oB := oB, cA := by have := cF j; fun_prop, cB := by have := cF k; fun_prop, cD := by have := cF l; fun_prop, cC := by have := cF m; fun_prop
      lA := fun x hx => label_scale hj (by have := lab _ (hN x hx _ yB) j; rwa [qj] at this)
      lB := fun y hy => label_scale hk (by have := lab _ (hN _ xA y hy) k; rwa [qk] at this)
      eD := fun x hx y hy => (labl x hx y hy).noext.2
      eC := fun x hx y hy => (labm x hx y hy).noext.2
      sA := fun x hx h => one _ (hN x hx _ yB) j (by rw [qj]; exact oneSided_scale hj h)
      sB := fun y hy h => one _ (hN _ xA y hy) k (by rw [qk]; exact oneSided_scale hk h)
      sD := fun x hx y hy h => one _ (hN x hx y hy) l (by rw [ql, ← e1]; exact oneSided_scale hl h)
      sC := fun x hx y hy h => one _ (hN x hx y hy) m (by rw [qm]; exact oneSided_scale hm h)
      σ0 := σ0
      nc := fun x hx x' hx' y hy y' hy' h1 h2 => by
        have a := hN x hx y hy; have b := hN x' hx' y' hy'
        have := H _ a.1 _ b.1 (by rw [← val _ a, ← val _ b, qj, qj]; exact h1) (by rw [← val _ a, ← val _ b, qk, qk]; exact h2)
        rw [← val _ a, ← val _ b, ← val _ a, ← val _ b, ql, ql, qm, qm] at this
        rw [e1, e1]; exact this }
  obtain ⟨O', sO, oO', ⟨p₀, hp₀⟩, e₁, e₂, e₃, h1, h2, h3, K⟩ := chain R μν μ0 ν0 xA yB
  have coq : ∀ p, co (q p) = p := fun p => by simp only [co]; rw [qj, qk, mul_div_cancel_left₀ _ hj, mul_div_cancel_left₀ _ hk]
  have sub : ∀ Q ∈ co ⁻¹' O', Q ∈ N := fun Q hQ => by have := sO hQ; rw [← qco Q]; exact hN _ this.1 _ this.2
  have v1 : ∀ Q ∈ co ⁻¹' O', F j (κj * (co Q).1) = L t j Q := fun Q hQ => by rw [← val _ (sub Q hQ)]; simp only [co]; rw [mul_div_cancel₀ _ hj]
  have v2 : ∀ Q ∈ co ⁻¹' O', F k (κk * (co Q).2) = L t k Q := fun Q hQ => by rw [← val _ (sub Q hQ)]; simp only [co]; rw [mul_div_cancel₀ _ hk]
  have v3 : ∀ Q ∈ co ⁻¹' O', F l (κl * ((co Q).1 - (co Q).2)) = L t l Q := fun Q hQ => by rw [← val _ (sub Q hQ), el]
  have v4 : ∀ Q ∈ co ⁻¹' O', F m (κm * (μ * (co Q).1 + ν * (co Q).2)) = L t m Q := fun Q hQ => by rw [← val _ (sub Q hQ), em]
  have fin : ∀ i : Fin 4, ∀ ε : Fin 4 → ℝ, (∀ i, ε i ≠ 0) → ParW633.OrdL t (co ⁻¹' O') ε i → False := fun i ε hε ho => by
    obtain ⟨Q, hQ, h | h⟩ := ParW633.theorem1 i (oO'.preimage cco) ⟨q p₀, by rw [mem_preimage, coq]; exact hp₀⟩ (fun Q hQ i => (ht Q (sub Q hQ).1 i).leaf) (fun i _ => hε i) ho
    · exact no Q (sub Q hQ).1 _ (of_lip h)
    · exact no Q (sub Q hQ).1 _ (of_lip h)
  rcases K with K | K
  · refine fin k (fun i => if i = j then e₁ else if i = l then e₂ else e₃) (fun i => by split_ifs <;> assumption) fun Q hQ Q' hQ' e h => ?_
    have a := h j jk; have b := h l kl.symm; have c := h m km.symm
    simp only [ite_true, jl.symm, jm.symm, lm.symm, ite_false] at a b c
    have ey : (co Q').2 = (co Q).2 := by simp only [co]; rw [e]
    refine K (co Q).1 (co Q').1 (co Q).2 hQ (by rw [← ey]; exact hQ') ?_ ?_ ?_
    · beta_reduce; rw [v1 Q hQ, v1 Q' hQ']; exact a
    · beta_reduce; rw [v3 Q hQ, ← ey, v3 Q' hQ']; exact b
    · beta_reduce; rw [v4 Q hQ, ← ey, v4 Q' hQ']; exact c
  · refine fin j (fun i => if i = k then e₁ else if i = l then e₂ else e₃) (fun i => by split_ifs <;> assumption) fun Q hQ Q' hQ' e h => ?_
    have a := h k jk.symm; have b := h l jl.symm; have c := h m jm.symm
    simp only [ite_true, kl.symm, km.symm, lm.symm, ite_false] at a b c
    have ex : (co Q').1 = (co Q).1 := by simp only [co]; rw [e]
    refine K (co Q).1 (co Q).2 (co Q').2 hQ (by rw [← ex]; exact hQ') ?_ ?_ ?_
    · beta_reduce; rw [v2 Q hQ, v2 Q' hQ']; exact a
    · beta_reduce; rw [v3 Q hQ, ← ex, v3 Q' hQ']; exact b
    · beta_reduce; rw [v4 Q hQ, ← ex, v4 Q' hQ']; exact c

lemma positions : ∀ j k l m : Fin 4, j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m →
    (k = 2 + j ∧ (l = 1 + j ∧ m = 3 + j ∨ m = 1 + j ∧ l = 3 + j)) ∨ (k = 1 + j ∧ (l = 2 + j ∧ m = 3 + j ∨ m = 2 + j ∧ l = 3 + j)) ∨ (j = 1 + k ∧ (l = 2 + k ∧ m = 3 + k ∨ m = 2 + k ∧ l = 3 + k)) := by decide

lemma dist4 : ∀ j : Fin 4, j ≠ 1 + j ∧ j ≠ 2 + j ∧ j ≠ 3 + j ∧ 1 + j ≠ 2 + j ∧ 1 + j ≠ 3 + j ∧ 2 + j ≠ 3 + j := by decide

/-- **No crossed rectangle of one kind.** `O` a non-empty open set of squares, near each of the four corners of each of them a `C⁰` foliation (the four need not belong together). If `O` contains no crossed rectangle of ONE kind `{jk}`, then at a corner of a square of `O` the leaves are graphs over one direction with chord slopes bounded on one side. -/
theorem theorem3 {t : Fin 4 → ℂ → ℝ} {O : Set (ℂ × ℂ)} {j k l m : Fin 4} (jk : j ≠ k) (jl : j ≠ l) (jm : j ≠ m) (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m) (oO : IsOpen O) (nO : O.Nonempty)
    (ht : ∀ Q ∈ O, ∀ i, IsLabel (t i) (sq Q.1 Q.2 i)) (no : ¬ Crossed t O j k l m) : ∃ Q ∈ O, ∃ i, OneSidedAt (t i) (sq Q.1 Q.2 i) := by
  obtain ⟨O', sO, oO', nO', σ, hσ, H⟩ := kind jk l m oO nO ht no
  have σ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have ht' : ∀ Q ∈ O', ∀ i, IsLabel (t i) (sq Q.1 Q.2 i) := fun Q hQ => ht Q (sO hQ)
  have H' : ∀ Q ∈ O', ∀ Q' ∈ O', L t j Q = L t j Q' → L t k Q = L t k Q' → 0 ≤ σ * ((L t m Q' - L t m Q) * (L t l Q' - L t l Q)) := fun Q a Q' b c d => by rw [mul_comm (L t m Q' - _)]; exact H Q a Q' b c d
  have c1 : (1 - I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  have c2 : (1 + I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  have tu : ∀ (M u : ℂ) (j n : Fin 4), sq M u (n + j) = sq M (u * I ^ (j : ℕ)) n := fun M u j n => (ParW633.sq_turn M u n j).symm
  have tu0 : ∀ (M u : ℂ) (j : Fin 4), sq M u j = sq M (u * I ^ (j : ℕ)) 0 := fun M u j => by simp [Gap.ParW591.sq]
  have I3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have q1 : ∀ z : ℂ, z / (1 - I) = z * (1 + I) / 2 := fun z => by rw [div_eq_div_iff c1 two_ne_zero]; linear_combination z * I_sq
  have q2 : ∀ z : ℂ, z / -(1 + I) = -(z * (1 - I)) / 2 := fun z => by rw [div_eq_div_iff (neg_ne_zero.2 c2) two_ne_zero]; linear_combination z * I_sq
  have q3 : ∀ z : ℂ, z / I = -(z * I) := fun z => by rw [div_eq_iff I_ne_zero]; linear_combination z * I_sq
  have q4 : ∀ z : ℂ, z / (-(1 - I) / 2) = -(z * (1 + I)) := fun z => by rw [div_eq_iff (div_ne_zero (neg_ne_zero.2 c1) two_ne_zero)]; linear_combination (z / 2) * I_sq
  -- opposite corners
  have diag : ∀ j : Fin 4, (∀ Q ∈ O', ∀ Q' ∈ O', L t j Q = L t j Q' → L t (2 + j) Q = L t (2 + j) Q' → 0 ≤ σ * ((L t (1 + j) Q' - L t (1 + j) Q) * (L t (3 + j) Q' - L t (3 + j) Q))) → ∃ Q ∈ O', ∃ i, OneSidedAt (t i) (sq Q.1 Q.2 i) := fun j H => by
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist4 j
    refine squares (μ := 1 / 2) (ν := 1 / 2) (κj := 1 - I) (κk := -(1 + I)) (κl := 1) (κm := -2 * I) d2 d1 d3 d4.symm d6 d5 c1 (neg_ne_zero.2 c2) one_ne_zero (by simp) (by norm_num) (by norm_num) (.inl (by norm_num)) (fun M u => ?_) (fun M u => ?_) oO' nO' ht' σ0 H
    · rw [tu, tu, tu0 M u j, q1, q2]; simp only [Gap.ParW591.sq]
      generalize u * I ^ (j : ℕ) = v
      simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      ring_nf; simp only [I_sq, I3]; ring
    · rw [tu, tu, tu0 M u j, q1, q2]; simp only [Gap.ParW591.sq]
      generalize u * I ^ (j : ℕ) = v
      simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      push_cast; ring_nf; simp only [I_sq, I3, I_pow_four]; try ring
  -- neighbours
  have side : ∀ j : Fin 4, (∀ Q ∈ O', ∀ Q' ∈ O', L t j Q = L t j Q' → L t (1 + j) Q = L t (1 + j) Q' → 0 ≤ σ * ((L t (2 + j) Q' - L t (2 + j) Q) * (L t (3 + j) Q' - L t (3 + j) Q))) → ∃ Q ∈ O', ∃ i, OneSidedAt (t i) (sq Q.1 Q.2 i) := fun j H => by
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dist4 j
    refine squares (μ := 2) (ν := -1) (κj := I) (κk := -(1 - I) / 2) (κl := 1) (κm := (1 + I) / 2) d1 d2 d3 d4 d5 d6 I_ne_zero (div_ne_zero (neg_ne_zero.2 c1) two_ne_zero) one_ne_zero (div_ne_zero c2 two_ne_zero) (by norm_num) (by norm_num) (.inr rfl) (fun M u => ?_) (fun M u => ?_) oO' nO' ht' σ0 H
    · rw [tu, tu, tu0 M u j, q3, q4]; simp only [Gap.ParW591.sq]
      generalize u * I ^ (j : ℕ) = v
      simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      ring_nf
    · rw [tu, tu, tu0 M u j, q3, q4]; simp only [Gap.ParW591.sq]
      generalize u * I ^ (j : ℕ) = v
      simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      push_cast; ring_nf; simp only [I_sq, I3, I_pow_four]; try ring
  have done : ∃ Q ∈ O', ∃ i, OneSidedAt (t i) (sq Q.1 Q.2 i) := by
    rcases positions j k l m jk jl jm kl km lm with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact diag _ H
    · exact diag _ H'
    · exact side _ H
    · exact side _ H'
    · exact side _ fun Q a Q' b c d => H Q a Q' b d c
    · exact side _ fun Q a Q' b c d => H' Q a Q' b d c
  obtain ⟨Q, hQ, h⟩ := done
  exact ⟨Q, sO hQ, h⟩

#print axioms chain
#print axioms squares
#print axioms theorem3

end Gap.ParW639
