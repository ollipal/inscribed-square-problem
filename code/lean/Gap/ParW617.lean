import Gap.ParW616

/-!
# ParW617: (ORD) on one open set of squares, for `C⁰` foliations

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639). Compare Proposition 7.1.

* `IsLabel t p`: near `p` the function `t` is the second coordinate of a chart (a homeomorphism from an open set of the plane onto an open set of `ℝ × ℝ`): the label of the leaves of a `C⁰` foliation.
* `IsLabel.leaf`: a `C⁰` foliation gives the weak properties of `ParW616.Leaf`: no local extremum, and `Chords` (the ordered pairs of points of one plaque of a chart box form a convex set in the coordinates).
* `graphs`: `LipAt` in words: in a neighbourhood of `p` every plaque is a curve `s ↦ g s`, `s` in an interval, with `⟨g s, e⟩ = s` and `|g s - g s'| ≤ |s - s'|`: a Lipschitz graph over the direction `e` (`|e| ≥ 1`; the constant is hidden in the length of `e`).
* **`theoremC_fol`**: `ParW616.theoremC` for labels in charts, conclusion as graphs.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW617

open Set Filter Topology Metric Complex
open Gap.ParW591 (sq)
open Gap.ParW595 (Ord)
open Gap.ParW613 Gap.ParW616
open scoped RealInnerProductSpace

/-- `t` is a label of a `C⁰` foliation near `p`. -/
def IsLabel (t : ℂ → ℝ) (p : ℂ) : Prop := ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), p ∈ e.source ∧ ∀ x ∈ e.source, t x = (e x).2

/-- A box about `p` inside `U`. -/
lemma box {e : OpenPartialHomeomorph ℂ (ℝ × ℝ)} {p : ℂ} (hp : p ∈ e.source) {U : Set ℂ} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, ball (e p) r ⊆ e.target ∧ ∀ q ∈ ball (e p) r, e.symm q ∈ U := by
  have h1 := (e.continuousAt_symm (e.map_source hp)).tendsto
  rw [e.left_inv hp] at h1
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hp)) (h1 hU))
  exact ⟨r, r0, fun q hq => (hr hq).1, fun q hq => (hr hq).2⟩

lemma mem_pball {q p : ℝ × ℝ} {r : ℝ} : q ∈ ball p r ↔ |q.1 - p.1| < r ∧ |q.2 - p.2| < r := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]

lemma label_symm {t : ℂ → ℝ} {e : OpenPartialHomeomorph ℂ (ℝ × ℝ)} (h : ∀ x ∈ e.source, t x = (e x).2) {q : ℝ × ℝ} (hq : q ∈ e.target) :
    t (e.symm q) = q.2 := by rw [h _ (e.map_target hq), e.right_inv hq]

lemma IsLabel.noext {t : ℂ → ℝ} {p : ℂ} (h : IsLabel t p) : ContinuousAt t p ∧ ¬ IsLocalExtr t p := by
  obtain ⟨e, hp, he⟩ := h
  refine ⟨(continuous_snd.continuousAt.comp (e.continuousAt hp)).congr ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hp] with x hx using (he x hx).symm
  have key : ∀ U ∈ 𝓝 p, (∃ x ∈ U, t x < t p) ∧ ∃ x ∈ U, t p < t x := fun U hU => by
    obtain ⟨r, r0, h1, h2⟩ := box hp hU
    have m1 : ((e p).1, (e p).2 - r / 2) ∈ ball (e p) r := mem_pball.2 ⟨by simpa using r0, by simp only; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith⟩
    have m2 : ((e p).1, (e p).2 + r / 2) ∈ ball (e p) r := mem_pball.2 ⟨by simpa using r0, by simp only; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith⟩
    exact ⟨⟨_, h2 _ m1, by rw [label_symm he (h1 m1), he p hp]; simp only; linarith⟩, ⟨_, h2 _ m2, by rw [label_symm he (h1 m2), he p hp]; simp only; linarith⟩⟩
  rintro (h | h)
  · obtain ⟨x, hx, hx'⟩ := (key _ h).1
    have : t p ≤ t x := hx
    linarith
  · obtain ⟨x, hx, hx'⟩ := (key _ h).2
    have : t x ≤ t p := hx
    linarith

lemma IsLabel.near {t : ℂ → ℝ} {p : ℂ} (h : IsLabel t p) : ∀ᶠ x in 𝓝 p, IsLabel t x := by
  obtain ⟨e, hp, he⟩ := h
  filter_upwards [e.open_source.mem_nhds hp] with x hx using ⟨e, hx, he⟩

/-- **A `C⁰` foliation gives the weak properties.** -/
theorem IsLabel.leaf {t : ℂ → ℝ} {p : ℂ} (h : IsLabel t p) : Leaf t p := by
  refine ⟨h.near.mono fun x hx => hx.noext, fun U hU => ?_⟩
  obtain ⟨e, hp, he⟩ := h
  obtain ⟨r, r0, h1, h2⟩ := box hp hU
  -- ordered pairs of points of one plaque, in the coordinates
  let A : Set (ℝ × ℝ × ℝ) := {q | q.1 < q.2.1 ∧ (q.1, q.2.2) ∈ ball (e p) r ∧ (q.2.1, q.2.2) ∈ ball (e p) r}
  have cA : Convex ℝ A := by
    rintro ⟨a, b, c⟩ ⟨x1, x2, x3⟩ ⟨a', b', c'⟩ ⟨y1, y2, y3⟩ α β α0 β0 αβ
    refine ⟨?_, (convex_ball (e p) r) x2 y2 α0 β0 αβ, (convex_ball (e p) r) x3 y3 α0 β0 αβ⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at x1 y1 ⊢
    rcases α0.eq_or_lt with h | h
    · have : β = 1 := by linarith
      subst h; subst this; simpa using y1
    · nlinarith [mul_lt_mul_of_pos_left x1 h, mul_le_mul_of_nonneg_left y1.le β0]
  refine ⟨e.source ∩ e ⁻¹' ball (e p) r, (e.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ r0) |> inter_mem (e.open_source.mem_nhds hp),
    (fun q : ℝ × ℝ × ℝ => (e.symm (q.1, q.2.2), e.symm (q.2.1, q.2.2))) '' A, cA.isPreconnected.image _ ?_, ?_, ?_⟩
  · refine ContinuousOn.prodMk ?_ ?_
    · exact e.continuousOn_symm.comp (by fun_prop) fun q hq => h1 hq.2.1
    · exact e.continuousOn_symm.comp (by fun_prop) fun q hq => h1 hq.2.2
  · rintro _ ⟨q, ⟨q1, q2, q3⟩, rfl⟩
    refine ⟨h2 _ q2, h2 _ q3, fun h => ?_, ?_⟩
    · have := congrArg Prod.fst (e.symm.injOn (h1 q2) (h1 q3) h)
      simp only at this; linarith
    · simp only; rw [label_symm he (h1 q2), label_symm he (h1 q3)]
  · rintro x ⟨xs, xb⟩ y ⟨ys, yb⟩ ne hxy
    rw [he x xs, he y ys] at hxy
    have hne : (e x).1 ≠ (e y).1 := fun h => ne (e.injOn xs ys (Prod.ext h hxy))
    have ex : e.symm ((e x).1, (e x).2) = x := e.left_inv xs
    have ey : e.symm ((e y).1, (e y).2) = y := e.left_inv ys
    rcases lt_or_gt_of_ne hne with h | h
    · left; exact ⟨((e x).1, (e y).1, (e x).2), ⟨h, xb, by simp only; rw [hxy]; exact yb⟩, by simp only; rw [ex, hxy, ey]⟩
    · right; exact ⟨((e y).1, (e x).1, (e y).2), ⟨h, yb, by simp only; rw [← hxy]; exact xb⟩, by simp only; rw [ey, ← hxy, ex]⟩

/-- Near `p` every leaf is a Lipschitz graph over one direction: `s ↦ g s`, `s` in an interval, `⟨g s, e⟩ = s`, `|g s - g s'| ≤ |s - s'|`. -/
def Graphs (t : ℂ → ℝ) (p : ℂ) : Prop := ∃ e : ℂ, ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧ ∀ c : ℝ, ∃ J : Set ℝ, OrdConnected J ∧ ∃ g : ℝ → ℂ,
  {x ∈ W | t x = c} = g '' J ∧ (∀ s ∈ J, ⟪g s, e⟫ = s) ∧ ∀ s ∈ J, ∀ s' ∈ J, ‖g s - g s'‖ ≤ |s - s'|

theorem graphs {t : ℂ → ℝ} {p : ℂ} (h : IsLabel t p) (hL : LipAt t p) : Graphs t p := by
  obtain ⟨φ, hp, he⟩ := h
  obtain ⟨e, r, r0, H⟩ := hL
  obtain ⟨ρ, ρ0, h1, h2⟩ := box hp (ball_mem_nhds p r0)
  have oW : IsOpen (φ.source ∩ φ ⁻¹' ball (φ p) ρ) := φ.isOpen_inter_preimage isOpen_ball
  have WB : ∀ x ∈ φ.source ∩ φ ⁻¹' ball (φ p) ρ, x ∈ ball p r := fun x hx => by have := h2 _ hx.2; rwa [φ.left_inv hx.1] at this
  refine ⟨e, _, oW, ⟨hp, mem_ball_self ρ0⟩, fun c => ?_⟩
  set P := {x ∈ φ.source ∩ φ ⁻¹' ball (φ p) ρ | t x = c} with hP
  have inj : InjOn (fun x => ⟪x, e⟫) P := fun x hx y hy hxy => by
    have := H x (WB x hx.1) y (WB y hy.1) (hx.2.trans hy.2.symm)
    simp only at hxy
    rw [inner_sub_left, hxy, sub_self, abs_zero, norm_le_zero_iff, sub_eq_zero] at this
    exact this.symm
  -- the plaque is connected
  have cP : IsPreconnected P := by
    have : P = φ.symm '' (ball (φ p) ρ ∩ {q | q.2 = c}) := by
      ext x; constructor
      · rintro ⟨⟨a, b⟩, d⟩; exact ⟨φ x, ⟨b, (he x a).symm.trans d⟩, φ.left_inv a⟩
      · rintro ⟨q, ⟨q1, q2⟩, rfl⟩
        exact ⟨⟨φ.map_target (h1 q1), by rw [mem_preimage, φ.right_inv (h1 q1)]; exact q1⟩, (label_symm he (h1 q1)).trans q2⟩
    rw [this]
    refine IsPreconnected.image (Convex.isPreconnected ((convex_ball _ _).inter ?_)) _ (φ.continuousOn_symm.mono fun q hq => h1 hq.1)
    rintro ⟨a, b⟩ (hb : b = c) ⟨a', b'⟩ (hb' : b' = c) α β _ _ αβ
    change α * b + β * b' = c
    rw [hb, hb', ← add_mul, αβ, one_mul]
  refine ⟨(fun x => ⟪x, e⟫) '' P, (cP.image _ (by fun_prop)).ordConnected, Function.invFunOn (fun x => ⟪x, e⟫) P, ?_, ?_, ?_⟩
  · ext x; constructor
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, inj.leftInvOn_invFunOn hx⟩
    · rintro ⟨s, hs, rfl⟩; exact Function.invFunOn_mem hs
  · intro s hs; exact Function.invFunOn_eq (f := fun x => ⟪x, e⟫) hs
  · intro s hs s' hs'
    have a := Function.invFunOn_mem hs
    have b := Function.invFunOn_mem hs'
    have a' := Function.invFunOn_eq (f := fun x => ⟪x, e⟫) hs
    have b' := Function.invFunOn_eq (f := fun x => ⟪x, e⟫) hs'
    have := H _ (WB _ b.1) _ (WB _ a.1) (b.2.trans a.2.symm)
    rwa [inner_sub_left, a', b'] at this

/-- **Lipschitz leaves, for `C⁰` foliations.** -/
theorem theoremC_fol {t : Fin 4 → ℂ → ℝ} {O : Set (ℂ × ℂ)} {ε : Fin 4 → ℝ} (oO : IsOpen O) (nO : O.Nonempty)
    (ht : ∀ Q ∈ O, ∀ j, IsLabel (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, ε j ≠ 0) (H : Ord (lab t O) ε) :
    ∃ Q ∈ O, Graphs (t 0) (sq Q.1 Q.2 0) ∨ Graphs (t 1) (sq Q.1 Q.2 1) := by
  obtain ⟨Q, hQ, h⟩ := theoremC oO nO (fun Q hQ j => (ht Q hQ j).leaf) hε H
  exact ⟨Q, hQ, h.imp (graphs (ht Q hQ 0)) (graphs (ht Q hQ 1))⟩

#print axioms IsLabel.leaf
#print axioms theoremC_fol

end Gap.ParW617
