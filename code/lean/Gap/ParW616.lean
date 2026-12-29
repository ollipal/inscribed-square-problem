import Gap.ParW591
import Gap.ParW595
import Gap.ParW615

/-!
# ParW616: (ORD) on one open set of squares gives Lipschitz leaves

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639). Compare Proposition 7.1.

**In plain words.** `t 0, …, t 3` are labels of the leaves near the four corners of the squares of an open set `𝒪`. If no two squares of `𝒪` are strictly comparable with the signs `ε` (this is (ORD)), then near corner 0 or corner 1 of some square of `𝒪` the leaves are Lipschitz graphs over one direction, with one constant.

* `Leaf F p`: the weak notion of a leaf label: near `p` continuous and without local extremum, and `Chords F p` (`ParW613`).
* `ord_weak`: under (ORD) no two squares of `𝒪` have all `ε_jΔt_j ≥ 0` and two of them `> 0`.
* `dich`: at every square of `𝒪`: a fold at corner 0 (8.1), or `LipAt` at corner 0 or 1.
* **`theoremC`**.

**Assumed / not used.** `ε j ≠ 0` (any real numbers). The four labels need not come from one foliation; `Chords` is used for `t 0` only (stated for all four). `𝒪` may contain degenerate squares.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW616

open Set Filter Topology Metric Complex
open Gap.ParW591 (sq)
open Gap.ParW595 (Ord)
open Gap.ParW611 Gap.ParW613 Gap.ParW614 Gap.ParW615
open scoped RealInnerProductSpace

/-- **Leaf label, weak form.** -/
structure Leaf (F : ℂ → ℝ) (p : ℂ) : Prop where
  loc : ∀ᶠ x in 𝓝 p, ContinuousAt F x ∧ ¬ IsLocalExtr F x
  ch : Chords F p

/-- The labels of the squares of `𝒪`. -/
noncomputable def lab (t : Fin 4 → ℂ → ℝ) (O : Set (ℂ × ℂ)) (Q : O) (j : Fin 4) : ℝ := t j (sq Q.1.1 Q.1.2 j)

lemma ext_mul {F : ℂ → ℝ} {c : ℝ} (c0 : c ≠ 0) {x : ℂ} (h : IsLocalExtr (fun z => c * F z) x) : IsLocalExtr F x := by
  rcases lt_or_gt_of_ne c0 with c1 | c1
  · rcases h with h | h
    · exact .inr (h.mono fun z hz => (mul_le_mul_left_of_neg c1).1 hz)
    · exact .inl (h.mono fun z hz => (mul_le_mul_left_of_neg c1).1 hz)
  · rcases h with h | h
    · exact .inl (h.mono fun z hz => (mul_le_mul_iff_right₀ c1).1 hz)
    · exact .inr (h.mono fun z hz => (mul_le_mul_iff_right₀ c1).1 hz)

lemma LipAt.of_mul {F : ℂ → ℝ} {c : ℝ} {p : ℂ} (h : LipAt (fun z => c * F z) p) : LipAt F p := by
  obtain ⟨e, r, r0, H⟩ := h
  exact ⟨e, r, r0, fun x hx y hy hxy => H x hx y hy (by simp only [hxy])⟩

lemma ext_comp {F : ℂ → ℝ} {z a : ℂ} (ha : a ≠ 0) {x : ℂ} (h : IsLocalExtr (fun x => F (z + a * x)) x) : IsLocalExtr F (z + a * x) := by
  have cg : ContinuousAt (fun y => (y - z) / a) (z + a * x) := by fun_prop
  have e : (z + a * x - z) / a = x := by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha]
  have t1 : Tendsto (fun y => (y - z) / a) (𝓝 (z + a * x)) (𝓝 x) := by have := cg.tendsto; rwa [e] at this
  have e' : ∀ y, z + a * ((y - z) / a) = y := fun y => by rw [mul_div_cancel₀ _ ha, add_sub_cancel]
  rcases h with h | h
  · left; filter_upwards [t1.eventually h] with y hy; simpa only [e'] using hy
  · right; filter_upwards [t1.eventually h] with y hy; simpa only [e'] using hy

lemma Chords.push {F f : ℂ → ℝ} {z a : ℂ} {c : ℝ} (c0 : c ≠ 0) (ha : a ≠ 0) (e : ∀ᶠ x in 𝓝 (0 : ℂ), f x = c * F (z + a * x)) (h : Chords F z) : Chords f 0 := by
  intro U hU
  have cA : Continuous fun y => (y - z) / a := by fun_prop
  have cB : Continuous fun x => z + a * x := by fun_prop
  have tA : Tendsto (fun y => (y - z) / a) (𝓝 z) (𝓝 0) := cA.tendsto' _ _ (by simp)
  have tB : Tendsto (fun x => z + a * x) (𝓝 0) (𝓝 z) := cB.tendsto' _ _ (by simp)
  have AB : ∀ x, (z + a * x - z) / a = x := fun x => by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha]
  have BA : ∀ y, z + a * ((y - z) / a) = y := fun y => by rw [mul_div_cancel₀ _ ha, add_sub_cancel]
  obtain ⟨V, hV, C, C1, C2, C3⟩ := h _ (tA (inter_mem hU e))
  refine ⟨(fun x => z + a * x) ⁻¹' V ∩ {x | f x = c * F (z + a * x)}, inter_mem (tB hV) e, (fun p : ℂ × ℂ => ((p.1 - z) / a, (p.2 - z) / a)) '' C,
    C1.image _ (by fun_prop), ?_, fun x hx y hy ne hxy => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := C2 p hp
    have b1 : f ((p.1 - z) / a) = _ := a1.2
    have b2 : f ((p.2 - z) / a) = _ := a2.2
    refine ⟨a1.1, a2.1, fun h => a3 ?_, ?_⟩
    · have := congrArg (fun x => z + a * x) h; simpa only [BA] using this
    · simp only; rw [b1, b2, BA, BA, a4]
  · have h1 : F (z + a * x) = F (z + a * y) := mul_left_cancel₀ c0 (by rw [← show f x = _ from hx.2, ← show f y = _ from hy.2, hxy])
    have h2 : z + a * x ≠ z + a * y := fun h => ne (mul_left_cancel₀ ha (add_left_cancel h))
    rcases C3 _ hx.1 _ hy.1 h2 h1 with h | h
    · left; exact ⟨_, h, by simp only [AB]⟩
    · right; exact ⟨_, h, by simp only [AB]⟩

/-! ## The weak form of (ORD) -/

lemma sq_cont (j : Fin 4) : Continuous fun Q : ℂ × ℂ => sq Q.1 Q.2 j := by unfold Gap.ParW591.sq; fun_prop

/-- Two corners are free coordinates. -/
lemma free {l m : Fin 4} (h : l ≠ m) (Q : ℂ × ℂ) : ∃ g : ℂ × ℂ → ℂ × ℂ, Tendsto g (𝓝 (sq Q.1 Q.2 l, sq Q.1 Q.2 m)) (𝓝 Q) ∧
    ∀ p, sq (g p).1 (g p).2 l = p.1 ∧ sq (g p).1 (g p).2 m = p.2 := by
  have d : I ^ (l : ℕ) - I ^ (m : ℕ) ≠ 0 := sub_ne_zero.2 fun e => h (Gap.ParW591.sq_inj (m := 0) (u := 1) one_ne_zero (by simp [Gap.ParW591.sq, e]))
  refine ⟨fun p => (p.1 - (p.1 - p.2) / (I ^ (l : ℕ) - I ^ (m : ℕ)) * I ^ (l : ℕ), (p.1 - p.2) / (I ^ (l : ℕ) - I ^ (m : ℕ))), ?_, fun p => ⟨?_, ?_⟩⟩
  · refine Continuous.tendsto' (by fun_prop) _ _ ?_
    have : (sq Q.1 Q.2 l - sq Q.1 Q.2 m) / (I ^ (l : ℕ) - I ^ (m : ℕ)) = Q.2 := by rw [div_eq_iff d]; simp only [Gap.ParW591.sq]; ring
    simp only [this]
    simp [Gap.ParW591.sq]
  · simp [Gap.ParW591.sq]
  · simp only [Gap.ParW591.sq]; field_simp; ring

lemma others : ∀ j k : Fin 4, j ≠ k → ∃ l m : Fin 4, l ≠ m ∧ ∀ i, i = j ∨ i = k ∨ i = l ∨ i = m := by decide

variable {t : Fin 4 → ℂ → ℝ} {O : Set (ℂ × ℂ)} {ε : Fin 4 → ℝ}

/-- Points near `p` where `ε t` is larger. -/
lemma more {F : ℂ → ℝ} {p : ℂ} {c : ℝ} (c0 : c ≠ 0) (h : ¬ IsLocalExtr F p) : ∃ᶠ x in 𝓝 p, 0 < c * (F x - F p) := by
  have h1 : ¬ IsLocalMax (fun z => c * F z) p := fun h' => h (ext_mul c0 (.inr h'))
  rw [IsLocalMax, IsMaxFilter, not_eventually] at h1
  exact h1.mono fun x hx => by rw [mul_sub]; linarith [not_le.1 hx]

/-- Under (ORD) no two squares have all four `ε_jΔt_j ≥ 0` and two of them `> 0`. -/
theorem ord_weak (oO : IsOpen O) (ht : ∀ Q ∈ O, ∀ j, ContinuousAt (t j) (sq Q.1 Q.2 j) ∧ ¬ IsLocalExtr (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, ε j ≠ 0)
    (H : Ord (lab t O) ε) {Q Q' : ℂ × ℂ} (hQ : Q ∈ O) (hQ' : Q' ∈ O) (h : ∀ j, 0 ≤ ε j * (t j (sq Q'.1 Q'.2 j) - t j (sq Q.1 Q.2 j)))
    {j k : Fin 4} (jk : j ≠ k) (hj : 0 < ε j * (t j (sq Q'.1 Q'.2 j) - t j (sq Q.1 Q.2 j))) (hk : 0 < ε k * (t k (sq Q'.1 Q'.2 k) - t k (sq Q.1 Q.2 k))) : False := by
  obtain ⟨l, m, lm, all⟩ := others j k jk
  obtain ⟨g, g1, g2⟩ := free lm Q'
  have st : ∀ i, 0 < ε i * (t i (sq Q'.1 Q'.2 i) - t i (sq Q.1 Q.2 i)) → ∀ᶠ P in 𝓝 Q', 0 < ε i * (t i (sq P.1 P.2 i) - t i (sq Q.1 Q.2 i)) := fun i hi => by
    have h1 : Tendsto (fun P : ℂ × ℂ => ε i * (t i (sq P.1 P.2 i) - t i (sq Q.1 Q.2 i))) (𝓝 Q') (𝓝 (ε i * (t i (sq Q'.1 Q'.2 i) - t i (sq Q.1 Q.2 i)))) :=
      (((ht Q' hQ' i).1.tendsto.comp (sq_cont i).continuousAt).sub_const _).const_mul _
    exact h1.eventually (lt_mem_nhds hi)
  have ev := g1.eventually ((show ∀ᶠ P in 𝓝 Q', P ∈ O from oO.mem_nhds hQ').and ((st j hj).and (st k hk)))
  rw [nhds_prod_eq] at ev
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 ev
  obtain ⟨x, hx, hx'⟩ := ((more (hε l) (ht Q' hQ' l).2).and_eventually hA).exists
  obtain ⟨y, hy, hy'⟩ := ((more (hε m) (ht Q' hQ' m).2).and_eventually hB).exists
  obtain ⟨k1, k2, k3⟩ := hAB hx' hy'
  refine H ⟨⟨Q, hQ⟩, ⟨g (x, y), k1⟩, fun i => ?_⟩
  simp only [lab]
  rcases all i with rfl | rfl | rfl | rfl
  · exact k2
  · exact k3
  · rw [(g2 (x, y)).1]; have := h i; simp only; rw [mul_sub] at this hx ⊢; linarith
  · rw [(g2 (x, y)).2]; have := h i; simp only; rw [mul_sub] at this hy ⊢; linarith

/-! ## Coordinates -/

/-- The square with `z₁ = z₁* + a₁x`, `z₃ = z₃* + a₃y`. -/
noncomputable def Qs (m u x y : ℂ) : ℂ × ℂ := (m + u * ((1 + I) * x + (1 - I) * y) / 2, u + u * ((1 - I) * x + (1 + I) * y) / 2)

section
variable (m u x y : ℂ)
lemma Q0 : sq (Qs m u x y).1 (Qs m u x y).2 0 = sq m u 0 + (2 * u) * ((x + y) / 2) := by simp [Qs, Gap.ParW591.sq]; ring
lemma Q1 : sq (Qs m u x y).1 (Qs m u x y).2 1 = sq m u 1 + (u * (1 + I)) * x := by
  simp [Qs, Gap.ParW591.sq]; linear_combination (-(u * x) / 2 + u * y / 2) * I_sq
lemma Q2 : sq (Qs m u x y).1 (Qs m u x y).2 2 = sq m u 2 + (u * I) * (x - y) := by simp [Qs, Gap.ParW591.sq]; ring
lemma Q3 : sq (Qs m u x y).1 (Qs m u x y).2 3 = sq m u 3 + (u * (1 - I)) * y := by
  simp [Qs, Gap.ParW591.sq, pow_succ]; linear_combination (u * x / 2 - u * y / 2) * I_sq
end

/-- Tietze: a function continuous on a closed disc agrees there with a continuous function. -/
lemma tietze {f : ℂ → ℝ} {r : ℝ} (h : ContinuousOn f (closedBall 0 r)) : ∃ g : ℂ → ℝ, Continuous g ∧ ∀ x ∈ closedBall (0 : ℂ) r, g x = f x := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall ⟨_, h.restrict⟩
  exact ⟨g, g.continuous, fun x hx => by simpa using DFunLike.congr_fun hg ⟨x, hx⟩⟩

/-- **At one square:** a fold at corner 0, or Lipschitz leaves at corner 0 or 1. -/
theorem dich (oO : IsOpen O) (ht : ∀ Q ∈ O, ∀ j, Leaf (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, ε j ≠ 0) (H : Ord (lab t O) ε) {m u : ℂ} (u0 : u ≠ 0) (hQ : (m, u) ∈ O) :
    Fold (fun z => -ε 0 * t 0 z) (sq m u 0) ∨ LipAt (t 0) (sq m u 0) ∨ LipAt (t 1) (sq m u 1) := by
  have ht' : ∀ Q ∈ O, ∀ j, ContinuousAt (t j) (sq Q.1 Q.2 j) ∧ ¬ IsLocalExtr (t j) (sq Q.1 Q.2 j) := fun Q hQ j => (ht Q hQ j).loc.self_of_nhds
  -- corners, coefficients, signs
  let J : Fin 3 → Fin 4 := ![0, 1, 3]
  let a : Fin 3 → ℂ := ![2 * u, u * (1 + I), u * (1 - I)]
  let s : Fin 3 → ℝ := ![-ε 0, ε 1, ε 3]
  have s0 : ∀ i, s i ≠ 0 := by intro i; fin_cases i <;> simp [s, hε]
  have a0 : ∀ i, a i ≠ 0 := by
    have h1 : (1 + I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
    have h2 : (1 - I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
    intro i; fin_cases i
    · exact mul_ne_zero two_ne_zero u0
    · exact mul_ne_zero u0 h1
    · exact mul_ne_zero u0 h2
  let f : Fin 3 → ℂ → ℝ := fun i x => s i * t (J i) (sq m u (J i) + a i * x)
  -- a radius
  have ev1 : ∀ i, ∀ᶠ x in 𝓝 (0 : ℂ), ContinuousAt (f i) x ∧ ¬ IsLocalExtr (f i) x := fun i => by
    have tB : Tendsto (fun x => sq m u (J i) + a i * x) (𝓝 0) (𝓝 (sq m u (J i))) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [tB.eventually (ht _ hQ (J i)).loc] with x hx
    refine ⟨continuousAt_const.mul (ContinuousAt.comp (f := fun x => sq m u (J i) + a i * x) hx.1 (by fun_prop)), fun h => hx.2 (ext_comp (a0 i) (ext_mul (s0 i) h))⟩
  have ev2 : ∀ᶠ p in 𝓝 ((0, 0) : ℂ × ℂ), Qs m u p.1 p.2 ∈ O := by
    have : Tendsto (fun p : ℂ × ℂ => Qs m u p.1 p.2) (𝓝 (0, 0)) (𝓝 (m, u)) := Continuous.tendsto' (by unfold Qs; fun_prop) _ _ (by simp [Qs])
    exact this.eventually (oO.mem_nhds hQ)
  obtain ⟨r1, r10, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 ev1)
  obtain ⟨r2, r20, h2⟩ := Metric.eventually_nhds_iff.1 ev2
  obtain ⟨R, R0, hR1, hR2⟩ : ∃ R > 0, 2 * R < r1 ∧ 2 * R < r2 := ⟨min r1 r2 / 3, by positivity, by linarith [min_le_left r1 r2, lt_min r10 r20], by linarith [min_le_right r1 r2, lt_min r10 r20]⟩
  have good : ∀ x : ℂ, ‖x‖ ≤ 2 * R → ∀ i, ContinuousAt (f i) x ∧ ¬ IsLocalExtr (f i) x := fun x hx => h1 (by rw [dist_zero_right]; linarith)
  have goodQ : ∀ x y : ℂ, ‖x‖ < 2 * R → ‖y‖ < 2 * R → Qs m u x y ∈ O := fun x y hx hy => h2 (y := (x, y)) (by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt (by simp only; linarith) (by simp only; linarith))
  choose F cF eF using fun i => tietze (r := 2 * R) (f := f i) fun x hx => (good x (by simpa using hx) i).1.continuousWithinAt
  have eF' : ∀ i x, ‖x‖ < 2 * R → F i x = f i x := fun i x hx => eF i x (by simpa using hx.le)
  have near : ∀ i, ∀ x ∈ ball (0 : ℂ) (2 * R), F i =ᶠ[𝓝 x] f i := fun i x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using eF' i y (by simpa using hy)
  have nF : ∀ i, NoExt (F i) 0 (2 * R) := fun i x hx h => (good x (by simpa using (ball_subset_closedBall hx)) i).2 (by
    rcases h with h | h
    · exact .inl ((near i x hx).isLocalMin_iff.1 h)
    · exact .inr ((near i x hx).isLocalMax_iff.1 h))
  -- (★)
  have star : ∀ w, ‖w‖ < R → Star (Df (F 0) w) (Df (F 1) w) (Df (F 2) w) R := by
    intro w hw x y hx hy
    have xw : ‖x + w‖ < 2 * R := (norm_add_le _ _).trans_lt (by linarith)
    have yw : ‖y + w‖ < 2 * R := (norm_add_le _ _).trans_lt (by linarith)
    have mn : ‖(x + y) / 2‖ < R := by
      rw [norm_div]; norm_num; linarith [norm_add_le x y]
    have mw : ‖(x + y) / 2 + w‖ < 2 * R := (norm_add_le _ _).trans_lt (by linarith)
    have hQa := goodQ x y (by linarith) (by linarith)
    have hQb := goodQ _ _ xw yw
    set Qa := Qs m u x y with hQa'
    set Qb := Qs m u (x + w) (y + w) with hQb'
    let d : Fin 4 → ℝ := fun j => ε j * (t j (sq Qb.1 Qb.2 j) - t j (sq Qa.1 Qa.2 j))
    have e0 : Df (F 0) w ((x + y) / 2) = -d 0 := by
      simp only [Df]; rw [eF' 0 _ mw, eF' 0 _ (by linarith)]
      simp only [d, hQa', hQb', Q0, f, s, J, a, Matrix.cons_val_zero]
      rw [show (x + w + (y + w)) / 2 = (x + y) / 2 + w by ring]; ring
    have e1 : Df (F 1) w x = d 1 := by
      simp only [Df]; rw [eF' 1 _ xw, eF' 1 _ (by linarith)]
      simp only [d, hQa', hQb', Q1, f, s, J, a, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have e3 : Df (F 2) w y = d 3 := by
      simp only [Df]; rw [eF' 2 _ yw, eF' 2 _ (by linarith)]
      simp only [d, hQa', hQb', Q3, f, s, J, a, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
    have e2 : d 2 = 0 := by simp only [d, hQa', hQb', Q2]; rw [add_sub_add_right_eq_sub, sub_self, mul_zero]
    have neg : ∀ j, ε j * (t j (sq Qa.1 Qa.2 j) - t j (sq Qb.1 Qb.2 j)) = -d j := fun j => by simp only [d]; ring
    rw [Gap.ParW611.half, e0, e1, e3]
    constructor
    · rintro ⟨b1, b3, b0, two⟩
      rw [neg_neg] at b0 two
      have all : ∀ j, 0 ≤ d j := by intro j; fin_cases j; exacts [b0, b1, e2.ge, b3]
      rcases two with ⟨c1, c3⟩ | ⟨c1, c0⟩ | ⟨c3, c0⟩
      · exact ord_weak oO ht' hε H hQa hQb all (show (1 : Fin 4) ≠ 3 by decide) c1 c3
      · exact ord_weak oO ht' hε H hQa hQb all (show (1 : Fin 4) ≠ 0 by decide) c1 c0
      · exact ord_weak oO ht' hε H hQa hQb all (show (3 : Fin 4) ≠ 0 by decide) c3 c0
    · rintro ⟨b1, b3, b0, two⟩
      have all : ∀ j, 0 ≤ ε j * (t j (sq Qa.1 Qa.2 j) - t j (sq Qb.1 Qb.2 j)) := by
        intro j; rw [neg]; fin_cases j; exacts [b0, b1, by simp [e2], b3]
      rcases two with ⟨c1, c3⟩ | ⟨c1, c0⟩ | ⟨c3, c0⟩
      · exact ord_weak oO ht' hε H hQb hQa all (show (1 : Fin 4) ≠ 3 by decide) (by rw [neg]; exact c1) (by rw [neg]; exact c3)
      · exact ord_weak oO ht' hε H hQb hQa all (show (1 : Fin 4) ≠ 0 by decide) (by rw [neg]; exact c1) (by rw [neg]; exact c0)
      · exact ord_weak oO ht' hε H hQb hQa all (show (3 : Fin 4) ≠ 0 by decide) (by rw [neg]; exact c3) (by rw [neg]; exact c0)
  have R2 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * R) := mem_ball_self (by positivity)
  by_cases B : ∀ δ > 0, ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < δ ∧ Mixed (Df (F 0) w) δ ∧ Mixed (Df (F 1) w) δ
  · left
    exact Fold.pull (F := fun z => -ε 0 * t 0 z) (a0 0) (near 0 0 R2) (caseB cF R0 nF star B)
  · right
    push Not at B
    obtain ⟨δ, δ0, hδ⟩ := B
    have mm : ∀ g : ℂ → ℝ, Mixed g (min δ (2 * R)) → Mixed g δ := fun g ⟨p, q, h1, h2, h3, h4⟩ => ⟨p, q, h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _), h3, h4⟩
    have sb : ball (0 : ℂ) (min δ (2 * R)) ⊆ ball 0 (2 * R) := ball_subset_ball (min_le_right _ _)
    rcases caseA (cF 0) (cF 1) (δ := min δ (2 * R)) (by positivity) (fun x hx => nF 0 x (sb hx)) (fun x hx => nF 1 x (sb hx))
      (Chords.push (s0 0) (a0 0) (near 0 0 R2) (ht _ hQ 0).ch)
      (fun w h1 h2 h3 => hδ w h1 (h2.trans_le (min_le_left _ _)) (mm _ h3.1) (mm _ h3.2)) with h | h
    · exact .inl (LipAt.of_mul (c := -ε 0) (LipAt.pull (F := fun z => -ε 0 * t 0 z) (a0 0) (near 0 0 R2) h))
    · exact .inr (LipAt.of_mul (c := ε 1) (LipAt.pull (F := fun z => ε 1 * t 1 z) (a0 1) (near 1 0 R2) h))

/-- **Lipschitz leaves.** (ORD) on one non-empty open set of squares ⟹ near corner 0 or 1 of one of its squares all leaves are Lipschitz graphs over one direction. -/
theorem theoremC (oO : IsOpen O) (nO : O.Nonempty) (ht : ∀ Q ∈ O, ∀ j, Leaf (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, ε j ≠ 0) (H : Ord (lab t O) ε) :
    ∃ Q ∈ O, LipAt (t 0) (sq Q.1 Q.2 0) ∨ LipAt (t 1) (sq Q.1 Q.2 1) := by
  -- a square that is not a point
  obtain ⟨⟨m, u⟩, hQ, u0⟩ : ∃ Q ∈ O, Q.2 ≠ 0 := by
    obtain ⟨⟨m, u⟩, hQ⟩ := nO
    have : Tendsto (fun v : ℂ => (m, v)) (𝓝[≠] u) (𝓝 (m, u)) := (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
    by_cases h : u = 0
    · subst h
      obtain ⟨v, h1, h2⟩ := ((this.eventually (oO.mem_nhds hQ)).and self_mem_nhdsWithin).exists
      exact ⟨_, h1, h2⟩
    · exact ⟨_, hQ, h⟩
  rcases dich oO ht hε H u0 hQ with h | h
  swap; · exact ⟨_, hQ, h⟩
  obtain ⟨E, N, E0, N0, r, r0, hF⟩ := h
  let z := sq m u 0
  have mv : Tendsto (fun q : ℂ => (m + (q - z), u)) (𝓝 z) (𝓝 (m, u)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have mv0 : ∀ q : ℂ, sq (m + (q - z)) u 0 = q := fun q => by simp [z, Gap.ParW591.sq]; ring
  obtain ⟨r', r0', hr'⟩ := Metric.eventually_nhds_iff.1 ((mv.eventually (oO.mem_nhds hQ)).and (ht _ hQ 0).loc)
  let ρ := min r r'
  have ρ0 : 0 < ρ := lt_min r0 r0'
  have gd : ∀ q ∈ ball z ρ, (m + (q - z), u) ∈ O ∧ ContinuousAt (t 0) q ∧ ¬ IsLocalExtr (t 0) q := fun q hq => hr' (lt_of_lt_of_le hq (min_le_right _ _))
  have hF' : FoldOn (fun z => -ε 0 * t 0 z) z E N ρ := fun x hx τ t0 hy => hF x (ball_subset_ball (min_le_left _ _) hx) τ t0 (ball_subset_ball (min_le_left _ _) hy)
  have n0 : 0 < ‖N‖ := norm_pos_iff.2 N0
  let p' : ℂ := z + (ρ / 2 / ‖N‖) • N
  have hp' : p' ∈ ball z ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ n0.ne']; linarith
  have hs : 0 < ⟪p' - z, N⟫ := by
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
  have h2 := dich oO ht hε H u0 (gd p' hp').1
  rw [mv0] at h2
  rcases h2 with h2 | h2
  · obtain ⟨q, hq, hq'⟩ := two_folds (F := fun z => -ε 0 * t 0 z) (fun q hq => (continuousAt_const.mul (gd q hq).2.1).continuousWithinAt)
      (fun q hq h => (gd q hq).2.2 (ext_mul (neg_ne_zero.2 (hε 0)) h)) E0 hF' hp' hs h2
    exact ⟨_, (gd q hq).1, .inl (by simp only [mv0]; exact LipAt.of_mul hq')⟩
  · exact ⟨_, (gd p' hp').1, by simp only [mv0]; exact h2⟩

#print axioms ord_weak
#print axioms dich
#print axioms theoremC

end Gap.ParW616
