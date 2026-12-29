import Gap.ParW617

/-!
# ParW633: an order of three labels at a common corner gives Lipschitz leaves

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639). It rests on `ParW616`.

**In plain words.** Let `𝒪` be an open set of squares and `l` a corner. If no two squares of `𝒪` with the SAME corner `z_l` have all three other labels strictly larger (with fixed signs `ε`), then at one of the squares, at the corner opposite to `l` or at the corner before `l`, all leaves are Lipschitz graphs over one direction.

* `OrdL t O ε l`: the order condition (ORD^l). `Ord.ordL`: (ORD) implies it (for labels in charts).
* `Weak2`: what the proof of `ParW616.theoremC` uses: no two squares with a common corner 2, all `ε_jΔt_j ≥ 0` and two of them `> 0`. `weak_of_ordL`: from (ORD²), by moving `w`.
* `dich2`, `lip2`: the proof of `ParW616.dich`, `theoremC`, from `Weak2`.
* **`theorem1`** (weak labels), **`theorem1_fol`** (labels in charts, conclusion as graphs), for every `l`, by turning the numbers of the corners.

The four labels need not come from one foliation, and `ε_l ≠ 0` is not needed.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW633

open Set Filter Topology Metric Complex
open Gap.ParW591 (sq)
open Gap.ParW595 (Ord)
open Gap.ParW611 Gap.ParW613 Gap.ParW614 Gap.ParW615 Gap.ParW616 Gap.ParW617
open scoped RealInnerProductSpace

variable {t : Fin 4 → ℂ → ℝ} {O : Set (ℂ × ℂ)} {ε : Fin 4 → ℝ}

/-- **(ORD^l).** -/
def OrdL (t : Fin 4 → ℂ → ℝ) (O : Set (ℂ × ℂ)) (ε : Fin 4 → ℝ) (l : Fin 4) : Prop :=
  ∀ Q ∈ O, ∀ Q' ∈ O, sq Q.1 Q.2 l = sq Q'.1 Q'.2 l → ¬ ∀ j, j ≠ l → 0 < ε j * (t j (sq Q'.1 Q'.2 j) - t j (sq Q.1 Q.2 j))

/-- The weak form, at corner 2. -/
def Weak2 (t : Fin 4 → ℂ → ℝ) (O : Set (ℂ × ℂ)) (ε : Fin 4 → ℝ) : Prop :=
  ∀ {Q Q' : ℂ × ℂ}, Q ∈ O → Q' ∈ O → sq Q.1 Q.2 2 = sq Q'.1 Q'.2 2 → (∀ j, 0 ≤ ε j * (t j (sq Q'.1 Q'.2 j) - t j (sq Q.1 Q.2 j))) →
    ∀ {j k : Fin 4}, j ≠ k → 0 < ε j * (t j (sq Q'.1 Q'.2 j) - t j (sq Q.1 Q.2 j)) → 0 < ε k * (t k (sq Q'.1 Q'.2 k) - t k (sq Q.1 Q.2 k)) → False

lemma two_of : ∀ l : Fin 4, ∃ j k : Fin 4, j ≠ l ∧ k ≠ l ∧ j ≠ k := by decide
lemma third : ∀ j k : Fin 4, j ≠ 2 → k ≠ 2 → j ≠ k → ∃ m : Fin 4, m ≠ 2 ∧ ∀ i, i ≠ 2 → i = j ∨ i = k ∨ i = m := by decide
lemma turn2 : ∀ l : Fin 4, 2 + (l + 2) = l := by decide
lemma turn1 : ∀ l : Fin 4, 1 + (l + 2) = l + 3 := by decide

/-- (ORD) implies (ORD^l) for every `l`. -/
theorem _root_.Gap.ParW595.Ord.ordL (oO : IsOpen O) (ht : ∀ Q ∈ O, ∀ j, ContinuousAt (t j) (sq Q.1 Q.2 j) ∧ ¬ IsLocalExtr (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, ε j ≠ 0)
    (H : Ord (lab t O) ε) (l : Fin 4) : OrdL t O ε l := by
  intro Q hQ Q' hQ' e h
  obtain ⟨j, k, jl, kl, jk⟩ : ∃ j k : Fin 4, j ≠ l ∧ k ≠ l ∧ j ≠ k := two_of l
  refine ord_weak oO ht hε H hQ hQ' (fun i => ?_) jk (h j jl) (h k kl)
  by_cases il : i = l
  · subst il; rw [e, sub_self, mul_zero]
  · exact (h i il).le

/-- **The third label is moved.** -/
theorem weak_of_ordL (oO : IsOpen O) (ht : ∀ Q ∈ O, ∀ j, ContinuousAt (t j) (sq Q.1 Q.2 j) ∧ ¬ IsLocalExtr (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, j ≠ 2 → ε j ≠ 0)
    (H : OrdL t O ε 2) : Weak2 t O ε := by
  intro Q Q' hQ hQ' e h j k jk hj hk
  have ne2 : ∀ i, 0 < ε i * (t i (sq Q'.1 Q'.2 i) - t i (sq Q.1 Q.2 i)) → i ≠ 2 := by
    rintro i hi rfl; rw [e, sub_self, mul_zero] at hi; exact hi.false
  have j2 := ne2 j hj; have k2 := ne2 k hk
  obtain ⟨m, m2, all⟩ : ∃ m : Fin 4, m ≠ 2 ∧ ∀ i, i ≠ 2 → i = j ∨ i = k ∨ i = m := third j k j2 k2 jk
  obtain ⟨g, g1, g2⟩ := free m2.symm Q'
  have st : ∀ i, 0 < ε i * (t i (sq Q'.1 Q'.2 i) - t i (sq Q.1 Q.2 i)) → ∀ᶠ P in 𝓝 Q', 0 < ε i * (t i (sq P.1 P.2 i) - t i (sq Q.1 Q.2 i)) := fun i hi => by
    have h1 : Tendsto (fun P : ℂ × ℂ => ε i * (t i (sq P.1 P.2 i) - t i (sq Q.1 Q.2 i))) (𝓝 Q') (𝓝 (ε i * (t i (sq Q'.1 Q'.2 i) - t i (sq Q.1 Q.2 i)))) :=
      (((ht Q' hQ' i).1.tendsto.comp (sq_cont i).continuousAt).sub_const _).const_mul _
    exact h1.eventually (lt_mem_nhds hi)
  have g1' : Tendsto (fun z => g (sq Q'.1 Q'.2 2, z)) (𝓝 (sq Q'.1 Q'.2 m)) (𝓝 Q') := g1.comp ((Continuous.tendsto (by fun_prop) _ : Tendsto (fun z : ℂ => (sq Q'.1 Q'.2 2, z)) _ _))
  have ev := g1'.eventually ((show ∀ᶠ P in 𝓝 Q', P ∈ O from oO.mem_nhds hQ').and ((st j hj).and (st k hk)))
  obtain ⟨x, hx, k1, k2, k3⟩ := ((more (hε m m2) (ht Q' hQ' m).2).and_eventually ev).exists
  refine H Q hQ _ k1 (by rw [(g2 _).1]; exact e) fun i i2 => ?_
  rcases all i i2 with rfl | rfl | rfl
  · exact k2
  · exact k3
  · rw [(g2 _).2]; have := h i; simp only; rw [mul_sub] at this hx ⊢; linarith

/-- **At one square:** a fold at corner 0, or Lipschitz leaves at corner 0 or 1. -/
theorem dich2 (oO : IsOpen O) (ht : ∀ Q ∈ O, ∀ j, Leaf (t j) (sq Q.1 Q.2 j)) (h0 : ε 0 ≠ 0) (h1' : ε 1 ≠ 0) (h3' : ε 3 ≠ 0) (H : Weak2 t O ε) {m u : ℂ} (u0 : u ≠ 0) (hQ : (m, u) ∈ O) :
    Fold (fun z => -ε 0 * t 0 z) (sq m u 0) ∨ LipAt (t 0) (sq m u 0) ∨ LipAt (t 1) (sq m u 1) := by
  -- corners, coefficients, signs
  let J : Fin 3 → Fin 4 := ![0, 1, 3]
  let a : Fin 3 → ℂ := ![2 * u, u * (1 + I), u * (1 - I)]
  let s : Fin 3 → ℝ := ![-ε 0, ε 1, ε 3]
  have s0 : ∀ i, s i ≠ 0 := by intro i; fin_cases i <;> simp [s, h0, h1', h3']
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
    have ec : sq Qa.1 Qa.2 2 = sq Qb.1 Qb.2 2 := by simp only [hQa', hQb', Q2]; rw [add_sub_add_right_eq_sub]
    have e2 : d 2 = 0 := by simp only [d, hQa', hQb', Q2]; rw [add_sub_add_right_eq_sub, sub_self, mul_zero]
    have neg : ∀ j, ε j * (t j (sq Qa.1 Qa.2 j) - t j (sq Qb.1 Qb.2 j)) = -d j := fun j => by simp only [d]; ring
    rw [Gap.ParW611.half, e0, e1, e3]
    constructor
    · rintro ⟨b1, b3, b0, two⟩
      rw [neg_neg] at b0 two
      have all : ∀ j, 0 ≤ d j := by intro j; fin_cases j; exacts [b0, b1, e2.ge, b3]
      rcases two with ⟨c1, c3⟩ | ⟨c1, c0⟩ | ⟨c3, c0⟩
      · exact H hQa hQb ec all (show (1 : Fin 4) ≠ 3 by decide) c1 c3
      · exact H hQa hQb ec all (show (1 : Fin 4) ≠ 0 by decide) c1 c0
      · exact H hQa hQb ec all (show (3 : Fin 4) ≠ 0 by decide) c3 c0
    · rintro ⟨b1, b3, b0, two⟩
      have all : ∀ j, 0 ≤ ε j * (t j (sq Qa.1 Qa.2 j) - t j (sq Qb.1 Qb.2 j)) := by
        intro j; rw [neg]; fin_cases j; exacts [b0, b1, by simp [e2], b3]
      rcases two with ⟨c1, c3⟩ | ⟨c1, c0⟩ | ⟨c3, c0⟩
      · exact H hQb hQa ec.symm all (show (1 : Fin 4) ≠ 3 by decide) (by rw [neg]; exact c1) (by rw [neg]; exact c3)
      · exact H hQb hQa ec.symm all (show (1 : Fin 4) ≠ 0 by decide) (by rw [neg]; exact c1) (by rw [neg]; exact c0)
      · exact H hQb hQa ec.symm all (show (3 : Fin 4) ≠ 0 by decide) (by rw [neg]; exact c3) (by rw [neg]; exact c0)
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

/-- **The common corner 2.** `Weak2` on one non-empty open set of squares ⟹ near corner 0 or 1 of one of its squares all leaves are Lipschitz graphs over one direction. -/
theorem lip2 (oO : IsOpen O) (nO : O.Nonempty) (ht : ∀ Q ∈ O, ∀ j, Leaf (t j) (sq Q.1 Q.2 j)) (h0 : ε 0 ≠ 0) (h1' : ε 1 ≠ 0) (h3' : ε 3 ≠ 0) (H : Weak2 t O ε) :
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
  rcases dich2 oO ht h0 h1' h3' H u0 hQ with h | h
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
  have h2 := dich2 oO ht h0 h1' h3' H u0 (gd p' hp').1
  rw [mv0] at h2
  rcases h2 with h2 | h2
  · obtain ⟨q, hq, hq'⟩ := two_folds (F := fun z => -ε 0 * t 0 z) (fun q hq => (continuousAt_const.mul (gd q hq).2.1).continuousWithinAt)
      (fun q hq h => (gd q hq).2.2 (ext_mul (neg_ne_zero.2 (h0)) h)) E0 hF' hp' hs h2
    exact ⟨_, (gd q hq).1, .inl (by simp only [mv0]; exact LipAt.of_mul hq')⟩
  · exact ⟨_, (gd p' hp').1, by simp only [mv0]; exact h2⟩

/-! ## Every corner -/

lemma sq_turn (m u : ℂ) (j n : Fin 4) : sq m (u * I ^ (n : ℕ)) j = sq m u (j + n) := by
  have : I ^ ((j + n : Fin 4) : ℕ) = I ^ ((j : ℕ) + n) := by
    rw [Fin.val_add]; exact (Complex.I_pow_eq_pow_mod _).symm
  simp only [Gap.ParW591.sq, this, pow_add]; ring

/-- **Every common corner.** (ORD^l) on one non-empty open set of squares ⟹ Lipschitz leaves at the corner `l + 2` (opposite) or `l + 3` of one of its squares. -/
theorem theorem1 (l : Fin 4) (oO : IsOpen O) (nO : O.Nonempty) (ht : ∀ Q ∈ O, ∀ j, Leaf (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, j ≠ l → ε j ≠ 0) (H : OrdL t O ε l) :
    ∃ Q ∈ O, LipAt (t (l + 2)) (sq Q.1 Q.2 (l + 2)) ∨ LipAt (t (l + 3)) (sq Q.1 Q.2 (l + 3)) := by
  let n : Fin 4 := l + 2
  let φ : ℂ × ℂ → ℂ × ℂ := fun Q => (Q.1, Q.2 * I ^ ((-n : Fin 4) : ℕ))
  have cφ : Continuous φ := by fun_prop
  have II : ∀ n : Fin 4, I ^ (n : ℕ) * I ^ ((-n : Fin 4) : ℕ) = 1 := fun n => by
    rw [← pow_add, Complex.I_pow_eq_pow_mod, ← Fin.val_add, add_neg_cancel]; simp
  have hφ : ∀ Q j, sq (φ Q).1 (φ Q).2 (j + n) = sq Q.1 Q.2 j := fun Q j => by
    rw [← sq_turn]; simp only [φ]; rw [mul_assoc, mul_comm (I ^ _), II, mul_one]
  have e2 : (2 : Fin 4) + n = l := turn2 l
  have ne : ∀ j : Fin 4, j ≠ 2 → j + n ≠ l := fun j hj h => hj (add_right_cancel (h.trans e2.symm))
  have ht' : ∀ Q ∈ φ ⁻¹' O, ∀ j, Leaf ((fun j => t (j + n)) j) (sq Q.1 Q.2 j) := fun Q hQ j => by
    have := ht _ hQ (j + n); rwa [hφ] at this
  have W : Weak2 (fun j => t (j + n)) (φ ⁻¹' O) fun j => ε (j + n) := by
    refine weak_of_ordL (oO.preimage cφ) (fun Q hQ j => (ht' Q hQ j).loc.self_of_nhds) (fun j hj => hε _ (ne j hj)) fun Q hQ Q' hQ' e h => ?_
    refine H (φ Q) hQ (φ Q') hQ' (by rw [← e2, hφ, hφ, e]) fun j hj => ?_
    have := h (j - n) fun h' => hj (by rw [← e2, ← h', sub_add_cancel])
    rw [← hφ Q, ← hφ Q', sub_add_cancel] at this
    simp only [sub_add_cancel] at this
    exact this
  have nφ : (φ ⁻¹' O).Nonempty := by
    obtain ⟨Q, hQ⟩ := nO
    refine ⟨(Q.1, Q.2 * I ^ (n : ℕ)), ?_⟩
    rw [mem_preimage]; simp only [φ]; rw [mul_assoc, II, mul_one]; exact hQ
  obtain ⟨Q, hQ, h⟩ := lip2 (ε := fun j => ε (j + n)) (oO.preimage cφ) nφ ht' (hε _ (ne 0 (by decide))) (hε _ (ne 1 (by decide))) (hε _ (ne 3 (by decide))) W
  refine ⟨φ Q, hQ, ?_⟩
  have e0 : (0 : Fin 4) + n = l + 2 := zero_add _
  have e1 : (1 : Fin 4) + n = l + 3 := turn1 l
  rw [← e0, ← e1, hφ, hφ]; exact h

/-- **The same for `C⁰` foliations.** -/
theorem theorem1_fol (l : Fin 4) (oO : IsOpen O) (nO : O.Nonempty) (ht : ∀ Q ∈ O, ∀ j, IsLabel (t j) (sq Q.1 Q.2 j)) (hε : ∀ j, j ≠ l → ε j ≠ 0) (H : OrdL t O ε l) :
    ∃ Q ∈ O, Graphs (t (l + 2)) (sq Q.1 Q.2 (l + 2)) ∨ Graphs (t (l + 3)) (sq Q.1 Q.2 (l + 3)) := by
  obtain ⟨Q, hQ, h⟩ := theorem1 l oO nO (fun Q hQ j => (ht Q hQ j).leaf) hε H
  exact ⟨Q, hQ, h.imp (graphs (ht Q hQ _)) (graphs (ht Q hQ _))⟩

#print axioms weak_of_ordL
#print axioms theorem1
#print axioms theorem1_fol

end Gap.ParW633
