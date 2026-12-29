import Mathlib
import Gap.ParW120
import Gap.ParW125
import Gap.ParW470

/-!
# ParW471: a continuous function on the line without essential level quadruple is affine

Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem 3.1 for `I = ℝ`. The proof differs from the one in the paper: it does not use Lemma 3.3.

`Ess P I` is defined in `ParW470`. For `P : ℝ → ℝ` continuous and `I` an open interval:
* step (1), `nlc`: without essential level quadruple `P` is constant on `I`, or locally constant near no point of `I`;
* step (2), `zero_ess`: if `P` is monotone on no interval, there is an essential level quadruple (from `ParW125.thmU0`); so `P` is strictly monotone on some subinterval (`mono_piece`);
* step (3), `core`: three moving corners on monotone arcs carry the fourth one; `spread`: `P` is locally strictly monotone at every point of `I`, so injective on `I` (`inj`);
* step (4), `affine_of_rel`: on `ℝ` the relation between the abscissae is kept when all four heights are moved by the same number; so the maps `x ↦ P⁻¹(P x + r)` are translations and `P` is affine;
* **`theoremW4`: `P` has no essential level quadruple on `ℝ` if and only if `P` is affine** (constants included).
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW471
open Gap.ParW470
open Gap.ParW120 (q OppSign Tube SignCond Phi IsLimitData NowhereMonotoneOn)
open Gap.ParW125 (ZeroGap IsZeroClass InWindow HasZeroClassOn thmU0)

variable {P : ℝ → ℝ} {I : Set ℝ}

/-- A point of the cube has coordinates in `[0, 1]`. -/
lemma mem_Q {n : ℕ} {x : Fin n → ℝ} (h : x ∈ Q n) (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := ⟨h.1 i, h.2 i⟩

/-! ## Plateaus -/

/-- An end of an open part `G` of an interval `I`. -/
lemma bdry {G : Set ℝ} (oG : IsOpen G) (oc : I.OrdConnected) (GI : G ⊆ I) {g c : ℝ} (hg : g ∈ G) (cI : c ∈ I) (cG : c ∉ G) :
    ∃ v ∈ I, v ∉ G ∧ ∃ κ > 0, Ioo (v - κ) v ⊆ G ∨ Ioo v (v + κ) ⊆ G := by
  have cp : ∀ a b : ℝ, IsCompact (Icc a b ∩ Gᶜ) := fun a b => isCompact_Icc.inter_right oG.isClosed_compl
  have ne : g ≠ c := fun h => cG (h ▸ hg)
  rcases lt_or_gt_of_ne ne with l | l
  · obtain ⟨v, hv, mv⟩ := (cp g c).exists_isLeast ⟨c, ⟨l.le, le_rfl⟩, cG⟩
    have gv : g < v := lt_of_le_of_ne hv.1.1 fun h => hv.2 (h ▸ hg)
    refine ⟨v, oc.out (GI hg) cI hv.1, hv.2, v - g, by linarith, Or.inl fun x hx => ?_⟩
    by_contra h
    linarith [mv ⟨⟨by linarith [hx.1], by linarith [hx.2, hv.1.2]⟩, h⟩, hx.2]
  · obtain ⟨v, hv, mv⟩ := (cp c g).exists_isGreatest ⟨c, ⟨le_rfl, l.le⟩, cG⟩
    have gv : v < g := lt_of_le_of_ne hv.1.2 fun h => hv.2 (h ▸ hg)
    refine ⟨v, oc.out cI (GI hg) hv.1, hv.2, g - v, by linarith, Or.inr fun x hx => ?_⟩
    by_contra h
    linarith [mv ⟨⟨by linarith [hx.1, hv.1.1], by linarith [hx.2]⟩, h⟩, hx.1]

/-- The places near which `P` is constant. -/
def LC (P : ℝ → ℝ) : Set ℝ := {x | ∀ᶠ y in 𝓝 x, P y = P x}

lemma LC_open : IsOpen (LC P) := isOpen_iff_mem_nhds.2 fun x hx => by
  have hx : ∀ᶠ y in 𝓝 x, P y = P x := hx
  filter_upwards [eventually_eventually_nhds.2 hx, hx] with y h h'
  show ∀ᶠ z in 𝓝 y, P z = P y
  filter_upwards [h] with z hz; rw [hz, h']

lemma LC_const {J : Set ℝ} (oJ : IsOpen J) (pJ : IsPreconnected J) (h : J ⊆ LC P) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : P x = P y := by
  have d : ∀ z ∈ J, HasDerivAt P 0 z := fun z hz => (hasDerivAt_const z (P z)).congr_of_eventuallyEq (h hz)
  exact oJ.is_const_of_deriv_eq_zero pJ (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) (fun z hz => (d z hz).deriv) hx hy

lemma LC_Icc (cP : Continuous P) {a b : ℝ} (hab : a < b) (h : Ioo a b ⊆ LC P) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : P x = P y := by
  have m : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have key : Icc a b ⊆ {z | P z = P ((a + b) / 2)} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun z hz => LC_const isOpen_Ioo isPreconnected_Ioo h hz m) (isClosed_eq cP continuous_const)
  exact (key hx).trans (key hy).symm

/-- **The plateau cell**: `ξ₀`, `ξ₂` near `v`, `ξ₁` near `v'`, `ξ₃` near `2v - v'` on a plateau. -/
theorem plateau (cP : Continuous P) {v v' ρ c l r l' r' : ℝ} (hv : 2 * ρ < |v - v'|) (pl : ∀ y, |y - (2 * v - v')| ≤ 3 * ρ → P y = c)
    (hl : |l - v| ≤ ρ) (hr : |r - v| ≤ ρ) (hl' : |l' - v'| ≤ ρ) (hr' : |r' - v'| ≤ ρ) (h : P r < P l) (h' : P r' < P l')
    (i1 : ∀ y, |y - v| ≤ ρ → y ∈ I) (i2 : ∀ y, |y - v'| ≤ ρ → y ∈ I) (i3 : ∀ y, |y - (2 * v - v')| ≤ 3 * ρ → y ∈ I) : Ess P I := by
  have lr : l ≠ r := fun e => by rw [e] at h; exact lt_irrefl _ h
  have lr' : l' ≠ r' := fun e => by rw [e] at h'; exact lt_irrefl _ h'
  have seg : ∀ {l r w t : ℝ}, |l - w| ≤ ρ → |r - w| ≤ ρ → 0 ≤ t ∧ t ≤ 1 → |l + t * (r - l) - w| ≤ ρ := fun {l r w t} h1 h2 ht => by
    have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
    exact abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  let h₀ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![c - 1 / 2 + x 0, l + x 1 * (r - l), l' + x 2 * (r' - l'), l + x 3 * (r - l)]
  have ch : Continuous h₀ := continuous_pi fun i => by fin_cases i <;> (simp only [h₀]; simp; fun_prop)
  let m := (P l + P r) / 2
  let m' := (P l' + P r') / 2
  have a : ∀ x ∈ Q 4, |h₀ x 1 - v| ≤ ρ ∧ |h₀ x 2 - v'| ≤ ρ ∧ |h₀ x 3 - v| ≤ ρ ∧ |h₀ x 1 - h₀ x 2 + h₀ x 3 - (2 * v - v')| ≤ 3 * ρ := fun x hx => by
    have b1 : |h₀ x 1 - v| ≤ ρ := seg hl hr (mem_Q hx 1)
    have b2 : |h₀ x 2 - v'| ≤ ρ := seg hl' hr' (mem_Q hx 2)
    have b3 : |h₀ x 3 - v| ≤ ρ := seg hl hr (mem_Q hx 3)
    refine ⟨b1, b2, b3, ?_⟩
    have b1 := abs_le.1 b1; have b2 := abs_le.1 b2; have b3 := abs_le.1 b3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have comp : ∀ x, Matrix.mulVec !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] (Psi P (h₀ x)) = ![h₀ x 0 - P (h₀ x 1 - h₀ x 2 + h₀ x 3), h₀ x 0 - P (h₀ x 1), h₀ x 0 - P (h₀ x 2), h₀ x 0 - P (h₀ x 3)] := fun x => by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Psi]
  refine ⟨h₀, !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0], ![0, c - m, c - m', c - m], ch.continuousOn, fun x _ y _ e => ?_, ?_, fun x hx => ?_, ?_⟩
  · have e0 : c - 1 / 2 + x 0 = c - 1 / 2 + y 0 := congrFun e 0
    have e1 : l + x 1 * (r - l) = l + y 1 * (r - l) := congrFun e 1
    have e2 : l' + x 2 * (r' - l') = l' + y 2 * (r' - l') := congrFun e 2
    have e3 : l + x 3 * (r - l) = l + y 3 * (r - l) := congrFun e 3
    funext i; fin_cases i
    · show x 0 = y 0; linarith
    · exact mul_right_cancel₀ (sub_ne_zero.2 lr.symm) (add_left_cancel e1)
    · exact mul_right_cancel₀ (sub_ne_zero.2 lr'.symm) (add_left_cancel e2)
    · exact mul_right_cancel₀ (sub_ne_zero.2 lr.symm) (add_left_cancel e3)
  · exact Matrix.det_ne_zero_of_right_inverse (B := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four])
  · obtain ⟨b1, b2, b3, b4⟩ := a x hx
    refine ⟨i1 _ b1, i2 _ b2, i1 _ b3, i3 _ b4, fun e => ?_⟩
    rw [e.1] at b1
    have := abs_sub_le v (h₀ x 2) v'
    rw [abs_sub_comm v (h₀ x 2)] at this; linarith
  · have p0 : ∀ x ∈ Q 4, P (h₀ x 1 - h₀ x 2 + h₀ x 3) = c := fun x hx => pl _ (a x hx).2.2.2
    have cc : Continuous fun x => ![h₀ x 0 - P (h₀ x 1 - h₀ x 2 + h₀ x 3), h₀ x 0 - P (h₀ x 1), h₀ x 0 - P (h₀ x 2), h₀ x 0 - P (h₀ x 3)] :=
      continuous_pi fun i => by fin_cases i <;> (simp; fun_prop)
    refine ⟨by simp only [comp]; exact cc.continuousOn, fun i x hx pr e => ?_, fun i x hx pr e => ?_⟩ <;> rw [comp]
    · have eta : 0 < i → h₀ x 0 = c := fun hi => by
        have := pr 0 hi
        rw [comp] at this
        have : h₀ x 0 - P (h₀ x 1 - h₀ x 2 + h₀ x 3) = 0 := this
        rw [p0 x hx] at this; linarith
      fin_cases i
      · show h₀ x 0 - P (h₀ x 1 - h₀ x 2 + h₀ x 3) < 0
        have e : x 0 = 0 := e
        rw [p0 x hx]; show c - 1 / 2 + x 0 - c < 0; rw [e]; linarith
      · show h₀ x 0 - P (l + x 1 * (r - l)) < c - m
        have e : x 1 = 0 := e
        rw [eta (by decide), e, zero_mul, add_zero]; simp only [m]; linarith
      · show h₀ x 0 - P (l' + x 2 * (r' - l')) < c - m'
        have e : x 2 = 0 := e
        rw [eta (by decide), e, zero_mul, add_zero]; simp only [m']; linarith
      · show h₀ x 0 - P (l + x 3 * (r - l)) < c - m
        have e : x 3 = 0 := e
        rw [eta (by decide), e, zero_mul, add_zero]; simp only [m]; linarith
    · have eta : 0 < i → h₀ x 0 = c := fun hi => by
        have := pr 0 hi
        rw [comp] at this
        have : h₀ x 0 - P (h₀ x 1 - h₀ x 2 + h₀ x 3) = 0 := this
        rw [p0 x hx] at this; linarith
      fin_cases i
      · show 0 < h₀ x 0 - P (h₀ x 1 - h₀ x 2 + h₀ x 3)
        have e : x 0 = 1 := e
        rw [p0 x hx]; show 0 < c - 1 / 2 + x 0 - c; rw [e]; linarith
      · show c - m < h₀ x 0 - P (l + x 1 * (r - l))
        have e : x 1 = 1 := e
        rw [eta (by decide), e, one_mul, add_sub_cancel]; simp only [m]; linarith
      · show c - m' < h₀ x 0 - P (l' + x 2 * (r' - l'))
        have e : x 2 = 1 := e
        rw [eta (by decide), e, one_mul, add_sub_cancel]; simp only [m']; linarith
      · show c - m < h₀ x 0 - P (l + x 3 * (r - l))
        have e : x 3 = 1 := e
        rw [eta (by decide), e, one_mul, add_sub_cancel]; simp only [m]; linarith

/-- Two different values near a point that is not in `LC`. -/
lemma two_values {v : ℝ} (hv : v ∉ LC P) {ρ : ℝ} (ρ0 : 0 < ρ) : ∃ l r, |l - v| ≤ ρ ∧ |r - v| ≤ ρ ∧ P r < P l := by
  by_contra hc; push Not at hc
  refine hv ?_
  show ∀ᶠ y in 𝓝 v, P y = P v
  filter_upwards [Metric.ball_mem_nhds v ρ0] with y hy
  have hy : |y - v| ≤ ρ := (Real.dist_eq y v ▸ Metric.mem_ball.1 hy).le
  have h0 : |v - v| ≤ ρ := by rw [sub_self, abs_zero]; exact ρ0.le
  exact le_antisymm (hc y v hy h0) (hc v y h0 hy)

/-- **Step (1).** Constant on `I`, or locally constant near no point of `I`. -/
theorem nlc (cP : Continuous P) (oI : IsOpen I) (oc : I.OrdConnected) (nE : ¬ Ess P I) (nc : ∃ x ∈ I, ∃ y ∈ I, P x ≠ P y) : ∀ x ∈ I, x ∉ LC P := by
  intro g gI gG
  obtain ⟨x, hx, y, hy, ne⟩ := nc
  have : ∃ c ∈ I, c ∉ LC P := by
    by_contra h; push Not at h
    exact ne (LC_const oI oc.isPreconnected h hx hy)
  obtain ⟨c, cI, cG⟩ := this
  obtain ⟨v, vI, vG, κ, κ0, side⟩ := bdry (oI.inter LC_open) oc inter_subset_left (⟨gI, gG⟩ : g ∈ I ∩ LC P) cI (fun h => cG h.2)
  have vG : v ∉ LC P := fun h => vG ⟨vI, h⟩
  obtain ⟨κ', κ0', hκ'⟩ := Metric.isOpen_iff.1 oI v vI
  obtain ⟨τ, τ0, t1, t2⟩ : ∃ τ > 0, τ ≤ κ ∧ τ < κ' := ⟨min κ (κ' / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have inI : ∀ y, |y - v| ≤ τ → y ∈ I := fun y hy => hκ' (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  -- another point of the complement on the other side, near by
  have far : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (∀ t, 0 < t → t < τ → v + σ * t ∈ LC P) → False := fun σ hσ hG => by
    have ex : ∃ t, 0 < t ∧ t < τ ∧ v - σ * t ∉ LC P := by
      by_contra h; push Not at h
      have c1 : Ioo (v - τ) v ⊆ LC P := fun y hy => by
        rcases hσ with rfl | rfl
        · have := h (v - y) (by linarith [hy.2]) (by linarith [hy.1]); rwa [one_mul, sub_sub_cancel] at this
        · have := hG (v - y) (by linarith [hy.2]) (by linarith [hy.1]); rwa [show v + -1 * (v - y) = y by ring] at this
      have c2 : Ioo v (v + τ) ⊆ LC P := fun y hy => by
        rcases hσ with rfl | rfl
        · have := hG (y - v) (by linarith [hy.1]) (by linarith [hy.2]); rwa [show v + 1 * (y - v) = y by ring] at this
        · have := h (y - v) (by linarith [hy.1]) (by linarith [hy.2]); rwa [show v - -1 * (y - v) = y by ring] at this
      refine vG ?_
      show ∀ᶠ y in 𝓝 v, P y = P v
      filter_upwards [Ioo_mem_nhds (show v - τ < v by linarith) (show v < v + τ by linarith)] with y hy
      rcases le_total y v with l | l
      · exact LC_Icc cP (by linarith) c1 ⟨hy.1.le, l⟩ ⟨by linarith, le_rfl⟩
      · exact LC_Icc cP (by linarith) c2 ⟨l, hy.2.le⟩ ⟨le_rfl, by linarith⟩
    obtain ⟨t, t0, tτ, ht⟩ := ex
    have s1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    -- the plateau is round `v + σ t`
    have tt : 0 < τ - t := by linarith
    obtain ⟨ρ, ρ0, r1, r2⟩ : ∃ ρ > 0, 4 * ρ < t ∧ t + 4 * ρ < τ := ⟨min t (τ - t) / 8, by positivity, by linarith [min_le_left t (τ - t)], by linarith [min_le_right t (τ - t)]⟩
    obtain ⟨l, r, hl, hr, h⟩ := two_values vG ρ0
    obtain ⟨l', r', hl', hr', h'⟩ := two_values ht ρ0
    have e : 2 * v - (v - σ * t) = v + σ * t := by ring
    have st : |σ * t| = t := by rw [abs_mul, s1, one_mul, abs_of_pos t0]
    refine nE (plateau (c := P (v + σ * t)) (v := v) (v' := v - σ * t) cP (by rw [sub_sub_cancel, st]; linarith) (fun y hy => ?_) hl hr hl' hr' h h' (fun y hy => inI y (by linarith)) (fun y hy => inI y ?_) (fun y hy => inI y ?_))
    · rw [e] at hy
      have hy := abs_le.1 hy
      have m : ∀ z, |z - (v + σ * t)| < 4 * ρ → z ∈ LC P := fun z hz => by
        have hz := abs_lt.1 hz
        rcases hσ with rfl | rfl
        · have := hG (z - v) (by linarith) (by linarith); rwa [show v + 1 * (z - v) = z by ring] at this
        · have := hG (v - z) (by linarith) (by linarith); rwa [show v + -1 * (v - z) = z by ring] at this
      exact LC_const (J := Ioo (v + σ * t - 4 * ρ) (v + σ * t + 4 * ρ)) isOpen_Ioo isPreconnected_Ioo (fun z hz => m z (abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · have := abs_sub_le y (v - σ * t) v
      rw [show v - σ * t - v = -(σ * t) by ring, abs_neg, st] at this; linarith
    · rw [e] at hy
      have := abs_sub_le y (v + σ * t) v
      rw [add_sub_cancel_left, st] at this; linarith
  rcases side with h | h
  · exact far (-1) (Or.inr rfl) fun t t0 tt => (h ⟨by linarith, by linarith⟩).2
  · exact far 1 (Or.inl rfl) fun t t0 tt => (h ⟨by linarith, by linarith⟩).2

/-! ## Zero-class limit data give an essential level quadruple -/

/-- The cell on a pair of tubes; the ends are named so that `q < 0` at `α₀`, `β₀` and `q > 0` at `α₁`, `β₁`; `s'` is the end face with negative class. -/
theorem tube_ess (cP : Continuous P) {s' s'' : ℝ} (hs : s' ≠ s'') {α₀ α₁ β₀ β₁ : ℝ → ℝ} (c1 : ContinuousOn α₀ (uIcc s' s'')) (c2 : ContinuousOn α₁ (uIcc s' s'')) (c3 : ContinuousOn β₀ (uIcc s' s'')) (c4 : ContinuousOn β₁ (uIcc s' s''))
    (pos : ∀ s ∈ uIcc s' s'', 0 < s) (qa : ∀ s ∈ uIcc s' s'', q P s (α₀ s) < 0 ∧ 0 < q P s (α₁ s)) (qb : ∀ s ∈ uIcc s' s'', q P s (β₀ s) < 0 ∧ 0 < q P s (β₁ s))
    (Θ' : ∀ a ∈ uIcc (α₀ s') (α₁ s'), ∀ b ∈ uIcc (β₀ s') (β₁ s'), q P s' a = 0 → q P s' b = 0 → P b - P a < 0) (Θ'' : ∀ a ∈ uIcc (α₀ s'') (α₁ s''), ∀ b ∈ uIcc (β₀ s'') (β₁ s''), q P s'' a = 0 → q P s'' b = 0 → 0 < P b - P a)
    (wa : ∀ s ∈ uIcc s' s'', ∀ a ∈ uIcc (α₀ s) (α₁ s), a ∈ I ∧ a + s ∈ I) (wb : ∀ s ∈ uIcc s' s'', ∀ b ∈ uIcc (β₀ s) (β₁ s), b ∈ I ∧ b + s ∈ I) : Ess P I := by
  have bt : ∀ {u w t : ℝ}, 0 ≤ t ∧ t ≤ 1 → u + t * (w - u) ∈ uIcc u w := fun {u w t} ht => by
    rcases le_total u w with l | l
    · exact mem_uIcc_of_le (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
    · exact mem_uIcc_of_ge (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
  let σ : (Fin 4 → ℝ) → ℝ := fun x => s' + x 2 * (s'' - s')
  let a : (Fin 4 → ℝ) → ℝ := fun x => α₀ (σ x) + x 0 * (α₁ (σ x) - α₀ (σ x))
  let b : (Fin 4 → ℝ) → ℝ := fun x => β₀ (σ x) + x 1 * (β₁ (σ x) - β₀ (σ x))
  let h : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![P (a x) - 1 / 2 + x 3, a x, a x + σ x, b x + σ x]
  have mσ : ∀ x ∈ Q 4, σ x ∈ uIcc s' s'' := fun x hx => bt (mem_Q hx 2)
  have cσ : Continuous σ := by unfold σ; fun_prop
  have ca : ContinuousOn a (Q 4) := (c1.comp cσ.continuousOn mσ).add ((continuous_apply (0 : Fin 4)).continuousOn.mul ((c2.comp cσ.continuousOn mσ).sub (c1.comp cσ.continuousOn mσ)))
  have cb : ContinuousOn b (Q 4) := (c3.comp cσ.continuousOn mσ).add ((continuous_apply (1 : Fin 4)).continuousOn.mul ((c4.comp cσ.continuousOn mσ).sub (c3.comp cσ.continuousOn mσ)))
  have cPa : ContinuousOn (fun x => P (a x)) (Q 4) := cP.comp_continuousOn ca
  have ch : ContinuousOn h (Q 4) := continuousOn_pi.2 fun i => by
    fin_cases i
    · exact (cPa.sub continuousOn_const).add (continuous_apply (3 : Fin 4)).continuousOn
    · exact ca
    · exact ca.add cσ.continuousOn
    · exact cb.add cσ.continuousOn
  have nα : ∀ s ∈ uIcc s' s'', α₁ s - α₀ s ≠ 0 := fun s hs e => by
    have := qa s hs; rw [sub_eq_zero.1 e] at this; linarith [this.1, this.2]
  have nβ : ∀ s ∈ uIcc s' s'', β₁ s - β₀ s ≠ 0 := fun s hs e => by
    have := qb s hs; rw [sub_eq_zero.1 e] at this; linarith [this.1, this.2]
  let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![q P (σ x) (a x), q P (σ x) (b x), P (b x) - P (a x), x 3 - 1 / 2]
  have comp : ∀ x, Matrix.mulVec !![1, -1, 0, 0; 0, 0, -1, 1; 1, 0, 0, -1; 1, 0, 0, 0] (Psi P (h x)) = F x := fun x => by
    have e : a x - (a x + σ x) + (b x + σ x) = b x := by ring
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Psi, h, F, q, e] <;> ring
  refine ⟨h, _, fun _ => 0, ch, fun x hx y hy e => ?_, Matrix.det_ne_zero_of_right_inverse (A := !![1, -1, 0, 0; 0, 0, -1, 1; 1, 0, 0, -1; 1, 0, 0, 0]) (B := !![0, 0, 0, 1; -1, 0, 0, 1; 0, -1, -1, 1; 0, 0, -1, 1]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]), fun x hx => ?_, ?_⟩
  · have e0 : P (a x) - 1 / 2 + x 3 = P (a y) - 1 / 2 + y 3 := congrFun e 0
    have e1 : a x = a y := congrFun e 1
    have e2 : a x + σ x = a y + σ y := congrFun e 2
    have e3 : b x + σ x = b y + σ y := congrFun e 3
    have es : σ x = σ y := by linarith
    have eb : b x = b y := by linarith
    have ms := mσ y hy
    funext i; fin_cases i
    · have : α₀ (σ x) + x 0 * (α₁ (σ x) - α₀ (σ x)) = α₀ (σ y) + y 0 * (α₁ (σ y) - α₀ (σ y)) := e1
      rw [es] at this; exact mul_right_cancel₀ (nα _ ms) (add_left_cancel this)
    · have : β₀ (σ x) + x 1 * (β₁ (σ x) - β₀ (σ x)) = β₀ (σ y) + y 1 * (β₁ (σ y) - β₀ (σ y)) := eb
      rw [es] at this; exact mul_right_cancel₀ (nβ _ ms) (add_left_cancel this)
    · exact mul_right_cancel₀ (sub_ne_zero.2 hs.symm) (add_left_cancel (es : s' + x 2 * (s'' - s') = s' + y 2 * (s'' - s')))
    · show x 3 = y 3; rw [e1] at e0; linarith
  · have A := wa _ (mσ x hx) (a x) (bt (mem_Q hx 0)); have B := wb _ (mσ x hx) (b x) (bt (mem_Q hx 1))
    refine ⟨A.1, A.2, B.2, ?_, fun e => ?_⟩
    · show a x - (a x + σ x) + (b x + σ x) ∈ I
      rw [show a x - (a x + σ x) + (b x + σ x) = b x by ring]; exact B.1
    · have : a x = a x + σ x := e.1
      linarith [pos _ (mσ x hx)]
  · have cq : ∀ {f : (Fin 4 → ℝ) → ℝ}, ContinuousOn f (Q 4) → ContinuousOn (fun x => q P (σ x) (f x)) (Q 4) := fun hf => (cP.comp_continuousOn (hf.add cσ.continuousOn)).sub (cP.comp_continuousOn hf)
    refine ⟨by
      simp only [comp]
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact cq ca
      · exact cq cb
      · exact (cP.comp_continuousOn cb).sub cPa
      · exact (continuous_apply (3 : Fin 4)).continuousOn.sub continuousOn_const, fun i x hx pr e => ?_, fun i x hx pr e => ?_⟩ <;> simp only [comp] at pr ⊢ <;> have ms := mσ x hx
    · fin_cases i
      · have e : x 0 = 0 := e
        show q P (σ x) (α₀ (σ x) + x 0 * (α₁ (σ x) - α₀ (σ x))) < 0
        rw [e, zero_mul, add_zero]; exact (qa _ ms).1
      · have e : x 1 = 0 := e
        show q P (σ x) (β₀ (σ x) + x 1 * (β₁ (σ x) - β₀ (σ x))) < 0
        rw [e, zero_mul, add_zero]; exact (qb _ ms).1
      · have e : x 2 = 0 := e
        have es : σ x = s' := by simp only [σ]; rw [e, zero_mul, add_zero]
        have p0 : q P (σ x) (a x) = 0 := pr 0 (by decide)
        have p1 : q P (σ x) (b x) = 0 := pr 1 (by decide)
        have ha : a x ∈ uIcc (α₀ (σ x)) (α₁ (σ x)) := bt (mem_Q hx 0)
        have hb : b x ∈ uIcc (β₀ (σ x)) (β₁ (σ x)) := bt (mem_Q hx 1)
        rw [es] at p0 p1 ha hb
        exact Θ' _ ha _ hb p0 p1
      · have e : x 3 = 0 := e
        show x 3 - 1 / 2 < 0; rw [e]; norm_num
    · fin_cases i
      · have e : x 0 = 1 := e
        show 0 < q P (σ x) (α₀ (σ x) + x 0 * (α₁ (σ x) - α₀ (σ x)))
        rw [e, one_mul, add_sub_cancel]; exact (qa _ ms).2
      · have e : x 1 = 1 := e
        show 0 < q P (σ x) (β₀ (σ x) + x 1 * (β₁ (σ x) - β₀ (σ x)))
        rw [e, one_mul, add_sub_cancel]; exact (qb _ ms).2
      · have e : x 2 = 1 := e
        have es : σ x = s'' := by simp only [σ]; rw [e, one_mul, add_sub_cancel]
        have p0 : q P (σ x) (a x) = 0 := pr 0 (by decide)
        have p1 : q P (σ x) (b x) = 0 := pr 1 (by decide)
        have ha : a x ∈ uIcc (α₀ (σ x)) (α₁ (σ x)) := bt (mem_Q hx 0)
        have hb : b x ∈ uIcc (β₀ (σ x)) (β₁ (σ x)) := bt (mem_Q hx 1)
        rw [es] at p0 p1 ha hb
        exact Θ'' _ ha _ hb p0 p1
      · have e : x 3 = 1 := e
        show 0 < x 3 - 1 / 2; rw [e]; norm_num

/-- The signs at the two ends of a tube do not change with `s`. -/
lemma orient (cP : Continuous P) {T : Tube} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (hT : T.Admissible s₁ s₂) (S : SignCond P T s₁ s₂) :
    (∀ s ∈ Icc s₁ s₂, q P s (T.lo s) < 0 ∧ 0 < q P s (T.hi s)) ∨ (∀ s ∈ Icc s₁ s₂, q P s (T.hi s) < 0 ∧ 0 < q P s (T.lo s)) := by
  have c : ContinuousOn (fun s => q P s (T.lo s)) (Icc s₁ s₂) := (cP.comp_continuousOn (hT.1.add continuousOn_id)).sub (cP.comp_continuousOn hT.1)
  have nz : ∀ s ∈ Icc s₁ s₂, q P s (T.lo s) ≠ 0 := fun s hs => by rcases S s hs with h | h; exacts [h.1.ne, h.1.ne']
  have m1 : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h⟩
  rcases S s₁ m1 with h1 | h1
  · refine Or.inl fun s hs => ?_
    rcases S s hs with h2 | h2
    · exact h2
    · obtain ⟨z, hz, e⟩ := isPreconnected_Icc.intermediate_value m1 hs c (show (0 : ℝ) ∈ Icc _ _ from ⟨h1.1.le, h2.1.le⟩)
      exact absurd e (nz z hz)
  · refine Or.inr fun s hs => ?_
    rcases S s hs with h2 | h2
    · obtain ⟨z, hz, e⟩ := isPreconnected_Icc.intermediate_value hs m1 c (show (0 : ℝ) ∈ Icc _ _ from ⟨h2.1.le, h1.1.le⟩)
      exact absurd e (nz z hz)
    · exact ⟨h2.2, h2.1⟩

/-- **Step (2).** Zero-class limit data give an essential level quadruple. -/
theorem zero_ess (cP : Continuous P) {u v : ℝ} (hI : Icc u v ⊆ I) (h : HasZeroClassOn P u v) : Ess P I := by
  obtain ⟨A, B, s₁, s₂, ⟨⟨h0, h12, hA, hB, SA, SB, -⟩, δ, δ0, hz⟩, wA, wB⟩ := h
  -- the tubes with named ends
  have name : ∀ T : Tube, T.Admissible s₁ s₂ → SignCond P T s₁ s₂ → InWindow T s₁ s₂ u v → ∃ α₀ α₁ : ℝ → ℝ, ContinuousOn α₀ (Icc s₁ s₂) ∧ ContinuousOn α₁ (Icc s₁ s₂) ∧ (∀ s ∈ Icc s₁ s₂, q P s (α₀ s) < 0 ∧ 0 < q P s (α₁ s)) ∧
      (∀ s ∈ Icc s₁ s₂, uIcc (α₀ s) (α₁ s) = Icc (T.lo s) (T.hi s)) ∧ ∀ s ∈ Icc s₁ s₂, ∀ a ∈ uIcc (α₀ s) (α₁ s), a ∈ I ∧ a + s ∈ I := fun T hT ST wT => by
    have w : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc (T.lo s) (T.hi s), a ∈ I ∧ a + s ∈ I := fun s hs a ha => by
      have := wT s hs
      have s0 : 0 < s := h0.trans_le hs.1
      exact ⟨hI ⟨this.1.trans ha.1, by linarith [this.2, ha.2]⟩, hI ⟨by linarith [this.1, ha.1], by linarith [this.2, ha.2]⟩⟩
    rcases orient cP h12.le hT ST with o | o
    · have e : ∀ s ∈ Icc s₁ s₂, uIcc (T.lo s) (T.hi s) = Icc (T.lo s) (T.hi s) := fun s hs => uIcc_of_le (hT.2.2 s hs).le
      exact ⟨T.lo, T.hi, hT.1, hT.2.1, o, e, fun s hs a ha => w s hs a (e s hs ▸ ha)⟩
    · have e : ∀ s ∈ Icc s₁ s₂, uIcc (T.hi s) (T.lo s) = Icc (T.lo s) (T.hi s) := fun s hs => uIcc_of_ge (hT.2.2 s hs).le
      exact ⟨T.hi, T.lo, hT.2.1, hT.1, o, e, fun s hs a ha => w s hs a (e s hs ▸ ha)⟩
  obtain ⟨α₀, α₁, c1, c2, qa, ea, ia⟩ := name A hA SA wA
  obtain ⟨β₀, β₁, c3, c4, qb, eb, ib⟩ := name B hB SB wB
  have m1 : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h12.le⟩
  have m2 : s₂ ∈ Icc s₁ s₂ := ⟨h12.le, le_rfl⟩
  have u1 : uIcc s₁ s₂ = Icc s₁ s₂ := uIcc_of_le h12.le
  have u2 : uIcc s₂ s₁ = Icc s₁ s₂ := uIcc_of_ge h12.le
  rcases hz with ⟨z1, z2⟩ | ⟨z1, z2⟩
  · refine tube_ess cP h12.ne (α₀ := α₀) (α₁ := α₁) (β₀ := β₀) (β₁ := β₁) (by rwa [u1]) (by rwa [u1]) (by rwa [u1]) (by rwa [u1]) (by rw [u1]; exact fun s hs => h0.trans_le hs.1) (by rwa [u1]) (by rwa [u1]) (fun a ha b hb qa qb => ?_) (fun a ha b hb qa qb => ?_) (by rwa [u1]) (by rwa [u1])
    · linarith [z1 _ ⟨a, ea _ m1 ▸ ha, b, eb _ m1 ▸ hb, qa, qb, rfl⟩]
    · linarith [z2 _ ⟨a, ea _ m2 ▸ ha, b, eb _ m2 ▸ hb, qa, qb, rfl⟩]
  · refine tube_ess cP h12.ne' (α₀ := α₀) (α₁ := α₁) (β₀ := β₀) (β₁ := β₁) (by rwa [u2]) (by rwa [u2]) (by rwa [u2]) (by rwa [u2]) (by rw [u2]; exact fun s hs => h0.trans_le hs.1) (by rwa [u2]) (by rwa [u2]) (fun a ha b hb qa qb => ?_) (fun a ha b hb qa qb => ?_) (by rwa [u2]) (by rwa [u2])
    · linarith [z2 _ ⟨a, ea _ m2 ▸ ha, b, eb _ m2 ▸ hb, qa, qb, rfl⟩]
    · linarith [z1 _ ⟨a, ea _ m1 ▸ ha, b, eb _ m1 ▸ hb, qa, qb, rfl⟩]

/-- `P` is strictly monotone on the interval of half length `ρ` round `x`. -/
def SM (P : ℝ → ℝ) (x ρ : ℝ) : Prop := StrictMonoOn P (Icc (x - ρ) (x + ρ)) ∨ StrictAntiOn P (Icc (x - ρ) (x + ρ))

/-- **Step (2), second half**: a strictly monotone piece in each subinterval. -/
theorem mono_piece (cP : Continuous P) (nE : ¬ Ess P I) (nl : ∀ x ∈ I, x ∉ LC P) {u v : ℝ} (huv : u < v) (hI : Icc u v ⊆ I) : ∃ x ∈ I, ∃ ρ > 0, Icc (x - ρ) (x + ρ) ⊆ I ∧ SM P x ρ := by
  have : ¬ NowhereMonotoneOn P u v := fun h => nE (zero_ess cP hI (thmU0 cP huv h))
  simp only [NowhereMonotoneOn] at this
  push Not at this
  obtain ⟨a, b, ha, hab, hb, h⟩ := this
  have sub : Icc a b ⊆ I := fun x hx => hI ⟨ha.trans hx.1, hx.2.trans hb⟩
  -- weakly monotone and equal at two points: constant between them
  have ncon : ∀ x y, a ≤ x → x < y → y ≤ b → ¬ ∀ z ∈ Ioo x y, P z = P x := fun x y h1 h2 h3 hc => by
    have m : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
    refine nl ((x + y) / 2) (sub ⟨by linarith [m.1], by linarith [m.2]⟩) ?_
    show ∀ᶠ z in 𝓝 ((x + y) / 2), P z = P ((x + y) / 2)
    filter_upwards [Ioo_mem_nhds m.1 m.2] with z hz; rw [hc z hz, hc _ m]
  have e1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have e2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  refine ⟨(a + b) / 2, sub ⟨by linarith, by linarith⟩, (b - a) / 2, by linarith, by rw [e1, e2]; exact sub, ?_⟩
  unfold SM; rw [e1, e2]
  by_cases hm : MonotoneOn P (Icc a b)
  · refine Or.inl fun x hx y hy l => lt_of_le_of_ne (hm hx hy l.le) fun e => ncon x y hx.1 l hy.2 fun z hz => ?_
    have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    exact le_antisymm ((hm hz' hy hz.2.le).trans e.ge) (hm hx hz' hz.1.le)
  · have hn := h hm
    refine Or.inr fun x hx y hy l => lt_of_le_of_ne (hn hx hy l.le) fun e => ncon x y hx.1 l hy.2 fun z hz => ?_
    have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    exact le_antisymm (hn hx hz' hz.1.le) (e.ge.trans (hn hz' hy hz.2.le))

/-! ## Monotonicity spreads -/

lemma SM.inj {x ρ : ℝ} (h : SM P x ρ) : InjOn P (Icc (x - ρ) (x + ρ)) := by
  rcases h with h | h; exacts [h.injOn, h.injOn]

lemma SM.sub {x ρ y ρ' : ℝ} (h : SM P x ρ) (hs : Icc (y - ρ') (y + ρ') ⊆ Icc (x - ρ) (x + ρ)) : SM P y ρ' := h.imp (fun h => h.mono hs) (fun h => h.mono hs)

/-- The ends of a monotone piece, named by the sign of `P`. -/
lemma ends {a ρ : ℝ} (ρ0 : 0 < ρ) (h : SM P a ρ) : ∃ a₀ a₁, uIcc a₀ a₁ = Icc (a - ρ) (a + ρ) ∧ a₀ ≠ a₁ ∧ ∃ τ > 0, ∀ t, |t| ≤ τ → P a₁ < P a + t ∧ P a + t < P a₀ := by
  have m0 : a - ρ ∈ Icc (a - ρ) (a + ρ) := ⟨le_rfl, by linarith⟩
  have m1 : a + ρ ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith, le_rfl⟩
  have m : a ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have key : ∀ a₀ a₁, P a₁ < P a → P a < P a₀ → ∃ τ > 0, ∀ t, |t| ≤ τ → P a₁ < P a + t ∧ P a + t < P a₀ := fun a₀ a₁ h1 h2 => by
    refine ⟨min (P a - P a₁) (P a₀ - P a) / 2, half_pos (lt_min (by linarith) (by linarith)), fun t ht => ?_⟩
    have := abs_le.1 ht
    constructor <;> linarith [min_le_left (P a - P a₁) (P a₀ - P a), min_le_right (P a - P a₁) (P a₀ - P a)]
  rcases h with h | h
  · exact ⟨a + ρ, a - ρ, uIcc_of_ge (by linarith), by linarith, key _ _ (h m0 m (by linarith)) (h m m1 (by linarith))⟩
  · exact ⟨a - ρ, a + ρ, uIcc_of_le (by linarith), by linarith, key _ _ (h m m1 (by linarith)) (h m0 m (by linarith))⟩

/-- **Step (3), the cell.** Corners `x, y, z` on monotone pieces round `a, b, c`: when their heights are moved by the same amount, so is the height of `P` at the fourth corner. The cell is a true box. -/
theorem core (cP : Continuous P) (nE : ¬ Ess P I) {a b c ρ : ℝ} (ρ0 : 0 < ρ) (ha : SM P a ρ) (hb : SM P b ρ) (hc : SM P c ρ)
    (iI : ∀ x ∈ Icc (a - ρ) (a + ρ), ∀ y ∈ Icc (b - ρ) (b + ρ), ∀ z ∈ Icc (c - ρ) (c + ρ), x ∈ I ∧ y ∈ I ∧ z ∈ I ∧ x - y + z ∈ I ∧ ¬ (x = y ∧ y = z)) :
    ∃ τ > 0, ∀ s s', |s| ≤ τ → |s'| ≤ τ → ∀ x ∈ Icc (a - ρ) (a + ρ), ∀ y ∈ Icc (b - ρ) (b + ρ), ∀ z ∈ Icc (c - ρ) (c + ρ), ∀ x' ∈ Icc (a - ρ) (a + ρ), ∀ y' ∈ Icc (b - ρ) (b + ρ), ∀ z' ∈ Icc (c - ρ) (c + ρ),
      P x = P a + s → P y = P b + s → P z = P c + s → P x' = P a + s' → P y' = P b + s' → P z' = P c + s' → P (x - y + z) - s ≤ P (x' - y' + z') - s' := by
  obtain ⟨a₀, a₁, ua, na, τ₁, t1, ea⟩ := ends ρ0 ha
  obtain ⟨b₀, b₁, ub, nb, τ₂, t2, eb⟩ := ends ρ0 hb
  obtain ⟨c₀, c₁, uc, nc, τ₃, t3, ec⟩ := ends ρ0 hc
  refine ⟨min τ₁ (min τ₂ τ₃), by positivity, fun s s' hs hs' x hx y hy z hz x' hx' y' hy' z' hz' e1 e2 e3 e1' e2' e3' => ?_⟩
  by_contra hk; push Not at hk
  have ns : s ≠ s' := fun e => by
    subst e
    rw [ha.inj hx hx' (e1.trans e1'.symm), hb.inj hy hy' (e2.trans e2'.symm), hc.inj hz hz' (e3.trans e3'.symm)] at hk
    exact lt_irrefl _ hk
  have bt : ∀ {u w t : ℝ}, 0 ≤ t ∧ t ≤ 1 → u + t * (w - u) ∈ uIcc u w := fun {u w t} ht => by
    rcases le_total u w with l | l
    · exact mem_uIcc_of_le (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
    · exact mem_uIcc_of_ge (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
  let h : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![s + x 3 * (s' - s), a₀ + x 0 * (a₁ - a₀), b₀ + x 1 * (b₁ - b₀), c₀ + x 2 * (c₁ - c₀)]
  have ch : Continuous h := continuous_pi fun i => by fin_cases i <;> (simp only [h]; simp; fun_prop)
  have me : ∀ w ∈ Q 4, |h w 0| ≤ min τ₁ (min τ₂ τ₃) := fun w hw => by
    have := abs_le.1 hs; have := abs_le.1 hs'
    have t := mem_Q hw 3
    show |s + w 3 * (s' - s)| ≤ _
    exact abs_le.2 ⟨by nlinarith [t.1, t.2], by nlinarith [t.1, t.2]⟩
  have ma : ∀ w ∈ Q 4, h w 1 ∈ Icc (a - ρ) (a + ρ) := fun w hw => ua ▸ bt (mem_Q hw 0)
  have mb : ∀ w ∈ Q 4, h w 2 ∈ Icc (b - ρ) (b + ρ) := fun w hw => ub ▸ bt (mem_Q hw 1)
  have mc : ∀ w ∈ Q 4, h w 3 ∈ Icc (c - ρ) (c + ρ) := fun w hw => uc ▸ bt (mem_Q hw 2)
  set κ := (P (x - y + z) - s + (P (x' - y' + z') - s')) / 2 with hκ
  refine nE ⟨h, 1, ![-P a, -P b, -P c, -κ], ch.continuousOn, fun w _ w' _ e => ?_, by simp, fun w hw => iI _ (ma w hw) _ (mb w hw) _ (mc w hw), ?_⟩
  · have e0 : s + w 3 * (s' - s) = s + w' 3 * (s' - s) := congrFun e 0
    have e1 : a₀ + w 0 * (a₁ - a₀) = a₀ + w' 0 * (a₁ - a₀) := congrFun e 1
    have e2 : b₀ + w 1 * (b₁ - b₀) = b₀ + w' 1 * (b₁ - b₀) := congrFun e 2
    have e3 : c₀ + w 2 * (c₁ - c₀) = c₀ + w' 2 * (c₁ - c₀) := congrFun e 3
    funext i; fin_cases i
    · exact mul_right_cancel₀ (sub_ne_zero.2 na.symm) (add_left_cancel e1)
    · exact mul_right_cancel₀ (sub_ne_zero.2 nb.symm) (add_left_cancel e2)
    · exact mul_right_cancel₀ (sub_ne_zero.2 nc.symm) (add_left_cancel e3)
    · exact mul_right_cancel₀ (sub_ne_zero.2 ns.symm) (add_left_cancel e0)
  · simp only [Matrix.one_mulVec]
    have cc : Continuous fun w => Psi P (h w) := by
      have := fun i => (continuous_apply i).comp ch
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (this 0).sub (cP.comp (this 1))
      · exact (this 0).sub (cP.comp (this 2))
      · exact (this 0).sub (cP.comp (this 3))
      · exact (this 0).sub (cP.comp (((this 1).sub (this 2)).add (this 3)))
    -- the last component on its two faces
    have last : ∀ w ∈ Q 4, (∀ j < (3 : Fin 4), Psi P (h w) j = (![-P a, -P b, -P c, -κ] : Fin 4 → ℝ) j) → P (h w 1) = P a + h w 0 ∧ P (h w 2) = P b + h w 0 ∧ P (h w 3) = P c + h w 0 := fun w hw pr => by
      have p0 : h w 0 - P (h w 1) = -P a := pr 0 (by decide)
      have p1 : h w 0 - P (h w 2) = -P b := pr 1 (by decide)
      have p2 : h w 0 - P (h w 3) = -P c := pr 2 (by decide)
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨cc.continuousOn, fun i w hw pr e => ?_, fun i w hw pr e => ?_⟩ <;> have B := me w hw
    · fin_cases i
      · have e : w 0 = 0 := e
        show h w 0 - P (a₀ + w 0 * (a₁ - a₀)) < -P a
        rw [e, zero_mul, add_zero]; linarith [(ea _ (B.trans (min_le_left _ _))).2]
      · have e : w 1 = 0 := e
        show h w 0 - P (b₀ + w 1 * (b₁ - b₀)) < -P b
        rw [e, zero_mul, add_zero]; linarith [(eb _ (B.trans ((min_le_right _ _).trans (min_le_left _ _)))).2]
      · have e : w 2 = 0 := e
        show h w 0 - P (c₀ + w 2 * (c₁ - c₀)) < -P c
        rw [e, zero_mul, add_zero]; linarith [(ec _ (B.trans ((min_le_right _ _).trans (min_le_right _ _)))).2]
      · have e : w 3 = 0 := e
        have es : h w 0 = s := by show s + w 3 * (s' - s) = s; rw [e, zero_mul, add_zero]
        obtain ⟨p0, p1, p2⟩ := last w hw pr
        rw [es] at p0 p1 p2
        show h w 0 - P (h w 1 - h w 2 + h w 3) < -κ
        rw [ha.inj (ma w hw) hx (p0.trans e1.symm), hb.inj (mb w hw) hy (p1.trans e2.symm), hc.inj (mc w hw) hz (p2.trans e3.symm), es]
        linarith
    · fin_cases i
      · have e : w 0 = 1 := e
        show -P a < h w 0 - P (a₀ + w 0 * (a₁ - a₀))
        rw [e, one_mul, add_sub_cancel]; linarith [(ea _ (B.trans (min_le_left _ _))).1]
      · have e : w 1 = 1 := e
        show -P b < h w 0 - P (b₀ + w 1 * (b₁ - b₀))
        rw [e, one_mul, add_sub_cancel]; linarith [(eb _ (B.trans ((min_le_right _ _).trans (min_le_left _ _)))).1]
      · have e : w 2 = 1 := e
        show -P c < h w 0 - P (c₀ + w 2 * (c₁ - c₀))
        rw [e, one_mul, add_sub_cancel]; linarith [(ec _ (B.trans ((min_le_right _ _).trans (min_le_right _ _)))).1]
      · have e : w 3 = 1 := e
        have es : h w 0 = s' := by show s + w 3 * (s' - s) = s'; rw [e, one_mul, add_sub_cancel]
        obtain ⟨p0, p1, p2⟩ := last w hw pr
        rw [es] at p0 p1 p2
        show -κ < h w 0 - P (h w 1 - h w 2 + h w 3)
        rw [ha.inj (ma w hw) hx' (p0.trans e1'.symm), hb.inj (mb w hw) hy' (p1.trans e2'.symm), hc.inj (mc w hw) hz' (p2.trans e3'.symm), es]
        linarith

/-- A continuous injective map on a compact set has a continuous inverse. -/
lemma inv_cont (cP : Continuous P) {K : Set ℝ} (hK : IsCompact K) (hi : InjOn P K) : ∃ X : ℝ → ℝ, ContinuousOn X (P '' K) ∧ ∀ x ∈ K, X (P x) = x := by
  have l := hi.leftInvOn_invFunOn
  refine ⟨Function.invFunOn P K, continuousOn_iff_isClosed.2 fun C hC => ⟨P '' (K ∩ C), ((hK.inter_right hC).image cP).isClosed, ?_⟩, l⟩
  ext t; constructor
  · rintro ⟨h, x, hx, rfl⟩
    have h : Function.invFunOn P K (P x) ∈ C := h
    rw [l hx] at h
    exact ⟨⟨x, ⟨hx, h⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, h⟩, rfl⟩, -⟩
    exact ⟨show Function.invFunOn P K (P x) ∈ C by rw [l hx]; exact h, x, hx, rfl⟩

/-- The arc of a monotone piece, by height. -/
lemma arc (cP : Continuous P) {a ρ : ℝ} (ρ0 : 0 < ρ) (h : SM P a ρ) : ∃ τ > 0, ∃ X : ℝ → ℝ, ContinuousOn X (Icc (-τ) τ) ∧ X 0 = a ∧ ∀ t ∈ Icc (-τ) τ, X t ∈ Icc (a - ρ) (a + ρ) ∧ P (X t) = P a + t := by
  obtain ⟨a₀, a₁, ua, -, τ, t0, ea⟩ := ends ρ0 h
  obtain ⟨X, cX, hX⟩ := inv_cont cP isCompact_Icc h.inj
  have im : ∀ t ∈ Icc (-τ) τ, P a + t ∈ P '' Icc (a - ρ) (a + ρ) := fun t ht => by
    have := ea t (abs_le.2 ht)
    rw [← ua]
    exact intermediate_value_uIcc cP.continuousOn (mem_uIcc_of_ge this.1.le this.2.le)
  refine ⟨τ, t0, fun t => X (P a + t), cX.comp (by fun_prop) im, ?_, fun t ht => ?_⟩
  · show X (P a + 0) = a
    rw [add_zero]; exact hX a ⟨by linarith, by linarith⟩
  · obtain ⟨x, hx, e⟩ := im t ht
    show X (P a + t) ∈ _ ∧ P (X (P a + t)) = _
    rw [← e, hX x hx]; exact ⟨hx, rfl⟩

/-- The set of points of strict monotonicity. -/
def O (P : ℝ → ℝ) (I : Set ℝ) : Set ℝ := {x | ∃ ρ > 0, Icc (x - ρ) (x + ρ) ⊆ I ∧ SM P x ρ}

lemma O_sub : O P I ⊆ I := fun x ⟨ρ, h0, h, _⟩ => h ⟨by linarith, by linarith⟩

lemma O_open : IsOpen (O P I) := Metric.isOpen_iff.2 fun x ⟨ρ, h0, h, hs⟩ => ⟨ρ / 2, by positivity, fun y hy => by
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have := abs_lt.1 hy
  have s : Icc (y - ρ / 2) (y + ρ / 2) ⊆ Icc (x - ρ) (x + ρ) := Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨ρ / 2, by positivity, s.trans h, hs.sub s⟩⟩

/-- **Step (3).** The fourth corner is a point of strict monotonicity. -/
theorem fourth (cP : Continuous P) (oI : IsOpen I) (nE : ¬ Ess P I) {a b c : ℝ} (ha : a ∈ O P I) (hb : b ∈ O P I) (hc : c ∈ O P I) (hd : a - b + c ∈ I) (ne : ¬ (a = b ∧ b = c)) : a - b + c ∈ O P I := by
  obtain ⟨ρ₁, r1, i1, s1⟩ := ha
  obtain ⟨ρ₂, r2, i2, s2⟩ := hb
  obtain ⟨ρ₃, r3, i3, s3⟩ := hc
  obtain ⟨ρ₄, r4, i4⟩ := Metric.isOpen_iff.1 oI _ hd
  have hg : 0 < |a - b| + |b - c| := by
    by_contra h
    have h1 := abs_nonneg (a - b); have h2 := abs_nonneg (b - c)
    exact ne ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)), sub_eq_zero.1 (abs_eq_zero.1 (by linarith))⟩
  have ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ < ρ₄ / 3 ∧ ρ < (|a - b| + |b - c|) / 4 := by
    filter_upwards [Ioc_mem_nhdsGT r1, Ioc_mem_nhdsGT r2, Ioc_mem_nhdsGT r3, Ioo_mem_nhdsGT (show 0 < ρ₄ / 3 by positivity), Ioo_mem_nhdsGT (show 0 < (|a - b| + |b - c|) / 4 by positivity)] with ρ h1 h2 h3 h4 h5
    exact ⟨h1.2, h2.2, h3.2, h4.2, h5.2⟩
  obtain ⟨ρ, ⟨l1, l2, l3, l4, l5⟩, r0⟩ := (ev.and self_mem_nhdsWithin).exists
  have r0 : 0 < ρ := r0
  have q1 : Icc (a - ρ) (a + ρ) ⊆ Icc (a - ρ₁) (a + ρ₁) := Icc_subset_Icc (by linarith) (by linarith)
  have q2 : Icc (b - ρ) (b + ρ) ⊆ Icc (b - ρ₂) (b + ρ₂) := Icc_subset_Icc (by linarith) (by linarith)
  have q3 : Icc (c - ρ) (c + ρ) ⊆ Icc (c - ρ₃) (c + ρ₃) := Icc_subset_Icc (by linarith) (by linarith)
  have s1 := s1.sub q1; have s2 := s2.sub q2; have s3 := s3.sub q3
  obtain ⟨τ, t0, H⟩ := core cP nE r0 s1 s2 s3 (fun x hx y hy z hz => ⟨i1 (q1 hx), i2 (q2 hy), i3 (q3 hz), i4 (by
    rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hx.1, hy.2, hz.1], by linarith [hx.2, hy.1, hz.2]⟩), fun e => by
      obtain ⟨rfl, rfl⟩ := e
      have : |a - b| ≤ 2 * ρ := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have : |b - c| ≤ 2 * ρ := abs_le.2 ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩
      linarith⟩)
  obtain ⟨σ₁, g1, X, cX, X0, hX⟩ := arc cP r0 s1
  obtain ⟨σ₂, g2, Y, cY, Y0, hY⟩ := arc cP r0 s2
  obtain ⟨σ₃, g3, Z, cZ, Z0, hZ⟩ := arc cP r0 s3
  set σ := min τ (min σ₁ (min σ₂ σ₃))
  have σ0 : 0 < σ := by positivity
  have k1 : Icc (-σ) σ ⊆ Icc (-τ) τ := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have m1 : σ ≤ σ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : σ ≤ σ₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have m3 : σ ≤ σ₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have k2 : Icc (-σ) σ ⊆ Icc (-σ₁) σ₁ := Icc_subset_Icc (neg_le_neg m1) m1
  have k3 : Icc (-σ) σ ⊆ Icc (-σ₂) σ₂ := Icc_subset_Icc (neg_le_neg m2) m2
  have k4 : Icc (-σ) σ ⊆ Icc (-σ₃) σ₃ := Icc_subset_Icc (neg_le_neg m3) m3
  let W : ℝ → ℝ := fun t => X t - Y t + Z t
  have cW : ContinuousOn W (Icc (-σ) σ) := ((cX.mono k2).sub (cY.mono k3)).add (cZ.mono k4)
  have z0 : (0 : ℝ) ∈ Icc (-σ) σ := ⟨by linarith, σ0.le⟩
  have W0 : W 0 = a - b + c := by show X 0 - Y 0 + Z 0 = _; rw [X0, Y0, Z0]
  have PW : ∀ t ∈ Icc (-σ) σ, P (W t) = P (a - b + c) + t := fun t ht => by
    have A := hX t (k2 ht); have B := hY t (k3 ht); have C := hZ t (k4 ht)
    have A' := hX 0 (k2 z0); have B' := hY 0 (k3 z0); have C' := hZ 0 (k4 z0)
    have u := H t 0 (abs_le.2 (k1 ht)) (abs_le.2 (k1 z0)) _ A.1 _ B.1 _ C.1 _ A'.1 _ B'.1 _ C'.1 A.2 B.2 C.2 A'.2 B'.2 C'.2
    have u' := H 0 t (abs_le.2 (k1 z0)) (abs_le.2 (k1 ht)) _ A'.1 _ B'.1 _ C'.1 _ A.1 _ B.1 _ C.1 A'.2 B'.2 C'.2 A.2 B.2 C.2
    rw [X0, Y0, Z0] at u u'
    show P (X t - Y t + Z t) = _
    linarith
  have iW : InjOn W (Icc (-σ) σ) := fun t ht t' ht' e => by
    have := PW t ht; rw [e, PW t' ht'] at this; linarith
  -- the image of the arc is a neighbourhood
  have nb : ∃ r > 0, Icc (a - b + c - r) (a - b + c + r) ⊆ W '' Icc (-σ) σ := by
    have e1 : -σ ∈ Icc (-σ) σ := ⟨le_rfl, by linarith⟩
    have e2 : σ ∈ Icc (-σ) σ := ⟨by linarith, le_rfl⟩
    have im : ∀ {p q : ℝ}, p ∈ Icc (-σ) σ → q ∈ Icc (-σ) σ → W p < a - b + c → a - b + c < W q → ∃ r > 0, Icc (a - b + c - r) (a - b + c + r) ⊆ W '' Icc (-σ) σ := fun {p q} hp hq h1 h2 =>
      ⟨min (a - b + c - W p) (W q - (a - b + c)), lt_min (by linarith) (by linarith), fun y hy => by
        have := isPreconnected_Icc.intermediate_value hp hq cW
        exact this ⟨by linarith [hy.1, min_le_left (a - b + c - W p) (W q - (a - b + c))], by linarith [hy.2, min_le_right (a - b + c - W p) (W q - (a - b + c))]⟩⟩
    rcases cW.strictMonoOn_of_injOn_Icc' (by linarith) iW with h | h
    · exact im e1 e2 (W0 ▸ h e1 z0 (by linarith)) (W0 ▸ h z0 e2 σ0)
    · exact im e2 e1 (W0 ▸ h z0 e2 σ0) (W0 ▸ h e1 z0 (by linarith))
  obtain ⟨r, r0', hr⟩ := nb
  obtain ⟨r', r0'', h1, h2⟩ : ∃ r' > 0, r' ≤ r ∧ r' < ρ₄ := ⟨min r (ρ₄ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have sb : Icc (a - b + c - r') (a - b + c + r') ⊆ Icc (a - b + c - r) (a - b + c + r) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨r', r0'', fun y hy => i4 (by rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩), ?_⟩
  refine cP.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) fun y hy y' hy' e => ?_
  obtain ⟨t, ht, rfl⟩ := hr (sb hy)
  obtain ⟨t', ht', rfl⟩ := hr (sb hy')
  rw [PW t ht, PW t' ht'] at e
  rw [add_left_cancel e]

/-- **Monotonicity spreads** over `I`. -/
theorem spread (cP : Continuous P) (oI : IsOpen I) (oc : I.OrdConnected) (nE : ¬ Ess P I) (ne : (O P I).Nonempty) : I ⊆ O P I := by
  intro c hc
  by_contra h
  obtain ⟨g, hg⟩ := ne
  obtain ⟨v, vI, vO, κ, κ0, side⟩ := bdry O_open oc O_sub hg hc h
  have key : ∀ δ : ℝ, δ ≠ 0 → v - δ ∈ O P I → v - 2 * δ ∈ O P I → False := fun δ d0 h1 h2 => by
    have e : v - δ - (v - 2 * δ) + (v - δ) = v := by ring
    have := fourth cP oI nE h1 h2 h1 (by rw [e]; exact vI) (fun e => d0 (by linarith [e.1]))
    rw [e] at this; exact vO this
  rcases side with h | h
  · exact key (κ / 3) (by positivity) (h ⟨by linarith, by linarith⟩) (h ⟨by linarith, by linarith⟩)
  · exact key (-(κ / 3)) (neg_ne_zero.2 (by positivity)) (h ⟨by linarith, by linarith⟩) (h ⟨by linarith, by linarith⟩)

/-- `P` is injective on `I`. -/
theorem inj (cP : Continuous P) (oc : I.OrdConnected) (h : I ⊆ O P I) : InjOn P I := by
  have key : ∀ a ∈ I, ∀ b ∈ I, a < b → P a ≠ P b := fun a ha b hb hab e => by
    obtain ⟨c, hc, ex⟩ := exists_isLocalExtr_Ioo hab cP.continuousOn e
    obtain ⟨ρ, r0, -, s⟩ := h (oc.out ha hb ⟨hc.1.le, hc.2.le⟩)
    have two : ∀ {p : ℝ → Prop}, (∀ᶠ y in 𝓝 c, p y) → ∃ r > 0, r ≤ ρ ∧ p (c - r) ∧ p (c + r) := fun {p} hp => by
      obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 hp
      refine ⟨min ρ (ε / 2), by positivity, min_le_left _ _, he ?_, he ?_⟩ <;> rw [Real.dist_eq]
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; exact (min_le_right _ _).trans_lt (by linarith)
      · rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact (min_le_right _ _).trans_lt (by linarith)
    have fin : ∀ r > 0, r ≤ ρ → (P (c - r) < P c ∧ P c < P (c + r)) ∨ (P c < P (c - r) ∧ P (c + r) < P c) := fun r h0 h1 => by
      have m0 : c - r ∈ Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
      have m1 : c + r ∈ Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
      have m : c ∈ Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
      rcases s with s | s
      · exact Or.inl ⟨s m0 m (by linarith), s m m1 (by linarith)⟩
      · exact Or.inr ⟨s m0 m (by linarith), s m m1 (by linarith)⟩
    rcases ex with ex | ex
    · obtain ⟨r, h0, h1, h2, h3⟩ := two ex
      rcases fin r h0 h1 with h | h <;> linarith [h.1, h.2]
    · obtain ⟨r, h0, h1, h2, h3⟩ := two ex
      rcases fin r h0 h1 with h | h <;> linarith [h.1, h.2]
  intro a ha b hb e
  rcases lt_trichotomy a b with l | l | l
  · exact absurd e (key a ha b hb l)
  · exact l
  · exact absurd e.symm (key b hb a ha l)

/-! ## The equation, and the theorem on the line -/

/-- The relation of the abscissae is kept when the heights are moved together, for small moves. -/
def Loc (P : ℝ → ℝ) : Prop := ∀ a b c, ∃ τ > 0, ∀ t, |t| ≤ τ → ∀ a' b' c', P a' = P a + t → P b' = P b + t → P c' = P c + t → P (a' - b' + c') = P (a - b + c) + t

/-- The same for all moves. -/
def Glob (P : ℝ → ℝ) : Prop := ∀ t a b c a' b' c', P a' = P a + t → P b' = P b + t → P c' = P c + t → P (a' - b' + c') = P (a - b + c) + t

lemma loc_of (cP : Continuous P) (nE : ¬ Ess P univ) (hO : ∀ x, x ∈ O P univ) (hi : Function.Injective P) : Loc P := fun a b c => by
  by_cases ne : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := ne
    refine ⟨1, one_pos, fun t _ a' b' c' h1 h2 h3 => ?_⟩
    rw [hi (h1.trans h2.symm), hi (h2.trans h3.symm), sub_self, zero_add, sub_self, zero_add, h3]
  obtain ⟨ρ₁, r1, -, s1⟩ := hO a
  obtain ⟨ρ₂, r2, -, s2⟩ := hO b
  obtain ⟨ρ₃, r3, -, s3⟩ := hO c
  have hg : 0 < |a - b| + |b - c| := by
    by_contra h
    have h1 := abs_nonneg (a - b); have h2 := abs_nonneg (b - c)
    exact ne ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)), sub_eq_zero.1 (abs_eq_zero.1 (by linarith))⟩
  have ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ < (|a - b| + |b - c|) / 4 := by
    filter_upwards [Ioc_mem_nhdsGT r1, Ioc_mem_nhdsGT r2, Ioc_mem_nhdsGT r3, Ioo_mem_nhdsGT (show 0 < (|a - b| + |b - c|) / 4 by positivity)] with ρ h1 h2 h3 h5
    exact ⟨h1.2, h2.2, h3.2, h5.2⟩
  obtain ⟨ρ, ⟨l1, l2, l3, l5⟩, r0⟩ := (ev.and self_mem_nhdsWithin).exists
  have r0 : 0 < ρ := r0
  have s1 := s1.sub (y := a) (ρ' := ρ) (Icc_subset_Icc (by linarith) (by linarith))
  have s2 := s2.sub (y := b) (ρ' := ρ) (Icc_subset_Icc (by linarith) (by linarith))
  have s3 := s3.sub (y := c) (ρ' := ρ) (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨τ, t0, H⟩ := core cP nE r0 s1 s2 s3 (fun x hx y hy z hz => ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _, fun e => by
      obtain ⟨rfl, rfl⟩ := e
      have : |a - b| ≤ 2 * ρ := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have : |b - c| ≤ 2 * ρ := abs_le.2 ⟨by linarith [hy.2, hz.1], by linarith [hy.1, hz.2]⟩
      linarith⟩)
  obtain ⟨σ₁, g1, X, -, -, hX⟩ := arc cP r0 s1
  obtain ⟨σ₂, g2, Y, -, -, hY⟩ := arc cP r0 s2
  obtain ⟨σ₃, g3, Z, -, -, hZ⟩ := arc cP r0 s3
  refine ⟨min τ (min σ₁ (min σ₂ σ₃)), by positivity, fun t ht a' b' c' h1 h2 h3 => ?_⟩
  have A := hX t (abs_le.1 (ht.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have B := hY t (abs_le.1 (ht.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))))
  have C := hZ t (abs_le.1 (ht.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))))
  rw [hi (A.2.trans h1.symm)] at A
  rw [hi (B.2.trans h2.symm)] at B
  rw [hi (C.2.trans h3.symm)] at C
  have a0 : a ∈ Icc (a - ρ) (a + ρ) := ⟨by linarith, by linarith⟩
  have b0 : b ∈ Icc (b - ρ) (b + ρ) := ⟨by linarith, by linarith⟩
  have c0 : c ∈ Icc (c - ρ) (c + ρ) := ⟨by linarith, by linarith⟩
  have ht := ht.trans (min_le_left _ _)
  have h0 : |(0 : ℝ)| ≤ τ := by rw [abs_zero]; exact t0.le
  have u := H t 0 ht h0 _ A.1 _ B.1 _ C.1 _ a0 _ b0 _ c0 A.2 B.2 C.2 (add_zero _).symm (add_zero _).symm (add_zero _).symm
  have u' := H 0 t h0 ht _ a0 _ b0 _ c0 _ A.1 _ B.1 _ C.1 (add_zero _).symm (add_zero _).symm (add_zero _).symm A.2 B.2 C.2
  linarith

lemma glob_of (cP : Continuous P) (hi : Function.Injective P) (h : Loc P) : Glob P := by
  have pos : ∀ t, 0 ≤ t → ∀ a b c a' b' c', P a' = P a + t → P b' = P b + t → P c' = P c + t → P (a' - b' + c') = P (a - b + c) + t := fun t t0 a b c a' b' c' h1 h2 h3 => by
    have path : ∀ x x', P x' = P x + t → ∃ X : ℝ → ℝ, ContinuousOn X (Icc 0 t) ∧ X 0 = x ∧ X t = x' ∧ ∀ s ∈ Icc 0 t, P (X s) = P x + s := fun x x' e => by
      obtain ⟨X, cX, hX⟩ := inv_cont cP (isCompact_uIcc (a := x) (b := x')) hi.injOn
      have im : ∀ s ∈ Icc 0 t, P x + s ∈ P '' uIcc x x' := fun s hs => intermediate_value_uIcc cP.continuousOn (mem_uIcc_of_le (by linarith [hs.1]) (by linarith [hs.2]))
      refine ⟨fun s => X (P x + s), cX.comp (by fun_prop) im, ?_, ?_, fun s hs => ?_⟩
      · show X (P x + 0) = x; rw [add_zero]; exact hX x left_mem_uIcc
      · show X (P x + t) = x'; rw [← e]; exact hX x' right_mem_uIcc
      · obtain ⟨y, hy, e'⟩ := im s hs
        show P (X (P x + s)) = _; rw [← e', hX y hy]
    obtain ⟨X, cX, X0, X1, hX⟩ := path a a' h1
    obtain ⟨Y, cY, Y0, Y1, hY⟩ := path b b' h2
    obtain ⟨Z, cZ, Z0, Z1, hZ⟩ := path c c' h3
    have cl : IsClosed ({s | P (X s - Y s + Z s) = P (a - b + c) + s} ∩ Icc 0 t) := by
      have := ((cP.comp_continuousOn ((cX.sub cY).add cZ)).sub (continuousOn_const.add continuousOn_id : ContinuousOn (fun s => P (a - b + c) + s) (Icc 0 t))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton (t := {0})
      convert this using 1
      ext s; constructor
      · rintro ⟨h, hs⟩; exact ⟨hs, sub_eq_zero.2 h⟩
      · rintro ⟨hs, h⟩; exact ⟨sub_eq_zero.1 h, hs⟩
    have all := cl.Icc_subset_of_forall_exists_gt (show P (X 0 - Y 0 + Z 0) = P (a - b + c) + 0 by rw [X0, Y0, Z0, add_zero]) (fun s ⟨hs, h0, hl⟩ y hy => by
      obtain ⟨τ, τ0, H⟩ := h (X s) (Y s) (Z s)
      have hy : s < y := hy
      set r := min τ (min (t - s) (y - s))
      have r0 : 0 < r := lt_min τ0 (lt_min (by linarith) (by linarith))
      have r1 : r ≤ t - s := (min_le_right _ _).trans (min_le_left _ _)
      have r2 : r ≤ y - s := (min_le_right _ _).trans (min_le_right _ _)
      have m : s ∈ Icc 0 t := ⟨h0, hl.le⟩
      have m' : s + r ∈ Icc 0 t := ⟨by linarith, by linarith⟩
      refine ⟨s + r, ?_, by linarith, by linarith⟩
      have := H r (by rw [abs_of_pos r0]; exact min_le_left _ _) (X (s + r)) (Y (s + r)) (Z (s + r)) (by rw [hX _ m', hX _ m]; ring) (by rw [hY _ m', hY _ m]; ring) (by rw [hZ _ m', hZ _ m]; ring)
      show P (X (s + r) - Y (s + r) + Z (s + r)) = P (a - b + c) + (s + r)
      rw [this, show P (X s - Y s + Z s) = P (a - b + c) + s from hs]; ring) ⟨t0, le_rfl⟩
    have all : P (X t - Y t + Z t) = P (a - b + c) + t := all
    rwa [X1, Y1, Z1] at all
  intro t a b c a' b' c' h1 h2 h3
  rcases le_total 0 t with l | l
  · exact pos t l a b c a' b' c' h1 h2 h3
  · linarith [pos (-t) (by linarith) a' b' c' a b c (by linarith) (by linarith) (by linarith)]

/-- **Step (4).** The relation forces an affine function. The places from which the height can be raised by `r` are closed under `a - b + c`, so they are all places; the move `x ↦ P⁻¹(P x + r)` is then a translation. -/
theorem affine_of_rel (cP : Continuous P) (sm : StrictMono P) (g : Glob P) : ∃ m c, ∀ x, P x = m * x + c := by
  have trans : ∀ h > 0, ∀ x, P (x + h) = P x + (P h - P 0) := fun h h0 => by
    set r := P h - P 0
    have r0 : 0 < r := sub_pos.2 (sm h0)
    have neg : ∀ x ≤ 0, ∃ y, P y = P x + r := fun x hx => by
      have := intermediate_value_Icc (show x ≤ h by linarith) cP.continuousOn
      obtain ⟨y, -, e⟩ := this (show P x + r ∈ Icc (P x) (P h) from ⟨by linarith, by linarith [sm.monotone hx]⟩)
      exact ⟨y, e⟩
    have ex : ∀ x, ∃ y, P y = P x + r := fun x => by
      rcases le_total x 0 with l | l
      · exact neg x l
      · obtain ⟨y, hy⟩ := neg (-x) (by linarith)
        have e0 : P h = P 0 + r := by simp only [r]; ring
        have := g r 0 (-x) 0 h y h e0 hy e0
        exact ⟨_, by rw [this]; congr 2; ring⟩
    choose T hT using ex
    have T0 : T 0 = h := sm.injective (by rw [hT 0]; simp only [r]; ring)
    have ad : ∀ x y, T (x + y) - (x + y) - h = (T x - x - h) + (T y - y - h) := fun x y => by
      have := g r x 0 y _ _ _ (hT x) (hT 0) (hT y)
      rw [sub_zero, ← hT (x + y)] at this
      have := sm.injective this
      rw [T0] at this; linarith
    let d : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => T x - x - h) ad
    have lb : ∀ x, -h < d x := fun x => by
      show -h < T x - x - h
      have : x < T x := sm.lt_iff_lt.1 (by rw [hT x]; linarith)
      linarith
    have np : ∀ x, 0 ≤ d x := fun x => by
      by_contra hc; push Not at hc
      obtain ⟨n, hn⟩ := exists_nat_gt (h / -(d x))
      have l := lb (n • x)
      rw [map_nsmul, nsmul_eq_mul] at l
      rw [div_lt_iff₀ (by linarith)] at hn
      linarith
    intro x
    have z : d x = 0 := le_antisymm (by have := np (-x); rw [map_neg] at this; linarith) (np x)
    have z : T x - x - h = 0 := z
    rw [← hT x]; congr 1; linarith
  have ad : ∀ x y, P (x + y) - P 0 = (P x - P 0) + (P y - P 0) := fun x y => by
    rcases lt_trichotomy y 0 with l | l | l
    · have h1 := trans (-y) (by linarith) (x + y)
      have h2 := trans (-y) (by linarith) y
      rw [add_neg_cancel_right] at h1
      rw [add_neg_cancel] at h2
      linarith
    · rw [l, add_zero]; ring
    · linarith [trans y l x]
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => P x - P 0) ad
  have cf : Continuous f := cP.sub continuous_const
  refine ⟨P 1 - P 0, P 0, fun x => ?_⟩
  have : f (x • (1 : ℝ)) = x • f 1 := map_real_smul f cf x 1
  have : P (x • (1 : ℝ)) - P 0 = x * (P 1 - P 0) := this
  rw [smul_eq_mul, mul_one] at this
  linarith

/-- **Theorem 3.1 on the line.** A continuous `P : ℝ → ℝ` has no essential level quadruple if and only if it is affine. -/
theorem theoremW4 (cP : Continuous P) : ¬ Ess P univ ↔ ∃ m c, ∀ x, P x = m * x + c := by
  refine ⟨fun nE => ?_, fun ⟨m, c, h⟩ => not_ess_affine fun x _ => h x⟩
  by_cases nc : ∃ x ∈ (univ : Set ℝ), ∃ y ∈ (univ : Set ℝ), P x ≠ P y
  · have nl := nlc cP isOpen_univ ordConnected_univ nE nc
    obtain ⟨x, -, ρ, r0, i, s⟩ := mono_piece cP nE nl zero_lt_one (subset_univ _)
    have hO := spread cP isOpen_univ ordConnected_univ nE ⟨x, ρ, r0, i, s⟩
    have hi : Function.Injective P := injOn_univ.1 (inj cP ordConnected_univ hO)
    have g := glob_of cP hi (loc_of cP nE (fun x => hO (mem_univ x)) hi)
    rcases cP.strictMono_of_inj hi with sm | sm
    · exact affine_of_rel cP sm g
    · obtain ⟨m, c, h⟩ := affine_of_rel (P := fun x => -P x) cP.neg (fun x y h => neg_lt_neg (sm h)) (fun t a b c a' b' c' h1 h2 h3 => by
        have := g (-t) a b c a' b' c' (by linarith) (by linarith) (by linarith)
        show -P _ = -P _ + t; linarith)
      exact ⟨-m, -c, fun x => by linarith [h x]⟩
  · push Not at nc
    exact ⟨0, P 0, fun x => by rw [zero_mul, zero_add]; exact nc x (mem_univ _) 0 (mem_univ _)⟩

/-- Example: `|x|` has an essential level quadruple. -/
example : Ess (fun x => |x|) univ := by
  by_contra h
  obtain ⟨m, c, h⟩ := (theoremW4 continuous_abs).1 h
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  simp at h0 h1 h2
  linarith

end Gap.ParW471
