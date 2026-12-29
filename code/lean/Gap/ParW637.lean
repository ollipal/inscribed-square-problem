import Gap.ParW630
import Gap.ParW636

/-!
# ParW637: the common direction of a mixed vector, and translation bundles

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `Dir F w K n`: on no chord of `K` orthogonal to `n` does `F(x + w) - F(x)` take both signs.
* `NP F w K`: `w` is a period of `F` on no open part of `K`. `generic`: this holds for all `w` outside a meagre set, also after a shift.
* **`lemma3`**: `w` changes `A` and `B` in both senses on two discs, and is a period of none of `A, B, C` ⟹ there is one unit vector `n` with `Dir A w` and `Dir B w`. (Input: the conclusion of `ParW636.lemma1`.)
* `uniq`: `n` is unique up to sign. `cont`: it depends continuously on `w`.

* `Shift F h S s`: shifts along `h` by less than `s` carry points of `S` on one leaf to points on one leaf. `Bun`: on a box the leaves are the graphs `v = f(u) + c`.
* **`bun_of_shift`**: `Shift` near a point where the leaves are no Lipschitz graphs ⟹ `Bun` near a point nearby. `Bun.oneSided`: one-sided slopes of `f` are one-sided slopes of the leaves.

`Dir` is stated for any set `K`, so that later `x` and `x + w₁` can both lie in `K`.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW637

open Set Filter Topology Metric Complex
open Gap.ParW613 (LipAt NoExt)
open Gap.ParW630 (SlopeLe SlopeGe OneSided)
open Gap.ParW615 (UpAlong cr cr_le cr_dec cr_cont cr_cont')
open Gap.ParW635 Gap.ParW636
open scoped RealInnerProductSpace Pointwise

/-- No chord of `K` orthogonal to `n` carries both signs of `F(x + w) - F(x)`. -/
def Dir (F : ℂ → ℝ) (w : ℂ) (K : Set ℂ) (n : ℂ) : Prop := ∀ x ∈ K, ∀ y ∈ K, ⟪x, n⟫ = ⟪y, n⟫ → F x < F (x + w) → F (y + w) < F y → False

/-- `w` is a period of `F` on no open part of `K`. -/
def NP (F : ℂ → ℝ) (w : ℂ) (K : Set ℂ) : Prop := ∀ x ∈ K, ∃ᶠ z in 𝓝 x, F (z + w) ≠ F z

/-- Both signs on `K`. -/
def Mix (F : ℂ → ℝ) (w : ℂ) (K : Set ℂ) : Prop := (∃ x ∈ K, F x < F (x + w)) ∧ ∃ x ∈ K, F (x + w) < F x

variable {F A B C : ℂ → ℝ} {w w₁ n n' m : ℂ} {K : Set ℂ}

lemma Dir.mono {K' : Set ℂ} (h : Dir F w K n) (s : K' ⊆ K) : Dir F w K' n := fun x hx y hy => h x (s hx) y (s hy)
lemma NP.mono {K' : Set ℂ} (h : NP F w K) (s : K' ⊆ K) : NP F w K' := fun x hx => h x (s hx)
lemma Mix.mono {K' : Set ℂ} (h : Mix F w K') (s : K' ⊆ K) : Mix F w K := ⟨h.1.imp fun _ a => ⟨s a.1, a.2⟩, h.2.imp fun _ a => ⟨s a.1, a.2⟩⟩
lemma Dir.neg (h : Dir F w K n) : Dir (fun x => -F x) w K n := fun x hx y hy e a b => h y hy x hx e.symm (neg_lt_neg_iff.1 b) (neg_lt_neg_iff.1 a)
lemma Dir.flip (h : Dir F w K n) : Dir F w K (-n) := fun x hx y hy e => h x hx y hy (by simpa only [inner_neg_right, neg_inj] using e)
lemma NP.neg (h : NP F w K) : NP (fun x => -F x) w K := fun x hx => (h x hx).mono fun _ hz e => hz (neg_injective e)

lemma ne_cases {a b : ℝ} (h : a ≠ b) : b < a ∨ a < b := (lt_or_gt_of_ne h).symm

/-- Periods on some open set form a meagre set. -/
theorem generic (cF : Continuous F) {p : ℂ} {R r : ℝ} (nF : ∀ x ∈ ball p (R + r), ¬ IsLocalExtr F x) (w₁ : ℂ) :
    ∀ᶠ w in residual ℂ, ‖w₁ + w‖ < r → NP F (w₁ + w) (ball p R) := by
  let 𝔅 := TopologicalSpace.countableBasis ℂ
  let G : Set ℂ → Set ℂ := fun O => (⋃ x ∈ O ∩ ball p R, {w | F (x + (w₁ + w)) ≠ F x}) ∪ {w | r < ‖w₁ + w‖}
  have hG : ∀ O ∈ 𝔅, (O ∩ ball p R).Nonempty → G O ∈ residual ℂ := by
    rintro O hO ⟨x, hx⟩
    refine residual_of_dense_open ((isOpen_biUnion fun x _ => isOpen_ne_fun (by fun_prop) continuous_const).union (isOpen_lt continuous_const (by fun_prop))) ?_
    refine dense_iff_inter_open.2 fun Ω oΩ ⟨v, hv⟩ => ?_
    by_contra h
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
    have h1 : ∀ w ∈ Ω, F (x + (w₁ + w)) = F x ∧ ‖w₁ + w‖ ≤ r := fun w hw => by
      refine ⟨by_contra fun hn => h w ⟨hw, .inl (mem_biUnion hx hn)⟩, not_lt.1 fun hn => h w ⟨hw, .inr hn⟩⟩
    refine nF (x + (w₁ + v)) (by
      have := (h1 v hv).2; have := mem_ball_iff_norm.1 hx.2
      rw [mem_ball_iff_norm, show x + (w₁ + v) - p = x - p + (w₁ + v) by ring]
      linarith [norm_add_le (x - p) (w₁ + v)]) (.inl ?_)
    have t : Tendsto (fun z => z - x - w₁) (𝓝 (x + (w₁ + v))) (𝓝 v) := Continuous.tendsto' (by fun_prop) _ _ (by ring)
    filter_upwards [t (oΩ.mem_nhds hv)] with z hz
    have := (h1 _ hz).1
    rw [show x + (w₁ + (z - x - w₁)) = z by ring] at this
    rw [this, (h1 v hv).1]
  have cb : 𝔅.Countable := TopologicalSpace.countable_countableBasis ℂ
  have all : ∀ᶠ w in residual ℂ, ∀ O ∈ 𝔅, (O ∩ ball p R).Nonempty → w ∈ G O := by
    rw [eventually_countable_ball cb]
    intro O hO
    by_cases h : (O ∩ ball p R).Nonempty
    · filter_upwards [hG O hO h] with w hw _ using hw
    · exact .of_forall fun w h' => absurd h' h
  filter_upwards [all] with w hw lt x hx
  rw [frequently_iff]
  intro U hU
  obtain ⟨O, hO, xO, OU⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).mem_nhds_iff.1 hU
  rcases hw O hO ⟨x, xO, hx⟩ with h | h
  · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 h; exact ⟨y, OU hy.1, h⟩
  · exact absurd h (not_lt.2 lt.le)

/-! ## The common direction -/

lemma op_pos (cF : Continuous F) (w : ℂ) : IsOpen {x | F x < F (x + w)} := isOpen_lt cF (by fun_prop)
lemma op_neg (cF : Continuous F) (w : ℂ) : IsOpen {x | F (x + w) < F x} := isOpen_lt (by fun_prop) cF

/-- The separating continuum in the set where `w` changes `F` in both senses. -/
lemma sep_both (cF : Continuous F) {p : ℂ} {R : ℝ} (R0 : 0 < R) (np : NP F w (closedBall p R)) {a b : ℂ} (ha : a ∈ closedBall p R) (hb : b ∈ closedBall p R) (a1 : F a < F (a + w)) (b1 : F (b + w) < F b) :
    ∃ S ⊆ closedBall p R, IsCompact S ∧ IsPreconnected S ∧ S.Nontrivial ∧ (∀ x ∈ S, Both F w x) ∧
      ∀ n : ℂ, n ≠ 0 → (∀ x ∈ S, ∀ y ∈ S, ⟪x, n⟫ = ⟪y, n⟫) → ⟪a, n⟫ ≠ ⟪b, n⟫ := by
  set P := {x | F x < F (x + w)} with hP
  set N := {x | F (x + w) < F x} with hN
  have aN : a ∉ closure N := fun h => by
    obtain ⟨x, h1, h2⟩ := mem_closure_iff.1 h P (op_pos cF w) a1; exact lt_asymm (show F x < F (x + w) from h1) h2
  have bP : b ∉ closure P := fun h => by
    obtain ⟨x, h1, h2⟩ := mem_closure_iff.1 h N (op_neg cF w) b1; exact lt_asymm (show F (x + w) < F x from h1) h2
  obtain ⟨S, S1, S2, S3, S4, S5⟩ := separate (isCompact_closedBall p R) (convex_closedBall p R) isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl (fun x hx h1 h2 => by
    have : x ∈ closure (P ∪ N) := mem_closure_iff_frequently.2 ((np x hx).mono fun z hz => ne_cases hz)
    rw [closure_union] at this
    exact this.elim h2 h1) ha hb (show a ∈ (closure N)ᶜ from aN) (show b ∈ (closure P)ᶜ from bP)
  have aS : a ∉ S := fun h => (S4 a h).1 aN
  have bS : b ∉ S := fun h => (S4 b h).2 bP
  have last : ∀ n : ℂ, n ≠ 0 → (∀ x ∈ S, ∀ y ∈ S, ⟪x, n⟫ = ⟪y, n⟫) → ⟪a, n⟫ ≠ ⟪b, n⟫ := by
    intro n n0 h e
    obtain ⟨z, -, hz⟩ := S5 _ Subset.rfl (convex_closedBall p R).isPreconnected ha hb
    rcases (chord R0 n0 (fun x hx => h x hx z hz) ha hb aS bS S5).2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
  refine ⟨S, S1, S2, S3, ?_, fun x hx => ⟨mem_closure_iff_frequently.1 (not_not.1 (S4 x hx).2), mem_closure_iff_frequently.1 (not_not.1 (S4 x hx).1)⟩, last⟩
  by_contra ns
  rw [not_nontrivial_iff] at ns
  have ab : a - b ≠ 0 := fun e => by rw [sub_eq_zero] at e; subst e; exact lt_asymm a1 b1
  refine last (I * (a - b)) (mul_ne_zero I_ne_zero ab) (fun x hx y hy => by rw [ns hx hy]) ?_
  rw [← sub_eq_zero, ← inner_sub_left]; simp [Complex.inner]; ring

lemma inner_I (a b : ℂ) : ⟪I * a, b⟫ = cr a b := by simp [Complex.inner, cr]; ring
lemma inner_I' (a b : ℂ) : ⟪a, I * b⟫ = cr b a := by rw [real_inner_comm, inner_I]
lemma cr_inner (a v : ℂ) : cr a v = -⟪a, I * v⟫ := by rw [inner_I', cr_symm]

/-- **The common direction.** -/
theorem lemma3 (cA : Continuous A) (cB : Continuous B) {μ ν : ℝ} (μ0 : μ ≠ 0) (ν0 : ν ≠ 0) {p p' : ℂ} {R R' : ℝ} (R0 : 0 < R) (R0' : 0 < R')
    (H : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p' R', Both A w x → Both B w y → C (μ * x + ν * y + w) = C (μ * x + ν * y))
    (nA : NP A w (closedBall p R)) (nB : NP B w (closedBall p' R')) (nC : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p' R', ∃ᶠ z in 𝓝 (μ * x + ν * y), C (z + w) ≠ C z)
    (mA : Mix A w (closedBall p R)) (mB : Mix B w (closedBall p' R')) : ∃ n : ℂ, ‖n‖ = 1 ∧ Dir A w (closedBall p R) n ∧ Dir B w (closedBall p' R') n := by
  -- the chords of all separating continua are parallel
  have par : ∀ S ⊆ closedBall p R, ∀ S' ⊆ closedBall p' R', IsCompact S → IsCompact S' → IsPreconnected S → IsPreconnected S' → (∀ x ∈ S, Both A w x) → (∀ x ∈ S', Both B w x) →
      ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S', ∀ y' ∈ S', cr (y - x) (y' - x') = 0 := by
    intro S S1 S' S1' k k' c c' b b' x hx y hy x' hx' y' hy'
    have em : interior ((fun z => (μ : ℂ) * z) '' S + (fun z => (ν : ℂ) * z) '' S') = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      have all : ∀ z ∈ (fun z => (μ : ℂ) * z) '' S + (fun z => (ν : ℂ) * z) '' S', C (z + w) = C z := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
        exact H a (S1 ha) a' (S1' ha') (b a ha) (b' a' ha')
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, e⟩ := interior_subset hz
      have f := nC a (S1 ha) a' (S1' ha')
      simp only at e; rw [e] at f
      obtain ⟨v, h1, h2⟩ := (f.and_eventually (mem_interior_iff_mem_nhds.1 hz)).exists
      exact h1 (all v h2)
    have := lemma2 (k.image (by fun_prop)) (k'.image (by fun_prop)) (c.image _ (by fun_prop)) (c'.image _ (by fun_prop)) em ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩
    simp only at this
    rw [← mul_sub, ← mul_sub, cr_smul, cr_smul'] at this
    exact ((mul_eq_zero.1 this).resolve_left μ0 |> mul_eq_zero.1).resolve_left ν0
  obtain ⟨⟨a, ha, a1⟩, a', ha', a1'⟩ := mA
  obtain ⟨⟨b, hb, b1⟩, b', hb', b1'⟩ := mB
  obtain ⟨S, S1, S2, S3, S4, S5, S6⟩ := sep_both cA R0 nA ha ha' a1 a1'
  obtain ⟨S', S1', S2', S3', S4', S5', S6'⟩ := sep_both cB R0' nB hb hb' b1 b1'
  obtain ⟨z, hz, z', hz', zz⟩ := S4'
  obtain ⟨y, hy, y', hy', yy⟩ := S4
  set v := z' - z with hv
  have v0 : v ≠ 0 := sub_ne_zero.2 zz.symm
  have nv : 0 < ‖v‖ := norm_pos_iff.2 v0
  let n : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * (I * v)
  have n1 : ‖n‖ = 1 := by simp only [n]; rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  have n0 : n ≠ 0 := norm_pos_iff.1 (by rw [n1]; exact one_pos)
  have lin : ∀ x x' : ℂ, cr (x' - x) v = 0 → ⟪x, n⟫ = ⟪x', n⟫ := fun x x' h => by
    rw [cr_inner, neg_eq_zero, inner_sub_left, sub_eq_zero] at h
    simp only [n]; rw [← real_smul, real_inner_smul_right, real_inner_smul_right, h]
  refine ⟨n, n1, fun x hx x' hx' e h1 h2 => ?_, fun x hx x' hx' e h1 h2 => ?_⟩
  · obtain ⟨T, T1, T2, T3, -, T5, T6⟩ := sep_both cA R0 nA hx hx' h1 h2
    exact T6 n n0 (fun s hs s' hs' => lin s s' (par T T1 S' S1' T2 S2' T3 S3' T5 S5' s hs s' hs' z hz z' hz')) e
  · obtain ⟨T, T1, T2, T3, -, T5, T6⟩ := sep_both cB R0' nB hx hx' h1 h2
    refine T6 n n0 (fun s hs s' hs' => lin s s' ?_) e
    have p1 := par S S1 T T1 S2 T2 S3 T3 S5 T5 y hy y' hy' s hs s' hs'
    have p2 := par S S1 S' S1' S2 S2' S3 S3' S5 S5' y hy y' hy' z hz z' hz'
    exact par_trans (sub_ne_zero.2 yy.symm) (by rw [cr_symm, p1, neg_zero]) (by rw [cr_symm, p2, neg_zero])

/-! ## The direction is unique and continuous -/

/-- Coordinates with respect to two directions. -/
lemma two_coord (h : cr n n' ≠ 0) (u y : ℝ) : ∃ v : ℂ, ⟪v, n⟫ = u ∧ ⟪v, n'⟫ = y ∧ ‖v‖ ≤ (|u| * ‖n'‖ + |y| * ‖n‖) / |cr n n'| := by
  have h' : cr n' n = -cr n n' := cr_symm _ _
  refine ⟨((u / cr n' n : ℝ) : ℂ) * (I * n') + ((y / cr n n' : ℝ) : ℂ) * (I * n), ?_, ?_, ?_⟩
  · rw [inner_add_left, ← real_smul, ← real_smul, real_inner_smul_left, real_inner_smul_left, inner_I, inner_I, cr_self, h']; field_simp; ring
  · rw [inner_add_left, ← real_smul, ← real_smul, real_inner_smul_left, real_inner_smul_left, inner_I, inner_I, cr_self]; field_simp; ring
  · refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, h', abs_neg]; ring

theorem uniq (cF : Continuous F) {p : ℂ} {R : ℝ} (np : NP F w (ball p R)) (mx : Mix F w (ball p R)) (h : Dir F w (ball p R) n) (h' : Dir F w (ball p R) n') : cr n n' = 0 := by
  by_contra ne
  -- where `F(x + w) - F(x) ≥ 0`
  set Q := {x | ∀ᶠ z in 𝓝 x, F z ≤ F (z + w)} with hQ
  have oQ : IsOpen Q := isOpen_iff_mem_nhds.2 fun x hx => (eventually_eventually_nhds.2 hx)
  have move : ∀ {n : ℂ}, Dir F w (ball p R) n → ∀ x ∈ ball p R, ∀ y ∈ ball p R, ⟪x, n⟫ = ⟪y, n⟫ → x ∈ Q → y ∈ Q := by
    intro n h x hx y hy e xQ
    by_contra yQ
    have t : Tendsto (fun z => z + (x - y)) (𝓝 y) (𝓝 x) := Continuous.tendsto' (by fun_prop) _ _ (by ring)
    have f : ∃ᶠ z in 𝓝 y, F (z + w) < F z := by
      have : ¬ ∀ᶠ z in 𝓝 y, F z ≤ F (z + w) := yQ
      rw [not_eventually] at this; exact this.mono fun z hz => not_le.1 hz
    have u1 : ∀ᶠ z in 𝓝 y, z + (x - y) ∈ Q := t (oQ.mem_nhds xQ)
    have u2 : ∀ᶠ z in 𝓝 y, z + (x - y) ∈ ball p R := t (isOpen_ball.mem_nhds hx)
    have u3 : ∀ᶠ z in 𝓝 y, z ∈ ball p R := isOpen_ball.mem_nhds hy
    obtain ⟨z, z1, z2, z3, z4⟩ := (f.and_eventually (u1.and (u2.and u3))).exists
    have t' : Tendsto (fun a => a - (x - y)) (𝓝 (z + (x - y))) (𝓝 z) := Continuous.tendsto' (by fun_prop) _ _ (by ring)
    have z2 : ∀ᶠ a in 𝓝 (z + (x - y)), F a ≤ F (a + w) := z2
    have u4 : ∀ᶠ a in 𝓝 (z + (x - y)), a ∈ ball p R := isOpen_ball.mem_nhds z3
    have u5 : ∀ᶠ a in 𝓝 (z + (x - y)), F (a - (x - y) + w) < F (a - (x - y)) := t' ((op_neg cF w).mem_nhds z1)
    have u6 : ∀ᶠ a in 𝓝 (z + (x - y)), a - (x - y) ∈ ball p R := t' (isOpen_ball.mem_nhds z4)
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := ((np _ z3).and_eventually (z2.and (u4.and (u5.and u6)))).exists
    exact h a a3 _ a5 (by rw [inner_sub_left, inner_sub_left, e]; ring) (lt_of_le_of_ne a2 a1.symm) a4
  have op : IsOpen (ball p R \ Q) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, xQ⟩
    -- two steps from `y` to `x`
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    have ct : Tendsto (fun y => (|⟪x - y, n⟫| * ‖n'‖ + |(0 : ℝ)| * ‖n‖) / |cr n n'| + ‖y - x‖) (𝓝 x) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [ct.eventually (gt_mem_nhds ε0), isOpen_ball.mem_nhds hx] with y hy hy'
    refine ⟨hy', fun yQ => xQ ?_⟩
    obtain ⟨v, v1, v2, v3⟩ := two_coord ne ⟪x - y, n⟫ 0
    have m1 : y + v ∈ ball p R := hε (by
      rw [mem_ball_iff_norm, show y + v - x = v + (y - x) by ring]; linarith [norm_add_le v (y - x)])
    have s1 : y + v ∈ Q := move h' y hy' _ m1 (by rw [inner_add_left, v2, add_zero]) yQ
    exact move h _ m1 x hx (by rw [inner_add_left, v1, inner_sub_left]; ring) s1
  obtain ⟨⟨a, ha, a1⟩, b, hb, b1⟩ := mx
  have aQ : a ∈ Q := by
    show ∀ᶠ z in 𝓝 a, F z ≤ F (z + w)
    filter_upwards [(op_pos cF w).mem_nhds a1] with z hz using le_of_lt hz
  have bQ : b ∉ Q := fun hb => absurd (show F b ≤ F (b + w) from hb.self_of_nhds) (not_le.2 b1)
  obtain ⟨z, -, h1, h2⟩ := (convex_ball p R).isPreconnected Q (ball p R \ Q) oQ op (fun x hx => by by_cases h : x ∈ Q; exacts [.inl h, .inr ⟨hx, h⟩]) ⟨a, ha, aQ⟩ ⟨b, hb, hb, bQ⟩
  exact h2.2 h1

theorem cont (cF : Continuous F) {p : ℂ} {R : ℝ} (np : NP F w (ball p R)) (mx : Mix F w (ball p R)) (n1 : ‖n‖ = 1) (h : Dir F w (ball p R) n) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ w' in 𝓝 w, ∀ n' : ℂ, ‖n'‖ = 1 → Dir F w' (ball p R) n' → ‖n' - n‖ < ε ∨ ‖n' + n‖ < ε := by
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨v, hv, H⟩ := exists_seq_forall_of_frequently hc
  push Not at H
  choose e e1 e2 e3 e4 using H
  obtain ⟨n₀, hn₀, φ, φm, φl⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq (fun k => mem_sphere_zero_iff_norm.2 (e1 k))
  have n₀1 : ‖n₀‖ = 1 := mem_sphere_zero_iff_norm.1 hn₀
  have vl := hv.comp φm.tendsto_atTop
  have D₀ : Dir F w (ball p R) n₀ := by
    intro x hx y hy exy a b
    let y' : ℕ → ℂ := fun k => y + ⟪x - y, e (φ k)⟫ • e (φ k)
    have yl : Tendsto y' atTop (𝓝 y) := by
      have : Tendsto y' atTop (𝓝 (y + ⟪x - y, n₀⟫ • n₀)) := tendsto_const_nhds.add ((tendsto_const_nhds.inner φl).smul φl)
      rwa [inner_sub_left, exy, sub_self, zero_smul, add_zero] at this
    have t1 : Tendsto (fun k => F (x + v (φ k))) atTop (𝓝 (F (x + w))) := (cF.tendsto _).comp (vl.const_add x)
    have t2 : Tendsto (fun k => F (y' k + v (φ k)) - F (y' k)) atTop (𝓝 (F (y + w) - F y)) := ((cF.tendsto _).comp (yl.add vl)).sub ((cF.tendsto _).comp yl)
    obtain ⟨k, k1, k2, k3⟩ := ((t1.eventually (lt_mem_nhds a)).and ((t2.eventually (gt_mem_nhds (sub_neg.2 b))).and (yl (isOpen_ball.mem_nhds hy)))).exists
    refine e2 (φ k) x hx (y' k) k3 ?_ k1 (sub_neg.1 k2)
    simp only [y']; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, e1, inner_sub_left]; ring
  have c0 := uniq cF np mx h D₀
  -- unit vectors that are parallel
  have hk : n₀ = n ∨ n₀ = -n := by
    have h2 := inner_cr c0
    rw [n1, n₀1] at h2
    have h3 : ⟪n, n₀⟫ = 1 ∨ ⟪n, n₀⟫ = -1 := by
      have : (⟪n, n₀⟫ - 1) * (⟪n, n₀⟫ + 1) = 0 := by linarith [h2, sq (⟪n, n₀⟫ : ℝ)]
      exact (mul_eq_zero.1 this).imp (fun h => by linarith) fun h => by linarith
    rcases h3 with h3 | h3
    · left; have := norm_sub_sq_real n₀ n; rw [real_inner_comm, h3, n1, n₀1] at this
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
    · right; have := norm_add_sq_real n₀ n; rw [real_inner_comm, h3, n1, n₀1] at this
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
  rcases hk with hk | hk
  · have : Tendsto (fun k => ‖e (φ k) - n‖) atTop (𝓝 0) := by simpa [hk] using (φl.sub_const n).norm
    obtain ⟨k, hk'⟩ := (this.eventually (gt_mem_nhds ε0)).exists
    exact absurd (e3 (φ k)) (not_le.2 hk')
  · have : Tendsto (fun k => ‖e (φ k) + n‖) atTop (𝓝 0) := by simpa [hk] using (φl.add_const n).norm
    obtain ⟨k, hk'⟩ := (this.eventually (gt_mem_nhds ε0)).exists
    exact absurd (e4 (φ k)) (not_le.2 hk')

/-! ## Small tools -/

lemma evo {X : Type*} [TopologicalSpace X] {O : Set X} (oO : IsOpen O) {x : X} (hx : x ∈ O) : ∀ᶠ z in 𝓝 x, z ∈ O := oO.mem_nhds hx
lemma evlt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g) {x : X} (h : f x < g x) : ∀ᶠ z in 𝓝 x, f z < g z := (isOpen_lt cf cg).mem_nhds h
lemma le_unit {x ν : ℂ} (h : ‖ν‖ = 1) : |⟪x, ν⟫| ≤ ‖x‖ := by simpa [h] using abs_real_inner_le_norm x ν

/-- Shifts along `h` respect the leaves of `F` on `S`. -/
def Shift (F : ℂ → ℝ) (h : ℂ) (S : Set ℂ) (s : ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, F x = F y → ∀ σ : ℝ, |σ| < s → F (x + σ • h) = F (y + σ • h)

/-! ## Coordinates -/

/-- The point with coordinates `u` along `n`, `v` along `h = i n`. -/
noncomputable def pt (n : ℂ) (u v : ℝ) : ℂ := u • n + v • (I * n)

lemma pt_cont (n : ℂ) : Continuous fun p : ℝ × ℝ => pt n p.1 p.2 := by unfold pt; fun_prop
lemma pt_shift (u v σ : ℝ) : pt n u v + σ • (I * n) = pt n u (v + σ) := by unfold pt; rw [add_smul]; abel
lemma inner_self_I (n : ℂ) : ⟪n, I * n⟫ = 0 := by rw [inner_I', cr_self]
lemma pt_n (n1 : ‖n‖ = 1) (u v : ℝ) : ⟪pt n u v, n⟫ = u := by
  unfold pt; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, n1, real_inner_comm, inner_self_I]; ring
lemma pt_h (n1 : ‖n‖ = 1) (u v : ℝ) : ⟪pt n u v, I * n⟫ = v := by
  unfold pt; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_I, real_inner_self_eq_norm_sq, norm_mul, norm_I, n1]; ring
lemma pt_self (n1 : ‖n‖ = 1) (x : ℂ) : pt n ⟪x, n⟫ ⟪x, I * n⟫ = x := by
  have h2 : n.re * n.re + n.im * n.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, n1]; norm_num
  apply Complex.ext <;> simp [pt, Complex.inner]
  · linear_combination x.re * h2
  · linear_combination x.im * h2
lemma pt_comb (α β u v u' v' : ℝ) : (α : ℂ) * pt n u v + β * pt n u' v' = pt n (α * u + β * u') (α * v + β * v') := by
  simp only [pt, real_smul]; push_cast; ring
lemma pt_norm (n1 : ‖n‖ = 1) (u v : ℝ) : ‖pt n u v‖ ≤ |u| + |v| := by
  unfold pt; refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, norm_mul, norm_I, n1]; simp
lemma pt_sub (u v u' v' : ℝ) : pt n u v - pt n u' v' = pt n (u - u') (v - v') := by simp only [pt, sub_smul]; abel

/-! ## Bundles -/

/-- **Translation bundle on a box:** the leaves of `F` are the graphs `v = f(u) + c`. -/
structure Bun (F : ℂ → ℝ) (n : ℂ) (u₀ v₀ δ ε : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < δ
  sgn : ε = 1 ∨ ε = -1
  cont : ContinuousOn f (ball u₀ δ)
  lt : ∀ u, |u - u₀| < δ → ∀ v, |v - v₀| < δ → ∀ u', |u' - u₀| < δ → ∀ v', |v' - v₀| < δ → (v - f u < v' - f u' ↔ ε * F (pt n u v) < ε * F (pt n u' v'))

lemma Bun.sub {u₀ v₀ δ ε u₁ v₁ δ₁ : ℝ} {f : ℝ → ℝ} (h : Bun F n u₀ v₀ δ ε f) (d0 : 0 < δ₁) (hu : |u₁ - u₀| + δ₁ ≤ δ) (hv : |v₁ - v₀| + δ₁ ≤ δ) : Bun F n u₁ v₁ δ₁ ε f := by
  have su : ∀ {u u₁ u₀ : ℝ}, |u₁ - u₀| + δ₁ ≤ δ → |u - u₁| < δ₁ → |u - u₀| < δ := fun {u u₁ u₀} h h' => by have := abs_sub_le u u₁ u₀; linarith
  exact ⟨d0, h.sgn, h.cont.mono fun u hx => by rw [mem_ball, Real.dist_eq] at hx ⊢; exact su hu hx, fun u hu' v hv' u' hu'' v' hv'' => h.lt u (su hu hu') v (su hv hv') u' (su hu hu'') v' (su hv hv'')⟩

lemma Bun.eq {u₀ v₀ δ ε : ℝ} {f : ℝ → ℝ} (h : Bun F n u₀ v₀ δ ε f) {u v u' v' : ℝ} (hu : |u - u₀| < δ) (hv : |v - v₀| < δ) (hu' : |u' - u₀| < δ) (hv' : |v' - v₀| < δ) :
    F (pt n u v) = F (pt n u' v') ↔ v - f u = v' - f u' := by
  have h1 := h.lt u hu v hv u' hu' v' hv'
  have h2 := h.lt u' hu' v' hv' u hu v hv
  have e0 : ε ≠ 0 := by rcases h.sgn with h | h <;> rw [h] <;> norm_num
  constructor
  · intro e; rw [e] at h1 h2
    exact le_antisymm (not_lt.1 fun h => (h2.1 h).false) (not_lt.1 fun h => (h1.1 h).false)
  · intro e
    exact mul_left_cancel₀ e0 (le_antisymm (not_lt.1 fun h => (h2.2 h).ne e.symm) (not_lt.1 fun h => (h1.2 h).ne e))

/-- **One-sided slopes of `f` give one-sided slopes of the leaves.** -/
lemma Bun.oneSided {u₀ v₀ δ ε : ℝ} {f : ℝ → ℝ} (h : Bun F n u₀ v₀ δ ε f) (n1 : ‖n‖ = 1) {a b : ℝ} (ab : a < b) (ha : u₀ - δ ≤ a) (hb : b ≤ u₀ + δ) (H : OneSided f a b) :
    ∃ u, |u - u₀| < δ ∧ OneSidedAt F (pt n u v₀) := by
  have m : |(a + b) / 2 - u₀| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have h0 := h.pos
  have n0 : n ≠ 0 := norm_pos_iff.1 (by rw [n1]; exact one_pos)
  have Ih : I * n ≠ 0 := mul_ne_zero I_ne_zero n0
  have hn : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  -- coordinates near the point
  have near : ∀ x ∈ ball (pt n ((a + b) / 2) v₀) (min ((b - a) / 2) δ), ⟪x, n⟫ ∈ Icc a b ∧ |⟪x, n⟫ - u₀| < δ ∧ |⟪x, I * n⟫ - v₀| < δ := fun x hx => by
    have h1 := (le_unit (x := x - pt n ((a + b) / 2) v₀) n1).trans_lt (mem_ball_iff_norm.1 hx)
    have h2 := (le_unit (x := x - pt n ((a + b) / 2) v₀) hn).trans_lt (mem_ball_iff_norm.1 hx)
    rw [inner_sub_left, pt_n n1, lt_min_iff] at h1
    rw [inner_sub_left, pt_h n1, lt_min_iff] at h2
    have h3 := abs_lt.1 h1.1
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, h2.2⟩
  have key : ∀ x ∈ ball (pt n ((a + b) / 2) v₀) (min ((b - a) / 2) δ), ∀ y ∈ ball (pt n ((a + b) / 2) v₀) (min ((b - a) / 2) δ), F x = F y → ⟪y, I * n⟫ - ⟪x, I * n⟫ = f ⟪y, n⟫ - f ⟪x, n⟫ := fun x hx y hy e => by
    obtain ⟨-, x2, x3⟩ := near x hx
    obtain ⟨-, y2, y3⟩ := near y hy
    have := (h.eq x2 x3 y2 y3).1 (by rw [pt_self n1, pt_self n1]; exact e)
    linarith
  have r0 : 0 < min ((b - a) / 2) δ := lt_min (by linarith) h0
  refine ⟨_, m, ?_⟩
  rcases H with ⟨C, H⟩ | ⟨C, H⟩
  · refine ⟨n, I * n, n0, Ih, inner_self_I n, C, _, r0, fun x hx y hy e p => ?_⟩
    rw [inner_sub_left] at p ⊢; rw [inner_sub_left, key x hx y hy e]
    exact H _ (near x hx).1 _ (near y hy).1 (by linarith)
  · refine ⟨n, -(I * n), n0, neg_ne_zero.2 Ih, by rw [inner_neg_right, inner_self_I, neg_zero], -C, _, r0, fun x hx y hy e p => ?_⟩
    rw [inner_sub_left] at p; rw [inner_sub_left, inner_sub_left, inner_neg_right, inner_neg_right]
    have k := key x hx y hy e
    have := H _ (near x hx).1 _ (near y hy).1 (by linarith)
    linarith

/-! ## Shifts that respect the leaves give a bundle -/

/-- Equal values at two places ⟹ equal values at two places at half the distance. -/
lemma half_chord {g : ℝ → ℝ} (cg : Continuous g) {a L : ℝ} (L0 : 0 < L) (h : g a = g (a + L)) (k : ℕ) : ∃ t, a ≤ t ∧ t + L / 2 ^ k ≤ a + L ∧ g t = g (t + L / 2 ^ k) := by
  induction k with
  | zero => exact ⟨a, le_rfl, by simp, by simpa using h⟩
  | succ k ih =>
    obtain ⟨t, t1, t2, t3⟩ := ih
    set M := L / 2 ^ (k + 1) with hM
    have M0 : 0 < M := by positivity
    have e : L / 2 ^ k = M + M := by rw [hM, pow_succ]; field_simp; ring
    rw [e] at t2 t3
    let φ : ℝ → ℝ := fun t => g (t + M) - g t
    have cφ : Continuous φ := by fun_prop
    have e2 : φ (t + M) = -φ t := by simp only [φ]; rw [t3, ← add_assoc]; ring
    have : (0 : ℝ) ∈ φ '' uIcc t (t + M) := intermediate_value_uIcc cφ.continuousOn (by
      rw [e2, mem_uIcc]; rcases le_total 0 (φ t) with h | h
      · exact .inr ⟨by linarith, h⟩
      · exact .inl ⟨h, by linarith⟩)
    obtain ⟨z, hz, hz'⟩ := this
    rw [uIcc_of_le (by linarith)] at hz
    exact ⟨z, by linarith [hz.1], by linarith [hz.2], by simp only [φ] at hz'; linarith⟩

/-- On a vertical chord `F` is injective or constant. -/
lemma inj_or_const {g : ℝ → ℝ} (cg : Continuous g) {v₀ η : ℝ} (H : ∀ t ∈ Ioo (v₀ - η) (v₀ + η), ∀ t' ∈ Ioo (v₀ - η) (v₀ + η), g t = g t' → ∀ σ : ℝ, |σ| < 2 * η → g (t + σ) = g (t' + σ)) :
    InjOn g (Ioo (v₀ - η) (v₀ + η)) ∨ ∀ v ∈ Ioo (v₀ - η) (v₀ + η), ∀ v' ∈ Ioo (v₀ - η) (v₀ + η), g v = g v' := by
  by_contra! h
  obtain ⟨h1, v, hv, v', hv', ne⟩ := h
  simp only [InjOn] at h1; push Not at h1
  obtain ⟨a, ha, b, hb, e, ab⟩ := h1
  wlog lt : a < b generalizing a b
  · exact this b hb a ha e.symm ab.symm (lt_of_le_of_ne (not_lt.1 lt) ab.symm)
  wlog le : v < v' generalizing v v'
  · exact this v' hv' v hv ne.symm (lt_of_le_of_ne (not_lt.1 le) fun h => ne (by rw [h]))
  refine ne ?_
  by_contra hne
  obtain ⟨κ, κ0, hκ⟩ := Metric.eventually_nhds_iff.1 ((isOpen_ne_fun cg (continuous_const (y := g v))).mem_nhds (Ne.symm hne) : ∀ᶠ z in 𝓝 v', g z ≠ g v)
  have L0 : 0 < b - a := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < κ / (b - a) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨t, t1, t2, t3⟩ := half_chord cg L0 (by rwa [add_sub_cancel]) k
  set p := (b - a) / 2 ^ k with hp
  have p0 : 0 < p := by positivity
  have pκ : p < κ := by
    rw [lt_div_iff₀ L0] at hk
    rw [hp, div_eq_mul_inv, ← inv_pow, mul_comm]; simpa using hk
  have per : ∀ z ∈ Ioo (v₀ - η) (v₀ + η), g z = g (z + p) := fun z hz => by
    have := H t ⟨by linarith [ha.1], by linarith [hb.2]⟩ (t + p) ⟨by linarith [ha.1], by linarith [hb.2]⟩ t3 (z - t) (abs_lt.2 ⟨by linarith [hz.1, hb.2], by linarith [hz.2, ha.1]⟩)
    rwa [add_sub_cancel, show t + p + (z - t) = z + p by ring] at this
  have steps : ∀ m : ℕ, v + m * p ≤ v' → g (v + m * p) = g v := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have e : v + ((m + 1 : ℕ) : ℝ) * p = v + m * p + p := by push_cast; ring
      rw [e] at hm ⊢
      rw [← per _ ⟨by have : 0 ≤ (m : ℝ) * p := by positivity
                      linarith [hv.1], by linarith [hv'.2]⟩]
      exact ih (by linarith)
  have f1 := Nat.floor_le (show 0 ≤ (v' - v) / p by have := sub_pos.2 le; positivity)
  have f2 := Nat.lt_floor_add_one ((v' - v) / p)
  rw [le_div_iff₀ p0] at f1
  rw [div_lt_iff₀ p0] at f2
  refine hκ (y := v + (⌊(v' - v) / p⌋₊ : ℝ) * p) ?_ (steps _ (by linarith))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The increasing case near a chord on which `F` is not constant. -/
lemma bun_incr (cF : Continuous F) {S : Set ℂ} {u₁ v₀ η s : ℝ} (η0 : 0 < η) (ηs : 2 * η ≤ s) (sh : Shift F (I * n) S s) (box : ∀ u v, |u - u₁| < η → v ∈ Ioo (v₀ - η) (v₀ + η) → pt n u v ∈ S)
    (dich : ∀ u, |u - u₁| < η → InjOn (fun v => F (pt n u v)) (Ioo (v₀ - η) (v₀ + η)) ∨ ∀ v ∈ Ioo (v₀ - η) (v₀ + η), ∀ v' ∈ Ioo (v₀ - η) (v₀ + η), F (pt n u v) = F (pt n u v'))
    (mo : F (pt n u₁ (v₀ - η / 2)) < F (pt n u₁ (v₀ + η / 2))) : ∃ δ f, Bun F n u₁ v₀ δ 1 f := by
  have cg : ∀ u, Continuous fun v => F (pt n u v) := fun u => cF.comp ((pt_cont n).comp (by fun_prop : Continuous fun v : ℝ => (u, v)))
  have cu : ∀ v, Continuous fun u => F (pt n u v) := fun v => cF.comp ((pt_cont n).comp (by fun_prop : Continuous fun u : ℝ => (u, v)))
  have mem : ∀ {x : ℝ}, |x| < η → v₀ + x ∈ Ioo (v₀ - η) (v₀ + η) := fun {x} h => ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have m1 : v₀ - η / 2 ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith, by linarith⟩
  have m2 : v₀ + η / 2 ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith, by linarith⟩
  -- increasing chords near `u₁`
  obtain ⟨δ₁, δ10, h1⟩ := Metric.eventually_nhds_iff.1 (evlt (cu _) (cu _) mo)
  have inc : ∀ u, |u - u₁| < min δ₁ η → StrictMonoOn (fun v => F (pt n u v)) (Ioo (v₀ - η) (v₀ + η)) := fun u hu => by
    rw [lt_min_iff] at hu
    have h2 := h1 (y := u) (by rw [Real.dist_eq]; exact hu.1)
    have inj := (dich u hu.2).resolve_right fun h => h2.ne (h _ m1 _ m2)
    exact ((cg u).continuousOn.strictMonoOn_of_injOn_Ioo (by linarith) inj).resolve_right fun h => lt_asymm h2 (h m1 m2 (by linarith))
  have i₁ := inc u₁ (by rw [sub_self, abs_zero]; positivity)
  have m0 : v₀ ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith, by linarith⟩
  have m3 : v₀ - η / 4 ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith, by linarith⟩
  have m4 : v₀ + η / 4 ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith, by linarith⟩
  obtain ⟨δ₂, δ20, h2⟩ := Metric.eventually_nhds_iff.1 ((evlt (cu (v₀ - η / 4)) (continuous_const (y := F (pt n u₁ v₀))) (i₁ m3 m0 (by linarith))).and (evlt (continuous_const (y := F (pt n u₁ v₀))) (cu (v₀ + η / 4)) (i₁ m0 m4 (by linarith))))
  have ex : ∀ u, ∃ v, |u - u₁| < δ₂ → v ∈ Ioo (v₀ - η / 4) (v₀ + η / 4) ∧ F (pt n u v) = F (pt n u₁ v₀) := fun u => by
    by_cases hu : |u - u₁| < δ₂
    · obtain ⟨a, b⟩ := h2 (y := u) (by rw [Real.dist_eq]; exact hu)
      obtain ⟨v, hv, e⟩ := intermediate_value_Ioo (by linarith) (cg u).continuousOn (show F (pt n u₁ v₀) ∈ Ioo _ _ from ⟨a, b⟩)
      exact ⟨v, fun _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose f hf using ex
  set δ := min (min δ₁ η) (min δ₂ (η / 4)) with hδ
  have δ0 : 0 < δ := by positivity
  have d1 : ∀ {x : ℝ}, |x| < δ → |x| < min δ₁ η ∧ |x| < η ∧ |x| < δ₂ ∧ |x| < η / 4 := fun {x} h =>
    ⟨h.trans_le (min_le_left _ _), h.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h.trans_le ((min_le_right _ _).trans (min_le_left _ _)), h.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have big : ∀ {v : ℝ}, v ∈ Ioo (v₀ - η / 4) (v₀ + η / 4) → v ∈ Ioo (v₀ - η) (v₀ + η) := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨δ, f, δ0, .inl rfl, fun u hu => ?_, fun u hu v hv u' hu' v' hv' => ?_⟩
  · -- continuity
    rw [mem_ball, Real.dist_eq] at hu
    obtain ⟨a1, a2, a3, a4⟩ := d1 hu
    obtain ⟨f1, f2⟩ := hf u a3
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun e e0 => ?_)
    set e' := min (e / 2) (η / 4) with he'
    have e'0 : 0 < e' := by positivity
    have e1 : e' ≤ e / 2 := min_le_left _ _
    have e2 : e' ≤ η / 4 := min_le_right _ _
    have k1 : f u - e' ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith [f1.1], by linarith [f1.2]⟩
    have k2 : f u + e' ∈ Ioo (v₀ - η) (v₀ + η) := ⟨by linarith [f1.1], by linarith [f1.2]⟩
    have g1 := inc u a1 k1 (big f1) (by linarith)
    have g2 := inc u a1 (big f1) k2 (by linarith)
    simp only [f2] at g1 g2
    filter_upwards [evlt (cu (f u - e')) (continuous_const (y := F (pt n u₁ v₀))) g1, evlt (continuous_const (y := F (pt n u₁ v₀))) (cu (f u + e')) g2, evlt (by fun_prop : Continuous fun u : ℝ => |u - u₁|) continuous_const hu] with z z1 z2 z3
    obtain ⟨b1, b2, b3, b4⟩ := d1 z3
    obtain ⟨q1, q2⟩ := hf z b3
    rw [← q2] at z1 z2
    have z1 := ((inc z b1).lt_iff_lt k1 (big q1)).1 z1
    have z2 := ((inc z b1).lt_iff_lt (big q1) k2).1 z2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨a1, a2, a3, a4⟩ := d1 hu
    obtain ⟨b1, b2, b3, b4⟩ := d1 hu'
    obtain ⟨-, -, -, c4⟩ := d1 hv
    obtain ⟨-, c2', -, -⟩ := d1 hv'
    obtain ⟨f1, f2⟩ := hf u a3
    obtain ⟨f1', f2'⟩ := hf u' b3
    rw [abs_lt] at c4
    have mv' : v' ∈ Ioo (v₀ - η) (v₀ + η) := by have := mem c2'; rwa [add_sub_cancel] at this
    have e := sh _ (box u _ a2 (big f1)) _ (box u' _ b2 (big f1')) (f2.trans f2'.symm) (v - f u) (abs_lt.2 ⟨by linarith [f1.2], by linarith [f1.1]⟩)
    rw [pt_shift, pt_shift, add_sub_cancel] at e
    have := (inc u' b1).lt_iff_lt (a := f u' + (v - f u)) (b := v') ⟨by linarith [f1.2, f1'.1], by linarith [f1.1, f1'.2]⟩ mv'
    rw [one_mul, one_mul, e, this]
    constructor <;> intro h <;> linarith

/-- If shifts along `h` respect the leaves near `x₀`, the leaves near some point are translates of one graph. -/
theorem bun_of_shift (cF : Continuous F) (n1 : ‖n‖ = 1) {x₀ : ℂ} {r s : ℝ} (r0 : 0 < r) (s0 : 0 < s) (sh : Shift F (I * n) (ball x₀ r) s) (nF : ∀ x ∈ ball x₀ r, ¬ IsLocalExtr F x) (nL : ¬ LipAt F x₀) :
    ∃ u₀ v₀ δ ε f, pt n u₀ v₀ ∈ ball x₀ r ∧ Bun F n u₀ v₀ δ ε f := by
  set η := min (r / 4) (s / 2) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ r / 4 := min_le_left _ _
  have η2 : η ≤ s / 2 := min_le_right _ _
  set v₀ := ⟪x₀, I * n⟫ with hv₀
  have hn : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  have box : ∀ u v, |u - ⟪x₀, n⟫| < 2 * η → v ∈ Ioo (v₀ - η) (v₀ + η) → pt n u v ∈ ball x₀ r := fun u v hu hv => by
    rw [mem_ball_iff_norm]
    conv_lhs => rw [← pt_self n1 x₀, pt_sub]
    have : |v - v₀| < η := abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    linarith [pt_norm n1 (u - ⟪x₀, n⟫) (v - v₀)]
  have cg : ∀ u, Continuous fun v => F (pt n u v) := fun u => cF.comp ((pt_cont n).comp (by fun_prop : Continuous fun v : ℝ => (u, v)))
  have dich : ∀ u, |u - ⟪x₀, n⟫| < 2 * η → InjOn (fun v => F (pt n u v)) (Ioo (v₀ - η) (v₀ + η)) ∨ ∀ v ∈ Ioo (v₀ - η) (v₀ + η), ∀ v' ∈ Ioo (v₀ - η) (v₀ + η), F (pt n u v) = F (pt n u v') := fun u hu =>
    inj_or_const (cg u) fun t ht t' ht' e σ hσ => by
      have := sh _ (box u t hu ht) _ (box u t' hu ht') e σ (by linarith)
      rwa [pt_shift, pt_shift] at this
  by_cases con : ∀ u, |u - ⟪x₀, n⟫| < η → ∀ v ∈ Ioo (v₀ - η) (v₀ + η), ∀ v' ∈ Ioo (v₀ - η) (v₀ + η), F (pt n u v) = F (pt n u v')
  · -- all chords constant: straight leaves
    exfalso; refine nL ?_
    have co : ∀ x ∈ ball x₀ η, |⟪x, n⟫ - ⟪x₀, n⟫| < η ∧ ⟪x, I * n⟫ ∈ Ioo (v₀ - η) (v₀ + η) := fun x hx => by
      have h1 := (le_unit (x := x - x₀) n1).trans_lt (mem_ball_iff_norm.1 hx)
      have h2 := (le_unit (x := x - x₀) hn).trans_lt (mem_ball_iff_norm.1 hx)
      rw [inner_sub_left] at h1 h2
      exact ⟨h1, by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
    have eq : ∀ x ∈ ball x₀ η, ∀ σ : ℝ, x + σ • (I * n) ∈ ball x₀ η → F x = F (x + σ • (I * n)) := fun x hx σ hy => by
      obtain ⟨a1, a2⟩ := co x hx
      obtain ⟨-, b2⟩ := co _ hy
      rw [← pt_self n1 x, pt_shift] at b2 ⊢
      rw [pt_h n1] at b2
      exact con _ a1 _ a2 _ b2
    refine ParW615.one_dir cF.continuousOn η0 (fun x hx => nF x (ball_subset_ball (by linarith) hx)) (norm_pos_iff.1 (by rw [hn]; exact one_pos)) (fun x hx σ _ hy => (eq x hx σ hy).le) fun x hx σ _ hy => ?_
    rw [smul_neg, ← neg_smul] at hy ⊢; exact (eq x hx _ hy).le
  · push Not at con
    obtain ⟨u₁, hu₁, v, hv, v', hv', ne⟩ := con
    have inj := (dich u₁ (by linarith)).resolve_right fun h => ne (h v hv v' hv')
    have ne' : F (pt n u₁ (v₀ - η / 2)) ≠ F (pt n u₁ (v₀ + η / 2)) := fun e => by
      have := inj (show v₀ - η / 2 ∈ _ from ⟨by linarith, by linarith⟩) (show v₀ + η / 2 ∈ _ from ⟨by linarith, by linarith⟩) e
      linarith
    have near : ∀ u, |u - u₁| < η → |u - ⟪x₀, n⟫| < 2 * η := fun u hu => by linarith [abs_sub_le u u₁ ⟪x₀, n⟫]
    rcases lt_or_gt_of_ne ne' with lt | lt
    · obtain ⟨δ, f, b⟩ := bun_incr cF η0 (by linarith) sh (fun u v hu => box u v (near u hu)) (fun u hu => dich u (near u hu)) lt
      exact ⟨u₁, v₀, δ, 1, f, box _ _ (by linarith) ⟨by linarith, by linarith⟩, b⟩
    · obtain ⟨δ, f, b⟩ := bun_incr (F := fun x => -F x) (n := n) cF.neg η0 (by linarith) (fun x hx y hy e σ hσ => congrArg Neg.neg (sh x hx y hy (neg_injective e) σ hσ)) (fun u v hu => box u v (near u hu))
        (fun u hu => (dich u (near u hu)).imp (fun h a ha b hb e => h ha hb (neg_injective e)) fun h a ha b hb => congrArg Neg.neg (h a ha b hb)) (neg_lt_neg lt)
      refine ⟨u₁, v₀, δ, -1, f, box _ _ (by linarith) ⟨by linarith, by linarith⟩, b.pos, .inr rfl, b.cont, fun u hu v hv u' hu' v' hv' => ?_⟩
      have := b.lt u hu v hv u' hu' v' hv'
      simpa using this

#print axioms generic
#print axioms lemma3
#print axioms uniq
#print axioms cont
#print axioms Bun.oneSided
#print axioms bun_of_shift

end Gap.ParW637
