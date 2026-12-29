import Mathlib

/-!
# ParW595: a monotone relation between the values at the corners is a Lipschitz graph with a tangent plane almost everywhere

Not used by the theorems that the papers name; other files here import it. A *label* is a function whose level sets are locally the leaves of a foliation (a defining function in the paper).

**In plain words.** `T(Q)` are the labels of the corners of the square `Q`. Suppose no two squares are strictly comparable in all labels at once, with fixed signs `ε_j = ±1` ((ORD)). Then all label tuples lie on one surface, which is a graph over the hyperplane across the direction `ε`, with slope at most 1. So the surface has a tangent plane at almost every point, and its coefficients have the signs `ε_j` or are `0`.

* `Ord T ε`: (ORD). `D T ε`: the set `D` of all points `s` with `ε_j(s_j - T(Q)_j) ≤ 0` for all `j` and some `Q`. `h T ε s`: the height of `∂D` over `s` in direction `ε`.
* `range_sub`, `frontier_D`: `T(𝒪) ⊆ ∂D = {h = 0}`. **`graph`**: each line in direction `ε` meets `∂D` in exactly one point. `h_lip`: `h` is 1-Lipschitz for the maximum norm.
* **`tangent`**: where `h` is differentiable, `∂D` has the tangent plane `Σ n_jds_j = 0` with `ε_jn_j ≥ 0`, `Σ ε_jn_j = 1`.
* **`tangent_ae`**: for `k + 1` labels this holds at `H^k`-almost every point of `∂D` (`k = 3` for squares).
* `axis`: if `n_j ≠ 0` at a point of `∂D`, no other point of `∂D` lies on the line through it parallel to the axis `s_j`.

`T` is any map from a non-empty set `𝒪` into `ℝ^ι`: nothing about squares, labels, continuity or openness of `𝒪` is used.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace Gap.ParW595

open Set Filter Topology MeasureTheory Metric Asymptotics

variable {X ι : Type*} [Fintype ι]

/-- (ORD): no two elements are strictly comparable with the signs `ε`. -/
def Ord (T : X → ι → ℝ) (ε : ι → ℝ) : Prop := ¬ ∃ Q Q', ∀ j, 0 < ε j * (T Q' j - T Q j)

/-- The set `D`: the points that lie below some `T Q` in the sense of the signs `ε`. -/
def D (T : X → ι → ℝ) (ε : ι → ℝ) : Set (ι → ℝ) := {s | ∃ Q, ∀ j, ε j * (s j - T Q j) ≤ 0}

/-- The height in direction `ε` at which the line through `s` leaves the cone of `Q`. -/
noncomputable def h1 (T : X → ι → ℝ) (ε : ι → ℝ) (s : ι → ℝ) (Q : X) : ℝ := ⨅ j, ε j * (T Q j - s j)

/-- The height of `∂D` over `s` in direction `ε`. -/
noncomputable def h (T : X → ι → ℝ) (ε : ι → ℝ) (s : ι → ℝ) : ℝ := ⨆ Q, h1 T ε s Q

variable {T : X → ι → ℝ} {ε : ι → ℝ}

lemma h1_le (s : ι → ℝ) (Q : X) (j : ι) : h1 T ε s Q ≤ ε j * (T Q j - s j) := ciInf_le (finite_range _).bddBelow j

variable [Nonempty ι]

lemma le_h1 {s : ι → ℝ} {Q : X} {t : ℝ} (H : ∀ j, t ≤ ε j * (T Q j - s j)) : t ≤ h1 T ε s Q := le_ciInf H

variable [Nonempty X] (O : Ord T ε) (hε : ∀ j, |ε j| = 1)
include O

lemma bdd (s : ι → ℝ) : BddAbove (range (h1 T ε s)) := by
  obtain ⟨Q⟩ := ‹Nonempty X›
  refine ⟨⨆ j, ε j * (T Q j - s j), ?_⟩
  rintro _ ⟨Q', rfl⟩
  by_contra! hc
  refine O ⟨Q, Q', fun j => ?_⟩
  have a1 := le_ciSup (f := fun j => ε j * (T Q j - s j)) (finite_range _).bddAbove j
  have a2 := h1_le (T := T) (ε := ε) s Q' j
  linarith

lemma le_h (s : ι → ℝ) (Q : X) : h1 T ε s Q ≤ h T ε s := le_ciSup (bdd O s) Q

lemma h_mono {s s' : ι → ℝ} {t : ℝ} (H : ∀ j, ε j * (s' j - s j) ≤ t) : h T ε s ≤ h T ε s' + t := by
  refine ciSup_le fun Q => ?_
  have : h1 T ε s Q - t ≤ h1 T ε s' Q := le_h1 fun j => by
    have := h1_le (T := T) (ε := ε) s Q j
    linarith [H j]
  linarith [le_h O s' Q]

lemma h_T (Q : X) : h T ε (T Q) = 0 := by
  refine le_antisymm (ciSup_le fun Q' => ?_) ((le_h1 fun j => ?_).trans (le_h O (T Q) Q))
  · by_contra! hc
    exact O ⟨Q, Q', fun j => hc.trans_le (h1_le _ _ _)⟩
  · rw [sub_self, mul_zero]

include hε

omit [Nonempty ι] [Nonempty X] O in
lemma ε_sq (j : ι) : ε j * ε j = 1 := by rw [← abs_mul_abs_self, hε, one_mul]

lemma h_shift (s : ι → ℝ) (t : ℝ) : h T ε (s + t • ε) = h T ε s - t := by
  have e : ∀ j, ε j * ((s + t • ε) j - s j) = t := fun j => by
    have := ε_sq hε j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    linear_combination t * this
  apply le_antisymm
  · have := h_mono O (s := s + t • ε) (s' := s) (t := -t) fun j => by linarith [e j]
    linarith
  · have := h_mono O (s := s) (s' := s + t • ε) (t := t) fun j => (e j).le
    linarith

/-- `h` is 1-Lipschitz for the maximum norm. -/
theorem h_lip : LipschitzWith 1 (h T ε) := by
  refine LipschitzWith.of_le_add fun s s' => h_mono O fun j => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, hε, one_mul, abs_sub_comm, ← Real.dist_eq]
  exact dist_le_pi_dist s s' j

lemma sub_D : {s | 0 < h T ε s} ⊆ D T ε := fun s hs => by
  obtain ⟨Q, hQ⟩ := exists_lt_of_lt_ciSup (show 0 < ⨆ Q, h1 T ε s Q from hs)
  exact ⟨Q, fun j => by linarith [hQ.trans_le (h1_le s Q j)]⟩

lemma D_sub : D T ε ⊆ {s | 0 ≤ h T ε s} := by
  rintro s ⟨Q, hQ⟩
  exact (le_h1 fun j => by linarith [hQ j]).trans (le_h O s Q)

/-- **`∂D = {h = 0}`.** -/
theorem frontier_D : frontier (D T ε) = {s | h T ε s = 0} := by
  have c := (h_lip O hε).continuous
  have near : ∀ s : ι → ℝ, Tendsto (fun t : ℝ => s + t • ε) (𝓝 0) (𝓝 s) := fun s => by
    have : Continuous fun t : ℝ => s + t • ε := by fun_prop
    simpa using this.tendsto 0
  ext s
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : 0 ≤ h T ε s := closure_minimal (D_sub O hε) (isClosed_le continuous_const c) h1
    refine le_antisymm (not_lt.1 fun hp => h2 ?_) a1
    exact interior_maximal (sub_D O hε) (isOpen_lt continuous_const c) hp
  · intro hs
    rw [mem_ofPred_eq] at hs
    refine ⟨?_, fun hi => ?_⟩
    · refine mem_closure_of_tendsto ((near s).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine sub_D O hε ?_
      rw [mem_Iio] at ht
      rw [mem_ofPred_eq, h_shift O hε, hs]
      linarith
    · have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), s + t • ε ∈ D T ε :=
        ((near s).mono_left nhdsWithin_le_nhds).eventually (mem_interior_iff_mem_nhds.1 hi)
      obtain ⟨t, t1, t2⟩ := (ev.and self_mem_nhdsWithin).exists
      have := D_sub O hε t1
      rw [mem_ofPred_eq, h_shift O hε, hs] at this
      have t2 : 0 < t := t2
      linarith

/-- **`T(𝒪)` lies on `∂D`.** -/
theorem range_sub : range T ⊆ frontier (D T ε) := by
  rintro _ ⟨Q, rfl⟩
  rw [frontier_D O hε]
  exact h_T O Q

/-- **`∂D` is a graph in the direction `ε`.** -/
theorem graph (s : ι → ℝ) (t : ℝ) : s + t • ε ∈ frontier (D T ε) ↔ t = h T ε s := by
  rw [frontier_D O hε, mem_ofPred_eq, h_shift O hε, sub_eq_zero, eq_comm]

omit [Nonempty ι] [Nonempty X] O hε in
/-- `n` is a normal of `A` at `p`: `Σ n_j(s_j - p_j) = o(|s - p|)` for `s ∈ A`, `s → p`. -/
def Normal (A : Set (ι → ℝ)) (p n : ι → ℝ) : Prop := (fun s => ∑ j, n j * (s j - p j)) =o[𝓝[A] p] fun s => s - p

/-- **The tangent plane, with the signs of its coefficients.** -/
theorem tangent {p : ι → ℝ} (hp : p ∈ frontier (D T ε)) (d : DifferentiableAt ℝ (h T ε) p) :
    ∃ n : ι → ℝ, Normal (frontier (D T ε)) p n ∧ (∀ j, 0 ≤ ε j * n j) ∧ ∑ j, ε j * n j = 1 := by
  classical
  set L := fderiv ℝ (h T ε) p with hL
  have rep : ∀ v : ι → ℝ, L v = ∑ j, v j * L (Pi.single j 1) := fun v => by
    conv_lhs => rw [show v = ∑ j, v j • (Pi.single j (1 : ℝ) : ι → ℝ) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have dir : ∀ v : ι → ℝ, HasDerivAt (fun t : ℝ => h T ε (p + t • v)) (L v) 0 := fun v => by
    have h2 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h3 : HasFDerivAt (h T ε) L (p + (0 : ℝ) • v) := by simpa using d.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  refine ⟨fun j => -L (Pi.single j 1), ?_, fun j => ?_, ?_⟩
  · have := (d.hasFDerivAt.isLittleO).mono (nhdsWithin_le_nhds (s := frontier (D T ε)))
    refine this.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [frontier_D O hε, mem_ofPred_eq] at hs hp
    rw [hs, hp, ← hL, rep, sub_zero, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring
  · -- `h` decreases in the direction `ε_j e_j`
    have k := dir (ε j • Pi.single j 1)
    rw [map_smul, smul_eq_mul] at k
    have : ε j * L (Pi.single j 1) ≤ 0 := by
      have mono : ∀ a b : ℝ, a ≤ b → h T ε (p + b • ε j • (Pi.single j 1 : ι → ℝ)) ≤ h T ε (p + a • ε j • (Pi.single j 1 : ι → ℝ)) := fun a b ab => by
        have := h_mono O (s := p + b • ε j • (Pi.single j 1 : ι → ℝ)) (s' := p + a • ε j • (Pi.single j 1 : ι → ℝ)) (t := 0) fun i => by
          by_cases hi : i = j
          · subst hi
            have := ε_sq hε i
            simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
            nlinarith
          · simp [Pi.single_eq_of_ne hi]
        simpa using this
      refine le_of_tendsto k.tendsto_slope ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      rw [slope_def_field, sub_zero]
      rcases lt_or_gt_of_ne (show b ≠ 0 from hb) with hb | hb
      · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (mono b 0 hb.le)) hb.le
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mono 0 b hb.le)) hb.le
    simp only [mul_neg]
    linarith
  · have k := dir ε
    have k' : HasDerivAt (fun t : ℝ => h T ε (p + t • ε)) (-1) 0 := by
      simp only [h_shift O hε]
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (h T ε p)
    have := k.unique k'
    rw [rep] at this
    simp only [mul_neg, Finset.sum_neg_distrib, this, neg_neg]

/-- If the coefficient `n_j` of a normal at `p` is not `0`, then `p` is the only point of `∂D` on its line parallel to the axis `s_j`. -/
theorem axis {p q n : ι → ℝ} (hp : p ∈ frontier (D T ε)) (hq : q ∈ frontier (D T ε)) (N : Normal (frontier (D T ε)) p n) {j : ι} (hj : n j ≠ 0)
    (hpq : ∀ i, i ≠ j → q i = p i) : q = p := by
  classical
  by_contra hne
  have d0 : q j - p j ≠ 0 := fun e => hne (funext fun i => by
    by_cases hi : i = j
    · subst hi; linarith
    · exact hpq i hi)
  have nn : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have nj : ‖q - p‖ = |q j - p j| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
    by_cases hi : i = j
    · subst hi; exact le_rfl
    · rw [Pi.sub_apply, hpq i hi, sub_self, norm_zero]; exact abs_nonneg _) (norm_le_pi_norm (q - p) j)
  -- the segment lies in `∂D`
  have seg : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → p + θ • (q - p) ∈ frontier (D T ε) := fun θ h0 h1 => by
    rw [frontier_D O hε, mem_ofPred_eq] at hp hq ⊢
    have one : ∀ {s s' : ι → ℝ}, (∀ i, i ≠ j → s' i = s i) → ε j * (s' j - s j) ≤ 0 → h T ε s ≤ h T ε s' := fun {s s'} e1 e2 => by
      have := h_mono O (s := s) (s' := s') (t := 0) fun i => by
        by_cases hi : i = j
        · subst hi; exact e2
        · rw [e1 i hi, sub_self, mul_zero]
      linarith
    have o1 : ∀ i, i ≠ j → (p + θ • (q - p)) i = p i := fun i hi => by
      simp [hpq i hi]
    have o2 : ∀ i, i ≠ j → (p + θ • (q - p)) i = q i := fun i hi => by rw [o1 i hi, hpq i hi]
    have v1 : (p + θ • (q - p)) j - p j = θ * (q j - p j) := by simp
    have v2 : (p + θ • (q - p)) j - q j = -((1 - θ) * (q j - p j)) := by simp; ring
    rcases le_total (ε j * (q j - p j)) 0 with hs | hs
    · refine le_antisymm (hq ▸ one (fun i hi => (o2 i hi).symm) ?_) (hp ▸ one o1 ?_)
      · rw [← neg_sub, v2]; nlinarith
      · rw [v1]; nlinarith
    · refine le_antisymm (hp ▸ one (fun i hi => (o1 i hi).symm) ?_) (hq ▸ one o2 ?_)
      · rw [← neg_sub, v1]; nlinarith
      · rw [v2]; nlinarith
  have t0 : Tendsto (fun θ : ℝ => p + θ • (q - p)) (𝓝[>] 0) (𝓝[frontier (D T ε)] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun θ : ℝ => p + θ • (q - p) := by fun_prop
      have := this.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with θ hθ
      exact seg θ hθ.1.le hθ.2.le
  have ev := t0.eventually (N.def (half_pos (abs_pos.2 hj)))
  obtain ⟨θ, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  have h2 : 0 < θ := h2
  have s1 : ∑ i, n i * ((p + θ • (q - p)) i - p i) = n j * (θ * (q j - p j)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hpq i hi]
    · simp
  rw [s1, add_sub_cancel_left, norm_smul, nj, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul] at h1
  have : 0 < |n j| * (|θ| * |q j - p j|) := by
    have := abs_pos.2 hj
    have := abs_pos.2 h2.ne'
    have := abs_pos.2 d0
    positivity
  nlinarith

/-! ## Almost every point -/

omit O hε [Fintype ι] [Nonempty ι] in
/-- For `k + 1` labels `∂D` has a tangent plane with the right signs at `H^k`-almost every point. -/
theorem tangent_ae {k : ℕ} {T : X → Fin (k + 1) → ℝ} {ε : Fin (k + 1) → ℝ} (O : Ord T ε) (hε : ∀ j, |ε j| = 1) :
    μH[k] {p ∈ frontier (D T ε) | ¬ ∃ n : Fin (k + 1) → ℝ, Normal (frontier (D T ε)) p n ∧ (∀ j, 0 ≤ ε j * n j) ∧ ∑ j, ε j * n j = 1} = 0 := by
  let i : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun c => Fin.cons 0 c
  let π : (Fin (k + 1) → ℝ) → Fin k → ℝ := fun s l => s l.succ - ε 0 * s 0 * ε l.succ
  have il : LipschitzWith 1 i := LipschitzWith.of_dist_le_mul fun c c' => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun l => ?_
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [i]
    · simpa [i] using dist_le_pi_dist c c' l
  have kl : LipschitzWith (1 * 1) (h T ε ∘ i) := (h_lip O hε).comp il
  let ψ : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun c => i c + h T ε (i c) • ε
  have ε1 : ‖ε‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hε j).le
  have ψl : LipschitzWith 2 ψ := LipschitzWith.of_dist_le_mul fun c c' => by
    have a1 := il.dist_le_mul c c'
    have a2 := kl.dist_le_mul c c'
    have a3 : dist (h T ε (i c) • ε) (h T ε (i c') • ε) ≤ dist (h T ε (i c)) (h T ε (i c')) := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
      exact mul_le_of_le_one_right dist_nonneg ε1
    have a4 := dist_add_add_le (i c) (h T ε (i c) • ε) (i c') (h T ε (i c') • ε)
    simp only [mul_one, NNReal.coe_one, one_mul, Function.comp] at a1 a2
    push_cast
    linarith
  have iπ : ∀ s, i (π s) = s + (-(ε 0 * s 0)) • ε := fun s => by
    ext l
    refine Fin.cases ?_ (fun l => ?_) l
    · have := ε_sq hε 0
      simp only [i, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination s 0 * this
    · simp only [i, π, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hπ : ∀ s, h T ε s = (h T ε ∘ i) (π s) - ε 0 * s 0 := fun s => by
    rw [Function.comp, iπ, h_shift O hε]; ring
  have N0 : volume {c | ¬ DifferentiableAt ℝ (h T ε ∘ i) c} = 0 := kl.ae_differentiableAt
  have sub : {p ∈ frontier (D T ε) | ¬ ∃ n : Fin (k + 1) → ℝ, Normal (frontier (D T ε)) p n ∧ (∀ j, 0 ≤ ε j * n j) ∧ ∑ j, ε j * n j = 1} ⊆
      ψ '' {c | ¬ DifferentiableAt ℝ (h T ε ∘ i) c} := by
    rintro p ⟨hp, hn⟩
    refine ⟨π p, fun dd => hn (tangent O hε hp ?_), ?_⟩
    · have πd : DifferentiableAt ℝ π p := by
        rw [differentiableAt_pi]; intro l; fun_prop
      have e : h T ε = fun s => (h T ε ∘ i) (π s) - ε 0 * s 0 := funext hπ
      rw [e]
      exact (DifferentiableAt.comp p dd πd).sub (by fun_prop)
    · have h0 : h T ε p = 0 := by rw [frontier_D O hε] at hp; exact hp
      have := hπ p
      rw [h0, Function.comp] at this
      simp only [ψ]
      rw [show h T ε (i (π p)) = ε 0 * p 0 by linarith, iπ, add_assoc, ← add_smul]
      simp
  refine measure_mono_null sub (le_antisymm ((ψl.hausdorffMeasure_image_le (Nat.cast_nonneg k) _).trans ?_) zero_le)
  have v : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin k)
    rwa [Fintype.card_fin] at this
  rw [v, N0, mul_zero]

end Gap.ParW595

#print axioms Gap.ParW595.range_sub
#print axioms Gap.ParW595.graph
#print axioms Gap.ParW595.tangent
#print axioms Gap.ParW595.axis
#print axioms Gap.ParW595.tangent_ae
