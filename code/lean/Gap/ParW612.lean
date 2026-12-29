import Gap.ParW610

/-!
# ParW612: translations that raise a function lie in a sector of opening `< π`

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639). Compare Lemma 7.4.

* `NoPer F r`: no small translation is a period of `F` on the disc `|x| < r`.
* **`lemma6`**: `F` continuous, `NoPer F (δ/4)`: there are `c > 0` and `e` such that every `w`, `|w| ≤ c`, with `F(x + w) ≥ F(x)` for all `|x| < δ` satisfies `|w| ≤ ⟨w, e⟩`. (That is a closed sector of opening `< π` about `e`.)

**The proof.** `F` is any continuous function. With `Σλ_i e_i = 0`, `λ_i > 0`, one walks with `⌊tλ_i/a_i⌋` steps `a_ie_i` at time `t`; this walk stays bounded for all times, so it returns near a former place, and `F` never falls on the way. Multiples bring all lengths into `[c/2, c]`.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW612

open Set Filter Topology Metric Complex
open scoped RealInnerProductSpace

/-- No small periods on the disc of radius `r`. -/
def NoPer (F : ℂ → ℝ) (r : ℝ) : Prop := ∃ c > 0, ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < c → ∃ x, ‖x‖ < r ∧ F (x + w) ≠ F x

/-- `F` does not fall under the translation `w`, on `|x| < r`. -/
def Up (F : ℂ → ℝ) (r : ℝ) (w : ℂ) : Prop := ∀ x, ‖x‖ < r → F x ≤ F (x + w)

variable {F : ℂ → ℝ}

lemma up_mul {r : ℝ} {w : ℂ} (h : Up F r w) (n : ℕ) (y : ℂ) (hy : ‖y‖ + n * ‖w‖ < r) : F y ≤ F (y + (n : ℝ) • w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hy
    have h1 := ih (by nlinarith [norm_nonneg w])
    have h2 := h (y + (n : ℝ) • w) (by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_natCast]; nlinarith [norm_nonneg w])
    refine h1.trans (h2.trans_eq ?_)
    push_cast; rw [add_smul, one_smul, add_assoc]

lemma up_sum {ι : Type*} [DecidableEq ι] {r C : ℝ} {v : ι → ℂ} (h : ∀ i, Up F r (v i)) (n : ι → ℕ) (hn : ∀ i, n i * ‖v i‖ ≤ C) (s : Finset ι) (y : ℂ)
    (hy : ‖y‖ + s.card * C < r) : F y ≤ F (y + ∑ i ∈ s, (n i : ℝ) • v i) := by
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.card_insert_of_notMem his] at hy
    push_cast at hy
    have C0 : 0 ≤ C := le_trans (by positivity) (hn i)
    have h1 := up_mul (h i) (n i) y (by nlinarith [hn i, (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)])
    have h2 := ih (y + (n i : ℝ) • v i) (by
      have := norm_add_le y ((n i : ℝ) • v i)
      rw [norm_smul, Real.norm_natCast] at this
      linarith [hn i])
    rw [Finset.sum_insert his, ← add_assoc]
    exact h1.trans h2

/-- Every limit direction of rising translations of length `≤ c` has a rising translation of length in `[c/2, c]`. -/
lemma lim_step (hF : Continuous F) {δ c : ℝ} (c0 : 0 < c) (cδ : 2 * c ≤ δ) {k : ℂ}
    (hk : k ∈ closure {k | ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ c ∧ Up F δ w ∧ k = (‖w‖⁻¹ : ℝ) • w}) :
    ∃ a : ℝ, 0 < a ∧ a ≤ c ∧ Up F (δ / 2) (a • k) := by
  obtain ⟨u, hu, ul⟩ := mem_closure_iff_seq_limit.1 hk
  choose w w0 wc wu we using hu
  have np : ∀ n, 0 < ‖w n‖ := fun n => norm_pos_iff.2 (w0 n)
  let N : ℕ → ℕ := fun n => ⌊c / ‖w n‖⌋₊
  have N1 : ∀ n, 1 ≤ N n := fun n => Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (np n), one_mul]; exact wc n)
  have Nu : ∀ n, N n * ‖w n‖ ≤ c := fun n => by
    have := Nat.floor_le (div_nonneg c0.le (np n).le)
    rwa [le_div_iff₀ (np n)] at this
  have Nl : ∀ n, c / 2 ≤ N n * ‖w n‖ := fun n => by
    have h1 := Nat.lt_floor_add_one (c / ‖w n‖)
    rw [div_lt_iff₀ (np n)] at h1
    have h2 : (1 : ℝ) ≤ N n := by exact_mod_cast N1 n
    have h3 : c < ((N n : ℝ) + 1) * ‖w n‖ := h1
    nlinarith [np n]
  obtain ⟨a, ha, φ, φm, hφ⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (N n : ℝ) * ‖w n‖) fun n => (⟨Nl n, Nu n⟩ : _ ∈ Icc (c / 2) c)
  refine ⟨a, by linarith [ha.1], ha.2, fun x hx => ?_⟩
  have h1 : Tendsto (fun n => F (x + ((N (φ n) : ℝ) * ‖w (φ n)‖) • u (φ n))) atTop (𝓝 (F (x + a • k))) :=
    (hF.tendsto _).comp ((hφ.smul (ul.comp φm.tendsto_atTop)).const_add x)
  refine ge_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  have := up_mul (wu (φ n)) (N (φ n)) x (by linarith [Nu (φ n)])
  convert this using 3
  rw [we, smul_smul, mul_assoc, mul_inv_cancel₀ (np _).ne', mul_one]

/-- The walk: rising translations `a_i z_i` with `0` in the convex hull give a period. -/
lemma walk (hF : Continuous F) {δ c : ℝ} (cδ : 60 * c < δ) {ι : Type} [Fintype ι] (card : Fintype.card ι ≤ 3) {z : ι → ℂ} (z1 : ∀ i, ‖z i‖ = 1)
    {l : ι → ℝ} (l0 : ∀ i, 0 < l i) (ls : ∑ i, l i = 1) (lz : ∑ i, l i • z i = 0) {a : ι → ℝ} (a0 : ∀ i, 0 < a i) (ac : ∀ i, a i ≤ c)
    (H : ∀ i, Up F (δ / 2) (a i • z i)) : ∃ i, ∀ x, ‖x‖ < δ / 4 → F (x + a i • z i) = F x := by
  classical
  have ne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at ls
  obtain ⟨o, ho⟩ := Finite.exists_max l
  have c0 : 0 < c := (a0 o).trans_le (ac o)
  let τ := a o / l o
  have τ0 : 0 < τ := div_pos (a0 o) (l0 o)
  let m : ℕ → ι → ℕ := fun k i => ⌊k * τ * l i / a i⌋₊
  have mo : ∀ k, m k o = k := fun k => by
    have : (k : ℝ) * τ * l o / a o = k := by
      have h1 := (l0 o).ne'; have h2 := (a0 o).ne'
      simp only [τ]; field_simp
    simp only [m, this, Nat.floor_natCast]
  have m1 : ∀ k i, m k i * a i ≤ k * τ * l i := fun k i => by
    have := Nat.floor_le (show 0 ≤ k * τ * l i / a i from div_nonneg (by have := (l0 i).le; positivity) (a0 i).le)
    rwa [le_div_iff₀ (a0 i)] at this
  have m2 : ∀ k i, k * τ * l i ≤ m k i * a i + a i := fun k i => by
    have := (Nat.lt_floor_add_one (k * τ * l i / a i)).le
    rw [div_le_iff₀ (a0 i), add_mul, one_mul] at this; exact this
  have mm : ∀ k i, m k i ≤ m (k + 1) i := fun k i => Nat.floor_le_floor (by
    have := (l0 i).le; have := (a0 i).le
    gcongr; simp)
  have τl : ∀ i, τ * l i ≤ a o := fun i => by
    have : τ * l i ≤ τ * l o := by gcongr; exact ho i
    rwa [div_mul_cancel₀ _ (l0 o).ne'] at this
  let pos : ℕ → ℂ := fun k => ∑ i, (m k i : ℝ) • a i • z i
  have bd : ∀ k, ‖pos k‖ ≤ 3 * c := fun k => by
    have e : pos k = ∑ i, (m k i * a i - k * τ * l i) • z i := by
      simp only [sub_smul, Finset.sum_sub_distrib, pos, smul_smul]
      symm; rw [sub_eq_self]
      simp only [mul_smul, ← Finset.smul_sum]
      rw [lz, smul_zero, smul_zero]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ c fun i _ => ?_).trans ?_)
    · rw [norm_smul, z1, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [m1 k i, m2 k i, ac i]
    · rw [Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast card
      gcongr
  -- one unit of time
  have st : ∀ x : ℂ, ‖x‖ < δ / 3 → ∀ k, F (x + pos k) ≤ F (x + pos k + a o • z o) ∧ F (x + pos k + a o • z o) ≤ F (x + pos (k + 1)) := by
    intro x hx k
    have nx := (norm_add_le x (pos k)).trans (add_le_add_right (bd k) _)
    refine ⟨H o _ (by linarith), ?_⟩
    have nz : ∀ i, ‖a i • z i‖ = a i := fun i => by rw [norm_smul, z1, mul_one, Real.norm_of_nonneg (a0 i).le]
    have h1 := up_sum (C := 2 * c) H (fun i => m (k + 1) i - m k i) (fun i => by
      rw [nz, Nat.cast_sub (mm k i)]
      have h1 := m1 (k + 1) i
      have h2 := m2 k i
      push_cast at h1
      nlinarith [τl i, ac i, ac o]) (Finset.univ.erase o) (x + pos k + a o • z o) (by
        have h1 := (norm_add_le (x + pos k) (a o • z o))
        rw [nz] at h1
        have h2 : ((Finset.univ.erase o).card : ℝ) ≤ 3 := by exact_mod_cast (Finset.card_le_univ _).trans card
        have h3 : ((Finset.univ.erase o).card : ℝ) * (2 * c) ≤ 3 * (2 * c) := by gcongr
        linarith [ac o])
    refine h1.trans_eq (congrArg F ?_)
    have h2 : pos (k + 1) - pos k = a o • z o + ∑ i ∈ Finset.univ.erase o, ((m (k + 1) i - m k i : ℕ) : ℝ) • a i • z i := by
      have : ∀ i, ((m (k + 1) i - m k i : ℕ) : ℝ) • a i • z i = (m (k + 1) i : ℝ) • a i • z i - (m k i : ℝ) • a i • z i := fun i => by
        rw [Nat.cast_sub (mm k i), sub_smul]
      have h3 : a o • z o = ((m (k + 1) o - m k o : ℕ) : ℝ) • a o • z o := by rw [mo, mo]; simp
      rw [h3, Finset.add_sum_erase _ (fun i => ((m (k + 1) i - m k i : ℕ) : ℝ) • a i • z i) (Finset.mem_univ o)]
      simp only [this, Finset.sum_sub_distrib, pos]
    rw [add_assoc, ← h2]; ring
  have mono : ∀ x : ℂ, ‖x‖ < δ / 3 → Monotone fun k => F (x + pos k) := fun x hx => monotone_nat_of_le_succ fun k => (st x hx k).1.trans (st x hx k).2
  obtain ⟨q, hq, φ, φm, hφ⟩ := (isCompact_closedBall (0 : ℂ) (3 * c)).tendsto_subseq (x := pos) fun k => by simpa using bd k
  have qb : ‖q‖ ≤ 3 * c := by simpa using hq
  refine ⟨o, fun y hy => ?_⟩
  have hx : ‖y - q‖ < δ / 3 := (norm_sub_le _ _).trans_lt (by linarith)
  have l1 : Tendsto (fun k => F (y - q + pos (φ k))) atTop (𝓝 (F y)) := by
    have := (hF.tendsto _).comp (hφ.const_add (y - q)); rwa [sub_add_cancel] at this
  have l2 : Tendsto (fun k => F (y - q + pos (φ k) + a o • z o)) atTop (𝓝 (F (y + a o • z o))) := by
    have := (hF.tendsto _).comp ((hφ.const_add (y - q)).add_const (a o • z o)); rwa [sub_add_cancel] at this
  refine le_antisymm (le_of_tendsto_of_tendsto' l2 (l1.comp (tendsto_add_atTop_nat 1)) fun k => ?_) (le_of_tendsto_of_tendsto' l1 l2 fun k => (st _ hx _).1)
  exact (st _ hx _).2.trans (mono _ hx (φm (Nat.lt_succ_self k)))

/-- The convex hull of a compact set in the plane is compact (Carathéodory). -/
lemma compact_hull {K : Set ℂ} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
  · simp
  have c1 : IsCompact (stdSimplex ℝ (Fin 3) ×ˢ (univ.pi fun _ : Fin 3 => K)) := (isCompact_stdSimplex ℝ (Fin 3)).prod (isCompact_univ_pi fun _ => hK)
  convert c1.image (f := fun p : (Fin 3 → ℝ) × (Fin 3 → ℂ) => ∑ j, p.1 j • p.2 j) (by fun_prop) using 1
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨ι, _, z, l, hz, ai, l0, ls, lz⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have card : Fintype.card ι ≤ Fintype.card (Fin 3) := by
      have h1 := ai.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
      rw [Complex.finrank_real_complex] at h2; simp; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
    have e0 : ∀ j, j ∉ range e → Function.extend e l 0 j = 0 := fun j hj => Function.extend_apply' _ _ _ hj
    refine ⟨(Function.extend e l 0, Function.extend e z fun _ => k0), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
    · by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj; simp only [e.injective.extend_apply]; exact (l0 i).le
      · exact (e0 j hj).ge
    · rw [← ls]
      exact (Fintype.sum_of_injective e e.injective l (Function.extend e l 0) e0 fun i => (e.injective.extend_apply _ _ _).symm).symm
    · by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj; simp only [e.injective.extend_apply]; exact hz ⟨i, rfl⟩
      · simp only [Function.extend_apply' _ _ _ hj]; exact hk0
    · rw [← lz]
      refine (Fintype.sum_of_injective e e.injective (fun i => l i • z i) _ (fun j hj => ?_) fun i => ?_).symm
      · simp only [e0 j hj, zero_smul]
      · simp only [e.injective.extend_apply]
  · rintro _ ⟨⟨l, z⟩, ⟨⟨l0, l1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ K).sum_mem (fun j _ => l0 j) l1 fun j _ => subset_convexHull ℝ K (hz j (mem_univ j))

/-- **The sector of the rising translations.** -/
theorem lemma6 (hF : Continuous F) {δ : ℝ} (δ0 : 0 < δ) (H : NoPer F (δ / 4)) :
    ∃ c > 0, ∃ e : ℂ, ∀ w, ‖w‖ ≤ c → Up F δ w → ‖w‖ ≤ ⟪w, e⟫ := by
  obtain ⟨c₁, c₁0, hc₁⟩ := H
  obtain ⟨c, c0, h1, h2⟩ : ∃ c > 0, c < c₁ ∧ 60 * c < δ :=
    ⟨min (c₁ / 2) (δ / 61), by positivity, (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (c₁ / 2) (δ / 61)]⟩
  let D : Set ℂ := {k | ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ c ∧ Up F δ w ∧ k = (‖w‖⁻¹ : ℝ) • w}
  have DS : closure D ⊆ sphere 0 1 := closure_minimal (by
    rintro _ ⟨w, w0, -, -, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 w0)]) isClosed_sphere
  have cK : IsCompact (closure D) := (isCompact_sphere _ _).of_isClosed_subset isClosed_closure DS
  have n0 : (0 : ℂ) ∉ convexHull ℝ (closure D) := by
    intro h
    obtain ⟨ι, _, z, l, hz, ai, l0, ls, lz⟩ := eq_pos_convex_span_of_mem_convexHull h
    have card : Fintype.card ι ≤ 3 := by
      have h1 := ai.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
      rw [Complex.finrank_real_complex] at h2; omega
    have hz' : ∀ i, z i ∈ closure D := fun i => hz ⟨i, rfl⟩
    choose a a0 ac au using fun i => lim_step hF c0 (by linarith) (hz' i)
    have z1 : ∀ i, ‖z i‖ = 1 := fun i => by simpa using DS (hz' i)
    obtain ⟨i, hi⟩ := walk hF h2 card z1 l0 ls lz a0 ac au
    have na : ‖a i • z i‖ = a i := by rw [norm_smul, z1, mul_one, Real.norm_of_nonneg (a0 i).le]
    obtain ⟨x, hx, hx'⟩ := hc₁ (a i • z i) (by rw [na]; exact a0 i) (by rw [na]; exact (ac i).trans_lt h1)
    exact hx' (hi x hx)
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) (compact_hull cK).isClosed n0
  rw [map_zero] at hu
  refine ⟨c, c0, (u⁻¹ : ℝ) • (InnerProductSpace.toDual ℝ ℂ).symm f, fun w wc hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | w0
  · simp
  have np : 0 < ‖w‖ := norm_pos_iff.2 w0
  have h3 := hf _ (subset_convexHull ℝ _ (subset_closure ⟨w, w0, wc, hw, rfl⟩))
  rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ np] at h3
  rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div, le_div_iff₀ hu]
  linarith

#print axioms lemma6

end Gap.ParW612
