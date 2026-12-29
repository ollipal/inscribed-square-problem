import Gap.ParW467
import Gap.ParW615

/-!
# ParW635: the sum of two plane continua has inner points, unless both are parallel segments

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

**In plain words.** `K`, `K'` compact connected sets of the plane. If `K + K'` has no inner point, every chord of `K` is parallel to every chord of `K'` (`lemma2`). So if neither is a point, both lie on parallel lines (`lemma2_lines`), and they are segments.

* `cover`: if `a = x₂ - x₁` and `b = y₂ - y₁` are independent, the translates of `K + K'` by the lattice `ℤa + ℤb` fill the plane.
* `separate`: two disjoint open sets in a convex compact set `D` of the plane are separated in `D` by a continuum outside both. (Unicoherence: `ParW467.lemma1`.)
* `chord`: a closed subset of a line that separates two points of a round disc contains the whole chord, and the two points lie on different sides.

**The proof.** `K`, `K'` are replaced by paths in their `ε`-neighbourhoods, continued periodically; the sum map is then at bounded distance from the identity (Poincaré-Miranda in the plane), and `ε → 0`. Then Baire.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW635

open Set Filter Topology Metric Complex
open Gap.ParW615 (cr cr_le cr_dec cr_cont cr_cont')
open scoped RealInnerProductSpace Pointwise

/-! ## The sum of two continua -/

lemma thick_joined {K : Set ℂ} (hK : IsPreconnected K) {x₁ x₂ : ℂ} (h1 : x₁ ∈ K) (h2 : x₂ ∈ K) {ε : ℝ} (ε0 : 0 < ε) : JoinedIn (thickening ε K) x₁ x₂ := by
  have sub : K ⊆ thickening ε K := self_subset_thickening ε0 K
  have c : IsConnected (thickening ε K) := by
    refine ⟨⟨x₁, sub h1⟩, isPreconnected_of_forall x₁ fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
    refine ⟨K ∪ ball x ε, union_subset sub fun z hz => mem_thickening_iff.2 ⟨x, hx, hz⟩, .inl h1, .inr hxy, hK.union x hx (mem_ball_self ε0) (convex_ball x ε).isPreconnected⟩
  exact ((isOpen_thickening.isConnected_iff_isPathConnected).1 c).joinedIn _ (sub h1) _ (sub h2)

/-- A path from `x₁` to `x₁ + a`, continued periodically. -/
lemma periodic {x₁ a : ℂ} {U : Set ℂ} (h : JoinedIn U x₁ (x₁ + a)) :
    ∃ r : ℝ → ℂ, Continuous r ∧ (∃ C, ∀ s, ‖r s‖ ≤ C) ∧ ∀ s : ℝ, ∃ p ∈ U, ∃ m : ℤ, x₁ + (s : ℂ) * a + r s = p + m * a := by
  obtain ⟨γ, hγ⟩ := h
  let r₀ : ℝ → ℂ := fun s => γ.extend s - x₁ - (s : ℂ) * a
  have c0 : Continuous r₀ := (γ.continuous_extend.sub continuous_const).sub (by fun_prop)
  have c1 : Continuous (r₀ ∘ Int.fract) := ContinuousOn.comp_fract'' c0.continuousOn (by simp [r₀])
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c0.continuousOn
  refine ⟨r₀ ∘ Int.fract, c1, ⟨C, fun s => hC _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩, fun s => ⟨γ.extend (Int.fract s), hγ _, ⌊s⌋, ?_⟩⟩
  have : (s : ℂ) = ((⌊s⌋ : ℝ) : ℂ) + ((Int.fract s : ℝ) : ℂ) := by rw [← ofReal_add, Int.floor_add_fract]
  simp only [r₀, Function.comp]; rw [this]; push_cast; ring

lemma cr_add (z z' w : ℂ) : cr (z + z') w = cr z w + cr z' w := by simp [cr]; ring
lemma cr_add' (z w w' : ℂ) : cr z (w + w') = cr z w + cr z w' := by simp [cr]; ring
lemma cr_smul (s : ℝ) (z w : ℂ) : cr ((s : ℂ) * z) w = s * cr z w := by simp [cr]; ring
lemma cr_smul' (s : ℝ) (z w : ℂ) : cr z ((s : ℂ) * w) = s * cr z w := by simp [cr]; ring
lemma cr_self (z : ℂ) : cr z z = 0 := by simp [cr]; ring
lemma cr_symm (z w : ℂ) : cr z w = -cr w z := by simp [cr]; ring

/-- **The translates of the two `ε`-neighbourhoods fill the plane.** -/
lemma cover_eps {K K' : Set ℂ} (hK : IsPreconnected K) (hK' : IsPreconnected K') {x₁ x₂ y₁ y₂ : ℂ} (h1 : x₁ ∈ K) (h2 : x₂ ∈ K) (h1' : y₁ ∈ K') (h2' : y₂ ∈ K')
    (ne : cr (x₂ - x₁) (y₂ - y₁) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) (z : ℂ) :
    ∃ p ∈ thickening ε K, ∃ q ∈ thickening ε K', ∃ m n : ℤ, z = p + q + m * (x₂ - x₁) + n * (y₂ - y₁) := by
  set a := x₂ - x₁ with ha
  set b := y₂ - y₁ with hb
  obtain ⟨r, cr1, ⟨C, hC⟩, hr⟩ := periodic (x₁ := x₁) (a := a) (by rw [ha, add_sub_cancel]; exact thick_joined hK h1 h2 ε0)
  obtain ⟨r', cr2, ⟨C', hC'⟩, hr'⟩ := periodic (x₁ := y₁) (a := b) (by rw [hb, add_sub_cancel]; exact thick_joined hK' h1' h2' ε0)
  let e : ℝ → ℝ → ℂ := fun s t => r s + r' t + (x₁ + y₁ - z)
  have ce : Continuous fun x : Fin 2 → ℝ => e (x 0) (x 1) := ((cr1.comp (continuous_apply 0)).add (cr2.comp (continuous_apply 1))).add continuous_const
  have be : ∀ s t, ‖e s t‖ ≤ C + C' + ‖x₁ + y₁ - z‖ := fun s t => (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hC s) (hC' t))) le_rfl)
  set d := cr a b with hd
  have d0 : 0 < |d| := abs_pos.2 ne
  set M := (C + C' + ‖x₁ + y₁ - z‖) * (‖a‖ + ‖b‖) / |d| with hM
  have B0 : 0 ≤ C + C' + ‖x₁ + y₁ - z‖ := (norm_nonneg _).trans (be 0 0)
  have M0 : 0 ≤ M := by positivity
  have b1 : ∀ s t, |cr (e s t) b / d| ≤ M := fun s t => by
    rw [abs_div, hM]
    exact div_le_div_of_nonneg_right ((cr_le _ _).trans (mul_le_mul (be s t) (by linarith [norm_nonneg a]) (norm_nonneg _) B0)) d0.le
  have b2 : ∀ s t, |cr a (e s t) / d| ≤ M := fun s t => by
    rw [abs_div, hM]
    refine div_le_div_of_nonneg_right ((cr_le _ _).trans ?_) d0.le
    rw [mul_comm]; exact mul_le_mul (be s t) (by linarith [norm_nonneg b]) (norm_nonneg _) B0
  obtain ⟨x, -, hx⟩ := Gap.Round42.poincareMiranda 2 (fun _ => -M) (fun _ => M) (fun _ => by simp only; linarith)
    (fun x => ![x 0 + cr (e (x 0) (x 1)) b / d, x 1 + cr a (e (x 0) (x 1)) / d]) (by
      refine continuousOn_pi.2 fun i => Continuous.continuousOn ?_
      fin_cases i
      · exact (continuous_apply 0).add (((cr_cont b).comp ce).div_const d)
      · exact (continuous_apply 1).add (((cr_cont' a).comp ce).div_const d)) (fun x _ i h => by
      fin_cases i
      · have h : x 0 = -M := h
        show x 0 + cr (e (x 0) (x 1)) b / d ≤ 0
        linarith [(abs_le.1 (b1 (x 0) (x 1))).2]
      · have h : x 1 = -M := h
        show x 1 + cr a (e (x 0) (x 1)) / d ≤ 0
        linarith [(abs_le.1 (b2 (x 0) (x 1))).2]) (fun x _ i h => by
      fin_cases i
      · have h : x 0 = M := h
        show 0 ≤ x 0 + cr (e (x 0) (x 1)) b / d
        linarith [(abs_le.1 (b1 (x 0) (x 1))).1]
      · have h : x 1 = M := h
        show 0 ≤ x 1 + cr a (e (x 0) (x 1)) / d
        linarith [(abs_le.1 (b2 (x 0) (x 1))).1])
  have e1 : x 0 + cr (e (x 0) (x 1)) b / d = 0 := congrFun hx 0
  have e2 : x 1 + cr a (e (x 0) (x 1)) / d = 0 := congrFun hx 1
  have key := cr_dec ne (e (x 0) (x 1))
  rw [← hd, show cr (e (x 0) (x 1)) b / d = -x 0 by linarith, show cr a (e (x 0) (x 1)) / d = -x 1 by linarith, real_smul, real_smul] at key
  obtain ⟨p, hp, m, hm⟩ := hr (x 0)
  obtain ⟨q, hq, n, hn⟩ := hr' (x 1)
  refine ⟨p, hp, q, hq, m, n, ?_⟩
  simp only [e] at key
  push_cast at key
  linear_combination (-1 : ℂ) * key + hm + hn

/-- **The translates of `K + K'` by the lattice fill the plane.** -/
theorem cover {K K' : Set ℂ} (kK : IsCompact K) (kK' : IsCompact K') (hK : IsPreconnected K) (hK' : IsPreconnected K') {x₁ x₂ y₁ y₂ : ℂ}
    (h1 : x₁ ∈ K) (h2 : x₂ ∈ K) (h1' : y₁ ∈ K') (h2' : y₂ ∈ K') (ne : cr (x₂ - x₁) (y₂ - y₁) ≠ 0) (z : ℂ) :
    ∃ m n : ℤ, ∃ p ∈ K, ∃ q ∈ K', z = p + q + m * (x₂ - x₁) + n * (y₂ - y₁) := by
  set a := x₂ - x₁ with ha
  set b := y₂ - y₁ with hb
  obtain ⟨C, hC⟩ := kK.isBounded.exists_norm_le
  obtain ⟨C', hC'⟩ := kK'.isBounded.exists_norm_le
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC _ h1)
  have C0' : 0 ≤ C' := (norm_nonneg _).trans (hC' _ h1')
  have d0 : 0 < |cr a b| := abs_pos.2 ne
  obtain ⟨N, hN⟩ := exists_nat_ge ((‖z‖ + (C + 1) + (C' + 1)) * (‖a‖ + ‖b‖) / |cr a b|)
  let E : ℤ × ℤ → Set ℂ := fun v => (fun p : ℂ × ℂ => p.1 + p.2 + v.1 * a + v.2 * b) '' (K ×ˢ K')
  have kE : ∀ v, IsCompact (E v) := fun v => (kK.prod kK').image (by fun_prop)
  let F := ⋃ v ∈ Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N, E v
  have cF : IsClosed F := ((finite_Icc _ _).prod (finite_Icc _ _)).isClosed_biUnion fun v _ => (kE v).isClosed
  have zF : z ∈ F := by
    by_contra h
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 cF.isOpen_compl z h
    have ε0 : 0 < min (δ / 2) 1 := by positivity
    obtain ⟨p, hp, q, hq, m, n, e⟩ := cover_eps hK hK' h1 h2 h1' h2' ne ε0 z
    obtain ⟨p', hp', dp⟩ := mem_thickening_iff.1 hp
    obtain ⟨q', hq', dq⟩ := mem_thickening_iff.1 hq
    rw [dist_eq_norm] at dp dq
    have np : ‖p‖ ≤ C + 1 := by
      have := norm_sub_norm_le p p'; linarith [hC _ hp', dp.trans_le (min_le_right _ _)]
    have nq : ‖q‖ ≤ C' + 1 := by
      have := norm_sub_norm_le q q'; linarith [hC' _ hq', dq.trans_le (min_le_right _ _)]
    have nz : ‖z - p - q‖ ≤ ‖z‖ + (C + 1) + (C' + 1) := by linarith [norm_sub_le (z - p) q, norm_sub_le z p]
    have ez : z - p - q = ((m : ℝ) : ℂ) * a + ((n : ℝ) : ℂ) * b := by rw [e]; push_cast; ring
    have bd : ∀ k : ℤ, |(k : ℝ) * cr a b| ≤ (‖z‖ + (C + 1) + (C' + 1)) * (‖a‖ + ‖b‖) → k ∈ Icc (-(N : ℤ)) N := fun k hk => by
      rw [abs_mul, ← le_div_iff₀ d0] at hk
      have := abs_le.1 (hk.trans hN)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have m1 : m ∈ Icc (-(N : ℤ)) N := bd m (by
      rw [show (m : ℝ) * cr a b = cr (z - p - q) b by rw [ez, cr_add, cr_smul, cr_smul, cr_self]; ring]
      exact (cr_le _ _).trans (mul_le_mul nz (by linarith [norm_nonneg a]) (norm_nonneg _) (by positivity)))
    have n1 : n ∈ Icc (-(N : ℤ)) N := bd n (by
      rw [show (n : ℝ) * cr a b = cr a (z - p - q) by rw [ez, cr_add', cr_smul', cr_smul', cr_self]; ring]
      refine (cr_le _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul nz (by linarith [norm_nonneg b]) (norm_nonneg _) (by positivity))
    refine hδ (a := p' + q' + m * a + n * b) ?_ (mem_iUnion₂.2 ⟨(m, n), ⟨m1, n1⟩, (p', q'), ⟨hp', hq'⟩, rfl⟩)
    rw [mem_ball, dist_eq_norm, e, show p' + q' + m * a + n * b - (p + q + m * a + n * b) = -((p - p') + (q - q')) by ring, norm_neg]
    linarith [norm_add_le (p - p') (q - q'), dp.trans_le (min_le_left _ _), dq.trans_le (min_le_left _ _)]
  obtain ⟨v, -, ⟨p, q⟩, ⟨hp, hq⟩, e⟩ := mem_iUnion₂.1 zF
  exact ⟨v.1, v.2, p, hp, q, hq, e.symm⟩

/-- **The sum of two continua.** If `K + K'` has no inner point, all chords of `K` are parallel to all chords of `K'`. -/
theorem lemma2 {K K' : Set ℂ} (kK : IsCompact K) (kK' : IsCompact K') (hK : IsPreconnected K) (hK' : IsPreconnected K') (h : interior (K + K') = ∅)
    {x₁ x₂ y₁ y₂ : ℂ} (h1 : x₁ ∈ K) (h2 : x₂ ∈ K) (h1' : y₁ ∈ K') (h2' : y₂ ∈ K') : cr (x₂ - x₁) (y₂ - y₁) = 0 := by
  by_contra ne
  let E : ℤ × ℤ → Set ℂ := fun v => (fun x => x + (v.1 * (x₂ - x₁) + v.2 * (y₂ - y₁))) '' (K + K')
  have cE : ∀ v, IsClosed (E v) := fun v => ((kK.add kK').image (by fun_prop)).isClosed
  obtain ⟨v, x, hx⟩ := nonempty_interior_of_iUnion_of_closed cE (eq_univ_of_forall fun z => by
    obtain ⟨m, n, p, hp, q, hq, e⟩ := cover kK kK' hK hK' h1 h2 h1' h2' ne z
    exact mem_iUnion.2 ⟨(m, n), p + q, add_mem_add hp hq, by rw [e]; ring⟩)
  have : E v = Homeomorph.addRight ((v.1 : ℂ) * (x₂ - x₁) + v.2 * (y₂ - y₁)) '' (K + K') := rfl
  rw [this, ← Homeomorph.image_interior, h, image_empty] at hx
  exact hx

/-- If moreover neither is a point, both lie on parallel lines. -/
theorem lemma2_lines {K K' : Set ℂ} (kK : IsCompact K) (kK' : IsCompact K') (hK : IsPreconnected K) (hK' : IsPreconnected K') (h : interior (K + K') = ∅)
    (n : K.Nontrivial) (n' : K'.Nontrivial) : ∃ e : ℂ, e ≠ 0 ∧ (∀ x ∈ K, ∀ y ∈ K, cr (y - x) e = 0) ∧ ∀ x ∈ K', ∀ y ∈ K', cr (y - x) e = 0 := by
  obtain ⟨x₁, h1, x₂, h2, ne⟩ := n
  obtain ⟨y₁, h1', y₂, h2', ne'⟩ := n'
  have e0 : y₂ - y₁ ≠ 0 := sub_ne_zero.2 ne'.symm
  refine ⟨y₂ - y₁, e0, fun x hx y hy => lemma2 kK kK' hK hK' h hx hy h1' h2', fun x hx y hy => ?_⟩
  have p1 := lemma2 kK kK' hK hK' h h1 h2 hx hy
  have p2 := lemma2 kK kK' hK hK' h h1 h2 h1' h2'
  by_contra hc
  have := cr_dec hc (x₂ - x₁)
  rw [show cr (y - x) (x₂ - x₁) = 0 by rw [cr_symm, p1, neg_zero], p2] at this
  simp only [zero_div, zero_smul, add_zero] at this
  exact ne (sub_eq_zero.1 this).symm

/-! ## Separation in a disc -/

/-- **Two disjoint open sets in a convex compact set are separated by a continuum outside both.** -/
theorem separate {D P N : Set ℂ} (kD : IsCompact D) (cD : Convex ℝ D) (oP : IsOpen P) (oN : IsOpen N) (dis : ∀ x ∈ D, x ∈ P → x ∈ N → False)
    {p q : ℂ} (hp : p ∈ D) (hq : q ∈ D) (pP : p ∈ P) (qN : q ∈ N) :
    ∃ S ⊆ D, IsCompact S ∧ IsPreconnected S ∧ (∀ x ∈ S, x ∉ P ∧ x ∉ N) ∧ ∀ T ⊆ D, IsPreconnected T → p ∈ T → q ∈ T → (T ∩ S).Nonempty := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 kD
  have : LocallyPathConnectedSpace D := cD.locallyPathConnectedSpace
  have : ContractibleSpace D := cD.contractibleSpace ⟨p, hp⟩
  let P' : Set D := {x | (x : ℂ) ∈ P}
  let N' : Set D := {x | (x : ℂ) ∈ N}
  have oP' : IsOpen P' := oP.preimage continuous_subtype_val
  have oN' : IsOpen N' := oN.preimage continuous_subtype_val
  have eP : (P'ᶜ : Set D).Nonempty := ⟨⟨q, hq⟩, fun h => dis q hq h qN⟩
  have eN : (N'ᶜ : Set D).Nonempty := ⟨⟨p, hp⟩, fun h => dis p hp pP h⟩
  let v : D → ℝ := fun x => infDist x N'ᶜ - infDist x P'ᶜ
  have cv : Continuous v := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have v1 : ∀ x, x ∈ P' → v x < 0 := fun x hx => by
    have a : infDist x N'ᶜ = 0 := infDist_zero_of_mem fun h => dis x x.2 hx h
    have b : 0 < infDist x P'ᶜ := (oP'.isClosed_compl.notMem_iff_infDist_pos eP).1 fun h => h hx
    simp only [v]; linarith
  have v2 : ∀ x, x ∈ N' → 0 < v x := fun x hx => by
    have a : infDist x P'ᶜ = 0 := infDist_zero_of_mem fun h => dis x x.2 h hx
    have b : 0 < infDist x N'ᶜ := (oN'.isClosed_compl.notMem_iff_infDist_pos eN).1 fun h => h hx
    simp only [v]; linarith
  obtain ⟨S, S1, S2, S3, -⟩ := Gap.ParW467.lemma1 cv (β := 0) (v1 ⟨p, hp⟩ pP) (v2 ⟨q, hq⟩ qN)
  have cl0 : ∀ x ∈ closure S, v x = 0 := fun x hx => closure_minimal S2 (isClosed_eq cv continuous_const) hx
  refine ⟨Subtype.val '' closure S, by rintro _ ⟨x, -, rfl⟩; exact x.2, isClosed_closure.isCompact.image continuous_subtype_val, S1.closure.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun h => (v1 x h).ne (cl0 x hx), fun h => (v2 x h).ne' (cl0 x hx)⟩
  · intro T TD hT pT qT
    have : IsPreconnected ((↑) ⁻¹' T : Set D) := (Topology.IsInducing.subtypeVal.isPreconnected_image).1 (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right TD])
    obtain ⟨x, h1, h2⟩ := S3 _ this pT qT
    exact ⟨x, h1, x, subset_closure h2, rfl⟩

/-- **A closed part of a line that separates a round disc is a full chord.** -/
theorem chord {c n p q : ℂ} {R u : ℝ} {S : Set ℂ} (R0 : 0 < R) (n0 : n ≠ 0) (hS : ∀ x ∈ S, ⟪x, n⟫ = u) (hp : p ∈ closedBall c R) (hq : q ∈ closedBall c R) (pS : p ∉ S) (qS : q ∉ S)
    (sep : ∀ T ⊆ closedBall c R, IsPreconnected T → p ∈ T → q ∈ T → (T ∩ S).Nonempty) :
    (∀ x ∈ closedBall c R, ⟪x, n⟫ = u → x ∈ S) ∧ (⟪p, n⟫ < u ∧ u < ⟪q, n⟫ ∨ ⟪q, n⟫ < u ∧ u < ⟪p, n⟫) := by
  have cD := convex_closedBall c R
  -- a segment meets the line only at its end `r`
  have seg : ∀ a r x : ℂ, ⟪a, n⟫ ≠ u → ⟪r, n⟫ = u → x ∈ segment ℝ a r → ⟪x, n⟫ = u → x = r := by
    rintro a r x h1 h2 ⟨s, t, s0, t0, st, rfl⟩ h3
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h2] at h3
    have : s * (⟪a, n⟫ - u) = 0 := by rw [show t = 1 - s by linarith] at h3; linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [h, show t = 1 by linarith]; simp
    · exact absurd (sub_eq_zero.1 h) h1
  have full : ∀ x ∈ closedBall c R, ⟪x, n⟫ = u → x ∈ S := by
    intro r hr ru
    by_contra rS
    -- a point off the line
    obtain ⟨m, hm, mu⟩ : ∃ m ∈ closedBall c R, ⟪m, n⟫ ≠ u := by
      by_contra! h
      have h1 := h c (mem_closedBall_self R0.le)
      have np : 0 < ‖n‖ := norm_pos_iff.2 n0
      have h2 := h (c + (R / ‖n‖) • n) (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ np.ne'])
      rw [inner_add_left, h1, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
      have : 0 < R / ‖n‖ * ‖n‖ ^ 2 := by positivity
      linarith
    have way : ∀ x ∈ closedBall c R, x ∉ S → ∃ T ⊆ closedBall c R, IsPreconnected T ∧ x ∈ T ∧ r ∈ T ∧ ∀ y ∈ T, y ∉ S := by
      intro x hx xS
      by_cases xu : ⟪x, n⟫ = u
      · refine ⟨segment ℝ m x ∪ segment ℝ m r, union_subset (cD.segment_subset hm hx) (cD.segment_subset hm hr),
          (convex_segment m x).isPreconnected.union m (left_mem_segment ℝ m x) (left_mem_segment ℝ m r) (convex_segment m r).isPreconnected, .inl (right_mem_segment ℝ m x), .inr (right_mem_segment ℝ m r), ?_⟩
        rintro y (hy | hy) yS
        · rw [seg m x y mu xu hy (hS y yS)] at yS; exact xS yS
        · rw [seg m r y mu ru hy (hS y yS)] at yS; exact rS yS
      · exact ⟨segment ℝ x r, cD.segment_subset hx hr, (convex_segment x r).isPreconnected, left_mem_segment ℝ x r, right_mem_segment ℝ x r, fun y hy yS => by
          rw [seg x r y xu ru hy (hS y yS)] at yS; exact rS yS⟩
    obtain ⟨T, T1, T2, T3, T4, T5⟩ := way p hp pS
    obtain ⟨T', T1', T2', T3', T4', T5'⟩ := way q hq qS
    obtain ⟨y, hy | hy, yS⟩ := sep (T ∪ T') (union_subset T1 T1') (T2.union r T4 T4' T2') (.inl T3) (.inr T3')
    · exact T5 y hy yS
    · exact T5' y hy yS
  refine ⟨full, ?_⟩
  have pu : ⟪p, n⟫ ≠ u := fun h => pS (full p hp h)
  have qu : ⟪q, n⟫ ≠ u := fun h => qS (full q hq h)
  obtain ⟨y, ⟨s, t, s0, t0, st, rfl⟩, yS⟩ := sep (segment ℝ p q) (cD.segment_subset hp hq) (convex_segment p q).isPreconnected (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  have h3 := hS _ yS
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h3
  have ts : t = 1 - s := by linarith
  have nol : ∀ {a b : ℝ}, a < u → b < u → s * a + t * b ≠ u := fun {a b} h h' e => by
    have h1 : s * (u - a) + t * (u - b) = 0 := by rw [ts] at e ⊢; linarith
    rcases s0.eq_or_lt with h2 | h2
    · rw [← h2, show t = 1 by linarith] at h1; linarith
    · linarith [mul_pos h2 (sub_pos.2 h), mul_nonneg t0 (sub_pos.2 h').le]
  have nol2 : ∀ {a b : ℝ}, u < a → u < b → s * a + t * b ≠ u := fun {a b} h h' e => by
    have h1 : s * (a - u) + t * (b - u) = 0 := by rw [ts] at e ⊢; linarith
    rcases s0.eq_or_lt with h2 | h2
    · rw [← h2, show t = 1 by linarith] at h1; linarith
    · linarith [mul_pos h2 (sub_pos.2 h), mul_nonneg t0 (sub_pos.2 h').le]
  rcases lt_or_gt_of_ne pu with h | h <;> rcases lt_or_gt_of_ne qu with h' | h'
  · exact absurd h3 (nol h h')
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h', h⟩
  · exact absurd h3 (nol2 h h')

#print axioms cover
#print axioms lemma2
#print axioms lemma2_lines
#print axioms separate
#print axioms chord

end Gap.ParW635
