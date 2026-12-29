import Mathlib

/-!
# ParW610: gliding along small steps; one jump

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `glide`: small steps `v k → 0` with directions `→ h`; from `x` to `x + τh` one goes in steps `v k` and stays in a convex open set.
* `glide_mono`: a continuous function that does not fall under the steps `v k` does not fall along `h`.
* `glide_set`: an open set carried into itself by the steps `v k` is carried into itself along `h`.
* `small_steps`: a continuous function that takes both signs on a disc has pairs of zeros in it at arbitrarily small distance. No continuum of zeros is needed.
* `one_jump`: two disjoint open sets of reals whose common complement looks the same near all of its points: a half-line each.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW610

open Set Filter Topology Metric Complex

section glide
variable {U : Set ℂ} {v : ℕ → ℂ} {h x : ℂ} {τ : ℝ}

theorem glide (hU : IsOpen U) (cU : Convex ℝ U) (v0 : ∀ k, v k ≠ 0) (vl : Tendsto v atTop (𝓝 0))
    (vh : Tendsto (fun k => (‖v k‖⁻¹ : ℝ) • v k) atTop (𝓝 h)) (τ0 : 0 ≤ τ) (hx : x ∈ U) (hy : x + τ • h ∈ U) :
    ∃ N : ℕ → ℕ, Tendsto (fun k => (N k : ℝ) • v k) atTop (𝓝 (τ • h)) ∧
      ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 x) → ∀ᶠ k in atTop, ∀ m ≤ N k, y k + (m : ℝ) • v k ∈ U := by
  have np : ∀ k, 0 < ‖v k‖ := fun k => norm_pos_iff.2 (v0 k)
  have key : ∀ k (m : ℝ), m • v k = (m * ‖v k‖) • ((‖v k‖⁻¹ : ℝ) • v k) := fun k m => by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (np k).ne', mul_one]
  have nl : Tendsto (fun k => ‖v k‖) atTop (𝓝 0) := by simpa using vl.norm
  refine ⟨fun k => ⌊τ / ‖v k‖⌋₊, ?_, fun y hy' => ?_⟩
  · have : Tendsto (fun k => (⌊τ / ‖v k‖⌋₊ : ℝ) * ‖v k‖) atTop (𝓝 τ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => τ - ‖v k‖) (h := fun _ => τ) (by simpa using (tendsto_const_nhds (x := τ)).sub nl)
        tendsto_const_nhds (fun k => ?_) fun k => ?_
      · have := Nat.lt_floor_add_one (τ / ‖v k‖)
        rw [div_lt_iff₀ (np k)] at this
        simp only; linarith
      · have := Nat.floor_le (div_nonneg τ0 (np k).le)
        rwa [le_div_iff₀ (np k)] at this
    exact (this.smul vh).congr fun k => (key k _).symm
  · have sg : segment ℝ x (x + τ • h) ⊆ U := cU.segment_subset hx hy
    have cs : IsCompact (segment ℝ x (x + τ • h)) := by
      rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
    obtain ⟨ε, ε0, hε⟩ := cs.exists_thickening_subset_open hU sg
    have l1 : Tendsto (fun k => ‖y k - x‖ + τ * ‖(‖v k‖⁻¹ : ℝ) • v k - h‖) atTop (𝓝 0) := by
      have a1 : Tendsto (fun k => ‖y k - x‖) atTop (𝓝 0) := by simpa using (hy'.sub_const x).norm
      have a2 : Tendsto (fun k => ‖(‖v k‖⁻¹ : ℝ) • v k - h‖) atTop (𝓝 0) := by simpa using (vh.sub_const h).norm
      simpa using a1.add (a2.const_mul τ)
    filter_upwards [l1.eventually (gt_mem_nhds ε0)] with k hk m hm
    apply hε
    have mle : (m : ℝ) * ‖v k‖ ≤ τ := by
      have := (Nat.cast_le (α := ℝ).2 hm).trans (Nat.floor_le (div_nonneg τ0 (np k).le))
      rwa [le_div_iff₀ (np k)] at this
    have m0 : 0 ≤ (m : ℝ) * ‖v k‖ := by positivity
    refine mem_thickening_iff.2 ⟨x + ((m : ℝ) * ‖v k‖) • h, ?_, ?_⟩
    · rcases τ0.eq_or_lt with rfl | τp
      · have : (m : ℝ) * ‖v k‖ = 0 := le_antisymm mle m0
        rw [this]; exact right_mem_segment _ _ _
      · refine ⟨1 - (m * ‖v k‖) / τ, (m * ‖v k‖) / τ, sub_nonneg.2 ((div_le_one τp).2 mle), by positivity, by ring, ?_⟩
        rw [smul_add, smul_smul, div_mul_cancel₀ _ τp.ne', ← add_assoc, ← add_smul]; simp
    · rw [dist_eq_norm, key k m]
      have : y k + ((m : ℝ) * ‖v k‖) • ((‖v k‖⁻¹ : ℝ) • v k) - (x + ((m : ℝ) * ‖v k‖) • h)
          = (y k - x) + ((m : ℝ) * ‖v k‖) • ((‖v k‖⁻¹ : ℝ) • v k - h) := by rw [smul_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hk)
      rw [norm_smul, Real.norm_of_nonneg m0]
      gcongr

theorem glide_mono (hU : IsOpen U) (cU : Convex ℝ U) (v0 : ∀ k, v k ≠ 0) (vl : Tendsto v atTop (𝓝 0))
    (vh : Tendsto (fun k => (‖v k‖⁻¹ : ℝ) • v k) atTop (𝓝 h)) (τ0 : 0 ≤ τ) (hx : x ∈ U) (hy : x + τ • h ∈ U)
    {F : ℂ → ℝ} (hF : Continuous F) (H : ∀ᶠ k in atTop, ∀ z ∈ U, z + v k ∈ U → F z ≤ F (z + v k)) : F x ≤ F (x + τ • h) := by
  obtain ⟨N, h1, h2⟩ := glide hU cU v0 vl vh τ0 hx hy
  have h3 : Tendsto (fun k => F (x + (N k : ℝ) • v k)) atTop (𝓝 (F (x + τ • h))) := (hF.tendsto _).comp (h1.const_add x)
  refine ge_of_tendsto h3 ?_
  filter_upwards [H, h2 (fun _ => x) tendsto_const_nhds] with k hk h2k
  have : ∀ m ≤ N k, F x ≤ F (x + (m : ℝ) • v k) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have e : x + ((m + 1 : ℕ) : ℝ) • v k = x + (m : ℝ) • v k + v k := by push_cast; rw [add_smul, one_smul, add_assoc]
      have := hk _ (h2k m (by omega)) (e ▸ h2k (m + 1) hm)
      rw [e]; exact (ih (by omega)).trans this
  exact this _ le_rfl

theorem glide_set (hU : IsOpen U) (cU : Convex ℝ U) (v0 : ∀ k, v k ≠ 0) (vl : Tendsto v atTop (𝓝 0))
    (vh : Tendsto (fun k => (‖v k‖⁻¹ : ℝ) • v k) atTop (𝓝 h)) (τ0 : 0 ≤ τ) (hx : x ∈ U) (hy : x + τ • h ∈ U)
    {A : Set ℂ} (hA : IsOpen A) (H : ∀ᶠ k in atTop, ∀ z ∈ U, z + v k ∈ U → z ∈ A → z + v k ∈ A) (xA : x ∈ A) : x + τ • h ∈ A := by
  obtain ⟨N, h1, h2⟩ := glide hU cU v0 vl vh τ0 hx hy
  have h3 : Tendsto (fun k => x + τ • h - (N k : ℝ) • v k) atTop (𝓝 x) := by simpa using h1.const_sub (x + τ • h)
  obtain ⟨k, hk, h2k, hA'⟩ := (H.and ((h2 _ h3).and (h3.eventually (hA.mem_nhds xA)))).exists
  have : ∀ m ≤ N k, x + τ • h - (N k : ℝ) • v k + (m : ℝ) • v k ∈ A := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.cast_zero, zero_smul, add_zero]; exact hA'
    | succ m ih =>
      intro hm
      have e : x + τ • h - (N k : ℝ) • v k + ((m + 1 : ℕ) : ℝ) • v k = x + τ • h - (N k : ℝ) • v k + (m : ℝ) • v k + v k := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [e]
      exact hk _ (h2k m (by omega)) (e ▸ h2k (m + 1) hm) (ih (by omega))
  simpa using this _ le_rfl

end glide

/-- Directions converge along a subsequence. -/
theorem dir_sub {v : ℕ → ℂ} (v0 : ∀ k, v k ≠ 0) :
    ∃ h : ℂ, ‖h‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => (‖v (φ k)‖⁻¹ : ℝ) • v (φ k)) atTop (𝓝 h) := by
  obtain ⟨h, hh, φ, h1, h2⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq (x := fun k => (‖v k‖⁻¹ : ℝ) • v k) fun k => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (v0 k))]
  exact ⟨h, by simpa using hh, φ, h1, h2⟩

/-- **Zeros at small distance.** -/
theorem small_steps {g : ℂ → ℝ} (hg : Continuous g) {δ : ℝ} {p q : ℂ} (hp : ‖p‖ < δ) (hq : ‖q‖ < δ) (gp : 0 < g p) (gq : g q < 0) :
    ∃ z z' : ℕ → ℂ, (∀ k, ‖z k‖ < δ ∧ ‖z' k‖ < δ ∧ g (z k) = 0 ∧ g (z' k) = 0 ∧ z k ≠ z' k) ∧ Tendsto (fun k => z k - z' k) atTop (𝓝 0) := by
  have pq : q - p ≠ 0 := fun e => by rw [sub_eq_zero.1 e] at gq; linarith
  -- end points near `q`
  have l0 : Tendsto (fun s : ℝ => p + (q - p) * (1 + s * I)) (𝓝 0) (𝓝 q) := by
    have : Continuous fun s : ℝ => p + (q - p) * (1 + s * I) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨σ, σ0, hσ⟩ := Metric.eventually_nhds_iff.1 ((l0.eventually ((hg.tendsto q).eventually (gt_mem_nhds gq))).and
    (l0.eventually (isOpen_ball.mem_nhds (show q ∈ ball (0 : ℂ) δ by simpa using hq))))
  let s : ℕ → ℝ := fun n => σ / (n + 2)
  have hs : ∀ n, 0 < s n ∧ s n < σ := fun n => ⟨by positivity, div_lt_self σ0 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have si : Function.Injective s := fun a b hab => by
    have : σ / ((a : ℝ) + 2) = σ / ((b : ℝ) + 2) := hab
    rw [div_eq_div_iff (by positivity) (by positivity)] at this
    have := mul_left_cancel₀ σ0.ne' this
    exact_mod_cast (by linarith : (a : ℝ) = b)
  have ex : ∀ n, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ g (p + θ * ((q - p) * (1 + s n * I))) = 0 := fun n => by
    have hn := (hσ (show dist (s n) 0 < σ by rw [Real.dist_eq, sub_zero, abs_of_pos (hs n).1]; exact (hs n).2)).1
    obtain ⟨θ, h1, h2⟩ := intermediate_value_Icc' (zero_le_one' ℝ) (f := fun θ : ℝ => g (p + θ * ((q - p) * (1 + s n * I))))
      (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ by simp only [ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero]; exact ⟨hn.le, gp.le⟩)
    refine ⟨θ, lt_of_le_of_ne h1.1 fun e => ?_, h1.2, h2⟩
    subst e; simp at h2; linarith
  choose θ t0 t1 hθ using ex
  let w : ℕ → ℂ := fun n => p + θ n * ((q - p) * (1 + s n * I))
  have wb : ∀ n, w n ∈ ball (0 : ℂ) δ := fun n => by
    have hn := (hσ (show dist (s n) 0 < σ by rw [Real.dist_eq, sub_zero, abs_of_pos (hs n).1]; exact (hs n).2)).2
    have := (convex_ball (0 : ℂ) δ) (show p ∈ ball (0 : ℂ) δ by simpa using hp) hn (sub_nonneg.2 (t1 n)) (t0 n).le (by ring)
    convert this using 1
    simp only [w, real_smul]; push_cast; ring
  have wi : Function.Injective w := fun a b hab => by
    have h1 : (θ a : ℂ) * (1 + s a * I) = θ b * (1 + s b * I) := mul_left_cancel₀ pq (by
      have : p + θ a * ((q - p) * (1 + s a * I)) = p + θ b * ((q - p) * (1 + s b * I)) := hab
      linear_combination this)
    have re := congrArg Complex.re h1
    have im := congrArg Complex.im h1
    simp at re im
    rw [re] at im
    exact si (mul_left_cancel₀ (t0 b).ne' im)
  obtain ⟨c, -, φ, h1, h2⟩ := (isCompact_closedBall (0 : ℂ) δ).tendsto_subseq fun n => ball_subset_closedBall (wb n)
  refine ⟨fun k => w (φ (k + 1)), fun k => w (φ k), fun k => ⟨by simpa using wb _, by simpa using wb _, hθ _, hθ _, fun e => ?_⟩, ?_⟩
  · exact absurd (h1.injective (wi e)) (by omega)
  · simpa using (h2.comp (tendsto_add_atTop_nat 1)).sub h2

/-! ## One jump -/

/-- The first point outside `a`, to the right of `c`. -/
lemma first {a : Set ℝ} (oa : IsOpen a) {c t : ℝ} (hc : ∀ᶠ s in 𝓝[>] c, s ∈ a) (ct : c < t) (ta : t ∉ a) :
    ∃ v, c < v ∧ v ≤ t ∧ v ∉ a ∧ ∀ s, c < s → s < v → s ∈ a := by
  obtain ⟨e, ce, he⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hc
  have et : e ≤ t := not_lt.1 fun h => ta (he ⟨ct, h⟩)
  let S : Set ℝ := Icc e t ∩ aᶜ
  have hS : IsClosed S := isClosed_Icc.inter oa.isClosed_compl
  have bS : BddBelow S := ⟨e, fun s hs => hs.1.1⟩
  have mS : sInf S ∈ S := hS.csInf_mem ⟨t, ⟨et, le_rfl⟩, ta⟩ bS
  refine ⟨sInf S, lt_of_lt_of_le ce mS.1.1, mS.1.2, mS.2, fun s h1 h2 => ?_⟩
  by_contra hs
  rcases lt_or_ge s e with h | h
  · exact hs (he ⟨h1, h⟩)
  · exact absurd (csInf_le bS ⟨⟨h, (h2.le.trans mS.1.2)⟩, hs⟩) (not_le.2 h2)

/-- The last point outside `a`, to the left of `c`. -/
lemma last {a : Set ℝ} (oa : IsOpen a) {c t : ℝ} (hc : ∀ᶠ s in 𝓝[<] c, s ∈ a) (ct : t < c) (ta : t ∉ a) :
    ∃ v, v < c ∧ t ≤ v ∧ v ∉ a ∧ ∀ s, s < c → v < s → s ∈ a := by
  have hc' : ∀ᶠ s in 𝓝[>] (-c), s ∈ Neg.neg ⁻¹' a := by
    have : Tendsto (Neg.neg : ℝ → ℝ) (𝓝[>] (-c)) (𝓝[<] c) := by simpa using tendsto_neg_nhdsGT (a := -c)
    exact this.eventually hc
  obtain ⟨v, h1, h2, h3, h4⟩ := first (oa.preimage continuous_neg) hc' (neg_lt_neg ct) (by simpa using ta)
  exact ⟨-v, by linarith, by linarith, h3, fun s hs1 hs2 => by simpa using h4 (-s) (by linarith) (by linarith)⟩

lemma jump_aux {I a b : Set ℝ} (hI : OrdConnected I) (oa : IsOpen a) (ob : IsOpen b) (dis : Disjoint a b)
    (pat : ∀ z ∈ I, ∀ z' ∈ I, z ∉ a → z ∉ b → z' ∉ a → z' ∉ b → ∀ᶠ t in 𝓝 (0 : ℝ), (z + t ∈ a → z' + t ∈ a) ∧ (z + t ∈ b → z' + t ∈ b))
    {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (pa : p ∈ a) (qb : q ∈ b) (qp : q < p) :
    ∃ u ∈ I, u ∉ a ∧ u ∉ b ∧ (∀ t ∈ I, t < u → t ∈ b) ∧ ∀ t ∈ I, u < t → t ∈ a := by
  have nab : ∀ {x}, x ∈ a → x ∉ b := fun h h' => disjoint_left.1 dis h h'
  obtain ⟨r, r1, r2, r3, r4⟩ := first ob (mem_nhdsWithin_of_mem_nhds (ob.mem_nhds qb)) qp (nab pa)
  have ra : r ∉ a := fun h => by
    obtain ⟨s, hs, hs'⟩ := ((show ∀ᶠ s in 𝓝[<] r, s ∈ a from mem_nhdsWithin_of_mem_nhds (oa.mem_nhds h)).and (Ioo_mem_nhdsLT r1)).exists
    exact nab hs (r4 s hs'.1 hs'.2)
  have rI : r ∈ I := hI.out hq hp ⟨r1.le, r2⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := last oa (mem_nhdsWithin_of_mem_nhds (oa.mem_nhds pa)) qp fun h => nab h qb
  have lb : l ∉ b := fun h => by
    obtain ⟨s, hs, hs'⟩ := ((show ∀ᶠ s in 𝓝[>] l, s ∈ b from mem_nhdsWithin_of_mem_nhds (ob.mem_nhds h)).and (Ioo_mem_nhdsGT l1)).exists
    exact nab (l4 s hs'.2 hs'.1) hs
  have lI : l ∈ I := hI.out hq hp ⟨l2, l1.le⟩
  have sh : ∀ z : ℝ, Tendsto (fun s => s - z) (𝓝 z) (𝓝 0) := fun z => by simpa using (tendsto_id (α := ℝ) (x := 𝓝 z)).sub_const z
  -- every zero has `b` on its left and `a` on its right
  have L : ∀ z ∈ I, z ∉ a → z ∉ b → ∀ᶠ s in 𝓝[<] z, s ∈ b := fun z hz za zb => by
    have h1 := (sh z).eventually ((pat r rI z hz ra r3 za zb).and (((continuous_const_add r).tendsto' 0 r (by simp)).eventually (lt_mem_nhds r1)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs'
    have := hs.1.2 (r4 _ hs.2 (by have : s < z := hs'; linarith))
    simpa using this
  have Rr : ∀ z ∈ I, z ∉ a → z ∉ b → ∀ᶠ s in 𝓝[>] z, s ∈ a := fun z hz za zb => by
    have h1 := (sh z).eventually ((pat l lI z hz l3 lb za zb).and (((continuous_const_add l).tendsto' 0 l (by simp)).eventually (gt_mem_nhds l1)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs'
    have := hs.1.1 (l4 _ hs.2 (by have : z < s := hs'; linarith))
    simpa using this
  refine ⟨r, rI, ra, r3, fun t ht tr => ?_, fun t ht rt => ?_⟩
  · by_contra tb
    obtain ⟨v, v1, v2, v3, v4⟩ := last ob (L r rI ra r3) tr tb
    have vI : v ∈ I := hI.out ht rI ⟨v2, v1.le⟩
    have hv : ∀ᶠ s in 𝓝[>] v, s ∈ a := by
      by_cases va : v ∈ a
      · exact mem_nhdsWithin_of_mem_nhds (oa.mem_nhds va)
      · exact Rr v vI va v3
    obtain ⟨s, hs, hs'⟩ := (hv.and (Ioo_mem_nhdsGT v1)).exists
    exact nab hs (v4 s hs'.2 hs'.1)
  · by_contra tb
    obtain ⟨v, v1, v2, v3, v4⟩ := first oa (Rr r rI ra r3) rt tb
    have vI : v ∈ I := hI.out rI ht ⟨v1.le, v2⟩
    have hv : ∀ᶠ s in 𝓝[<] v, s ∈ b := by
      by_cases va : v ∈ b
      · exact mem_nhdsWithin_of_mem_nhds (ob.mem_nhds va)
      · exact L v vI v3 va
    obtain ⟨s, hs, hs'⟩ := (hv.and (Ioo_mem_nhdsLT v1)).exists
    exact nab (v4 s hs'.1 hs'.2) hs

/-- **One jump.** `a`, `b` open, disjoint, both meet the interval `I`; the picture near all points of `I` outside `a ∪ b` is the same. Then there is one such point. -/
theorem one_jump {I a b : Set ℝ} (hI : OrdConnected I) (oa : IsOpen a) (ob : IsOpen b) (dis : Disjoint a b)
    (pat : ∀ z ∈ I, ∀ z' ∈ I, z ∉ a → z ∉ b → z' ∉ a → z' ∉ b → ∀ᶠ t in 𝓝 (0 : ℝ), (z + t ∈ a → z' + t ∈ a) ∧ (z + t ∈ b → z' + t ∈ b))
    {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (pa : p ∈ a) (qb : q ∈ b) :
    ∃ u ∈ I, u ∉ a ∧ u ∉ b ∧ ((∀ t ∈ I, t < u → t ∈ b) ∧ (∀ t ∈ I, u < t → t ∈ a) ∨ (∀ t ∈ I, t < u → t ∈ a) ∧ ∀ t ∈ I, u < t → t ∈ b) := by
  rcases lt_trichotomy q p with h | h | h
  · obtain ⟨u, h1, h2, h3, h4⟩ := jump_aux hI oa ob dis pat hp hq pa qb h
    exact ⟨u, h1, h2, h3, .inl h4⟩
  · exact absurd qb (h ▸ fun h' => disjoint_left.1 dis pa h')
  · obtain ⟨u, h1, h2, h3, h4⟩ := jump_aux hI ob oa dis.symm
      (fun z hz z' hz' a1 a2 a3 a4 => (pat z hz z' hz' a2 a1 a4 a3).mono fun _ h => ⟨h.2, h.1⟩) hq hp qb pa h
    exact ⟨u, h1, h3, h2, .inr h4⟩

#print axioms glide
#print axioms glide_mono
#print axioms glide_set
#print axioms small_steps
#print axioms one_jump

end Gap.ParW610
