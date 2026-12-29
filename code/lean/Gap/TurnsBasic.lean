import Mathlib

/-!
# Lifts of the argument, winding numbers, and two identities for a moving square

What the files `ParW340` to `ParW345` use besides Mathlib, in independent parts, each in a namespace of its own.

* `Loops`: continuous logarithms of `γ - z` along a curve `γ`, their increment `delta γ z`, concatenation of curves,
  and the winding number `wind γ z` of a closed curve.
* `AngleLift`: a continuous function without zeros on a convex set has a continuous angle, unique up to a constant.
* `Corners`: the corners `z m` of the square `1, i, -1, -i`, and an identity for the directions of two corners.
-/

namespace Gap.Loops

open Set Metric Real Topology MeasureTheory unitInterval

noncomputable section

open Classical

/-! ## 1. Lifts and increments -/

/-- `L` is a continuous logarithm of `γ − z` along `I`. -/
def IsLiftI (γ : C(I, ℂ)) (z : ℂ) (L : I → ℂ) : Prop :=
  Continuous L ∧ ∀ t, Complex.exp (L t) = γ t - z

/-- Lifts exist off the curve (`exp` is a covering map of `ℂ ∖ {0}`). -/
theorem exists_liftI {γ : C(I, ℂ)} {z : ℂ} (hz : ∀ t, γ t ≠ z) : ∃ L, IsLiftI γ z L := by
  let f : C(I, {w : ℂ // w ≠ 0}) :=
    ⟨fun s => ⟨γ s - z, sub_ne_zero.mpr (hz s)⟩, (γ.continuous.sub continuous_const).subtype_mk _⟩
  obtain ⟨F, hF, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts f (Complex.log (γ 0 - z))
    (Subtype.ext (Complex.exp_log (sub_ne_zero.mpr (hz 0))).symm)
  exact ⟨F, F.continuous, fun s => congrArg Subtype.val (congrFun hF s)⟩

theorem IsLiftI.ne {γ : C(I, ℂ)} {z : ℂ} {L : I → ℂ} (hL : IsLiftI γ z L) (t : I) : γ t ≠ z := fun e =>
  Complex.exp_ne_zero (L t) (by rw [hL.2, e, sub_self])

/-- Two lifts have the same increments. -/
theorem lift_diff {γ : C(I, ℂ)} {z : ℂ} {L M : I → ℂ} (hL : IsLiftI γ z L) (hM : IsLiftI γ z M)
    (s t : I) : L t - L s = M t - M s := by
  have he : ∀ u, Complex.exp (L u - M u) = 1 := fun u => by
    rw [Complex.exp_sub, hL.2, hM.2, div_self (sub_ne_zero.mpr (hM.ne u))]
  have hc := Complex.isCoveringMap_exp.const_of_comp (hL.1.sub hM.1)
    (fun a a' => Subtype.ext (show Complex.exp ((L - M) a) = Complex.exp ((L - M) a') by
      simp only [Pi.sub_apply, he])) s t
  simp only [Pi.sub_apply] at hc
  linear_combination -hc

/-- The increment of a lift of `γ − z` (`0` if `γ` meets `z`). -/
def delta (γ : C(I, ℂ)) (z : ℂ) : ℂ :=
  if h : ∀ t, γ t ≠ z then (exists_liftI h).choose 1 - (exists_liftI h).choose 0 else 0

theorem delta_eq {γ : C(I, ℂ)} {z : ℂ} {L : I → ℂ} (hL : IsLiftI γ z L) : delta γ z = L 1 - L 0 := by
  have hz : ∀ t, γ t ≠ z := hL.ne
  rw [delta, dif_pos hz]
  exact lift_diff (exists_liftI hz).choose_spec hL 0 1

theorem delta_of_mem {γ : C(I, ℂ)} {z : ℂ} (h : z ∈ range γ) : delta γ z = 0 := by
  obtain ⟨t, ht⟩ := h
  rw [delta, dif_neg (fun h' => h' t ht)]

theorem IsLiftI.comp {γ : C(I, ℂ)} {z : ℂ} {L : I → ℂ} (hL : IsLiftI γ z L) (φ : C(I, I)) :
    IsLiftI (γ.comp φ) z (L ∘ φ) := ⟨hL.1.comp φ.continuous, fun t => hL.2 (φ t)⟩

/-- Reparametrisation. -/
theorem delta_comp {γ : C(I, ℂ)} {z : ℂ} {L : I → ℂ} (hL : IsLiftI γ z L) (φ : C(I, I)) :
    delta (γ.comp φ) z = L (φ 1) - L (φ 0) := delta_eq (hL.comp φ)

/-! ### Sub-arcs -/

/-- The affine map `u ↦ (1 − u)s + ut` of `I`. -/
def affI (s t : I) : C(I, I) :=
  ⟨fun u => ⟨(1 - (u : ℝ)) * s + u * t,
      ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, u.2.1, u.2.2],
       by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, u.2.1, u.2.2]⟩⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

theorem affI_val (s t u : I) : ((affI s t u : I) : ℝ) = (1 - (u : ℝ)) * s + u * t := rfl

theorem affI_zero (s t : I) : affI s t 0 = s := Subtype.ext (by rw [affI_val]; simp)

theorem affI_one (s t : I) : affI s t 1 = t := Subtype.ext (by rw [affI_val]; simp)

/-- The sub-arc of `γ` from parameter `s` to parameter `t`. -/
def sub (γ : C(I, ℂ)) (s t : I) : C(I, ℂ) := γ.comp (affI s t)

theorem sub_apply (γ : C(I, ℂ)) (s t u : I) : sub γ s t u = γ (affI s t u) := rfl

theorem delta_sub {γ : C(I, ℂ)} {z : ℂ} {L : I → ℂ} (hL : IsLiftI γ z L) (s t : I) :
    delta (sub γ s t) z = L t - L s := by
  rw [sub, delta_comp hL, affI_one, affI_zero]

/-! ### Concatenation -/

/-- `γ` followed by `δ` (`Path.trans`). -/
def cat (γ δ : C(I, ℂ)) (h : γ 1 = δ 0) : C(I, ℂ) :=
  ((⟨γ, rfl, h⟩ : Path (γ 0) (δ 0)).trans (⟨δ, rfl, rfl⟩ : Path (δ 0) (δ 1))).toContinuousMap

theorem cat_cases (γ δ : C(I, ℂ)) (h : γ 1 = δ 0) (t : I) :
    (∃ u : I, (u : ℝ) = 2 * t ∧ (t : ℝ) ≤ 1 / 2 ∧ cat γ δ h t = γ u) ∨
      (∃ u : I, (u : ℝ) = 2 * t - 1 ∧ 1 / 2 < (t : ℝ) ∧ cat γ δ h t = δ u) := by
  unfold cat
  rw [Path.coe_toContinuousMap, Path.trans_apply]
  split_ifs with ht
  · exact Or.inl ⟨_, rfl, ht, rfl⟩
  · exact Or.inr ⟨_, rfl, not_le.1 ht, rfl⟩

theorem cat_zero (γ δ : C(I, ℂ)) (h : γ 1 = δ 0) : cat γ δ h 0 = γ 0 := by
  unfold cat; rw [Path.coe_toContinuousMap]; exact Path.source _

theorem cat_one (γ δ : C(I, ℂ)) (h : γ 1 = δ 0) : cat γ δ h 1 = δ 1 := by
  unfold cat; rw [Path.coe_toContinuousMap]; exact Path.target _

/-- A lift of a concatenation, from lifts of the pieces. -/
theorem lift_cat {γ δ : C(I, ℂ)} (h : γ 1 = δ 0) {z : ℂ} {L M : I → ℂ} (hL : IsLiftI γ z L)
    (hM : IsLiftI δ z M) : ∃ Λ : I → ℂ, IsLiftI (cat γ δ h) z Λ ∧ Λ 0 = L 0 ∧ Λ 1 = M 1 + (L 1 - M 0) := by
  let P : Path (L 0) (L 1) := ⟨⟨L, hL.1⟩, rfl, rfl⟩
  let Q : Path (L 1) (M 1 + (L 1 - M 0)) :=
    ⟨⟨fun t => M t + (L 1 - M 0), hM.1.add continuous_const⟩, by show M 0 + (L 1 - M 0) = L 1; ring, rfl⟩
  refine ⟨P.trans Q, ⟨(P.trans Q).continuous, fun t => ?_⟩, (P.trans Q).source, (P.trans Q).target⟩
  rcases cat_cases γ δ h t with ⟨u, hu, ht, e⟩ | ⟨u, hu, ht, e⟩
  · rw [e, Path.trans_apply, dif_pos ht]
    have : (⟨2 * (t : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ : I) = u := Subtype.ext hu.symm
    rw [this]; exact hL.2 u
  · rw [e, Path.trans_apply, dif_neg (not_le.2 ht)]
    have : (⟨2 * (t : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨ht.le, t.2.2⟩⟩ : I) = u := Subtype.ext hu.symm
    rw [this]
    show Complex.exp (M u + (L 1 - M 0)) = _
    rw [Complex.exp_add, Complex.exp_sub, hM.2 u, hL.2, hM.2 0, h, div_self (sub_ne_zero.mpr (hM.ne 0)), mul_one]

/-- **Additivity under concatenation.** -/
theorem delta_cat {γ δ : C(I, ℂ)} (h : γ 1 = δ 0) {z : ℂ} (hγ : z ∉ range γ) (hδ : z ∉ range δ) :
    delta (cat γ δ h) z = delta γ z + delta δ z := by
  obtain ⟨L, hL⟩ := exists_liftI (γ := γ) (z := z) fun t e => hγ ⟨t, e⟩
  obtain ⟨M, hM⟩ := exists_liftI (γ := δ) (z := z) fun t e => hδ ⟨t, e⟩
  obtain ⟨Λ, hΛ, h0, h1⟩ := lift_cat h hL hM
  rw [delta_eq hΛ, delta_eq hL, delta_eq hM, h0, h1]; ring

/-! ### The winding number of a closed curve -/

theorem two_pi_I_ne : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

/-- The winding number: `delta γ z = wind γ z · 2πi` for a closed curve (`0` on the curve). -/
def wind (γ : C(I, ℂ)) (z : ℂ) : ℤ :=
  if h : ∃ n : ℤ, delta γ z = n * (2 * π * Complex.I) then h.choose else 0

theorem wind_eq_of {γ : C(I, ℂ)} {z : ℂ} {n : ℤ} (h : delta γ z = n * (2 * π * Complex.I)) : wind γ z = n := by
  have h' : ∃ n : ℤ, delta γ z = n * (2 * π * Complex.I) := ⟨n, h⟩
  rw [wind, dif_pos h']
  have hc : delta γ z = (h'.choose : ℂ) * (2 * π * Complex.I) := h'.choose_spec
  have this : (n : ℂ) * (2 * π * Complex.I) = (h'.choose : ℂ) * (2 * π * Complex.I) := h.symm.trans hc
  exact_mod_cast (mul_right_cancel₀ two_pi_I_ne this).symm

theorem delta_loop {γ : C(I, ℂ)} (hl : γ 0 = γ 1) (z : ℂ) : ∃ n : ℤ, delta γ z = n * (2 * π * Complex.I) := by
  by_cases hz : ∀ t, γ t ≠ z
  · obtain ⟨L, hL⟩ := exists_liftI hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (L 1) = Complex.exp (L 0) by
      rw [hL.2, hL.2, hl])
    exact ⟨n, by rw [delta_eq hL, hn]; ring⟩
  · push Not at hz
    obtain ⟨t, ht⟩ := hz
    exact ⟨0, by rw [delta_of_mem ⟨t, ht⟩]; simp⟩

theorem delta_eq_wind {γ : C(I, ℂ)} (hl : γ 0 = γ 1) (z : ℂ) :
    delta γ z = wind γ z * (2 * π * Complex.I) := by
  obtain ⟨n, hn⟩ := delta_loop hl z
  rw [wind_eq_of hn, hn]

end

end Gap.Loops

namespace Gap.AngleLift

open Real Set

/-- **Existence of a continuous angle lift.** A continuous nonvanishing `f : S → ℂ` on a nonempty convex subset `S`
of a real normed space (a rectangle, a box) has a continuous `β` with `f = |f| e^{iβ}` on `S`. Proof: `S` is
contractible (`Convex.contractibleSpace`), hence simply connected, and locally path-connected
(`Convex.locallyPathConnectedSpace`); `Circle.exp : ℝ → S¹` is a covering map (`Circle.isCoveringMap_exp`), so
`f/|f|` lifts (`IsCoveringMap.existsUnique_continuousMap_lifts`). -/
theorem exists_angle_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S)
    (hne : S.Nonempty) {f : E → ℂ} (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) :
    ∃ β : E → ℝ, ContinuousOn β S ∧ ∀ x ∈ S, f x = ‖f x‖ * Complex.exp ((β x : ℂ) * Complex.I) := by
  haveI := hS.contractibleSpace hne
  haveI := hS.locallyPathConnectedSpace
  have hfS : Continuous (fun x : S => f x) := hf.domRestrict
  have hne0 : ∀ x : S, (‖f x‖ : ℂ) ≠ 0 := fun x => by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact h0 x x.2
  have hn : ∀ x : S, f x / (‖f x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
    show f x / (‖f x‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (h0 x x.2))]
  let g : C(S, Circle) := ⟨fun x => ⟨f x / (‖f x‖ : ℂ), hn x⟩,
    Continuous.subtype_mk (hfS.div (Complex.continuous_ofReal.comp hfS.norm) hne0) _⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective (g ⟨x0, hx0⟩)
  obtain ⟨F, -, hF⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g ⟨x0, hx0⟩ t0 ht0).exists
  classical
  refine ⟨fun x => if h : x ∈ S then F ⟨x, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict (fun x => if h : x ∈ S then F ⟨x, h⟩ else 0) = F := by
      funext x; simp [Set.domRestrict, x.2]
    rw [this]; exact F.continuous
  · intro x hx
    have h1 : (Circle.exp (F ⟨x, hx⟩) : ℂ) = f x / (‖f x‖ : ℂ) := by
      have := congrFun hF ⟨x, hx⟩
      simp only [Function.comp_apply] at this
      rw [this]; rfl
    rw [Circle.coe_exp] at h1
    simp only [hx, dite_true]
    rw [h1, mul_div_cancel₀ _ (hne0 ⟨x, hx⟩)]

/-- **Two lifts differ by a constant multiple of 2π** on a connected domain (uniqueness part, used for spans:
the span of a lift does not depend on the lift). -/
theorem lift_unique {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsPreconnected S) {β β' : E → ℝ}
    (hβ : ContinuousOn β S) (hβ' : ContinuousOn β' S)
    (h : ∀ x ∈ S, Complex.exp ((β x : ℂ) * Complex.I) = Complex.exp ((β' x : ℂ) * Complex.I))
    {x0 : E} (hx0 : x0 ∈ S) : ∀ x ∈ S, β x - β' x = β x0 - β' x0 := by
  -- the difference takes values in 2πℤ, a discrete set; a continuous map from a preconnected set into it is constant
  have hd : ∀ x ∈ S, ∃ n : ℤ, β x - β' x = n * (2 * π) := fun x hx => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x hx)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hc : ContinuousOn (fun x => (β x - β' x) / (2 * π)) S := (hβ.sub hβ').div_const _
  have hint : ∀ x ∈ S, (β x - β' x) / (2 * π) ∈ Set.range (Int.cast : ℤ → ℝ) := fun x hx => by
    obtain ⟨n, hn⟩ := hd x hx
    exact ⟨n, by rw [hn]; field_simp⟩
  have himg := hS.image _ hc
  have hhalf : ∀ n : ℤ, (n + 1 / 2 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro n ⟨k, hk⟩
    have h2 : ((2 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  intro x hx
  obtain ⟨n, hn⟩ := hd x hx
  obtain ⟨m, hm⟩ := hd x0 hx0
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have gx : (β x - β' x) / (2 * π) = n := by rw [hn]; field_simp
  have gx0 : (β x0 - β' x0) / (2 * π) = m := by rw [hm]; field_simp
  have mx : (n : ℝ) ∈ (fun x => (β x - β' x) / (2 * π)) '' S := ⟨x, hx, gx⟩
  have mx0 : (m : ℝ) ∈ (fun x => (β x - β' x) / (2 * π)) '' S := ⟨x0, hx0, gx0⟩
  have hnm : n = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hsub := himg.Icc_subset mx mx0
      have hmem : (n + 1 / 2 : ℝ) ∈ Icc (n : ℝ) m := by
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        constructor <;> linarith
      obtain ⟨y, hy, hy'⟩ := hsub hmem
      exact hhalf n (hy' ▸ hint y hy)
    · have hsub := himg.Icc_subset mx0 mx
      have hmem : (m + 1 / 2 : ℝ) ∈ Icc (m : ℝ) n := by
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        constructor <;> linarith
      obtain ⟨y, hy, hy'⟩ := hsub hmem
      exact hhalf m (hy' ▸ hint y hy)
  rw [hn, hm, hnm]

end Gap.AngleLift

namespace Gap.Corners

open Complex Set Filter Topology

/-- The corners `1, i, −1, −i` of the scaled square. -/
noncomputable def z (m : Fin 4) : ℂ := I ^ (m : ℕ)

lemma z_norm (m : Fin 4) : ‖z m‖ = 1 := by simp [z]

lemma conj_exp (x : ℝ) : (starRingEnd ℂ) (exp (x * I)) = exp (-(x * I)) := by
  rw [← Complex.exp_conj]; simp

/-- Two points `u w²` and `u` of the unit circle, seen from the centre: the sine of the angle minus `arg w` has the sign of `|a|² − |b|²`. -/
theorem chord_key (a b u w : ℂ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ((a * (u * w ^ 2) - b) * (starRingEnd ℂ) (a * u - b) * (starRingEnd ℂ) w).im = (‖a‖ ^ 2 - ‖b‖ ^ 2) * w.im := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, hu]; norm_num
  have hw' : w.re * w.re + w.im * w.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, hw]; norm_num
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  have e : (a * (u * w ^ 2) - b) * (starRingEnd ℂ) (a * u - b) * (starRingEnd ℂ) w
      = a * (starRingEnd ℂ) a * (u * (starRingEnd ℂ) u) * (w * (starRingEnd ℂ) w) * w + b * (starRingEnd ℂ) b * (starRingEnd ℂ) w
        - (a * u * w * (starRingEnd ℂ) b * (w * (starRingEnd ℂ) w) + (starRingEnd ℂ) (a * u * w * (starRingEnd ℂ) b)) := by
    simp only [map_sub, map_mul, conj_conj]; ring
  have wu : w * (starRingEnd ℂ) w = 1 := by rw [mul_conj, normSq_apply, hw']; simp
  have uu : u * (starRingEnd ℂ) u = 1 := by rw [mul_conj, normSq_apply, hu']; simp
  rw [e, wu, uu, mul_one, mul_one, mul_one, mul_conj, mul_conj, sub_im, add_im, add_conj]
  simp [normSq_apply]; ring

lemma z_add (m l : Fin 4) : z (m + l) = z m * z l := by
  simp only [z, Fin.val_add, ← pow_add, ← I_pow_eq_pow_mod]

end Gap.Corners
