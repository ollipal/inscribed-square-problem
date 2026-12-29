import Mathlib
import Gap.ParW343

/-!
# ParW345: Theorem C, the area that a turn costs

Paper: "The turning of a curve along a moving square", Theorem C, with `C = 471859200` (Remark 13).

`FreeArc.price`, `FreeArc.theorem_C`: let `β` be a simple arc of class `C¹`, of any length, with radius of curvature `≥ R` (the unit tangent is a
`1/R`-Lipschitz function of the arc length), `ℓ` the distance of its ends and `w` the winding number of the loop "`β`, then the segment
from its end back to its start". Then the tangent turns along `β` by at most `14747122 + 117976960·ℓ/R + 471859200·∫|w|/R²`, hence by at most
`C(1 + ℓ/R + ∫|w|/R²)`. Nothing is assumed about a curve beyond the ends of `β`. That `∫|w|` is finite is not proved; if it were infinite,
the inequality would say nothing.

**Proof.** Cut off end pieces of length `R/16`. The rest satisfies the hypotheses of `arc_price` in `ParW343`: two of its places at distance
`≤ R/128` have almost parallel tangent lines (`lines_close_on`). `cut_ends`: cutting off two end pieces of length `≤ s` along which the tangent changes by
`≤ 1/2` raises `∫|w|` by at most `4s(ℓ + 2s)`, since the two winding numbers agree off a rectangle about the segment (`off_box`, `delta_half`) and differ in it
by at most `2` (`delta_mono`, `delta_seg`).
-/

namespace Gap.ParW345

open Set Complex MeasureTheory
open Gap.Loops (IsLiftI exists_liftI lift_diff delta delta_eq delta_eq_wind delta_cat delta_sub sub sub_apply wind wind_eq_of affI affI_val affI_zero affI_one cat cat_zero cat_one)
open Gap.ParW343

local notation "𝕀" => unitInterval

/-! ## 1. How much a short piece turns about a point off it -/

/-- `b/a` is off the ray `(-∞, 0]`, if `b` is no multiple `r·a` with `r ≤ 0`. -/
lemma slit_of_ne {a b : ℂ} (ha : a ≠ 0) (h : ∀ r : ℝ, r ≤ 0 → b ≠ r * a) : b / a ∈ slitPlane := by
  by_contra c
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at c
  refine h (b / a).re c.1 ?_
  have : ((b / a).re : ℂ) = b / a := Complex.ext (by simp) (by simpa using c.2.symm)
  rw [this, div_mul_cancel₀ _ ha]

lemma ang_lt {a b : ℂ} (h : b / a ∈ slitPlane) : |ang a b| < Real.pi := by
  rw [ang]
  exact lt_of_le_of_ne (abs_arg_le_pi _) fun e => by
    obtain ⟨h1, h2⟩ := mem_slitPlane_iff_arg.1 h
    rcases (abs_eq Real.pi_pos.le).1 e with e | e
    · exact h1 e
    · linarith [neg_pi_lt_arg (b / a)]

/-- A segment is seen from a point off it under an angle `< π`. -/
lemma delta_seg {A B z : ℂ} (hz : ∀ t, seg A B t ≠ z) : |(delta (seg A B) z).im| < Real.pi := by
  obtain ⟨L, hL⟩ := exists_liftI hz
  rw [delta_eq hL]
  have h0 : seg A B 0 = A := by simp [seg]
  have n : A - z ≠ 0 := by rw [← h0]; exact sub_ne_zero.2 (hz 0)
  have sl : ∀ u, (seg A B (affI 0 1 u) - z) / (seg A B 0 - z) ∈ slitPlane := fun u => by
    rw [h0]
    refine slit_of_ne n fun r hr e => ?_
    have hv : ((affI 0 1 u : 𝕀) : ℝ) = u := by rw [affI_val]; simp
    simp only [seg, ContinuousMap.coe_mk, hv] at e
    have p : 0 < 1 - r := by linarith
    have pc : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have q : (0 : ℝ) ≤ u / (1 - r) := div_nonneg u.2.1 p.le
    have q' : (u : ℝ) / (1 - r) ≤ 1 := (div_le_one p).2 (by linarith [u.2.2])
    refine hz ⟨u / (1 - r), q, q'⟩ ?_
    simp only [seg, ContinuousMap.coe_mk]
    push_cast at pc ⊢
    field_simp
    linear_combination e
  rw [lift_step' hL 0 1 sl]
  exact ang_lt (by simpa only [affI_one] using sl 1)

/-- An arc that moves strictly to one side turns about a point off it by at most `2π`. -/
lemma delta_mono {g : C(𝕀, ℂ)} {v z : ℂ} (hm : StrictMono fun t => (v * g t).re) (hz : ∀ t, g t ≠ z) : |(delta g z).im| ≤ 2 * Real.pi := by
  obtain ⟨L, hL⟩ := exists_liftI hz
  rw [delta_eq hL]
  set f : 𝕀 → ℝ := fun t => (v * (g t - z)).re with hf
  have fm : StrictMono f := fun s t h => by
    have := hm h
    simp only [hf, mul_sub, sub_re] at this ⊢
    linarith
  have fc : Continuous f := by fun_prop
  have key : ∀ s t : 𝕀, s ≤ t → (0 ≤ f s ∨ f t ≤ 0) → |(L t - L s).im| < Real.pi := fun s t hst h => by
    have n : g s - z ≠ 0 := sub_ne_zero.2 (hz s)
    have sl : ∀ u, (g (affI s t u) - z) / (g s - z) ∈ slitPlane := fun u => by
      refine slit_of_ne n fun r hr e => ?_
      have b1 : s ≤ affI s t u := Subtype.coe_le_coe.1 (by rw [affI_val]; nlinarith [u.2.1, u.2.2, Subtype.coe_le_coe.2 hst])
      have b2 : affI s t u ≤ t := Subtype.coe_le_coe.1 (by rw [affI_val]; nlinarith [u.2.1, u.2.2, Subtype.coe_le_coe.2 hst])
      have m1 := fm.monotone b1
      have m2 := fm.monotone b2
      have e' : f (affI s t u) = r * f s := by
        simp only [hf]; rw [e, show v * ((r : ℂ) * (g s - z)) = (r : ℂ) * (v * (g s - z)) by ring, re_ofReal_mul]
      have same : f (affI s t u) = f s → False := fun h => by
        rw [fm.injective h] at e
        have : ((r - 1 : ℝ) : ℂ) * (g s - z) = 0 := by push_cast; linear_combination -e
        rcases mul_eq_zero.1 this with h | h
        · have : r - 1 = 0 := by exact_mod_cast h
          linarith
        · exact n h
      rcases h with h | h
      · exact same (le_antisymm (by nlinarith) m1)
      · have h1 : f s ≤ 0 := by linarith
        have h2 : 0 ≤ r * f s := mul_nonneg_of_nonpos_of_nonpos hr h1
        have h3 : r * f s = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · rw [h4, ofReal_zero, zero_mul] at e
          exact hz _ (sub_eq_zero.1 e)
        · exact same (by rw [e', h3, h4])
    rw [lift_step' hL s t sl]
    exact ang_lt (by simpa only [affI_one] using sl 1)
  have pp := Real.pi_pos
  rcases le_or_gt 0 (f 0) with c | c
  · linarith [key 0 1 zero_le_one (Or.inl c)]
  rcases le_or_gt (f 1) 0 with c' | c'
  · linarith [key 0 1 zero_le_one (Or.inr c')]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := 𝕀)) fc.continuousOn ⟨c.le, c'.le⟩
  have k1 := key 0 t t.2.1 (Or.inr ht.le)
  have k2 := key t 1 t.2.2 (Or.inl ht.ge)
  rw [show L 1 - L 0 = (L 1 - L t) + (L t - L 0) by ring, add_im]
  exact (abs_add_le _ _).trans (by linarith)

/-- If a piece lies in an open half-plane whose edge contains `z`, its increment is a difference of logarithms. -/
lemma delta_half {g : C(𝕀, ℂ)} {v z : ℂ} (h : ∀ t, 0 < (v * (g t - z)).re) : delta g z = log (v * (g 1 - z)) - log (v * (g 0 - z)) := by
  have v0 : v ≠ 0 := by rintro rfl; simpa using h 0
  have L : IsLiftI g z fun t => log (v * (g t - z)) - log v := by
    refine ⟨(Continuous.clog (by fun_prop) fun t => mem_slitPlane_iff.2 (Or.inl (h t))).sub continuous_const, fun t => ?_⟩
    have n : v * (g t - z) ≠ 0 := by intro e; have := h t; rw [e] at this; simp at this
    rw [Complex.exp_sub, Complex.exp_log n, Complex.exp_log v0, mul_div_cancel_left₀ _ v0]
  rw [delta_eq L]; ring

/-! ## 2. Cutting off the ends of an arc: what happens to `w` -/

variable {γ γ' : ℝ → ℂ} {Θ : ℝ → ℝ}

lemma arc_zero (hγ : Continuous γ) (a b : ℝ) : arc γ hγ a b 0 = γ a := by simp [arc]
lemma arc_one (hγ : Continuous γ) (a b : ℝ) : arc γ hγ a b 1 = γ b := by simp [arc]

lemma arc_mem {hγ : Continuous γ} {a b : ℝ} (h : a ≤ b) (t : 𝕀) : ∃ x ∈ Icc a b, arc γ hγ a b t = γ x :=
  ⟨_, ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩

lemma delta_split (hγ : Continuous γ) {a a' b' b : ℝ} (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b) (hab : a < b) {z : ℂ} (hz : ∀ t, arc γ hγ a b t ≠ z) :
    delta (arc γ hγ a b) z = delta (arc γ hγ a a') z + delta (arc γ hγ a' b') z + delta (arc γ hγ b' b) z := by
  obtain ⟨L, hL⟩ := exists_liftI hz
  have p : 0 < b - a := by linarith
  let σ : ∀ x, x ∈ Icc a b → 𝕀 := fun x hx => ⟨(x - a) / (b - a), div_nonneg (by linarith [hx.1]) p.le, (div_le_one p).2 (by linarith [hx.2])⟩
  have key : ∀ x y (hx : x ∈ Icc a b) (hy : y ∈ Icc a b), delta (arc γ hγ x y) z = L (σ y hy) - L (σ x hx) := fun x y hx hy => by
    rw [← delta_sub hL (σ x hx) (σ y hy)]
    congr 1
    ext u : 1
    rw [sub_apply]
    simp only [arc, ContinuousMap.coe_mk, affI_val, σ]
    congr 1
    field_simp
    ring
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ma' : a' ∈ Icc a b := ⟨h1, h2.trans h3⟩
  have mb' : b' ∈ Icc a b := ⟨h1.trans h2, h3⟩
  rw [key a b ma mb, key a a' ma ma', key a' b' ma' mb', key b' b mb' mb]
  ring

/-- **The two winding numbers differ by the increments along the two ends and the two segments.** -/
lemma wind_sub (hγ : Continuous γ) {a a' b' b : ℝ} (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b) (hab : a < b) {z : ℂ} (hz : ∀ t, arc γ hγ a b t ≠ z) (s1 : ∀ t, seg (γ b) (γ a) t ≠ z)
    (s2 : ∀ t, seg (γ b') (γ a') t ≠ z) :
    ((wind (back (arc γ hγ a b)) z : ℂ) - wind (back (arc γ hγ a' b')) z) * (2 * Real.pi * I) =
      delta (arc γ hγ a a') z + delta (arc γ hγ b' b) z + delta (seg (γ b) (γ a)) z - delta (seg (γ b') (γ a')) z := by
  have hz' : ∀ t, arc γ hγ a' b' t ≠ z := fun t => by
    obtain ⟨x, hx, e⟩ := arc_mem (hγ := hγ) h2 t
    have p : 0 < b - a := by linarith
    have := hz ⟨(x - a) / (b - a), div_nonneg (by linarith [hx.1]) p.le, (div_le_one p).2 (by linarith [hx.2])⟩
    rw [e]
    convert this using 1
    simp only [arc, ContinuousMap.coe_mk]
    congr 1
    field_simp
    ring
  have e1 : delta (back (arc γ hγ a b)) z = delta (arc γ hγ a b) z + delta (seg (γ b) (γ a)) z := by
    have := delta_cat (γ := arc γ hγ a b) (δ := seg (arc γ hγ a b 1) (arc γ hγ a b 0)) (by simp [seg]) (z := z) (by rintro ⟨t, h⟩; exact hz t h)
      (by rintro ⟨t, h⟩; rw [arc_zero, arc_one] at h; exact s1 t h)
    rw [back, this, arc_zero, arc_one]
  have e2 : delta (back (arc γ hγ a' b')) z = delta (arc γ hγ a' b') z + delta (seg (γ b') (γ a')) z := by
    have := delta_cat (γ := arc γ hγ a' b') (δ := seg (arc γ hγ a' b' 1) (arc γ hγ a' b' 0)) (by simp [seg]) (z := z) (by rintro ⟨t, h⟩; exact hz' t h)
      (by rintro ⟨t, h⟩; rw [arc_zero, arc_one] at h; exact s2 t h)
    rw [back, this, arc_zero, arc_one]
  rw [delta_eq_wind (back_loop _)] at e1 e2
  rw [sub_mul, e1, e2, delta_split hγ h1 h2 h3 hab hz]
  ring

/-! ## 3. The area between the two segments -/

/-- The rectangle with the segment from `A` in direction `u`, length `l`, as its axis, prolonged and widened by `s`. -/
def box (A u : ℂ) (l s : ℝ) : Set ℂ := {x | (-s ≤ (u * (x - A)).re ∧ (u * (x - A)).re ≤ l + s) ∧ (-s ≤ (u * (x - A)).im ∧ (u * (x - A)).im ≤ s)}

lemma box_convex (A u : ℂ) (l s : ℝ) : Convex ℝ (box A u l s) := by
  intro x hx y hy p q hp hq hpq
  have e : u * (p • x + q • y - A) = (p : ℂ) * (u * (x - A)) + (q : ℂ) * (u * (y - A)) := by
    have : (p : ℂ) + q = 1 := by exact_mod_cast hpq
    rw [real_smul, real_smul]; linear_combination (u * A) * this
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hy
  obtain rfl : q = 1 - p := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [e] <;> simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul] <;> nlinarith

lemma volume_box {A u : ℂ} (hu : ‖u‖ = 1) {l s : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s) : volume (box A u l s) = ENNReal.ofReal ((l + 2 * s) * (2 * s)) := by
  let U : Circle := ⟨u, by simpa [Submonoid.unitSphere] using hu⟩
  have h1 : MeasurePreserving (fun x : ℂ => rotation U (x - A)) := (rotation U).measurePreserving.comp (measurePreserving_sub_right volume A)
  have h2 : box A u l s = (fun x : ℂ => rotation U (x - A)) ⁻¹' (Icc (-s) (l + s) ×ℂ Icc (-s) s) := by
    ext x; simp only [mem_preimage, mem_reProdIm, mem_Icc, rotation_apply]; rfl
  have h3 : MeasurableSet (Icc (-s) (l + s) ×ℂ Icc (-s) s) := (measurableSet_Icc.preimage measurable_re).inter (measurableSet_Icc.preimage measurable_im)
  rw [h2, h1.measure_preimage h3.nullMeasurableSet]
  have h4 : (Icc (-s) (l + s) ×ℂ Icc (-s) s) = Complex.measurableEquivRealProd ⁻¹' (Icc (-s) (l + s) ×ˢ Icc (-s) s) := by
    ext x; simp [mem_reProdIm, Complex.measurableEquivRealProd]; tauto
  rw [h4, Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma measurable_box (A u : ℂ) (l s : ℝ) : MeasurableSet (box A u l s) := by
  have c : Continuous fun x : ℂ => u * (x - A) := by fun_prop
  exact (((isClosed_le continuous_const (continuous_re.comp c)).inter (isClosed_le (continuous_re.comp c) continuous_const)).inter
    ((isClosed_le continuous_const (continuous_im.comp c)).inter (isClosed_le (continuous_im.comp c) continuous_const))).measurableSet

/-- From a point off the box all of the box is on one side. -/
lemma off_box {A u z : ℂ} {l s : ℝ} (hz : z ∉ box A u l s) : ∃ v : ℂ, ∀ x ∈ box A u l s, 0 < (v * (x - z)).re := by
  have hz : (u * (z - A)).re < -s ∨ l + s < (u * (z - A)).re ∨ (u * (z - A)).im < -s ∨ s < (u * (z - A)).im := by
    by_contra! c
    exact hz ⟨⟨c.1, c.2.1⟩, c.2.2.1, c.2.2.2⟩
  have e : ∀ x, u * (x - z) = u * (x - A) - u * (z - A) := fun x => by ring
  rcases hz with h | h | h | h
  · exact ⟨u, fun x hx => by rw [e, sub_re]; linarith [hx.1.1]⟩
  · exact ⟨-u, fun x hx => by rw [neg_mul, neg_re, e, sub_re]; linarith [hx.1.2]⟩
  · exact ⟨-I * u, fun x hx => by rw [mul_assoc, e]; simp only [neg_mul, neg_re, I_mul_re, sub_im]; linarith [hx.2.1]⟩
  · exact ⟨I * u, fun x hx => by rw [mul_assoc, e]; simp only [I_mul_re, sub_im]; linarith [hx.2.2]⟩

/-- A differentiable curve has measure zero. -/
lemma null_curve {f : ℝ → ℂ} (hf : Differentiable ℝ f) : volume (range f) = 0 := by
  have h0 : volume {z : ℂ | z.im = 0} = 0 := by
    have : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by ext x; simp [Complex.measurableEquivRealProd]
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (f := fun z : ℂ => f z.re) (s := {z : ℂ | z.im = 0}) (fun z _ => by
    have := (hf z.re).comp z (Complex.reCLM.differentiableAt (x := z))
    exact this.differentiableWithinAt) h0
  refine measure_mono_null ?_ h1
  rintro _ ⟨t, rfl⟩
  exact ⟨(t : ℂ), by simp, by simp⟩

lemma seg_mem_box {A u : ℂ} {l s : ℝ} {P Q : ℂ} (hP : P ∈ box A u l s) (hQ : Q ∈ box A u l s) (t : 𝕀) : seg P Q t ∈ box A u l s := by
  have := box_convex A u l s hP hQ (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  simpa [seg, real_smul] using this

/-- **Cutting off two nearly straight end pieces of length `≤ s` changes `∫|w|` by at most `4s(ℓ + 2s)`.** -/
theorem cut_ends (hγ : Continuous γ) (hd : ∀ x, HasDerivAt γ (γ' x) x) (h1 : ∀ x, ‖γ' x‖ = 1) {a a' b' b s : ℝ} (ha : a < a') (hm : a' ≤ b') (hb : b' < b) (sa : a' - a ≤ s) (sb : b - b' ≤ s)
    (ca : ∀ x ∈ Icc a a', ‖γ' x - γ' a‖ ≤ 1 / 2) (cb : ∀ x ∈ Icc b' b, ‖γ' x - γ' b'‖ ≤ 1 / 2) :
    windArea (back (arc γ hγ a' b')) ≤ windArea (back (arc γ hγ a b)) + ENNReal.ofReal (2 * ((‖γ b - γ a‖ + 2 * s) * (2 * s))) := by
  set l := ‖γ b - γ a‖ with hl
  have l0 : 0 ≤ l := norm_nonneg _
  have s0 : 0 < s := by linarith
  have lip : ∀ x y, ‖γ x - γ y‖ ≤ |x - y| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (f' := γ') (C := 1) (s := univ) (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => (h1 x).le) convex_univ (mem_univ y) (mem_univ x)
    rwa [one_mul, Real.norm_eq_abs] at this
  -- the direction of the segment
  obtain ⟨u, hu, hl'⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * (γ b - γ a) = l := by
    rcases eq_or_ne (γ b - γ a) 0 with e | e
    · exact ⟨1, norm_one, by rw [hl, e]; simp⟩
    · have n : (‖γ b - γ a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 e
      refine ⟨‖γ b - γ a‖ / (γ b - γ a), by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 e)], by rw [div_mul_cancel₀ _ e]⟩
  set N := box (γ a) u l s with hN
  have nearA : ∀ x ∈ Icc a a', γ x ∈ N := fun x hx => by
    have : ‖u * (γ x - γ a)‖ ≤ s := by rw [norm_mul, hu, one_mul]; exact (lip x a).trans (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    have r := abs_le.1 ((abs_re_le_norm _).trans this)
    have i := abs_le.1 ((abs_im_le_norm _).trans this)
    exact ⟨⟨r.1, by linarith [r.2]⟩, i⟩
  have nearB : ∀ x ∈ Icc b' b, γ x ∈ N := fun x hx => by
    have : ‖u * (γ x - γ b)‖ ≤ s := by rw [norm_mul, hu, one_mul]; exact (lip x b).trans (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])
    have r := abs_le.1 ((abs_re_le_norm _).trans this)
    have i := abs_le.1 ((abs_im_le_norm _).trans this)
    have e : u * (γ x - γ a) = u * (γ x - γ b) + l := by rw [← hl']; ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [e] <;> simp only [add_re, add_im, ofReal_re, ofReal_im] <;> linarith [r.1, r.2, i.1, i.2]
  have mA := nearA a ⟨le_rfl, ha.le⟩
  have mA' := nearA a' ⟨ha.le, le_rfl⟩
  have mB := nearB b ⟨hb.le, le_rfl⟩
  have mB' := nearB b' ⟨le_rfl, hb.le⟩
  -- the end pieces move to one side
  have mono : ∀ p q, p < q → (∀ x ∈ Icc p q, ‖γ' x - γ' p‖ ≤ 1 / 2) → ∃ v : ℂ, StrictMono fun t => (v * arc γ hγ p q t).re := fun p q hpq hc => by
    refine ⟨(starRingEnd ℂ) (γ' p), ?_⟩
    have D : ∀ x, HasDerivAt (fun x => ((starRingEnd ℂ) (γ' p) * γ x).re) ((starRingEnd ℂ) (γ' p) * γ' x).re x := fun x => by
      have := (Complex.reCLM.hasFDerivAt (x := (starRingEnd ℂ) (γ' p) * γ x)).comp_hasDerivAt x ((hd x).const_mul ((starRingEnd ℂ) (γ' p)))
      exact this
    have M : StrictMonoOn (fun x => ((starRingEnd ℂ) (γ' p) * γ x).re) (Icc p q) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc p q) (fun x _ => (D x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [(D x).deriv]
      rw [interior_Icc] at hx
      have e : (starRingEnd ℂ) (γ' p) * γ' x = 1 + (starRingEnd ℂ) (γ' p) * (γ' x - γ' p) := by
        have : (starRingEnd ℂ) (γ' p) * γ' p = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, h1]; norm_num
        linear_combination this
      have := (abs_re_le_norm ((starRingEnd ℂ) (γ' p) * (γ' x - γ' p))).trans ((by rw [norm_mul, RCLike.norm_conj, h1, one_mul] : _ = ‖γ' x - γ' p‖).le.trans (hc x (Ioo_subset_Icc_self hx)))
      rw [e, add_re, one_re]; linarith [(abs_le.1 this).1]
    intro t t' h
    have h : (t : ℝ) < t' := h
    exact M ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩ ⟨by nlinarith [t'.2.1, t'.2.2], by nlinarith [t'.2.1, t'.2.2]⟩ (by nlinarith)
  obtain ⟨va, Ma⟩ := mono a a' ha ca
  obtain ⟨vb, Mb⟩ := mono b' b hb cb
  -- the bound at almost every point
  have dseg : ∀ P Q : ℂ, volume (range fun t : ℝ => (1 - (t : ℂ)) * P + (t : ℂ) * Q) = 0 := fun P Q => null_curve fun t => by
    have : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
    exact (((this.const_sub 1).mul_const P).add (this.mul_const Q)).differentiableAt
  have ae : ∀ᵐ z, ‖(wind (back (arc γ hγ a' b')) z : ℝ)‖ₑ ≤ ‖(wind (back (arc γ hγ a b)) z : ℝ)‖ₑ + N.indicator (fun _ => ENNReal.ofReal 2) z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_curve fun x => (hd x).differentiableAt), measure_eq_zero_iff_ae_notMem.1 (dseg (γ b) (γ a)), measure_eq_zero_iff_ae_notMem.1 (dseg (γ b') (γ a'))] with z z1 z2 z3
    have n1 : ∀ p q t, arc γ hγ p q t ≠ z := fun p q t h => z1 ⟨_, h⟩
    have n2 : ∀ t, seg (γ b) (γ a) t ≠ z := fun t h => z2 ⟨_, h⟩
    have n3 : ∀ t, seg (γ b') (γ a') t ≠ z := fun t h => z3 ⟨_, h⟩
    have W := wind_sub hγ ha.le hm hb.le (by linarith) (n1 a b) n2 n3
    set w := wind (back (arc γ hγ a b)) z
    set w' := wind (back (arc γ hγ a' b')) z
    have pp := Real.pi_pos
    by_cases hz : z ∈ N
    · rw [indicator_of_mem hz]
      have i := congrArg im W
      have li : (((w : ℂ) - w') * (2 * Real.pi * I)).im = ((w : ℝ) - w') * (2 * Real.pi) := by simp
      rw [li, sub_im, add_im, add_im] at i
      have b1 := abs_le.1 (delta_mono Ma (n1 a a'))
      have b2 := abs_le.1 (delta_mono Mb (n1 b' b))
      have b3 := abs_lt.1 (delta_seg n2)
      have b4 := abs_lt.1 (delta_seg n3)
      have u1 : (w : ℝ) - w' < 3 := by
        by_contra! c; nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 2 * Real.pi)]
      have u2 : -3 < (w : ℝ) - w' := by
        by_contra! c; nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 2 * Real.pi)]
      have u1' : w - w' < 3 := by exact_mod_cast u1
      have u2' : -3 < w - w' := by exact_mod_cast u2
      have v1 : (w : ℝ) - w' ≤ 2 := by exact_mod_cast (by omega : w - w' ≤ 2)
      have v2 : -2 ≤ (w : ℝ) - w' := by exact_mod_cast (by omega : -2 ≤ w - w')
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_sub_abs_le_abs_sub (w' : ℝ) w
      have t : |(w' : ℝ) - w| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · rw [indicator_of_notMem hz, add_zero]
      obtain ⟨v, hv⟩ := off_box hz
      rw [delta_half (v := v) fun t => by obtain ⟨x, hx, e⟩ := arc_mem (hγ := hγ) ha.le t; rw [e]; exact hv _ (nearA x hx),
        delta_half (v := v) fun t => by obtain ⟨x, hx, e⟩ := arc_mem (hγ := hγ) hb.le t; rw [e]; exact hv _ (nearB x hx),
        delta_half (v := v) fun t => hv _ (seg_mem_box mB mA t), delta_half (v := v) fun t => hv _ (seg_mem_box mB' mA' t)] at W
      have z0 : ∀ P Q, seg P Q 0 = P := fun P Q => by simp [seg]
      have o1 : ∀ P Q, seg P Q 1 = Q := fun P Q => by simp [seg]
      simp only [arc_zero, arc_one, z0, o1] at W
      have : ((w : ℂ) - w') * (2 * Real.pi * I) = 0 := by rw [W]; ring
      rcases mul_eq_zero.1 this with h | h
      · have : w = w' := by exact_mod_cast sub_eq_zero.1 h
        rw [this]
      · exact absurd h Complex.two_pi_I_ne_zero
  calc windArea (back (arc γ hγ a' b')) ≤ ∫⁻ z, (‖(wind (back (arc γ hγ a b)) z : ℝ)‖ₑ + N.indicator (fun _ => ENNReal.ofReal 2) z) := lintegral_mono_ae ae
    _ = windArea (back (arc γ hγ a b)) + ∫⁻ z, N.indicator (fun _ => ENNReal.ofReal 2) z := lintegral_add_right _ (measurable_const.indicator (measurable_box _ _ _ _))
    _ = _ := by rw [lintegral_indicator_const (measurable_box _ _ _ _), volume_box hu l0 s0.le, ← ENNReal.ofReal_mul (by norm_num)]

/-! ## 4. The price of a turn for an arc alone -/

/-- `lines_close` of ParW343 for a curve that is simple on `[a, b]` only, at places at arc length `≥ ρ` from the ends. -/
lemma lines_close_on {ρ η a b : ℝ} (hd : ∀ x, HasDerivAt γ (γ' x) x) (ha : ∀ x, γ' x = exp (Θ x * I)) (inj : InjOn γ (Icc a b)) (hρ : 0 < ρ) (hη : 0 ≤ η) {p q : ℝ} (mp : p ∈ Icc (a + ρ) (b - ρ)) (mq : q ∈ Icc (a + ρ) (b - ρ))
    (hp : StraightAt ρ η γ' p) (hq : StraightAt ρ η γ' q) : |Real.sin (Θ p - Θ q)| ≤ 2 * η + ‖γ p - γ q‖ / ρ := by
  by_contra! h
  obtain ⟨s, t, hs, ht, e⟩ := strands_meet hρ hη hd ha hp hq h
  have s' := abs_le.1 hs
  have t' := abs_le.1 ht
  have hn := inj ⟨by linarith [mp.1], by linarith [mp.2]⟩ ⟨by linarith [mq.1], by linarith [mq.2]⟩ e
  have a := hp (p + s) (by rwa [add_sub_cancel_left])
  have b := hq (q + t) (by rwa [add_sub_cancel_left])
  rw [← hn] at b
  have c := abs_sin_le (Θ p) (Θ q)
  rw [← ha, ← ha, show γ' p - γ' q = (γ' (p + s) - γ' q) - (γ' (p + s) - γ' p) by ring] at c
  have : 0 ≤ ‖γ p - γ q‖ / ρ := by positivity
  linarith [norm_sub_le (γ' (p + s) - γ' q) (γ' (p + s) - γ' p)]

/-- Where the tangent changes by at most `1/16`, its angle changes by at most `1/8`. -/
lemma small_turn {x y : ℝ} (hxy : x ≤ y) (hc : ContinuousOn Θ (Icc x y)) (h : ∀ t ∈ Icc x y, ‖exp (Θ t * I) - exp (Θ x * I)‖ ≤ 1 / 16) : |Θ y - Θ x| ≤ 1 / 8 := by
  by_contra! c
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hxy ((hc.sub continuousOn_const).abs (f := fun t => Θ t - Θ x)) (show (1 / 8 : ℝ) ∈ _ from ⟨by simp, c.le⟩)
  have h1 := (abs_sin_le (Θ t) (Θ x)).trans (h t ht)
  have h2 : |Real.sin (Θ t - Θ x)| = Real.sin (1 / 8) := by
    have e : |Θ t - Θ x| = 1 / 8 := e
    have p : 0 < Real.sin (1 / 8) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    rcases (abs_eq (by norm_num)).1 e with e | e
    · rw [e, abs_of_pos p]
    · rw [e, Real.sin_neg, abs_neg, abs_of_pos p]
  have h3 := Real.sin_gt_sub_cube (x := 1 / 8) (by norm_num)
  rw [h2] at h1
  norm_num at h1 h3
  linarith

/-- The theorem for an arc whose parametrisation is prolonged beyond `[a, b]` in some way as a `C¹` curve (the prolonged curve may cross everything; nothing is asked of it). -/
theorem free_aux (hγ : Continuous γ) (hd : ∀ x, HasDerivAt γ (γ' x) x) (hA : ∀ x, γ' x = exp (Θ x * I)) (hΘ : Continuous Θ) {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (inj : InjOn γ (Icc a b))
    (curv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖γ' x - γ' y‖ ≤ |x - y| / R) {W : ℝ} (W0 : 0 ≤ W) (hW : windArea (back (arc γ hγ a b)) ≤ ENNReal.ofReal W) :
    |Θ b - Θ a| ≤ 14747122 + 117976960 * ‖γ b - γ a‖ / R + 471859200 * W / R ^ 2 := by
  have l0 : 0 ≤ ‖γ b - γ a‖ := norm_nonneg _
  have q1 : 0 ≤ 117976960 * ‖γ b - γ a‖ / R := by positivity
  have q2 : 0 ≤ 471859200 * W / R ^ 2 := by positivity
  have h1 : ∀ x, ‖γ' x‖ = 1 := fun x => by rw [hA, norm_exp_ofReal_mul_I]
  have near : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| ≤ R / 16 → ‖γ' x - γ' y‖ ≤ 1 / 16 := fun x hx y hy h => (curv x hx y hy).trans (by rw [div_le_iff₀ hR]; linarith)
  have turn : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ R / 16 → |Θ y - Θ x| ≤ 1 / 8 := fun x y h1 h2 h3 h4 => small_turn h2 hΘ.continuousOn fun t ht => by
    rw [← hA, ← hA]
    exact near t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x ⟨h1, by linarith⟩ (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  rcases le_or_gt (b - a) (R / 8) with c | c
  · have t1 := abs_le.1 (turn a ((a + b) / 2) le_rfl (by linarith) (by linarith) (by linarith))
    have t2 := abs_le.1 (turn ((a + b) / 2) b (by linarith) (by linarith) le_rfl (by linarith))
    exact abs_le.2 ⟨by linarith [t1.1, t2.1], by linarith [t1.2, t2.2]⟩
  set a' := a + R / 16 with ha'
  set b' := b - R / 16 with hb'
  have t1 := abs_le.1 (turn a a' le_rfl (by linarith) (by linarith) (by linarith))
  have t2 := abs_le.1 (turn b' b (by linarith) (by linarith) le_rfl (by linarith))
  -- the area
  have cut := cut_ends hγ hd h1 (a := a) (a' := a') (b' := b') (b := b) (s := R / 16) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun x hx => (near x ⟨hx.1, by linarith [hx.2]⟩ a ⟨le_rfl, hab⟩ (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])).trans (by norm_num))
    (fun x hx => (near x ⟨by linarith [hx.1], hx.2⟩ b' ⟨by linarith, by linarith⟩ (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])).trans (by norm_num))
  set l := ‖γ b - γ a‖ with hl
  set W' := W + 2 * ((l + 2 * (R / 16)) * (2 * (R / 16))) with hW'
  have W'0 : 0 ≤ W' := by positivity
  have area : windArea (back (arc γ hγ a' b')) ≤ ENNReal.ofReal W' := by
    rw [hW', ENNReal.ofReal_add W0 (by positivity)]
    exact cut.trans (add_le_add_left hW _)
  -- the distance of the new ends
  have lip : ∀ x y, ‖γ x - γ y‖ ≤ |x - y| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (f' := γ') (C := 1) (s := univ) (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => (h1 x).le) convex_univ (mem_univ y) (mem_univ x)
    rwa [one_mul, Real.norm_eq_abs] at this
  have ends : ‖γ b' - γ a'‖ ≤ l + R / 8 := by
    have e1 := lip b' b
    have e2 := lip a a'
    rw [abs_of_nonpos (by linarith)] at e1 e2
    rw [show γ b' - γ a' = (γ b' - γ b) + (γ b - γ a) + (γ a - γ a') by ring]
    linarith [norm_add₃_le (a := γ b' - γ b) (b := γ b - γ a) (c := γ a - γ a')]
  -- the arc without its ends
  let ℓ : 𝕀 → ℝ := fun t => (1 - (t : ℝ)) * a' + t * b'
  have hab' : a' ≤ b' := by linarith
  have hℓ : ∀ t, ℓ t ∈ Icc a' b' := fun t => ⟨by simp only [ℓ]; nlinarith [t.2.1, t.2.2], by simp only [ℓ]; nlinarith [t.2.1, t.2.2]⟩
  have st : ∀ p ∈ Icc a' b', StraightAt (R / 16) (1 / 16) γ' p := fun p hp x hx => by
    have := abs_le.1 hx
    exact near x ⟨by linarith [hp.1], by linarith [hp.2]⟩ p ⟨by linarith [hp.1], by linarith [hp.2]⟩ hx
  have key := arc_price (β := arc γ hγ a' b') (ψ := fun t => 2 * Θ (ℓ t)) (by fun_prop) (δ := R / 640) (by positivity) (fun s t hst => by
    refine (ang_double _ _).trans ?_
    have h1 := lines_close_on hd hA inj (by positivity : 0 < R / 16) (by norm_num : (0 : ℝ) ≤ 1 / 16) (hℓ s) (hℓ t) (st _ (hℓ s)) (st _ (hℓ t))
    have h2 : ‖γ (ℓ s) - γ (ℓ t)‖ / (R / 16) ≤ 1 / 8 := by
      have hst : ‖γ (ℓ s) - γ (ℓ t)‖ ≤ 5 * (R / 640) := hst
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [Real.pi_lt_four, Real.pi_pos]) W'0 area
  have e0 : ℓ 0 = a' := by simp [ℓ]
  have e1 : ℓ 1 = b' := by simp [ℓ]
  simp only [e0, e1, arc_zero, arc_one] at key
  rw [← mul_sub, abs_mul, abs_two] at key
  have r1 : 38 * ‖γ b' - γ a'‖ / (R / 640) ≤ 24320 * l / R + 3040 := by
    rw [div_le_iff₀ (by positivity), show (24320 * l / R + 3040) * (R / 640) = 38 * (l + R / 8) by field_simp; ring]; linarith
  have r2 : 2304 * W' / (R / 640) ^ 2 = 943718400 * W / R ^ 2 + 235929600 * l / R + 29491200 := by
    rw [hW']; field_simp; ring
  have r3 : 24320 * l / R + 235929600 * l / R = 2 * (117976960 * l / R) - 0 := by ring
  have r4 : 943718400 * W / R ^ 2 = 2 * (471859200 * W / R ^ 2) := by ring
  have m : |Θ b' - Θ a'| ≤ 14747121.5 + 117976960 * l / R + 471859200 * W / R ^ 2 := by
    rw [r2] at key; norm_num; linarith
  have m := abs_le.1 m
  exact abs_le.2 ⟨by linarith [t1.1, t2.1, m.1], by linarith [t1.2, t2.2, m.2]⟩

/-- **A free simple arc** `β = γ|[a, b]` of class `C¹`, parametrised by arc length, with radius of curvature `≥ R` (its unit tangent `γ' = e^{iΘ}` is `1/R`-Lipschitz). All conditions are on `[a, b]` only. -/
structure FreeArc (γ γ' : ℝ → ℂ) (Θ : ℝ → ℝ) (a b R : ℝ) : Prop where
  le : a ≤ b
  deriv : ∀ x ∈ Icc a b, HasDerivWithinAt γ (γ' x) (Icc a b) x
  angle : ∀ x ∈ Icc a b, γ' x = exp (Θ x * I)
  angle_cont : ContinuousOn Θ (Icc a b)
  inj : InjOn γ (Icc a b)
  curv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖γ' x - γ' y‖ ≤ |x - y| / R

variable {a b R : ℝ}

/-- The arc as a path on the unit interval. -/
def FreeArc.path (F : FreeArc γ γ' Θ a b R) : C(𝕀, ℂ) := ⟨fun t => γ ((1 - (t : ℝ)) * a + t * b), by
  have h : ContinuousOn γ (Icc a b) := fun x hx => (F.deriv x hx).continuousWithinAt
  exact h.comp_continuous (by fun_prop) fun t => ⟨by nlinarith [t.2.1, t.2.2, F.le], by nlinarith [t.2.1, t.2.2, F.le]⟩⟩

/-- **THEOREM C, with constants: the price of a turn for an arc alone.** Let `β` be a simple arc of class `C¹` with radius of curvature `≥ R`, of any length, `ℓ` the distance of its ends, `w` the winding number of the loop
"`β`, then the segment back to its start", `∫|w| dA ≤ W`. Then the tangent turns along `β` by at most `14747122 + 117976960·ℓ/R + 471859200·W/R²`. Nothing is assumed beyond the ends of `β`. -/
theorem FreeArc.price (F : FreeArc γ γ' Θ a b R) (hR : 0 < R) {W : ℝ} (W0 : 0 ≤ W) (hW : windArea (back F.path) ≤ ENNReal.ofReal W) :
    |Θ b - Θ a| ≤ 14747122 + 117976960 * ‖γ b - γ a‖ / R + 471859200 * W / R ^ 2 := by
  rcases F.le.eq_or_lt with rfl | hab
  · simp only [sub_self, abs_zero, norm_zero]; positivity
  -- prolong the parametrisation by straight rays
  let Θ₁ : ℝ → ℝ := IccExtend F.le ((Icc a b).domRestrict Θ)
  have c₁ : Continuous Θ₁ := (continuousOn_iff_continuous_domRestrict.1 F.angle_cont).Icc_extend'
  have e₁ : ∀ x ∈ Icc a b, Θ₁ x = Θ x := fun x hx => IccExtend_of_mem _ _ hx
  let g' : ℝ → ℂ := fun x => exp (Θ₁ x * I)
  have cg' : Continuous g' := by fun_prop
  let g : ℝ → ℂ := fun x => γ a + ∫ t in a..x, g' t
  have dg : ∀ x, HasDerivAt g (g' x) x := fun x => (intervalIntegral.integral_hasDerivAt_right (cg'.intervalIntegrable _ _) (cg'.stronglyMeasurableAtFilter _ _) cg'.continuousAt).const_add _
  have eg' : ∀ x ∈ Icc a b, g' x = γ' x := fun x hx => by simp only [g']; rw [e₁ x hx, F.angle x hx]
  have eg : ∀ x ∈ Icc a b, g x = γ x := eq_of_derivWithin_eq (fun x _ => (dg x).differentiableAt.differentiableWithinAt) (fun x hx => (F.deriv x hx).differentiableWithinAt)
    (fun x hx => by
      have hx' := Ico_subset_Icc_self hx
      have U := uniqueDiffOn_Icc hab x hx'
      rw [(dg x).hasDerivWithinAt.derivWithin U, (F.deriv x hx').derivWithin U, eg' x hx']) (by simp [g])
  have ma : a ∈ Icc a b := ⟨le_rfl, F.le⟩
  have mb : b ∈ Icc a b := ⟨F.le, le_rfl⟩
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (dg x).continuousAt
  have p : arc g cg a b = F.path := by
    ext t : 1
    exact eg _ ⟨by nlinarith [t.2.1, t.2.2, F.le], by nlinarith [t.2.1, t.2.2, F.le]⟩
  have key := free_aux cg dg (fun _ => rfl) c₁ F.le hR (F.inj.congr fun x hx => (eg x hx).symm) (fun x hx y hy => by rw [eg' x hx, eg' y hy]; exact F.curv x hx y hy) W0 (by rw [p]; exact hW)
  rwa [e₁ a ma, e₁ b mb, eg a ma, eg b mb] at key

/-- The same without `W`, as an inequality in `[0, ∞]`: `|turning| ≤ C(1 + ℓ/R + ∫|w| dA/R²)`, `C = 471859200`. -/
theorem FreeArc.theorem_C (F : FreeArc γ γ' Θ a b R) (hR : 0 < R) :
    ENNReal.ofReal |Θ b - Θ a| ≤ 471859200 * (1 + ENNReal.ofReal (‖γ b - γ a‖ / R) + windArea (back F.path) / ENNReal.ofReal (R ^ 2)) := by
  rcases eq_or_ne (windArea (back F.path)) ⊤ with h | h
  · rw [h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top, ENNReal.mul_top (by norm_num)]; exact le_top
  set W := (windArea (back F.path)).toReal with hW
  have W0 : 0 ≤ W := ENNReal.toReal_nonneg
  have e : windArea (back F.path) = ENNReal.ofReal W := (ENNReal.ofReal_toReal h).symm
  have key := F.price hR W0 e.le
  have l0 : 0 ≤ ‖γ b - γ a‖ / R := by positivity
  have w0 : 0 ≤ W / R ^ 2 := by positivity
  rw [e, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one l0, ← ENNReal.ofReal_add (by linarith) w0,
    show (471859200 : ENNReal) = ENNReal.ofReal 471859200 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (key.trans ?_)
  rw [mul_div_assoc, mul_div_assoc]
  linarith

end Gap.ParW345

