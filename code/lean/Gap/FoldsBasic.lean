import BrouwerExt.Brouwer_product

/-!
# The theorem of Poincaré and Miranda, and four small lemmas

What the files `ParW366` to `ParW372` use besides Mathlib.

* `Miranda`: the theorem of Poincaré and Miranda for boxes of `ℝⁿ`, from Brouwer's fixed point theorem. The
  latter is proved in the directory `BrouwerExt`, which is the work of others; see `BrouwerExt/VENDORED.md`.
* `Basic`: a continuous function without zeros on a simply connected space has a continuous logarithm.
* `Basic`: the definition of a square.
* `Basic`: small steps along a vector field on a compact set.
-/

namespace Gap.Miranda

open Set Filter Topology Real

/-! ## The theorem of Poincaré and Miranda -/

/-- **Poincaré–Miranda theorem** on a box of `ℝⁿ` (closed sign conditions). Classical; equivalent to Brouwer's
fixed point theorem; not in Mathlib (Mathlib has no Brouwer theorem in dimension `> 1`). -/
def PoincareMiranda (n : ℕ) : Prop :=
  ∀ lo hi : Fin n → ℝ, lo ≤ hi → ∀ F : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn F (Icc lo hi) →
    (∀ x ∈ Icc lo hi, ∀ i, x i = lo i → F x i ≤ 0) → (∀ x ∈ Icc lo hi, ∀ i, x i = hi i → 0 ≤ F x i) →
    ∃ x ∈ Icc lo hi, F x = 0

/-- **Brouwer's fixed point theorem for boxes** of `ℝⁿ`. Not in Mathlib for `n > 1`. (Proved in Lean for the
standard simplex in every dimension by Lyu–Li, arXiv 2607.05987, for other versions of Lean and Mathlib. The proof used here
is in `BrouwerExt`.) -/
def BrouwerBox (n : ℕ) : Prop :=
  ∀ lo hi : Fin n → ℝ, lo ≤ hi → ∀ f : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn f (Icc lo hi) →
    MapsTo f (Icc lo hi) (Icc lo hi) → ∃ x ∈ Icc lo hi, f x = x

/-- Coordinatewise clamp to the box. -/
noncomputable def clampBox {n : ℕ} (lo hi v : Fin n → ℝ) : Fin n → ℝ := fun i => max (lo i) (min (hi i) (v i))

lemma clampBox_mem {n : ℕ} {lo hi : Fin n → ℝ} (h : lo ≤ hi) (v : Fin n → ℝ) : clampBox lo hi v ∈ Icc lo hi :=
  ⟨fun _ => le_max_left _ _, fun i => max_le (h i) (min_le_left _ _)⟩

/-- **Poincaré–Miranda from Brouwer** (the standard argument: a fixed point of `x ↦ clamp(x − F x)` is a zero). -/
theorem poincareMiranda_of_brouwer {n : ℕ} (hB : BrouwerBox n) : PoincareMiranda n := by
  intro lo hi hlh F hF hlo hhi
  have hc : ContinuousOn (fun x => clampBox lo hi (fun i => x i - F x i)) (Icc lo hi) := by
    refine continuousOn_pi.2 fun i => ?_
    unfold clampBox
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
      ((continuous_apply i).continuousOn.sub ((continuous_apply i).comp_continuousOn hF))
  obtain ⟨x, hx, hfx⟩ := hB lo hi hlh _ hc (fun x _ => clampBox_mem hlh _)
  refine ⟨x, hx, funext fun i => ?_⟩
  show F x i = 0
  have hfi := congrFun hfx i
  simp only [clampBox] at hfi
  have h1 := hx.1 i
  have h2 := hx.2 i
  rcases eq_or_lt_of_le h1 with e1 | l1
  · -- `x i = lo i`: `F ≤ 0` there, and the clamp gives `F ≥ 0` unless also `x i = hi i`
    have hle := hlo x hx i e1.symm
    rcases eq_or_lt_of_le h2 with e2 | l2
    · exact le_antisymm hle (hhi x hx i e2)
    · by_contra hne
      have hneg : F x i < 0 := lt_of_le_of_ne hle hne
      have : min (hi i) (x i - F x i) > lo i := lt_min (lt_of_le_of_lt h1 l2) (by linarith)
      rw [max_eq_right this.le] at hfi
      rcases min_choice (hi i) (x i - F x i) with h | h <;> rw [h] at hfi <;> linarith
  · rcases eq_or_lt_of_le h2 with e2 | l2
    · have hge := hhi x hx i e2
      by_contra hne
      have hpos : 0 < F x i := lt_of_le_of_ne hge (Ne.symm hne)
      have hm : min (hi i) (x i - F x i) = x i - F x i := min_eq_right (by linarith)
      rw [hm] at hfi
      rcases max_choice (lo i) (x i - F x i) with h | h <;> rw [h] at hfi <;> linarith
    · -- interior coordinate
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : min (hi i) (x i - F x i) = hi i ∨ min (hi i) (x i - F x i) = x i - F x i := min_choice _ _
        rcases this with h | h <;> rw [h] at hfi
        · rw [max_eq_right (h1.trans h2)] at hfi; linarith
        · rw [max_eq_right (by linarith)] at hfi; linarith
      · have hm : min (hi i) (x i - F x i) = x i - F x i := min_eq_right (by linarith)
        rw [hm] at hfi
        rcases max_choice (lo i) (x i - F x i) with h | h <;> rw [h] at hfi <;> linarith

end Gap.Miranda

namespace Gap.Miranda

open Set Filter Topology Real
open Gametheory (finiteSimplex)

/-! ## Part A: Brouwer's fixed point theorem for boxes, every dimension -/

/-- Clamp to `[0, 1]`. -/
noncomputable def cl01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma cl01_mem (t : ℝ) : 0 ≤ cl01 t ∧ cl01 t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cl01_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : cl01 t = t := by
  unfold cl01; rw [min_eq_right h1, max_eq_right h0]

lemma continuous_cl01 : Continuous cl01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The two-point weight vector `(t, 1 − t)` of a clamped `t`. -/
noncomputable def w2 (t : ℝ) : Fin 2 → ℝ := ![cl01 t, 1 - cl01 t]

lemma w2_mem (t : ℝ) : w2 t ∈ finiteSimplex ℝ (Fin 2) := by
  have h := cl01_mem t
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [w2] <;> linarith [h.1, h.2]
  · simp [w2, Fin.sum_univ_two]

/-- The constant cardinality function `2` (each factor is a 1-simplex). -/
def card2 (n : ℕ) : Fin n → ℕ+ := fun _ => 2

/-- Encoding of `ℝⁿ` into the product of 1-simplices (continuous everywhere). -/
noncomputable def enc {n : ℕ} (lo hi : Fin n → ℝ) (x : Fin n → ℝ) : ProductSimplices (card2 n) :=
  fun i => ⟨w2 ((x i - lo i) / (hi i - lo i)), w2_mem _⟩

/-- Decoding: first weight of each factor, clamped and rescaled into the box. -/
noncomputable def dec {n : ℕ} (lo hi : Fin n → ℝ) (y : ProductSimplices (card2 n)) : Fin n → ℝ :=
  fun i => lo i + (hi i - lo i) * cl01 ((y i).1 (0 : Fin 2))

lemma continuous_enc {n : ℕ} (lo hi : Fin n → ℝ) : Continuous (enc lo hi) := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  have ht : Continuous fun x : Fin n → ℝ => cl01 ((x i - lo i) / (hi i - lo i)) :=
    continuous_cl01.comp (((continuous_apply i).sub continuous_const).div_const _)
  show Continuous fun x : Fin n → ℝ => (![cl01 ((x i - lo i) / (hi i - lo i)),
    1 - cl01 ((x i - lo i) / (hi i - lo i))] : Fin 2 → ℝ)
  refine continuous_pi fun j => ?_
  fin_cases j
  · simpa using ht
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact continuous_const.sub ht

lemma continuous_dec {n : ℕ} (lo hi : Fin n → ℝ) : Continuous (dec lo hi) := by
  refine continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_cl01.comp ?_))
  have h1 : Continuous fun y : ProductSimplices (card2 n) => y i := continuous_apply i
  have h2 : Continuous fun y : ProductSimplices (card2 n) => ((y i).1 : Fin 2 → ℝ) :=
    continuous_subtype_val.comp h1
  exact (continuous_apply (0 : Fin 2)).comp h2

lemma dec_mem {n : ℕ} {lo hi : Fin n → ℝ} (hlh : lo ≤ hi) (y : ProductSimplices (card2 n)) :
    dec lo hi y ∈ Icc lo hi := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp only [dec] <;>
    have h := cl01_mem ((y i).1 (0 : Fin 2)) <;> have hd : 0 ≤ hi i - lo i := sub_nonneg.2 (hlh i)
  · nlinarith
  · nlinarith

lemma dec_enc {n : ℕ} {lo hi x : Fin n → ℝ} (hx : x ∈ Icc lo hi) : dec lo hi (enc lo hi x) = x := by
  funext i
  have hfst : ((enc lo hi x) i).1 (0 : Fin 2) = cl01 ((x i - lo i) / (hi i - lo i)) := by
    simp [enc, w2]
  simp only [dec, hfst]
  have h1 := hx.1 i
  have h2 := hx.2 i
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · rw [← he, sub_self, zero_mul, add_zero]; linarith
  · have hd : 0 < hi i - lo i := sub_pos.2 hlt
    have q0 : 0 ≤ (x i - lo i) / (hi i - lo i) := div_nonneg (by linarith) hd.le
    have q1 : (x i - lo i) / (hi i - lo i) ≤ 1 := (div_le_one hd).2 (by linarith)
    rw [cl01_of_mem (cl01_mem _).1 (cl01_mem _).2, cl01_of_mem q0 q1, mul_div_cancel₀ _ hd.ne']
    ring

/-- **Brouwer's fixed point theorem for boxes of `ℝⁿ`, every `n`**. -/
theorem brouwerBox (n : ℕ) : BrouwerBox n := by
  intro lo hi hlh f hf hmaps
  rcases n with _ | m
  · exact ⟨lo, ⟨le_rfl, hlh⟩, funext fun i => i.elim0⟩
  · have hc : Continuous (enc lo hi ∘ f ∘ dec lo hi) :=
      (continuous_enc lo hi).comp (hf.comp_continuous (continuous_dec lo hi) (dec_mem hlh))
    obtain ⟨y, hy⟩ := Brouwer_Product (card2 (m + 1)) _ hc
    refine ⟨dec lo hi y, dec_mem hlh y, ?_⟩
    have hfx : f (dec lo hi y) ∈ Icc lo hi := hmaps (dec_mem hlh y)
    calc f (dec lo hi y) = dec lo hi (enc lo hi (f (dec lo hi y))) := (dec_enc hfx).symm
      _ = dec lo hi y := congrArg (dec lo hi) hy

theorem poincareMiranda (n : ℕ) : PoincareMiranda n := poincareMiranda_of_brouwer (brouwerBox n)

end Gap.Miranda

namespace Gap.Basic

open MeasureTheory Set Filter Topology Complex Metric

/-- A continuous map without zeros on a simply connected space has a continuous logarithm. -/
lemma exists_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ L : X → ℂ, Continuous L ∧ ∀ x, exp (L x) = f x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts (A := X) ⟨fun x => ⟨f x, h0 x⟩, by fun_prop⟩ x₀ (log (f x₀)) (Subtype.ext (exp_log (h0 x₀)))
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

end Gap.Basic

namespace Gap.Basic

open Set Filter Topology

/-- `A, B, C, D` is a square, counterclockwise. -/
def IsSquare (A B C D : ℂ) : Prop := A ≠ B ∧ D - A = Complex.I * (B - A) ∧ C - B = Complex.I * (B - A)

end Gap.Basic

namespace Gap.Basic

open Set Filter Topology Complex Metric MeasureTheory

/-- **One small step lowers `F` by a fixed amount** on a compact set on which the field `V` descends. `G z v` is the derivative of `F` at `z` in the direction `v`. -/
lemma small_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {G : E → E → ℝ} {V : E → E} {K : Set E} (cG : Continuous fun p : E × E => G p.1 p.2) (cV : ContinuousOn V K)
    (dF : ∀ z v : E, ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (z + s • v)) (G (z + s • v) v) s) (hK : IsCompact K) (desc : ∀ z ∈ K, G z (V z) < 0) :
    ∃ τ₀ > 0, ∃ m > 0, ∀ z ∈ K, ∀ τ ∈ Icc (0 : ℝ) τ₀, F (z + τ • V z) ≤ F z - m * τ := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, 1, one_pos, by simp⟩
  have c0 : ContinuousOn (fun z => G z (V z)) K := cG.comp_continuousOn (continuousOn_id.prodMk cV)
  obtain ⟨z₀, h₀, mx⟩ := hK.exists_isMaxOn ne c0
  have m0 := desc z₀ h₀
  -- on `K × [0, 1]` the derivative along the step is uniformly continuous
  have cH : ContinuousOn (fun p : E × ℝ => G (p.1 + p.2 • V p.1) (V p.1)) (K ×ˢ Icc 0 1) := by
    have cV' : ContinuousOn (fun p : E × ℝ => V p.1) (K ×ˢ Icc 0 1) := cV.comp continuousOn_fst fun p hp => hp.1
    exact cG.comp_continuousOn ((continuousOn_fst.add (continuousOn_snd.smul cV')).prodMk cV')
  have uc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous cH
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 uc (-G z₀ (V z₀) / 2) (by linarith)
  refine ⟨min 1 (δ / 2), by positivity, -G z₀ (V z₀) / 2, by linarith, fun z hz τ hτ => ?_⟩
  have bd : ∀ s ∈ Icc (0 : ℝ) τ, G (z + s • V z) (V z) ≤ G z₀ (V z₀) / 2 := fun s hs => by
    have s1 : s ≤ min 1 (δ / 2) := hs.2.trans hτ.2
    have h := hδ (z, s) ⟨hz, hs.1, s1.trans (min_le_left _ _)⟩ (z, 0) ⟨hz, le_rfl, zero_le_one⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact max_lt δ0 (by linarith [s1.trans (min_le_right _ _)]))
    simp only [zero_smul, add_zero, Real.dist_eq] at h
    have := mx hz
    simp only [mem_ofPred_eq] at this
    linarith [(abs_lt.1 h).2]
  have mv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 τ) (f := fun s : ℝ => F (z + s • V z)) (C := G z₀ (V z₀) / 2) (fun s _ => (dF z (V z) s).continuousAt.continuousWithinAt)
    (fun s _ => (dF z (V z) s).differentiableAt.differentiableWithinAt) (fun s hs => by rw [(dF z (V z) s).deriv]; exact bd s (interior_subset hs)) 0 ⟨le_rfl, hτ.1⟩ τ ⟨hτ.1, le_rfl⟩ hτ.1
  simp only [zero_smul, add_zero, sub_zero] at mv
  linarith

/-- **A small step changes `F` by little,** uniformly on a compact set. -/
lemma small_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {V : E → E} {Q : Set E} (cF : Continuous F) (cV : ContinuousOn V Q) (hQ : IsCompact Q) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ τ₀ > 0, ∀ z ∈ Q, ∀ τ ∈ Icc (0 : ℝ) τ₀, |F (z + τ • V z) - F z| < ε := by
  have cH : ContinuousOn (fun p : E × ℝ => F (p.1 + p.2 • V p.1)) (Q ×ˢ Icc 0 1) :=
    cF.comp_continuousOn (continuousOn_fst.add (continuousOn_snd.smul (cV.comp continuousOn_fst fun p hp => hp.1)))
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 ((hQ.prod isCompact_Icc).uniformContinuousOn_of_continuous cH) ε ε0
  refine ⟨min 1 (δ / 2), by positivity, fun z hz τ hτ => ?_⟩
  have h := hδ (z, τ) ⟨hz, hτ.1, hτ.2.trans (min_le_left _ _)⟩ (z, 0) ⟨hz, le_rfl, zero_le_one⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    exact max_lt δ0 (by linarith [hτ.2.trans (min_le_right _ _)]))
  simpa [Real.dist_eq] using h

end Gap.Basic
