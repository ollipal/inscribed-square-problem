import Mathlib
import BrouwerExt.Brouwer_product
import BrouwerExt.Simplex
import Gap.Round40
import Gap.Round41

/-!
# Round42: Brouwer's theorem for boxes, in every dimension

* **`brouwerBox`**: a continuous map of a closed box `Icc lo hi ⊆ ℝⁿ` (`lo ≤ hi`) to itself has a fixed point. It follows from the theorem for products of simplices in the directory `BrouwerExt`, which is the work of others; see `BrouwerExt/VENDORED.md`. `enc`, `dec`: the box as a product of 1-simplices.
* `poincareMiranda`, `cubePartition`: the statements of `Round40` and `Round41`, for every `n`.
-/

namespace Gap.Round42

open Set Filter Topology Real Round40 Round41
open Gametheory (finiteSimplex)

/-! ## Brouwer's fixed point theorem for boxes, every dimension -/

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

theorem cubePartition (n : ℕ) : CubePartition n := cubePartition_of_brouwer (brouwerBox n)

end Gap.Round42
