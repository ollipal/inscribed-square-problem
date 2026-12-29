import Mathlib
import Gap.Ext

/-!
# Round40: the theorem of Poincaré and Miranda from Brouwer's fixed point theorem

* `PoincareMiranda n`: let `F` be continuous on a box of `ℝⁿ`, with the component `F_i` `≤ 0` on the face `x_i = lo_i` and `≥ 0` on the face `x_i = hi_i`; then `F` has a zero in the box.
* `BrouwerBox n`: every continuous map of a closed box of `ℝⁿ` to itself has a fixed point.
* **`poincareMiranda_of_brouwer`**: the second statement gives the first one, for every `n`. `brouwerBox_two`: the plane case.

Both statements are proved for every `n` in `Round42`.
-/

namespace Gap.Round40

open Set Filter Topology Real

/-! ## The two statements -/

/-- **Poincaré–Miranda theorem** on a box of `ℝⁿ` (closed sign conditions). Classical; equivalent to Brouwer's
fixed point theorem; not in Mathlib (Mathlib has no Brouwer theorem in dimension `> 1`). -/
def PoincareMiranda (n : ℕ) : Prop :=
  ∀ lo hi : Fin n → ℝ, lo ≤ hi → ∀ F : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn F (Icc lo hi) →
    (∀ x ∈ Icc lo hi, ∀ i, x i = lo i → F x i ≤ 0) → (∀ x ∈ Icc lo hi, ∀ i, x i = hi i → 0 ≤ F x i) →
    ∃ x ∈ Icc lo hi, F x = 0

/-- **Brouwer's fixed point theorem for boxes** of `ℝⁿ`. Proved for every `n` in `Round42`, from the theorem for
products of simplices of Lyu and Li (arXiv:2607.05987) in `BrouwerExt`; for
the plane also from `JordanExt`, see `brouwerBox_two`. -/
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

/-- **Dimension 2**, from the theorem of Brouwer for compact convex sets of the plane,
`Gap.Ext.brouwer_plane`. -/
theorem brouwerBox_two : BrouwerBox 2 := by
  intro lo hi hlh f hf hmaps
  set S : Set (EuclideanSpace ℝ (Fin 2)) := WithLp.ofLp ⁻¹' (Icc lo hi) with hS
  have hconv : Convex ℝ S :=
    (convex_Icc lo hi).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
  have hcomp : IsCompact S := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr isCompact_Icc
  have hne : S.Nonempty := ⟨WithLp.toLp 2 lo, by simp [hS, hlh]⟩
  have hc : Continuous fun z : S => WithLp.toLp 2 (f (WithLp.ofLp (z : EuclideanSpace ℝ (Fin 2)))) :=
    (PiLp.continuous_toLp 2 _).comp (hf.comp_continuous ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
      fun z => z.2)
  obtain ⟨z, hz⟩ := Gap.Ext.brouwer_plane S hconv hcomp hne
    ⟨fun z => ⟨WithLp.toLp 2 (f (WithLp.ofLp (z : EuclideanSpace ℝ (Fin 2)))), hmaps z.2⟩,
      hc.subtype_mk _⟩
  refine ⟨WithLp.ofLp (z : EuclideanSpace ℝ (Fin 2)), z.2, ?_⟩
  have := congrArg (fun w : S => WithLp.ofLp (w : EuclideanSpace ℝ (Fin 2))) hz
  simpa using this

end Gap.Round40
