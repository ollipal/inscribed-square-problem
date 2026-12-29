import Mathlib

/-!
# ParW267: continuous angles

Used in `ParW303`.

`exists_angle_lift`: a continuous function without zeros on a convex set has a continuous angle there, from Mathlib's theorem on lifts for covering maps.
-/

namespace Gap.ParW267

open Real Set

noncomputable section

/-! ## continuous angle lifts on convex domains (Mathlib's covering-map lifting) -/

section Lift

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

end Lift

end

end Gap.ParW267
