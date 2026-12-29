import Gap.ParW368
import Gap.ParW369

/-!
# ParW371: the area rule for four continuous functions

Paper: "Folded arcs in thin strips contain small squares", Proposition 12 and its counterpart, with the constant `6`. The functions are only continuous.

* `Rem f K C`: *the zeros of `f` in `K` can be removed by a change inside `C`*. There is a function `u` without zeros off `K`, equal to `1` off `C`, such that `f·u` extends
  without zeros over `K`. This takes the place of "the degree of `f` on `K` is `0`".
* `Rem.transport`: removable zeros stay removable under a deformation, as long as they do not meet the other zeros and stay in a compact set. `Rem.shrink`: the change can be made in any smaller ball.
* `Four.fall` (Proposition 12): if the integral of `D = f₁ - f₂ + f₃ - f₄` falls by more than `6H²`, the near-squares with `D > 0` are removable, over every place and for every free corner.
  `Four.rise`: the counterpart. `Four.not_both`: not both parts are removable.

**Proof.** `Slab.orbit`, `Slab.rem`: the descending flow of `𝒫₄` (`ParW368`), slowed down at the walls, in finitely many small steps.
-/

namespace Gap.ParW371

open Set Filter Topology MeasureTheory
open Complex (I)

/-! ## Removable sets of zeros -/

section Removable

variable {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {K K₁ K₂ C C' : Set X}

/-- **`K` is a removable part of the zeros of `f`, by a change inside `C`:** a function `u`, continuous and without zeros off `K`, `= 1` off `C`, such that `f·u` extends to a continuous function `h` without zeros on `K`. (In words: the zeros in `K` cancel each other. This takes the place of "the degree of `f` on `K` is `0`".) -/
def Rem (f : X → ℂ) (K C : Set X) : Prop :=
  ∃ u h : X → ℂ, ContinuousOn u Kᶜ ∧ Continuous h ∧ (∀ x ∉ K, u x ≠ 0) ∧ (∀ x ∉ K, h x = f x * u x) ∧ (∀ x ∈ K, h x ≠ 0) ∧ ∀ x ∉ C, u x = 1

lemma Rem.empty (cf : Continuous f) : Rem f ∅ C := ⟨1, f, continuousOn_const, cf, by simp, by simp, by simp, by simp⟩
lemma Rem.mono (h : Rem f K C) (s : C ⊆ C') : Rem f K C' := by
  obtain ⟨u, h, a, b, c, d, e, k⟩ := h; exact ⟨u, h, a, b, c, d, e, fun x hx => k x fun h => hx (s h)⟩

/-- Two removable sets: the union. -/
lemma Rem.union (h₁ : Rem f K₁ C) (h₂ : Rem f K₂ C) (cl₁ : IsClosed K₁) (cl₂ : IsClosed K₂) (dis : Disjoint K₁ K₂) : Rem f (K₁ ∪ K₂) C := by
  classical
  obtain ⟨u₁, k₁, a₁, b₁, c₁, d₁, e₁, i₁⟩ := h₁
  obtain ⟨u₂, k₂, a₂, b₂, c₂, d₂, e₂, i₂⟩ := h₂
  have n2 : ∀ x ∈ K₁, x ∉ K₂ := fun x hx h => disjoint_left.1 dis hx h
  refine ⟨fun x => u₁ x * u₂ x, fun x => if x ∈ K₂ then k₂ x * u₁ x else k₁ x * u₂ x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (a₁.mono (compl_subset_compl.2 subset_union_left)).mul (a₂.mono (compl_subset_compl.2 subset_union_right))
  · have ee : ∀ x ∉ K₁, x ∉ K₂ → k₂ x * u₁ x = k₁ x * u₂ x := fun x h1 h2 => by rw [d₁ x h1, d₂ x h2]; ring
    rw [← continuousOn_univ, ← show K₂ᶜ ∪ K₁ᶜ = univ by rw [← compl_inter, dis.symm.inter_eq, compl_empty]]
    refine ContinuousOn.union_of_isOpen ?_ ?_ cl₂.isOpen_compl cl₁.isOpen_compl
    · exact (b₁.continuousOn.mul a₂).congr fun x hx => ite_eq_right hx
    · exact (b₂.continuousOn.mul a₁).congr fun x hx => by
        by_cases h : x ∈ K₂
        · exact ite_eq_left h
        · exact (ite_eq_right h).trans (ee x hx h).symm
  · exact fun x hx => mul_ne_zero (c₁ x fun h => hx (Or.inl h)) (c₂ x fun h => hx (Or.inr h))
  · intro x hx
    simp only [ite_eq_right fun h => hx (Or.inr h), d₁ x fun h => hx (Or.inl h)]; ring
  · rintro x (hx | hx)
    · simp only [ite_eq_right (n2 x hx)]; exact mul_ne_zero (e₁ x hx) (c₂ x (n2 x hx))
    · simp only [ite_eq_left hx]; exact mul_ne_zero (e₂ x hx) (c₁ x fun h => n2 x h hx)
  · exact fun x hx => by simp only [i₁ x hx, i₂ x hx, mul_one]

/-- Two removable sets: the difference. -/
lemma Rem.diff (h₁ : Rem f (K₁ ∪ K₂) C) (h₂ : Rem f K₂ C) (cl₁ : IsClosed K₁) (cl₂ : IsClosed K₂) (dis : Disjoint K₁ K₂) (cf : Continuous f) (KC : K₂ ⊆ C) : Rem f K₁ C := by
  classical
  obtain ⟨u₁, k₁, a₁, b₁, c₁, d₁, e₁, i₁⟩ := h₁
  obtain ⟨u₂, k₂, a₂, b₂, c₂, d₂, e₂, i₂⟩ := h₂
  have n1 : ∀ x ∈ K₂, x ∉ K₁ := fun x hx h => disjoint_left.1 dis h hx
  -- on `K₂` the quotient of the two extensions
  have v1 : ∀ x ∉ K₁, k₂ x ≠ 0 → (if x ∈ K₂ then k₁ x / k₂ x else u₁ x / u₂ x) = k₁ x / k₂ x := fun x h1 h => by
    by_cases h2 : x ∈ K₂
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, d₁ x (by rintro (h | h) <;> contradiction), d₂ x h2]
      rw [d₂ x h2] at h
      rw [mul_div_mul_left _ _ (left_ne_zero_of_mul h)]
  have ic : ContinuousOn (fun x => if x ∈ K₂ then k₁ x / k₂ x else u₁ x / u₂ x) K₁ᶜ := by
    have cv : K₁ᶜ = (K₁ᶜ ∩ {x | k₂ x ≠ 0}) ∪ (K₁ᶜ ∩ K₂ᶜ) := by
      ext x; constructor
      · intro hx; by_cases h : x ∈ K₂
        · exact Or.inl ⟨hx, e₂ x h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (h | h) <;> exact h.1
    rw [cv]
    refine ContinuousOn.union_of_isOpen ?_ ?_ (cl₁.isOpen_compl.inter (isOpen_ne_fun b₂ continuous_const)) (cl₁.isOpen_compl.inter cl₂.isOpen_compl)
    · exact (b₁.continuousOn.div b₂.continuousOn fun x hx => hx.2).congr fun x hx => v1 x hx.1 hx.2
    · exact ((a₁.mono fun x hx => by rintro (h | h); exacts [hx.1 h, hx.2 h]).div (a₂.mono fun x hx => hx.2) fun x hx => c₂ x hx.2).congr fun x hx => ite_eq_right hx.2
  refine ⟨fun x => if x ∈ K₂ then k₁ x / k₂ x else u₁ x / u₂ x, fun x => if x ∈ K₁ then k₁ x / u₂ x else f x * (if x ∈ K₂ then k₁ x / k₂ x else u₁ x / u₂ x), ic, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← continuousOn_univ, ← show K₂ᶜ ∪ K₁ᶜ = univ by rw [← compl_inter, dis.symm.inter_eq, compl_empty]]
    refine ContinuousOn.union_of_isOpen ?_ ?_ cl₂.isOpen_compl cl₁.isOpen_compl
    · refine (b₁.continuousOn.div a₂ fun x hx => c₂ x hx).congr fun x hx => ?_
      by_cases h : x ∈ K₁
      · exact ite_eq_left h
      · simp only [ite_eq_right h, ite_eq_right (show x ∉ K₂ from hx)]
        show _ = k₁ x / u₂ x
        rw [d₁ x (by rintro (h | h) <;> contradiction)]; ring
    · exact (cf.continuousOn.mul ic).congr fun x hx => ite_eq_right hx
  · intro x hx
    by_cases h : x ∈ K₂
    · simp only [ite_eq_left h]; exact div_ne_zero (e₁ x (Or.inr h)) (e₂ x h)
    · simp only [ite_eq_right h]; exact div_ne_zero (c₁ x (by rintro (h | h) <;> contradiction)) (c₂ x h)
  · exact fun x hx => ite_eq_right hx
  · exact fun x hx => by simp only [ite_eq_left hx]; exact div_ne_zero (e₁ x (Or.inl hx)) (c₂ x fun h => n1 x h hx)
  · intro x hx
    by_cases h : x ∈ K₂
    · simp only [ite_eq_left h]
      exact absurd h fun h => hx (KC h)
    · simp only [ite_eq_right h, i₁ x hx, i₂ x hx, div_one]

/-- **All zeros removed:** `f` agrees off `C` with a function without zeros. -/
lemma Rem.all (h : Rem f K C) (hK : ∀ x, f x = 0 → x ∈ K) : ∃ h : X → ℂ, Continuous h ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∉ C, x ∉ K → h x = f x := by
  obtain ⟨u, h, a, b, c, d, e, k⟩ := h
  refine ⟨h, b, fun x => ?_, fun x h1 h2 => by rw [d x h2, k x h1, mul_one]⟩
  by_cases hx : x ∈ K
  · exact e x hx
  · rw [d x hx]; exact mul_ne_zero (fun h => hx (hK x h)) (c x hx)

/-- `f` matters only near `C`. -/
lemma Rem.congr (h : Rem f K C) (cg : Continuous g) (cl : IsClosed K) (KC : K ⊆ interior C) (e : ∀ x ∈ C, g x = f x) : Rem g K C := by
  classical
  obtain ⟨u, h, a, b, c, d, k, i⟩ := h
  refine ⟨u, fun x => if x ∈ C then h x else g x, a, ?_, c, fun x hx => ?_, fun x hx => by simp only [ite_eq_left (interior_subset (KC hx))]; exact k x hx, i⟩
  · rw [← continuousOn_univ, ← show interior C ∪ Kᶜ = univ by rw [eq_univ_iff_forall]; intro x; by_cases h : x ∈ K; exacts [Or.inl (KC h), Or.inr h]]
    refine ContinuousOn.union_of_isOpen (b.continuousOn.congr fun x hx => by simp only [ite_eq_left (interior_subset hx)]) ((cg.continuousOn.mul a).congr fun x hx => ?_) isOpen_interior cl.isOpen_compl
    by_cases h : x ∈ C
    · simp only [ite_eq_left h, d x hx, Pi.mul_apply, e x h]
    · simp only [ite_eq_right h, Pi.mul_apply, i x h, mul_one]
  · by_cases h : x ∈ C
    · simp only [ite_eq_left h, d x hx, e x h]
    · simp only [ite_eq_right h, i x h, mul_one]

/-- Change of coordinates. -/
lemma Rem.comp {Y : Type*} [TopologicalSpace Y] (h : Rem f K C) (φ : Y ≃ₜ X) : Rem (f ∘ φ) (φ ⁻¹' K) (φ ⁻¹' C) := by
  obtain ⟨u, h, a, b, c, d, e, k⟩ := h
  exact ⟨u ∘ φ, h ∘ φ, a.comp φ.continuous.continuousOn fun x hx => hx, b.comp φ.continuous, fun x hx => c _ hx, fun x hx => d _ hx, fun x hx => e _ hx, fun x hx => k _ hx⟩

end Removable

/-! ## Removable sets under deformation, and in smaller boxes -/

section Transport

variable {X P : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [NormalSpace X] [TopologicalSpace P] {C : Set X}

omit [T2Space X] [LocallyCompactSpace X] in
/-- One small step. `M` is a compact neighbourhood of the zeros in question, without other zeros; on its boundary `f` and `g` differ by less than `|f|`. -/
lemma step {f g : X → ℂ} {K K' L L' U M : Set X} (cg : Continuous g) (oU : IsOpen U) (UM : closure U = M) (MC : M ⊆ C)
    (zf : ∀ x, f x = 0 → x ∈ K ∪ K') (zg : ∀ x, g x = 0 → x ∈ L ∪ L') (KU : K ⊆ U) (LU : L ⊆ U) (cL : IsClosed L) (KM : ∀ x ∈ M, x ∉ K') (LM : ∀ x ∈ M, x ∉ L')
    (cf : Continuous f) (near : ∀ x ∈ M, x ∉ U → ‖g x - f x‖ ≤ 2 / 3 * ‖f x‖) (R : Rem f K C) : Rem g L C := by
  classical
  obtain ⟨u, h, a, b, c, d, e, i⟩ := R
  have clM : IsClosed M := UM ▸ isClosed_closure
  have UM' : U ⊆ M := UM ▸ subset_closure
  have fb : ∀ x ∈ M \ U, f x ≠ 0 := fun x hx h0 => by
    rcases zf x h0 with k | k
    · exact hx.2 (KU k)
    · exact KM x hx.1 k
  -- the quotient `g / f` on the boundary, continued with values near `1`
  obtain ⟨r, cr, r1, r2⟩ : ∃ r : X → ℂ, Continuous r ∧ (∀ x, r x ≠ 0) ∧ ∀ x ∈ M \ U, r x * f x = g x := by
    have : TietzeExtension (Metric.closedBall (1 : ℂ) (2 / 3)) := Metric.instTietzeExtensionClosedBall ℂ 1 (by norm_num)
    have cq : Continuous fun x : ↥(M \ U) => g x / f x := (cg.continuousOn.div cf.continuousOn fb).domRestrict
    obtain ⟨r, r1, r2⟩ := ContinuousMap.exists_forall_mem_restrict_eq (s := M \ U) (clM.sdiff oU) (t := Metric.closedBall (1 : ℂ) (2 / 3)) ⟨_, cq⟩ (fun x => by
      have f0 := fb x x.2
      rw [Metric.mem_closedBall, dist_eq_norm]
      show ‖g x / f x - 1‖ ≤ 2 / 3
      rw [div_sub_one f0, norm_div, div_le_iff₀ (norm_pos_iff.2 f0)]
      exact near x x.2.1 x.2.2)
    refine ⟨r, r.continuous, fun x h0 => ?_, fun x hx => ?_⟩
    · have := r1 x
      rw [h0, Metric.mem_closedBall, dist_eq_norm] at this; norm_num at this
    · have := DFunLike.congr_fun r2 ⟨x, hx⟩
      change r x = g x / f x at this
      rw [this, div_mul_cancel₀ _ (fb x hx)]
  have hU : ∀ x ∈ M, h x ≠ 0 := fun x hx h0 => by
    by_cases k : x ∈ K
    · exact e x k h0
    · rw [d x k] at h0
      rcases mul_eq_zero.1 h0 with q | q
      · exact (zf x q).elim k (KM x hx)
      · exact c x k q
  have bd : ∀ x ∈ M \ U, h x * r x = g x * u x := fun x hx => by
    rw [d x fun k => hx.2 (KU k), ← r2 x hx]; ring
  set h' : X → ℂ := fun x => if x ∈ U then h x * r x else g x * u x with hh'
  have eM : ∀ x ∈ M, h' x = h x * r x := fun x hx => by
    by_cases k : x ∈ U
    · exact ite_eq_left k
    · rw [hh']; simp only [ite_eq_right k]; exact (bd x ⟨hx, k⟩).symm
  have eU : ∀ x ∉ U, h' x = g x * u x := fun x hx => ite_eq_right hx
  have ch : Continuous h' := by
    rw [← continuousOn_univ, ← show M ∪ Uᶜ = univ by rw [eq_univ_iff_forall]; intro x; by_cases k : x ∈ U; exacts [Or.inl (UM' k), Or.inr k]]
    exact ((b.mul cr).continuousOn.congr eM).union_of_isClosed ((cg.continuousOn.mul (a.mono (compl_subset_compl.2 KU))).congr eU) clM oU.isClosed_compl
  have gU : ∀ x ∈ M, x ∉ L → g x ≠ 0 := fun x hx k h0 => (zg x h0).elim k (LM x hx)
  refine ⟨fun x => if x ∈ U then h x * r x / g x else u x, h', ?_, ch, ?_, ?_, ?_, ?_⟩
  · have cv : Lᶜ = (Lᶜ ∩ {x | g x ≠ 0}) ∪ (Lᶜ ∩ Mᶜ) := by
      ext x; constructor
      · intro hx; by_cases k : x ∈ M
        · exact Or.inl ⟨hx, gU x k hx⟩
        · exact Or.inr ⟨hx, k⟩
      · rintro (k | k) <;> exact k.1
    rw [cv]
    refine ContinuousOn.union_of_isOpen ?_ ?_ (cL.isOpen_compl.inter (isOpen_ne_fun cg continuous_const)) (cL.isOpen_compl.inter clM.isOpen_compl)
    · refine (ch.continuousOn.div cg.continuousOn fun x hx => hx.2).congr fun x hx => ?_
      show _ = h' x / g x
      by_cases k : x ∈ U
      · simp only [hh', ite_eq_left k]
      · simp only [hh', ite_eq_right k]; rw [mul_div_cancel_left₀ _ hx.2]
    · exact (a.mono fun x hx k => hx.2 (UM' (KU k))).congr fun x hx => ite_eq_right fun k => hx.2 (UM' k)
  · intro x hx
    by_cases k : x ∈ U
    · simp only [ite_eq_left k]; exact div_ne_zero (mul_ne_zero (hU x (UM' k)) (r1 x)) (gU x (UM' k) hx)
    · simp only [ite_eq_right k]; exact c x fun h => k (KU h)
  · intro x hx
    by_cases k : x ∈ U
    · simp only [hh', ite_eq_left k]; rw [mul_div_cancel₀ _ (gU x (UM' k) hx)]
    · simp only [hh', ite_eq_right k]
  · exact fun x hx => by rw [eM x (UM' (LU hx))]; exact mul_ne_zero (hU x (UM' (LU hx))) (r1 x)
  · exact fun x hx => by simp only [ite_eq_right fun k => hx (MC (UM' k))]; exact i x hx

/-- **Removable zeros stay removable under a deformation.** `F p` depends continuously on `p` in a connected space; its zeros form two disjoint closed sets `Z`, `Z'` of `P × X`; `Z` stays in a compact set `C₀` in the interior of `C`. -/
theorem Rem.transport [PreconnectedSpace P] {F : P × X → ℂ} {Z Z' : Set (P × X)} {C₀ : Set X} (cF : Continuous F) (cZ : IsClosed Z) (cZ' : IsClosed Z') (dis : Disjoint Z Z') (hZ : ∀ z, F z = 0 → z ∈ Z ∪ Z')
    (kC : IsCompact C₀) (CC : C₀ ⊆ interior C) (Zc : ∀ z ∈ Z, z.2 ∈ C₀) (p q : P) (R : Rem (fun x => F (p, x)) {x | (p, x) ∈ Z} C) : Rem (fun x => F (q, x)) {x | (q, x) ∈ Z} C := by
  have loc : ∀ p : P, ∀ᶠ q in 𝓝 p, (Rem (fun x => F (p, x)) {x | (p, x) ∈ Z} C ↔ Rem (fun x => F (q, x)) {x | (q, x) ∈ Z} C) := by
    intro p
    have sl : ∀ {W : Set (P × X)}, IsClosed W → ∀ q, IsClosed {x | (q, x) ∈ W} := fun hW q => hW.preimage (by fun_prop)
    have kK : IsCompact {x | (p, x) ∈ Z} := kC.of_isClosed_subset (sl cZ p) fun x hx => Zc _ hx
    obtain ⟨M, kM, h1, h2⟩ := exists_compact_between kK ((sl cZ' p).isOpen_compl.inter isOpen_interior) (fun x hx => ⟨fun h => disjoint_left.1 dis hx h, CC (Zc _ hx)⟩ : {x | (p, x) ∈ Z} ⊆ {x | (p, x) ∈ Z'}ᶜ ∩ interior C)
    have UM : closure (interior M) ⊆ M := closure_minimal interior_subset kM.isClosed
    have kM' : IsCompact (closure (interior M)) := kM.of_isClosed_subset isClosed_closure UM
    have e1 : ∀ᶠ q in 𝓝 p, ∀ x ∈ C₀ \ interior M, (q, x) ∉ Z := (kC.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx => cZ.isOpen_compl.mem_nhds fun h => hx.2 (h1 h)
    have e2 : ∀ᶠ q in 𝓝 p, ∀ x ∈ M, (q, x) ∉ Z' := kM.eventually_forall_of_forall_eventually fun x hx => cZ'.isOpen_compl.mem_nhds fun h => (h2 hx).1 h
    have e3 : ∀ᶠ q in 𝓝 p, ∀ x ∈ M \ interior M, 4 * ‖F (q, x) - F (p, x)‖ < ‖F (p, x)‖ := (kM.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx => by
      have n0 : F (p, x) ≠ 0 := fun h => (hZ _ h).elim (fun h => hx.2 (h1 h)) (fun h => (h2 hx.1).1 h)
      have c1 : Continuous fun z : P × X => ‖F (p, z.2)‖ - 4 * ‖F z - F (p, z.2)‖ := by fun_prop
      have : ∀ᶠ z in 𝓝 (p, x), 0 < ‖F (p, z.2)‖ - 4 * ‖F z - F (p, z.2)‖ := c1.continuousAt.eventually (lt_mem_nhds (by simpa using n0))
      filter_upwards [this] with z hz; linarith
    filter_upwards [e1, e2, e3] with q q1 q2 q3
    have LU : {x | (q, x) ∈ Z} ⊆ interior M := fun x hx => by by_contra k; exact q1 x ⟨Zc _ hx, k⟩ hx
    have MC : closure (interior M) ⊆ C := fun x hx => interior_subset (h2 (UM hx)).2
    have b3 : ∀ x ∈ closure (interior M), x ∉ interior M → 4 * ‖F (q, x) - F (p, x)‖ < ‖F (p, x)‖ := fun x hx k => q3 x ⟨UM hx, k⟩
    constructor
    · exact step (K' := {x | (p, x) ∈ Z'}) (L' := {x | (q, x) ∈ Z'}) (by fun_prop) isOpen_interior rfl MC (fun x h => hZ _ h) (fun x h => hZ _ h) h1 LU (sl cZ q) (fun x hx => (h2 (UM hx)).1) (fun x hx => q2 x (UM hx)) (by fun_prop) fun x hx k => by
        have := b3 x hx k; linarith [norm_nonneg (F (p, x))]
    · exact step (K' := {x | (q, x) ∈ Z'}) (L' := {x | (p, x) ∈ Z'}) (by fun_prop) isOpen_interior rfl MC (fun x h => hZ _ h) (fun x h => hZ _ h) LU h1 (sl cZ p) (fun x hx => q2 x (UM hx)) (fun x hx => (h2 (UM hx)).1) (by fun_prop) fun x hx k => by
        have := b3 x hx k
        have t := norm_sub_norm_le (F (p, x)) (F (q, x))
        rw [norm_sub_rev] at t ⊢; rw [norm_sub_rev] at this
        have s := norm_sub_rev (F (p, x)) (F (q, x))
        linarith [norm_nonneg (F (q, x))]
  have : IsLocallyConstant fun p : P => Rem (fun x => F (p, x)) {x | (p, x) ∈ Z} C := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p; filter_upwards [loc p] with q h; exact propext h.symm
  exact (this.apply_eq_of_preconnectedSpace p q).mp R

end Transport

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {K C : Set E} {z₀ : E} {ρ : ℝ}

/-- **Removing by a change inside a smaller ball.** Off `K` the factor `u` has a continuous logarithm on the sphere, because along the rays it is joined to the constant `1`; so it can be changed to `1` on the sphere. -/
theorem Rem.shrink (R : Rem f K C) (cf : Continuous f) (hρ : 0 < ρ) (bC : Bornology.IsBounded C) (KB : K ⊆ Metric.ball z₀ ρ) : Rem f K (Metric.closedBall z₀ ρ) := by
  classical
  obtain ⟨u, h, a, b, c, d, e, i⟩ := R
  obtain ⟨N, hN⟩ := bC.subset_ball z₀
  set N' := max N ρ with hN'
  have NN : ρ ≤ N' := le_max_right _ _
  set A := Metric.sphere z₀ ρ with hA
  set P : unitInterval × A → E := fun q => z₀ + (N' / ρ + (q.1 : ℝ) * (1 - N' / ρ)) • ((q.2 : E) - z₀) with hP
  have cP : Continuous P := by simp only [hP]; fun_prop
  have k1 : 1 ≤ N' / ρ := by rw [le_div_iff₀ hρ, one_mul]; exact NN
  have fac : ∀ q : unitInterval × A, 1 ≤ N' / ρ + (q.1 : ℝ) * (1 - N' / ρ) := fun q => by nlinarith [q.1.2.1, q.1.2.2]
  have dP : ∀ q, ‖P q - z₀‖ = (N' / ρ + (q.1 : ℝ) * (1 - N' / ρ)) * ρ := fun q => by
    have : ‖(q.2 : E) - z₀‖ = ρ := mem_sphere_iff_norm.1 q.2.2
    rw [hP]; simp only [add_sub_cancel_left]; rw [norm_smul, this, Real.norm_of_nonneg (zero_le_one.trans (fac q))]
  have PK : ∀ q, P q ∉ K := fun q hq => by
    have := KB hq
    rw [Metric.mem_ball, dist_eq_norm, dP] at this
    nlinarith [fac q]
  let H : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨u (P q), c _ (PK q)⟩, Continuous.subtype_mk (a.comp_continuous cP PK) _⟩
  have H0 : ∀ y : A, H (0, y) = ⟨Complex.exp ((ContinuousMap.const A (0 : ℂ)) y), Complex.exp_ne_zero _⟩ := fun y => by
    apply Subtype.ext
    show u (P (0, y)) = Complex.exp 0
    rw [Complex.exp_zero]
    refine i _ fun k => ?_
    have := hN k
    rw [Metric.mem_ball, dist_eq_norm, dP] at this
    change (N' / ρ + (0 : ℝ) * (1 - N' / ρ)) * ρ < N at this
    rw [zero_mul, add_zero, div_mul_cancel₀ _ hρ.ne'] at this
    exact absurd this (not_lt.2 (le_max_left _ _))
  set Λ := Complex.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const A 0) H0 with hΛ
  have lf : ∀ y : A, Complex.exp (Λ (1, y)) = u y := fun y => by
    have := congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H (ContinuousMap.const A 0) H0) (1, y))
    change Complex.exp (Λ (1, y)) = u (P (1, y)) at this
    rw [this, hP]; simp
  obtain ⟨θ, hθ⟩ := ContinuousMap.exists_restrict_eq (s := A) Metric.isClosed_sphere (Λ.comp ((ContinuousMap.const A (1 : unitInterval)).prodMk (ContinuousMap.id A)))
  have eθ : ∀ x ∈ A, u x * Complex.exp (-θ x) = 1 := fun x hx => by
    have : θ x = Λ (1, ⟨x, hx⟩) := DFunLike.congr_fun hθ ⟨x, hx⟩
    rw [Complex.exp_neg, this, lf ⟨x, hx⟩, mul_inv_cancel₀]
    exact c x fun k => by
      have := KB k; rw [Metric.mem_ball] at this; rw [hA, Metric.mem_sphere] at hx; linarith
  have cθ : Continuous fun x => Complex.exp (-θ x) := Complex.continuous_exp.comp θ.continuous.neg
  have KA : ∀ x ∉ Metric.ball z₀ ρ, x ∉ K := fun x hx k => hx (KB k)
  have cl : ∀ x ∈ Metric.closedBall z₀ ρ, x ∉ Metric.ball z₀ ρ → x ∈ A := fun x hx k => le_antisymm hx (not_lt.1 k)
  have cov : ∀ x : E, x ∈ Metric.closedBall z₀ ρ ∨ x ∉ Metric.ball z₀ ρ := fun x => by
    by_cases k : x ∈ Metric.ball z₀ ρ; exacts [Or.inl (Metric.ball_subset_closedBall k), Or.inr k]
  refine ⟨fun x => if x ∈ Metric.ball z₀ ρ then u x * Complex.exp (-θ x) else 1, fun x => if x ∈ Metric.ball z₀ ρ then h x * Complex.exp (-θ x) else f x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ, ← show (Subtype.val ⁻¹' Metric.closedBall z₀ ρ ∪ Subtype.val ⁻¹' (Metric.ball z₀ ρ)ᶜ : Set ↥Kᶜ) = univ from eq_univ_iff_forall.2 fun x => cov x]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (Metric.isClosed_closedBall.preimage continuous_subtype_val) (Metric.isOpen_ball.isClosed_compl.preimage continuous_subtype_val)
    · refine ((continuousOn_iff_continuous_domRestrict.1 (a.mul cθ.continuousOn)).continuousOn).congr fun x hx => ?_
      show (if (x : E) ∈ Metric.ball z₀ ρ then u x * Complex.exp (-θ x) else 1) = u x * Complex.exp (-θ x)
      by_cases k : (x : E) ∈ Metric.ball z₀ ρ
      · exact ite_eq_left k
      · rw [ite_eq_right k, eθ x (cl x hx k)]
    · exact (continuousOn_const (c := (1 : ℂ))).congr fun x hx => ite_eq_right hx
  · rw [← continuousOn_univ, ← show Metric.closedBall z₀ ρ ∪ (Metric.ball z₀ ρ)ᶜ = univ from eq_univ_iff_forall.2 cov]
    refine ContinuousOn.union_of_isClosed ((b.mul cθ).continuousOn.congr fun x hx => ?_) (cf.continuousOn.congr fun x hx => ite_eq_right hx) Metric.isClosed_closedBall Metric.isOpen_ball.isClosed_compl
    by_cases k : x ∈ Metric.ball z₀ ρ
    · exact ite_eq_left k
    · show (if x ∈ Metric.ball z₀ ρ then h x * Complex.exp (-θ x) else f x) = h x * Complex.exp (-θ x)
      rw [ite_eq_right k, d x (KA x k), mul_assoc, eθ x (cl x hx k), mul_one]
  · intro x hx
    by_cases k : x ∈ Metric.ball z₀ ρ
    · simp only [ite_eq_left k]; exact mul_ne_zero (c x hx) (Complex.exp_ne_zero _)
    · simp only [ite_eq_right k]; exact one_ne_zero
  · intro x hx
    by_cases k : x ∈ Metric.ball z₀ ρ
    · simp only [ite_eq_left k, d x hx, mul_assoc]
    · simp only [ite_eq_right k, mul_one]
  · exact fun x hx => by simp only [ite_eq_left (KB hx)]; exact mul_ne_zero (e x hx) (Complex.exp_ne_zero _)
  · exact fun x hx => ite_eq_right fun k => hx (Metric.ball_subset_closedBall k)

end Shrink

/-! ## A fall of the area removes the near-squares with `D > 0` -/

section Flow

open ParW368 (P4 Al Dx Da Db P4_line P4_cont near_level P4_near)

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {H h x₀ xm x₁ κ₁ κ₂ δ L R R' M : ℝ}

/-- The coordinate `b` moves towards `[-H, H]`. -/
lemma b_step {s b q H R : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hq : |q| ≤ H) (HR : H ≤ R) (hb : |b| ≤ R) : |b - s * (q + b)| ≤ R := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  rw [abs_le]
  constructor
  · linarith [mul_nonneg s0 (by linarith : 0 ≤ R - q), mul_nonneg (by linarith : 0 ≤ 1 - s) (by linarith : 0 ≤ b + R), (by ring : (1 - s) * (b + R) + s * (R - q) = b - s * (q + b) + R)]
  · linarith [mul_nonneg s0 (by linarith : 0 ≤ R + q), mul_nonneg (by linarith : 0 ≤ 1 - s) (by linarith : 0 ≤ R - b), (by ring : (1 - s) * (R - b) + s * (R + q) = R - (b - s * (q + b)))]

/-- The data of the descent over `[x₀, x₁]`, seen from the middle place `xm`: near-squares over `x₀` are higher than `κ₁ + δ`, those over `xm` between `κ₂` and `κ₁`, those over `x₁` lower than `κ₂ - δ`. The other lines are choices of large numbers. -/
structure Slab (f₁ f₂ f₃ f₄ : ℝ → ℝ) (H h x₀ xm x₁ κ₁ κ₂ δ L R R' M : ℝ) : Prop where
  H0 : 0 < H
  c₁ : Continuous f₁
  c₂ : Continuous f₂
  c₃ : Continuous f₃
  c₄ : Continuous f₄
  r₁ : ∀ x, h ≤ f₁ x ∧ f₁ x ≤ h + H
  r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H
  r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H
  r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H
  N : ∀ x ∈ Icc x₀ x₁, ∀ a b, Da f₂ f₃ (x, a, b) = 0 → Db f₃ f₄ (x, a, b) = 0 → Dx f₁ f₂ f₃ f₄ (x, a, b) ≠ 0
  o₀ : x₀ < xm
  o₁ : xm < x₁
  δ0 : 0 < δ
  κκ : κ₂ < κ₁
  l₀ : ∀ a b, Da f₂ f₃ (x₀, a, b) = 0 → Db f₃ f₄ (x₀, a, b) = 0 → κ₁ + δ < P4 f₁ f₂ f₃ f₄ (x₀, a, b)
  lm : ∀ a b, Da f₂ f₃ (xm, a, b) = 0 → Db f₃ f₄ (xm, a, b) = 0 → κ₂ < P4 f₁ f₂ f₃ f₄ (xm, a, b) ∧ P4 f₁ f₂ f₃ f₄ (xm, a, b) < κ₁
  l₁ : ∀ a b, Da f₂ f₃ (x₁, a, b) = 0 → Db f₃ f₄ (x₁, a, b) = 0 → P4 f₁ f₂ f₃ f₄ (x₁, a, b) < κ₂ - δ
  R1 : 2 * H < R'
  R2 : R' < R
  far : ∀ x ∈ Icc x₀ x₁, ∀ a b, |a| = R → |b| ≤ H → P4 f₁ f₂ f₃ f₄ (x, a, b) < -L - δ
  low : ∀ x ∈ Icc x₀ x₁, ∀ a b, |a| ≤ R' → -L + δ < P4 f₁ f₂ f₃ f₄ (x, a, b)
  Lκ : -L < κ₂
  top : ∀ a b, |a| ≤ R' → |b| ≤ R' → P4 f₁ f₂ f₃ f₄ (xm, a, b) ≤ M
  Mκ : κ₁ ≤ M

/-- The speed in the direction `x`: `0` over `x₀` and `x₁`, and over `xm` outside the levels between `κ₂` and `κ₁`. -/
noncomputable def xi (x₀ xm x₁ κ₁ κ₂ : ℝ) (x l : ℝ) : ℝ := (x - x₀) * (x₁ - x) * ((x - xm) ^ 2 + max 0 (min (l - κ₂) (κ₁ - l)))
/-- The speed in the direction `a`: `0` for `a = ±R`. -/
noncomputable def om (R a : ℝ) : ℝ := (R - a) * (R + a)

lemma xi_nonneg {x l : ℝ} (hx : x ∈ Icc x₀ x₁) : 0 ≤ xi x₀ xm x₁ κ₁ κ₂ x l :=
  mul_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (add_nonneg (sq_nonneg _) (le_max_left _ _))
lemma xi_zero {x l : ℝ} (h : xi x₀ xm x₁ κ₁ κ₂ x l = 0) : x = x₀ ∨ x = x₁ ∨ x = xm ∧ (l ≤ κ₂ ∨ κ₁ ≤ l) := by
  have m0 := le_max_left 0 (min (l - κ₂) (κ₁ - l))
  rcases mul_eq_zero.1 h with k | k
  · rcases mul_eq_zero.1 k with k | k
    · left; linarith
    · right; left; linarith
  · right; right
    have s := sq_nonneg (x - xm)
    have e1 : (x - xm) ^ 2 = 0 := le_antisymm (by linarith) s
    refine ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.1 e1], ?_⟩
    by_contra! q
    have : 0 < min (l - κ₂) (κ₁ - l) := lt_min (by linarith) (by linarith)
    linarith [le_max_right 0 (min (l - κ₂) (κ₁ - l))]
lemma xi_mid {l : ℝ} (h : l ≤ κ₂ ∨ κ₁ ≤ l) : xi x₀ xm x₁ κ₁ κ₂ xm l = 0 := by
  have : max 0 (min (l - κ₂) (κ₁ - l)) = 0 := max_eq_left (by
    rcases h with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith))
  simp [xi, this]

/-- The field: the descending gradient with these speeds. -/
noncomputable def Vf (f₁ f₂ f₃ f₄ : ℝ → ℝ) (x₀ xm x₁ κ₁ κ₂ R : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(xi x₀ xm x₁ κ₁ κ₂ z.1 (P4 f₁ f₂ f₃ f₄ z) * Dx f₁ f₂ f₃ f₄ z), -(om R z.2.1 * Da f₂ f₃ z), -Db f₃ f₄ z)

/-- The set where the field descends strictly. -/
def Str (f₁ f₂ f₃ f₄ : ℝ → ℝ) (xm κ₁ κ₂ δ L M : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | (κ₂ - δ ≤ P4 f₁ f₂ f₃ f₄ z ∧ P4 f₁ f₂ f₃ f₄ z ≤ κ₁ + δ) ∨ (z.1 = xm ∧ κ₁ ≤ P4 f₁ f₂ f₃ f₄ z ∧ P4 f₁ f₂ f₃ f₄ z ≤ M) ∨ (z.1 ≤ xm ∧ -L - δ ≤ P4 f₁ f₂ f₃ f₄ z ∧ P4 f₁ f₂ f₃ f₄ z ≤ κ₂)}

variable (T : Slab f₁ f₂ f₃ f₄ H h x₀ xm x₁ κ₁ κ₂ δ L R R' M)
include T

lemma Slab.cP : Continuous (P4 f₁ f₂ f₃ f₄) := P4_cont T.c₁ T.c₂ T.c₃ T.c₄
lemma Slab.cD : Continuous (Dx f₁ f₂ f₃ f₄) ∧ Continuous (Da f₂ f₃) ∧ Continuous (Db f₃ f₄) := by
  have := T.c₁; have := T.c₂; have := T.c₃; have := T.c₄
  refine ⟨by unfold Dx; fun_prop, by unfold Da; fun_prop, by unfold Db; fun_prop⟩
lemma Slab.cV : Continuous (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R) := by
  obtain ⟨a, b, c⟩ := T.cD; have := T.cP
  unfold Vf xi om; fun_prop

/-- The derivative of `𝒫₄` along the field is negative on `Str`. -/
lemma Slab.desc {z : ℝ × ℝ × ℝ} (hz : z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R) (hs : z ∈ Str f₁ f₂ f₃ f₄ xm κ₁ κ₂ δ L M) :
    Dx f₁ f₂ f₃ f₄ z * (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R z).1 + Da f₂ f₃ z * (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R z).2.1 + Db f₃ f₄ z * (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R z).2.2 < 0 := by
  obtain ⟨x, a, b⟩ := z
  obtain ⟨hx, ha, hb⟩ := hz
  simp only at hx ha hb
  have H0 := T.H0; have R1 := T.R1; have R2 := T.R2; have δ0 := T.δ0; have κκ := T.κκ; have Lκ := T.Lκ
  set l := P4 f₁ f₂ f₃ f₄ (x, a, b) with hl
  have sx := xi_nonneg (xm := xm) (κ₁ := κ₁) (κ₂ := κ₂) (l := l) hx
  have sa : 0 ≤ om R a := mul_nonneg (by linarith [ha.2]) (by linarith [ha.1])
  have p1 := mul_nonneg sx (sq_nonneg (Dx f₁ f₂ f₃ f₄ (x, a, b)))
  have p2 := mul_nonneg sa (sq_nonneg (Da f₂ f₃ (x, a, b)))
  have p3 := sq_nonneg (Db f₃ f₄ (x, a, b))
  have e : Dx f₁ f₂ f₃ f₄ (x, a, b) * (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (x, a, b)).1 + Da f₂ f₃ (x, a, b) * (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (x, a, b)).2.1 + Db f₃ f₄ (x, a, b) * (Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (x, a, b)).2.2
      = -(xi x₀ xm x₁ κ₁ κ₂ x l * Dx f₁ f₂ f₃ f₄ (x, a, b) ^ 2 + om R a * Da f₂ f₃ (x, a, b) ^ 2 + Db f₃ f₄ (x, a, b) ^ 2) := by simp only [Vf, ← hl]; ring
  rw [e, neg_lt_zero]
  by_contra! q
  have z3 : Db f₃ f₄ (x, a, b) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) p3)
  have z2 : om R a * Da f₂ f₃ (x, a, b) ^ 2 = 0 := le_antisymm (by linarith) p2
  have z1 : xi x₀ xm x₁ κ₁ κ₂ x l * Dx f₁ f₂ f₃ f₄ (x, a, b) ^ 2 = 0 := le_antisymm (by linarith) p1
  have b1 : |b| ≤ H := by
    simp only [Db] at z3
    rw [abs_le]; constructor <;> linarith [(T.r₃ (x + a - b)).1, (T.r₃ (x + a - b)).2, (T.r₄ (x - b)).1, (T.r₄ (x - b)).2]
  have ll : -L - δ ≤ l := by rcases hs with k | k | k; exacts [by linarith [k.1], by linarith [k.2.1], k.2.1]
  have na : |a| ≠ R := fun e => by linarith [T.far x hx a b e b1]
  have za : Da f₂ f₃ (x, a, b) = 0 := by
    rcases mul_eq_zero.1 z2 with k | k
    · exfalso
      rcases mul_eq_zero.1 k with k | k
      · exact na (by rw [show a = R by linarith, abs_of_nonneg (by linarith)])
      · exact na (by rw [show a = -R by linarith, abs_neg, abs_of_nonneg (by linarith)])
    · exact pow_eq_zero_iff two_ne_zero |>.1 k
  have o0 := T.o₀; have o1 := T.o₁
  rcases mul_eq_zero.1 z1 with k | k
  · rcases xi_zero k with k | k | ⟨k, k'⟩
    · subst k
      have := T.l₀ a b za z3
      rcases hs with s | s | s
      · linarith [s.2]
      · linarith [s.1]
      · linarith [s.2.2]
    · subst k
      have := T.l₁ a b za z3
      rcases hs with s | s | s
      · linarith [s.1]
      · linarith [s.1]
      · linarith [s.1]
    · subst k
      have := T.lm a b za z3
      rcases k' with k' | k' <;> linarith [this.1, this.2]
  · exact T.N x hx a b za z3 (pow_eq_zero_iff two_ne_zero |>.1 k)

set_option maxHeartbeats 600000 in
/-- **One step.** A small multiple `v = τV` of the field, with all that is used of it: for `z` in the box and `0 ≤ σ ≤ 1`, `z' = z + σv(z)`. -/
lemma Slab.step : ∃ τ > 0, ∃ m > 0, ∀ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z', z' = z + (σ * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R z →
    z' ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R ∧ |P4 f₁ f₂ f₃ f₄ z' - P4 f₁ f₂ f₃ f₄ z| < δ ∧ (z ∈ Str f₁ f₂ f₃ f₄ xm κ₁ κ₂ δ L M → P4 f₁ f₂ f₃ f₄ z' ≤ P4 f₁ f₂ f₃ f₄ z - m * σ)
      ∧ (P4 f₁ f₂ f₃ f₄ z ≤ κ₂ → (z.1 ≤ xm → z'.1 ≤ xm) ∧ (xm ≤ z.1 → xm ≤ z'.1)) ∧ τ ≤ 1 := by
  have H0 := T.H0; have R1 := T.R1; have R2 := T.R2; have δ0 := T.δ0; have κκ := T.κκ; have Lκ := T.Lκ; have o0 := T.o₀; have o1 := T.o₁
  have R0 : 0 < R := by linarith
  set Q := Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R with hQd
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have cP := T.cP
  have cV := T.cV
  obtain ⟨cx, ca, cb⟩ := T.cD
  have clS : IsClosed (Str f₁ f₂ f₃ f₄ xm κ₁ κ₂ δ L M) :=
    ((isClosed_le continuous_const cP).inter (isClosed_le cP continuous_const)).union (((isClosed_eq continuous_fst continuous_const).inter ((isClosed_le continuous_const cP).inter (isClosed_le cP continuous_const))).union
      ((isClosed_le continuous_fst continuous_const).inter ((isClosed_le continuous_const cP).inter (isClosed_le cP continuous_const))))
  obtain ⟨τ₀, t0, m, m0, st⟩ := Basic.small_step (F := P4 f₁ f₂ f₃ f₄) (G := fun z v => Dx f₁ f₂ f₃ f₄ z * v.1 + Da f₂ f₃ z * v.2.1 + Db f₃ f₄ z * v.2.2) (V := Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R) (by fun_prop) cV.continuousOn (fun z v s => P4_line T.c₁ T.c₂ T.c₃ T.c₄ z v s) (hQ.inter_right clS) fun z hz => T.desc hz.1 hz.2
  obtain ⟨τ₂, t2, sc⟩ := Basic.small_change cP cV.continuousOn hQ δ0
  have L0 : 0 < x₁ - x₀ := by linarith
  set C := (x₁ - x₀) * ((x₁ - x₀) ^ 2 + (κ₁ - κ₂)) * (2 * H) + (x₁ - x₀) ^ 2 * (x₁ - x₀) * (2 * H) + 2 * R * (H + R) + 1 with hC
  have C1 : 1 ≤ C := by have : 0 ≤ κ₁ - κ₂ := by linarith
                        have : 0 ≤ (x₁ - x₀) * ((x₁ - x₀) ^ 2 + (κ₁ - κ₂)) * (2 * H) + (x₁ - x₀) ^ 2 * (x₁ - x₀) * (2 * H) + 2 * R * (H + R) := by positivity
                        linarith
  have C0 : 0 < C := by linarith
  set τ := min τ₀ (min τ₂ (1 / C)) with hτ
  have τp : 0 < τ := lt_min t0 (lt_min t2 (by positivity))
  have τC : τ * C ≤ 1 := (le_div_iff₀ C0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have τ1 : τ ≤ 1 := by nlinarith
  refine ⟨τ, τp, m * τ, by positivity, ?_⟩
  rintro z hz σ hσ z' rfl
  have s0 : 0 ≤ σ * τ := mul_nonneg hσ.1 τp.le
  have s1 : σ * τ ≤ τ := by nlinarith [hσ.2]
  have sC : σ * τ * C ≤ 1 := (mul_le_mul_of_nonneg_right s1 C0.le).trans τC
  refine (fun (p : _ ∧ _) => ⟨p.1, sc z hz _ ⟨s0, s1.trans ((min_le_right _ _).trans (min_le_left _ _))⟩, fun hs => (st z ⟨hz, hs⟩ _ ⟨s0, s1.trans (min_le_left _ _)⟩).trans (by linarith), p.2, τ1⟩) ?_
  -- a product with a small factor
  have sl : ∀ {u w W : ℝ}, 0 ≤ u → |w| ≤ W → σ * τ * W ≤ 1 → |σ * τ * (u * w)| ≤ u := fun {u w W} hu hw h => by
    rw [abs_mul (σ * τ), abs_mul u, abs_of_nonneg s0, abs_of_nonneg hu]
    have : σ * τ * |w| ≤ 1 := (mul_le_mul_of_nonneg_left hw s0).trans h
    nlinarith
  have kk : 0 ≤ κ₁ - κ₂ := by linarith
  have w1 : 0 ≤ (x₁ - x₀) * ((x₁ - x₀) ^ 2 + (κ₁ - κ₂)) * (2 * H) := by positivity
  have w2 : 0 ≤ (x₁ - x₀) ^ 2 * (x₁ - x₀) * (2 * H) := by positivity
  have w3 : 0 ≤ 2 * R * (H + R) := by positivity
  have sW : ∀ {W : ℝ}, W ≤ C → σ * τ * W ≤ 1 := fun h => (mul_le_mul_of_nonneg_left h s0).trans sC
  obtain ⟨x, a, b⟩ := z
  obtain ⟨hx, ha, hb⟩ := hz
  simp only at hx ha hb
  set l := P4 f₁ f₂ f₃ f₄ (x, a, b) with hl
  have dD : |Dx f₁ f₂ f₃ f₄ (x, a, b)| ≤ 2 * H := by
    simp only [Dx]; rw [abs_le]
    constructor <;> linarith [(T.r₁ x).1, (T.r₁ x).2, (T.r₂ (x + a)).1, (T.r₂ (x + a)).2, (T.r₃ (x + a - b)).1, (T.r₃ (x + a - b)).2, (T.r₄ (x - b)).1, (T.r₄ (x - b)).2]
  have dA : |Da f₂ f₃ (x, a, b)| ≤ H + R := by
    simp only [Da]; rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, (T.r₂ (x + a)).1, (T.r₂ (x + a)).2, (T.r₃ (x + a - b)).1, (T.r₃ (x + a - b)).2]
  have q1 : 0 ≤ x - x₀ := by linarith [hx.1]
  have q2 : 0 ≤ x₁ - x := by linarith [hx.2]
  have q3 : (x - xm) ^ 2 ≤ (x₁ - x₀) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
  have z0 := le_max_left 0 (min (l - κ₂) (κ₁ - l))
  have z1 : max 0 (min (l - κ₂) (κ₁ - l)) ≤ κ₁ - κ₂ := max_le kk (by
    rcases le_total l κ₂ with k | k
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith))
  set E := (x - xm) ^ 2 + max 0 (min (l - κ₂) (κ₁ - l)) with hE
  have E0 : 0 ≤ E := by positivity
  have E1 : E ≤ (x₁ - x₀) ^ 2 + (κ₁ - κ₂) := by linarith
  have ex : ((x, a, b) + (σ * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (x, a, b)).1 = x - σ * τ * ((x - x₀) * (x₁ - x) * E * Dx f₁ f₂ f₃ f₄ (x, a, b)) := by
    simp only [Vf, xi, ← hl, ← hE, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rw [ex]
      have u1 := abs_le.1 (sl (u := x - x₀) (w := (x₁ - x) * E * Dx f₁ f₂ f₃ f₄ (x, a, b)) q1 (W := (x₁ - x₀) * ((x₁ - x₀) ^ 2 + (κ₁ - κ₂)) * (2 * H)) (by
        rw [abs_mul, abs_mul, abs_of_nonneg q2, abs_of_nonneg E0]
        exact mul_le_mul (mul_le_mul (by linarith) E1 E0 L0.le) dD (abs_nonneg _) (by positivity)) (sW (by linarith)))
      have u2 := abs_le.1 (sl (u := x₁ - x) (w := (x - x₀) * E * Dx f₁ f₂ f₃ f₄ (x, a, b)) q2 (W := (x₁ - x₀) * ((x₁ - x₀) ^ 2 + (κ₁ - κ₂)) * (2 * H)) (by
        rw [abs_mul, abs_mul, abs_of_nonneg q1, abs_of_nonneg E0]
        exact mul_le_mul (mul_le_mul (by linarith) E1 E0 L0.le) dD (abs_nonneg _) (by positivity)) (sW (by linarith)))
      rw [show (x - x₀) * ((x₁ - x) * E * Dx f₁ f₂ f₃ f₄ (x, a, b)) = (x - x₀) * (x₁ - x) * E * Dx f₁ f₂ f₃ f₄ (x, a, b) by ring] at u1
      rw [show (x₁ - x) * ((x - x₀) * E * Dx f₁ f₂ f₃ f₄ (x, a, b)) = (x - x₀) * (x₁ - x) * E * Dx f₁ f₂ f₃ f₄ (x, a, b) by ring] at u2
      constructor <;> linarith [u1.2, u2.1]
    · have r1 : 0 ≤ R - a := by linarith [ha.2]
      have r2 : 0 ≤ R + a := by linarith [ha.1]
      have u1 := abs_le.1 (sl (u := R - a) (w := (R + a) * Da f₂ f₃ (x, a, b)) r1 (W := 2 * R * (H + R)) (by
        rw [abs_mul, abs_of_nonneg r2]; exact mul_le_mul (by linarith) dA (abs_nonneg _) (by positivity)) (sW (by linarith)))
      have u2 := abs_le.1 (sl (u := R + a) (w := (R - a) * Da f₂ f₃ (x, a, b)) r2 (W := 2 * R * (H + R)) (by
        rw [abs_mul, abs_of_nonneg r1]; exact mul_le_mul (by linarith) dA (abs_nonneg _) (by positivity)) (sW (by linarith)))
      have ea : ((x, a, b) + (σ * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (x, a, b)).2.1 = a - σ * τ * ((R - a) * ((R + a) * Da f₂ f₃ (x, a, b))) := by
        simp only [Vf, om, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
      rw [ea]
      rw [show (R + a) * ((R - a) * Da f₂ f₃ (x, a, b)) = (R - a) * ((R + a) * Da f₂ f₃ (x, a, b)) by ring] at u2
      constructor <;> linarith [u1.1, u2.2]
    · have eb : ((x, a, b) + (σ * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (x, a, b)).2.2 = b - σ * τ * Db f₃ f₄ (x, a, b) := by
        simp only [Vf, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      rw [eb]; simp only [Db]
      exact abs_le.1 (b_step (q := f₄ (x - b) - f₃ (x + a - b)) (H := H) s0 (s1.trans τ1) (abs_le.2 ⟨by linarith [(T.r₃ (x + a - b)).2, (T.r₄ (x - b)).1], by linarith [(T.r₃ (x + a - b)).1, (T.r₄ (x - b)).2]⟩) (by linarith) (abs_le.2 hb))
  · intro hlκ
    have ze : max 0 (min (l - κ₂) (κ₁ - l)) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
    rw [ex]
    have u := abs_le.1 (sl (u := |x - xm|) (w := (x - x₀) * (x₁ - x) * |x - xm| * Dx f₁ f₂ f₃ f₄ (x, a, b)) (abs_nonneg _) (W := (x₁ - x₀) ^ 2 * (x₁ - x₀) * (2 * H)) (by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg q1, abs_of_nonneg q2, abs_abs]
      refine mul_le_mul (mul_le_mul ?_ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)) dD (abs_nonneg _) (by positivity)
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) q2 L0.le) (sW (by linarith)))
    rw [show |x - xm| * ((x - x₀) * (x₁ - x) * |x - xm| * Dx f₁ f₂ f₃ f₄ (x, a, b)) = (x - x₀) * (x₁ - x) * E * Dx f₁ f₂ f₃ f₄ (x, a, b) by rw [hE, ze, add_zero, ← sq_abs (x - xm)]; ring] at u
    simp only
    constructor
    · intro k; rw [abs_of_nonpos (by linarith : x - xm ≤ 0)] at u; linarith [u.1]
    · intro k; rw [abs_of_nonneg (by linarith : 0 ≤ x - xm)] at u; linarith [u.2]

end Flow

section Orbit

open ParW368 (P4 Al Dx Da Db P4_line P4_cont near_level P4_near)

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {H h x₀ xm x₁ κ₁ κ₂ δ L R R' M : ℝ}

/-- A quantity that falls by `m` in each step as long as it is `≥ c`. -/
lemma iter_desc {α : Type*} {g : α → α} {F : α → ℝ} {S : Set α} {c m : ℝ} (m0 : 0 < m) (inv : ∀ z ∈ S, g z ∈ S) (d : ∀ z ∈ S, c ≤ F z → F (g z) ≤ F z - m) (s : ∀ z ∈ S, F z ≤ c → F (g z) ≤ c) :
    ∀ n : ℕ, ∀ z ∈ S, F z - n * m ≤ c → F (g^[n] z) ≤ c := by
  intro n
  induction n with
  | zero => intro z _ h; simpa using h
  | succ n ih =>
    intro z hz h
    rw [Function.iterate_succ_apply]
    refine ih (g z) (inv z hz) ?_
    push_cast at h
    rcases le_total c (F z) with k | k
    · linarith [d z hz k]
    · have : 0 ≤ (n : ℝ) * m := by positivity
      linarith [s z hz k]
lemma iter_inv {α : Type*} {g : α → α} {S : Set α} (inv : ∀ z ∈ S, g z ∈ S) (n : ℕ) : ∀ z ∈ S, g^[n] z ∈ S := by
  induction n with
  | zero => exact fun z hz => hz
  | succ n ih => intro z hz; rw [Function.iterate_succ_apply]; exact ih _ (inv z hz)

/-- One step `z ↦ z + στV(z)`. -/
noncomputable def et (f₁ f₂ f₃ f₄ : ℝ → ℝ) (x₀ xm x₁ κ₁ κ₂ R τ σ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := z + (σ * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R z

/-- **The orbits.** Points `(xm, a, b)` with `|a|, |b| ≤ R'`, moved by `k` steps and a part `σ` of a step (not `k = 0`, `σ = 0`). They never come back to their starting point; a point with `|a| = R'` or `|b| = R'` changes this coordinate; and after a fixed number of steps no point has `x ≤ xm` and the old `a`, `b`. -/
theorem Slab.orbit (T : Slab f₁ f₂ f₃ f₄ H h x₀ xm x₁ κ₁ κ₂ δ L R R' M) : ∃ τ > 0, ∃ n : ℕ, 1 ≤ n ∧ ∀ y : ℝ × ℝ, |y.1| ≤ R' → |y.2| ≤ R' →
    (∀ k : ℕ, ∀ σ ∈ Icc (0 : ℝ) 1, 0 < σ ∨ 1 ≤ k → ∀ w, w = et f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R τ σ ((et f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R τ 1)^[k] (xm, y.1, y.2)) →
      w ≠ (xm, y.1, y.2) ∧ (|y.1| = R' → w.2.1 ≠ y.1) ∧ (|y.2| = R' → w.2.2 ≠ y.2)) ∧
    ∀ w, w = (et f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R τ 1)^[n] (xm, y.1, y.2) → w.2 = y → xm < w.1 := by
  have H0 := T.H0; have R1 := T.R1; have R2 := T.R2; have δ0 := T.δ0; have κκ := T.κκ; have Lκ := T.Lκ; have o0 := T.o₀; have o1 := T.o₁; have Mκ := T.Mκ
  obtain ⟨τ, τp, m, m0, st⟩ := T.step
  set Q := Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R with hQd
  set P := P4 f₁ f₂ f₃ f₄ with hP
  set g := et f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R τ with hg
  have sm : ∀ z ∈ Q, ∀ σ ∈ Icc (0 : ℝ) 1, _ := fun z hz σ hσ => st z hz σ hσ (g σ z) rfl
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- over `xm`, outside the middle levels, `x` does not change
  have fix : ∀ z : ℝ × ℝ × ℝ, z.1 = xm → (P z ≤ κ₂ ∨ κ₁ ≤ P z) → ∀ σ, (g σ z).1 = xm := fun z hz hl σ => by
    have : (g σ z).1 = z.1 + σ * τ * (-(xi x₀ xm x₁ κ₁ κ₂ z.1 (P z) * Dx f₁ f₂ f₃ f₄ z)) := rfl
    rw [this, hz, xi_mid hl]; ring
  set S₁ : Set (ℝ × ℝ × ℝ) := {z | z ∈ Q ∧ P z ≤ M ∧ (z.1 = xm ∨ P z ≤ κ₁)} with hS₁
  have low1 : ∀ z ∈ Q, P z ≤ κ₁ → ∀ σ ∈ Icc (0 : ℝ) 1, P (g σ z) ≤ κ₁ := fun z hz k σ hσ => by
    obtain ⟨-, b, c, -, -⟩ := sm z hz σ hσ
    have s0 : 0 ≤ m * σ := mul_nonneg m0.le hσ.1
    rcases le_total (κ₂ - δ) (P z) with q | q
    · linarith [c (Or.inl ⟨q, by linarith⟩)]
    · linarith [(abs_lt.1 b).2]
  have str1 : ∀ z ∈ S₁, κ₂ - δ ≤ P z → z ∈ Str f₁ f₂ f₃ f₄ xm κ₁ κ₂ δ L M := fun z hz q => by
    rcases le_total (P z) κ₁ with k | k
    · exact Or.inl ⟨q, by show P z ≤ _; linarith⟩
    · rcases hz.2.2 with e | e
      · exact Or.inr (Or.inl ⟨e, k, hz.2.1⟩)
      · exact Or.inl ⟨q, by show P z ≤ _; linarith⟩
  have inv1 : ∀ z ∈ S₁, g 1 z ∈ S₁ := fun z hz => by
    obtain ⟨a, b, c, d, -⟩ := sm z hz.1 1 I1
    by_cases k : P z ≤ κ₁
    · have := low1 z hz.1 k 1 I1
      exact ⟨a, by linarith, Or.inr this⟩
    · push Not at k
      have e := hz.2.2.resolve_right (not_le.2 k)
      exact ⟨a, by linarith [c (str1 z hz (by linarith)), hz.2.1], Or.inl (fix z e (Or.inr k.le) 1)⟩
  -- the level after one more step, compared with the level `v` of the start
  have lv : ∀ v, -L + δ < v → ∀ w ∈ S₁, P w ≤ v → (v ≤ κ₂ → w.1 = xm) → ∀ σ ∈ Icc (0 : ℝ) 1, P (g σ w) ≤ v ∧ (P w < v ∨ 0 < σ → P (g σ w) < v) ∧ (v ≤ κ₂ → (g σ w).1 = xm) := fun v hv w hw h1 h2 σ hσ => by
    obtain ⟨a, b, c, d, -⟩ := sm w hw.1 σ hσ
    have b2 := (abs_lt.1 b).2
    have s0 : 0 ≤ m * σ := mul_nonneg m0.le hσ.1
    have fin : P (g σ w) ≤ P w - m * σ ∨ P (g σ w) < v := by
      by_cases k : v ≤ κ₂
      · by_cases q : -L - δ ≤ P w
        · exact Or.inl (c (Or.inr (Or.inr ⟨(h2 k).le, q, h1.trans k⟩)))
        · right; push Not at q; linarith
      · push Not at k
        by_cases q : κ₂ - δ ≤ P w
        · exact Or.inl (c (str1 w hw q))
        · right; push Not at q; linarith
    refine ⟨by rcases fin with f | f <;> linarith, fun k => ?_, fun k => fix w (h2 k) (Or.inl (h1.trans k)) σ⟩
    rcases fin with f | f
    · rcases k with k | k
      · linarith
      · have := mul_pos m0 k; linarith
    · exact f
  -- the coordinates `a` and `b`
  have ea : ∀ (z : ℝ × ℝ × ℝ) σ, (g σ z).2.1 = z.2.1 - σ * τ * (om R z.2.1 * Da f₂ f₃ z) := fun z σ => by
    show z.2.1 + σ * τ * (-(om R z.2.1 * Da f₂ f₃ z)) = _; ring
  have eb : ∀ (z : ℝ × ℝ × ℝ) σ, (g σ z).2.2 = z.2.2 - σ * τ * Db f₃ f₄ z := fun z σ => by
    show z.2.2 + σ * τ * (-Db f₃ f₄ z) = _; ring
  have up : ∀ w ∈ Q, ∀ σ ∈ Icc (0 : ℝ) 1, (R' ≤ w.2.1 → w.2.1 ≤ (g σ w).2.1 ∧ (w.2.1 = R' → 0 < σ → R' < (g σ w).2.1)) ∧ (w.2.1 ≤ -R' → (g σ w).2.1 ≤ w.2.1 ∧ (w.2.1 = -R' → 0 < σ → (g σ w).2.1 < -R')) := fun w hw σ hσ => by
    have s0 : 0 ≤ σ * τ := mul_nonneg hσ.1 τp.le
    have o1 : 0 ≤ om R w.2.1 := mul_nonneg (by linarith [hw.2.1.2]) (by linarith [hw.2.1.1])
    have r2 := T.r₂ (w.1 + w.2.1); have r3 := T.r₃ (w.1 + w.2.1 - w.2.2)
    rw [ea]
    constructor
    · intro k
      have dn : 0 < -Da f₂ f₃ w := by simp only [Da]; linarith
      have p := mul_nonneg s0 (mul_nonneg o1 dn.le)
      refine ⟨by linarith, fun e hs => ?_⟩
      have o2 : 0 < om R w.2.1 := by rw [e]; exact mul_pos (by linarith) (by linarith)
      have := mul_pos (mul_pos hs τp) (mul_pos o2 dn); linarith
    · intro k
      have dn : 0 < Da f₂ f₃ w := by simp only [Da]; linarith
      have p := mul_nonneg s0 (mul_nonneg o1 dn.le)
      refine ⟨by linarith, fun e hs => ?_⟩
      have o2 : 0 < om R w.2.1 := by rw [e]; exact mul_pos (by linarith) (by linarith)
      have := mul_pos (mul_pos hs τp) (mul_pos o2 dn); linarith
  have inb : ∀ w ∈ Q, ∀ σ ∈ Icc (0 : ℝ) 1, (w.2.2 ≤ R' → (g σ w).2.2 ≤ R' ∧ (w.2.2 < R' ∨ 0 < σ → (g σ w).2.2 < R')) ∧ (-R' ≤ w.2.2 → -R' ≤ (g σ w).2.2 ∧ (-R' < w.2.2 ∨ 0 < σ → -R' < (g σ w).2.2)) := fun w hw σ hσ => by
    have s0 : 0 ≤ σ * τ := mul_nonneg hσ.1 τp.le
    have s1 : σ * τ ≤ 1 := by nlinarith [hσ.2, (sm w hw σ hσ).2.2.2.2]
    have r3 := T.r₃ (w.1 + w.2.1 - w.2.2); have r4 := T.r₄ (w.1 - w.2.2)
    rw [eb]; simp only [Db]
    set q := f₄ (w.1 - w.2.2) - f₃ (w.1 + w.2.1 - w.2.2) with hq
    have id1 : R' - (w.2.2 - σ * τ * (q + w.2.2)) = (1 - σ * τ) * (R' - w.2.2) + σ * τ * (R' + q) := by ring
    have id2 : w.2.2 - σ * τ * (q + w.2.2) + R' = (1 - σ * τ) * (w.2.2 + R') + σ * τ * (R' - q) := by ring
    have c0 : 0 ≤ 1 - σ * τ := by linarith
    constructor
    · intro k
      have p1 := mul_nonneg c0 (by linarith : 0 ≤ R' - w.2.2)
      have p2 := mul_nonneg s0 (by linarith : 0 ≤ R' + q)
      refine ⟨by linarith, fun hs => ?_⟩
      by_cases hs' : 0 < σ
      · have := mul_pos (mul_pos hs' τp) (by linarith : 0 < R' + q); linarith
      · have : σ = 0 := le_antisymm (not_lt.1 hs') hσ.1
        rw [this]; linarith [hs.resolve_right hs']
    · intro k
      have p1 := mul_nonneg c0 (by linarith : 0 ≤ w.2.2 + R')
      have p2 := mul_nonneg s0 (by linarith : 0 ≤ R' - q)
      refine ⟨by linarith, fun hs => ?_⟩
      by_cases hs' : 0 < σ
      · have := mul_pos (mul_pos hs' τp) (by linarith : 0 < R' - q); linarith
      · have : σ = 0 := le_antisymm (not_lt.1 hs') hσ.1
        rw [this]; linarith [hs.resolve_right hs']
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((M - κ₁) / m)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((κ₁ - κ₂) / m)
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge ((κ₂ + L) / m)
  rw [div_le_iff₀ m0] at hn₁ hn₂ hn₃
  refine ⟨τ, τp, (n₃ + n₂) + (n₁ + 1), by omega, fun y ya yb => ?_⟩
  obtain ⟨a, b⟩ := y
  simp only at ya yb ⊢
  obtain ⟨a1, a2⟩ := abs_le.1 ya
  obtain ⟨b1, b2⟩ := abs_le.1 yb
  have hm : xm ∈ Icc x₀ x₁ := ⟨o0.le, o1.le⟩
  have z1 : (xm, a, b) ∈ S₁ := ⟨⟨hm, ⟨by show -R ≤ a; linarith, by show a ≤ R; linarith⟩, ⟨by show -R ≤ b; linarith, by show b ≤ R; linarith⟩⟩, T.top a b ya yb, Or.inl rfl⟩
  have vl : -L + δ < P (xm, a, b) := T.low xm hm a b ya
  have orb : ∀ k, (g 1)^[k] (xm, a, b) ∈ S₁ := fun k => iter_inv inv1 k _ z1
  have lvk : ∀ k, P ((g 1)^[k] (xm, a, b)) ≤ P (xm, a, b) ∧ (1 ≤ k → P ((g 1)^[k] (xm, a, b)) < P (xm, a, b)) ∧ (P (xm, a, b) ≤ κ₂ → ((g 1)^[k] (xm, a, b)).1 = xm) := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, fun h => absurd h (by norm_num), fun _ => rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨q1, q2, q3⟩ := lv _ vl _ (orb k) ih.1 ih.2.2 1 I1
      exact ⟨q1, fun _ => q2 (Or.inr one_pos), q3⟩
  have ak : ∀ k, (a = R' → R' ≤ ((g 1)^[k] (xm, a, b)).2.1 ∧ (1 ≤ k → R' < ((g 1)^[k] (xm, a, b)).2.1)) ∧ (a = -R' → ((g 1)^[k] (xm, a, b)).2.1 ≤ -R' ∧ (1 ≤ k → ((g 1)^[k] (xm, a, b)).2.1 < -R')) := by
    intro k
    induction k with
    | zero => exact ⟨fun e => ⟨e.ge, fun h => absurd h (by norm_num)⟩, fun e => ⟨e.le, fun h => absurd h (by norm_num)⟩⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨u1, u2⟩ := up _ (orb k).1 1 I1
      constructor
      · intro e
        obtain ⟨v1, v2⟩ := u1 (ih.1 e).1
        have : R' < (g 1 ((g 1)^[k] (xm, a, b))).2.1 := by
          rcases (ih.1 e).1.eq_or_lt with q | q
          · exact v2 q.symm one_pos
          · linarith
        exact ⟨this.le, fun _ => this⟩
      · intro e
        obtain ⟨v1, v2⟩ := u2 (ih.2 e).1
        have : (g 1 ((g 1)^[k] (xm, a, b))).2.1 < -R' := by
          rcases (ih.2 e).1.eq_or_lt with q | q
          · exact v2 q one_pos
          · linarith
        exact ⟨this.le, fun _ => this⟩
  have bk : ∀ k, (((g 1)^[k] (xm, a, b)).2.2 ≤ R' ∧ (1 ≤ k → ((g 1)^[k] (xm, a, b)).2.2 < R')) ∧ (-R' ≤ ((g 1)^[k] (xm, a, b)).2.2 ∧ (1 ≤ k → -R' < ((g 1)^[k] (xm, a, b)).2.2)) := by
    intro k
    induction k with
    | zero => exact ⟨⟨b2, fun h => absurd h (by norm_num)⟩, ⟨b1, fun h => absurd h (by norm_num)⟩⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨u1, u2⟩ := inb _ (orb k).1 1 I1
      have v1 := u1 ih.1.1
      have v2 := u2 ih.2.1
      exact ⟨⟨v1.1, fun _ => v1.2 (Or.inr one_pos)⟩, ⟨v2.1, fun _ => v2.2 (Or.inr one_pos)⟩⟩
  constructor
  · rintro k σ hσ hk w rfl
    set u := (g 1)^[k] (xm, a, b) with hu
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := (lv _ vl u (orb k) (lvk k).1 (lvk k).2.2 σ hσ).2.1 (hk.symm.imp (lvk k).2.1 id)
      rw [show g σ u = (xm, a, b) from e] at this; exact lt_irrefl _ this
    · obtain ⟨u1, u2⟩ := up u (orb k).1 σ hσ
      have R0 : 0 < R' := by linarith
      rcases (abs_eq R0.le).1 e with e | e
      · obtain ⟨v1, v2⟩ := u1 ((ak k).1 e).1
        have : R' < (g σ u).2.1 := by
          rcases hk with q | q
          · rcases ((ak k).1 e).1.eq_or_lt with r | r
            · exact v2 r.symm q
            · linarith
          · linarith [((ak k).1 e).2 q]
        rw [e]; exact this.ne'
      · obtain ⟨v1, v2⟩ := u2 ((ak k).2 e).1
        have : (g σ u).2.1 < -R' := by
          rcases hk with q | q
          · rcases ((ak k).2 e).1.eq_or_lt with r | r
            · exact v2 r q
            · linarith
          · linarith [((ak k).2 e).2 q]
        rw [e]; exact this.ne
    · obtain ⟨u1, u2⟩ := inb u (orb k).1 σ hσ
      have R0 : 0 < R' := by linarith
      rcases (abs_eq R0.le).1 e with e | e
      · rw [e]; exact ((u1 (bk k).1.1).2 (hk.symm.imp (bk k).1.2 id)).ne
      · rw [e]; exact ((u2 (bk k).2.1).2 (hk.symm.imp (bk k).2.2 id)).ne'
  · rintro w rfl hw
    set S₂ : Set (ℝ × ℝ × ℝ) := {z | z ∈ Q ∧ P z ≤ κ₁} with hS₂
    set S₃ : Set (ℝ × ℝ × ℝ) := {z | z ∈ Q ∧ P z ≤ κ₂ ∧ z.1 ≤ xm} with hS₃
    set S₄ : Set (ℝ × ℝ × ℝ) := {z | z ∈ Q ∧ P z ≤ κ₂ ∧ xm ≤ z.1} with hS₄
    have low2 : ∀ z ∈ Q, P z ≤ κ₂ → P (g 1 z) ≤ κ₂ := fun z hz k => by
      obtain ⟨-, b, c, -, -⟩ := sm z hz 1 I1
      rcases le_total (κ₂ - δ) (P z) with q | q
      · linarith [c (Or.inl ⟨q, by show P z ≤ _; linarith⟩)]
      · linarith [(abs_lt.1 b).2]
    have inv2 : ∀ z ∈ S₂, g 1 z ∈ S₂ := fun z hz => ⟨(sm z hz.1 1 I1).1, low1 z hz.1 hz.2 1 I1⟩
    have inv3 : ∀ z ∈ S₃, g 1 z ∈ S₃ := fun z hz => ⟨(sm z hz.1 1 I1).1, low2 z hz.1 hz.2.1, ((sm z hz.1 1 I1).2.2.2.1 hz.2.1).1 hz.2.2⟩
    have inv4 : ∀ z ∈ S₄, g 1 z ∈ S₄ := fun z hz => ⟨(sm z hz.1 1 I1).1, low2 z hz.1 hz.2.1, ((sm z hz.1 1 I1).2.2.2.1 hz.2.1).2 hz.2.2⟩
    have e1 : P ((g 1)^[n₁ + 1] (xm, a, b)) ≤ κ₁ := iter_desc m0 inv1 (fun z hz k => by have := (sm z hz.1 1 I1).2.2.1 (str1 z hz (by linarith)); linarith) (fun z hz k => low1 z hz.1 k 1 I1) (n₁ + 1) _ z1 (by push_cast; linarith [T.top a b ya yb])
    have e2 := iter_desc m0 inv2 (c := κ₂) (F := P) (fun z hz k => by have := (sm z hz.1 1 I1).2.2.1 (Or.inl ⟨by show _ ≤ P z; linarith, by show P z ≤ _; linarith [hz.2]⟩); linarith) (fun z hz k => low2 z hz.1 k) n₂ _ ⟨(orb (n₁ + 1)).1, e1⟩ (by linarith)
    rw [← Function.iterate_add_apply] at e2
    have e0 := orb (n₂ + (n₁ + 1))
    have ne := (lvk (n₃ + n₂ + (n₁ + 1))).2.1 (by omega)
    by_contra! hx
    have eq : (g 1)^[n₃ + n₂ + (n₁ + 1)] (xm, a, b) = (g 1)^[n₃] ((g 1)^[n₂ + (n₁ + 1)] (xm, a, b)) := by rw [← Function.iterate_add_apply, add_assoc]
    rcases le_total ((g 1)^[n₂ + (n₁ + 1)] (xm, a, b)).1 xm with k | k
    · have e3 := iter_desc m0 inv3 (c := -L) (F := P) (fun z hz k => by have := (sm z hz.1 1 I1).2.2.1 (Or.inr (Or.inr ⟨hz.2.2, by show _ ≤ P z; linarith, hz.2.1⟩)); linarith) (fun z hz k => by
        obtain ⟨-, b, c, -, -⟩ := sm z hz.1 1 I1
        rcases le_total (-L - δ) (P z) with q | q
        · linarith [c (Or.inr (Or.inr ⟨hz.2.2, q, hz.2.1⟩))]
        · linarith [(abs_lt.1 b).2]) n₃ _ ⟨e0.1, e2, k⟩ (by linarith)
      rw [← eq] at e3
      have := T.low _ (orb (n₃ + n₂ + (n₁ + 1))).1.1 ((g 1)^[n₃ + n₂ + (n₁ + 1)] (xm, a, b)).2.1 ((g 1)^[n₃ + n₂ + (n₁ + 1)] (xm, a, b)).2.2 (by rw [hw]; exact ya)
      change _ < P ((g 1)^[n₃ + n₂ + (n₁ + 1)] (xm, a, b)) at this
      linarith
    · have e4 := iter_inv inv4 n₃ _ ⟨e0.1, e2, k⟩
      rw [← eq] at e4
      have : (g 1)^[n₃ + n₂ + (n₁ + 1)] (xm, a, b) = (xm, a, b) := Prod.ext (le_antisymm hx e4.2.2) hw
      rw [this] at ne; exact lt_irrefl _ ne

end Orbit

section AreaRem

open ParW368 (P4 Al Dx Da Db P4_line P4_cont near_level P4_near path_level)

variable {X P : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [NormalSpace X] [TopologicalSpace P] {C : Set X}

/-- `Rem.transport` for a compact space of parameters: it is enough that the zeros in question stay in the interior of the compact set `C`. -/
theorem Rem.transport' [PreconnectedSpace P] [CompactSpace P] {F : P × X → ℂ} {Z Z' : Set (P × X)} (cF : Continuous F) (cZ : IsClosed Z) (cZ' : IsClosed Z') (dis : Disjoint Z Z') (hZ : ∀ z, F z = 0 → z ∈ Z ∪ Z')
    (kC : IsCompact C) (Zc : ∀ z ∈ Z, z.2 ∈ interior C) (p q : P) (R : Rem (fun x => F (p, x)) {x | (p, x) ∈ Z} C) : Rem (fun x => F (q, x)) {x | (q, x) ∈ Z} C := by
  have k : IsCompact Z := (isCompact_univ.prod kC).of_isClosed_subset cZ fun z hz => ⟨mem_univ _, interior_subset (Zc z hz)⟩
  exact Rem.transport cF cZ cZ' dis hZ (k.image continuous_snd) (by rintro _ ⟨z, hz, rfl⟩; exact Zc z hz) (fun z hz => ⟨z, hz, rfl⟩) p q R

omit [T2Space X] [LocallyCompactSpace X] [NormalSpace X] in
/-- A constant factor. -/
lemma Rem.smul {f : X → ℂ} {K : Set X} (h : Rem f K C) {c : ℂ} (c0 : c ≠ 0) : Rem (fun x => c * f x) K C := by
  obtain ⟨u, h, a, b, d, e, i, j⟩ := h
  exact ⟨u, fun x => c * h x, a, continuous_const.mul b, d, fun x hx => by simp only [e x hx]; ring, fun x hx => mul_ne_zero c0 (i x hx), j⟩

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {H h x₀ xm x₁ κ₁ κ₂ δ L R R' M : ℝ}

/-- The two equations of a near-square over the place `x` of `A`, as one complex function of `(a, b)`. -/
noncomputable def Eq2 (f₂ f₃ f₄ : ℝ → ℝ) (x : ℝ) (y : ℝ × ℝ) : ℂ := ⟨Da f₂ f₃ (x, y.1, y.2), Db f₃ f₄ (x, y.1, y.2)⟩

/-- `(a, b)` moved into the square `[-R', R']²`. -/
noncomputable def cl (R' : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (max (-R') (min R' y.1), max (-R') (min R' y.2))
lemma cl_cont : Continuous (cl R') := by unfold cl; fun_prop
lemma cl_le (h : 0 ≤ R') (y : ℝ × ℝ) : |(cl R' y).1| ≤ R' ∧ |(cl R' y).2| ≤ R' :=
  ⟨abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
lemma cl_id {y : ℝ × ℝ} (h1 : |y.1| ≤ R') (h2 : |y.2| ≤ R') : cl R' y = y := by
  obtain ⟨a, b⟩ := abs_le.1 h1; obtain ⟨c, d⟩ := abs_le.1 h2
  exact Prod.ext (by simp only [cl]; rw [min_eq_right b, max_eq_right a]) (by simp only [cl]; rw [min_eq_right d, max_eq_right c])
lemma cl_one {R' x : ℝ} (h : 0 < R') (k : |max (-R') (min R' x)| ≠ R') : |x| < R' := by
  by_contra! q
  rcases le_abs.1 q with q | q
  · exact k (by rw [min_eq_left q, max_eq_right (by linarith), abs_of_pos h])
  · exact k (by rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos h])
lemma mem_int {y : ℝ × ℝ} (h1 : |y.1| < R') (h2 : |y.2| < R') : y ∈ interior (Metric.closedBall (0 : ℝ × ℝ) R') :=
  Metric.ball_subset_interior_closedBall (by rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt h1 h2)
lemma mem_cb {y : ℝ × ℝ} (h : y ∈ Metric.closedBall (0 : ℝ × ℝ) R') : |y.1| ≤ R' ∧ |y.2| ≤ R' := by
  rw [mem_closedBall_zero_iff, Prod.norm_def] at h; exact max_le_iff.1 h

/-- **The near-squares with `D > 0` over `xm` are removable.** -/
theorem Slab.rem (T : Slab f₁ f₂ f₃ f₄ H h x₀ xm x₁ κ₁ κ₂ δ L R R' M) :
    Rem (Eq2 f₂ f₃ f₄ xm) {y | Eq2 f₂ f₃ f₄ xm y = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (xm, y.1, y.2)} (Metric.closedBall 0 R') := by
  have H0 := T.H0; have R1 := T.R1; have R2 := T.R2
  have R0 : 0 < R' := by linarith
  obtain ⟨τ, τp, n, n1, orb⟩ := T.orbit
  set g := et f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R τ with hg
  set B := Metric.closedBall (0 : ℝ × ℝ) R' with hB
  have kB : IsCompact B := isCompact_closedBall _ _
  have cV := T.cV
  have cg : Continuous fun p : ℝ × (ℝ × ℝ × ℝ) => g p.1 p.2 := by
    show Continuous fun p : ℝ × (ℝ × ℝ × ℝ) => p.2 + (p.1 * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R p.2
    fun_prop
  have c1 : Continuous (g 1) := cg.comp (continuous_const.prodMk continuous_id)
  set s : ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (xm, (cl R' y).1, (cl R' y).2) with hs
  have cs : Continuous s := by have := cl_cont (R' := R'); fun_prop
  -- the displacement after `k` steps and a part of a step
  set w : ℕ → unitInterval × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun k p => g p.1 ((g 1)^[k] (s p.2)) - s p.2 with hw
  have cw : ∀ k, Continuous (w k) := fun k => (cg.comp ((continuous_subtype_val.comp continuous_fst).prodMk ((c1.iterate k).comp (cs.comp continuous_snd)))).sub (cs.comp continuous_snd)
  set F : ℕ → unitInterval × (ℝ × ℝ) → ℂ := fun k p => ⟨(w k p).2.1, (w k p).2.2⟩ with hF
  have cc : ∀ {Y : Type} [TopologicalSpace Y] {u v : Y → ℝ}, Continuous u → Continuous v → Continuous fun y => (⟨u y, v y⟩ : ℂ) := fun hu hv => Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk hv)
  have cF : ∀ k, Continuous (F k) := fun k => cc ((cw k).snd.fst) ((cw k).snd.snd)
  have F0 : ∀ k p, F k p = 0 → (w k p).2.1 = 0 ∧ (w k p).2.2 = 0 := fun k p h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have key : ∀ k (p : unitInterval × (ℝ × ℝ)), (0 < (p.1 : ℝ) ∨ 1 ≤ k) → F k p = 0 → (w k p).1 ≠ 0 ∧ |p.2.1| < R' ∧ |p.2.2| < R' := fun k p hk h => by
    obtain ⟨e1, e2⟩ := F0 k p h
    obtain ⟨q1, q2, q3⟩ := (orb (cl R' p.2) (cl_le R0.le _).1 (cl_le R0.le _).2).1 k p.1 p.1.2 hk _ rfl
    refine ⟨fun e => q1 ?_, cl_one R0 fun k => ?_, cl_one R0 fun k => ?_⟩
    · exact sub_eq_zero.1 (Prod.ext e (Prod.ext e1 e2))
    · exact q2 k (sub_eq_zero.1 e1)
    · exact q3 k (sub_eq_zero.1 e2)
  -- one step back
  have back : ∀ k, 1 ≤ k → Rem (fun y => F k (1, y)) {y | F k (1, y) = 0 ∧ (w k (1, y)).1 ≤ 0} B → Rem (fun y => F k (0, y)) {y | F k (0, y) = 0 ∧ (w k (0, y)).1 ≤ 0} B := fun k hk h =>
    Rem.transport' (Z := {p | F k p = 0 ∧ (w k p).1 ≤ 0}) (Z' := {p | F k p = 0 ∧ 0 ≤ (w k p).1}) (cF k) ((isClosed_eq (cF k) continuous_const).inter (isClosed_le (cw k).fst continuous_const)) ((isClosed_eq (cF k) continuous_const).inter (isClosed_le continuous_const (cw k).fst))
      (disjoint_left.2 fun p h1 h2 => (key k p (Or.inr hk) h1.1).1 (le_antisymm h1.2 h2.2)) (fun p hp => (le_total (w k p).1 0).imp (fun q => ⟨hp, q⟩) fun q => ⟨hp, q⟩) kB (fun p hp => mem_int (key k p (Or.inr hk) hp.1).2.1 (key k p (Or.inr hk) hp.1).2.2) 1 0 h
  have g0 : ∀ z, g 0 z = z := fun z => by show z + ((0 : ℝ) * τ) • _ = z; rw [zero_mul, zero_smul, add_zero]
  have join : ∀ k y, w (k + 1) (0, y) = w k (1, y) := fun k y => by
    show g ((0 : unitInterval) : ℝ) ((g 1)^[k + 1] (s y)) - s y = g ((1 : unitInterval) : ℝ) ((g 1)^[k] (s y)) - s y
    rw [Function.iterate_succ_apply']
    exact congrArg (· - s y) (g0 _)
  have joinF : ∀ k y, F (k + 1) (0, y) = F k (1, y) := fun k y => by simp only [hF, join]
  have last : Rem (fun y => F n (0, y)) {y | F n (0, y) = 0 ∧ (w n (0, y)).1 ≤ 0} B := by
    have : {y | F n (0, y) = 0 ∧ (w n (0, y)).1 ≤ 0} = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => by
      obtain ⟨e1, e2⟩ := F0 n _ hy.1
      have q := (orb (cl R' y) (cl_le R0.le _).1 (cl_le R0.le _).2).2 (g 0 ((g 1)^[n] (s y))) (g0 _) (Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2))
      have : (w n (0, y)).1 = (g 0 ((g 1)^[n] (s y))).1 - xm := rfl
      linarith [hy.2]
    rw [this]; exact Rem.empty ((cF n).comp (continuous_const.prodMk continuous_id))
  have all : ∀ j, j + 1 ≤ n → Rem (fun y => F (n - 1 - j) (1, y)) {y | F (n - 1 - j) (1, y) = 0 ∧ (w (n - 1 - j) (1, y)).1 ≤ 0} B := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : n = n - 1 - 0 + 1 := by omega
      rw [e] at last
      simpa only [joinF, join] using last
    | succ j ih =>
      intro hj
      have := back (n - 1 - j) (by omega) (ih (by omega))
      rw [show n - 1 - j = n - 1 - (j + 1) + 1 by omega] at this
      simpa only [joinF, join] using this
  have first := all (n - 1) (by omega)
  rw [show n - 1 - (n - 1) = 0 by omega] at first
  -- from the field to the two equations
  have om0 : ∀ y, 0 < om R (cl R' y).1 := fun y => by
    obtain ⟨a, b⟩ := abs_le.1 (cl_le R0.le y).1
    exact mul_pos (by linarith) (by linarith)
  set u : unitInterval × (ℝ × ℝ) → ℂ := fun p => ⟨((1 - p.1) + p.1 * (τ * om R (cl R' p.2).1)) * Da f₂ f₃ (s p.2), ((1 - p.1) + p.1 * τ) * Db f₃ f₄ (s p.2)⟩ with hu
  obtain ⟨cx, ca, cb⟩ := T.cD
  have cu : Continuous u := by
    have := cl_cont (R' := R')
    refine cc ?_ ?_ <;> (try unfold om) <;> fun_prop
  have pos : ∀ (t : unitInterval) {r : ℝ}, 0 < r → 0 < (1 - (t : ℝ)) + t * r := fun t r hr => by
    rcases t.2.2.eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith [mul_nonneg t.2.1 hr.le]
  have u0 : ∀ p, u p = 0 → Da f₂ f₃ (s p.2) = 0 ∧ Db f₃ f₄ (s p.2) = 0 := fun p h =>
    ⟨(mul_eq_zero.1 (congrArg Complex.re h : _ * _ = (0 : ℝ))).resolve_left (pos _ (mul_pos τp (om0 _))).ne', (mul_eq_zero.1 (congrArg Complex.im h : _ * _ = (0 : ℝ))).resolve_left (pos _ τp).ne'⟩
  have hm : xm ∈ Icc x₀ x₁ := ⟨T.o₀.le, T.o₁.le⟩
  have small : ∀ y, Da f₂ f₃ (s y) = 0 → Db f₃ f₄ (s y) = 0 → |y.1| < R' ∧ |y.2| < R' := fun y e1 e2 => by
    simp only [Da, Db, hs] at e1 e2
    have r2 := T.r₂ (xm + (cl R' y).1); have r3 := T.r₃ (xm + (cl R' y).1 - (cl R' y).2); have r4 := T.r₄ (xm - (cl R' y).2)
    exact ⟨cl_one R0 (abs_lt.2 ⟨by linarith, by linarith⟩ : |(cl R' y).1| < R').ne, cl_one R0 (abs_lt.2 ⟨by linarith, by linarith⟩ : |(cl R' y).2| < R').ne⟩
  have st : Rem (fun y => u (1, y)) {y | u (1, y) = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (s y)} B := by
    have wv : ∀ y, w 0 (1, y) = (1 * τ) • Vf f₁ f₂ f₃ f₄ x₀ xm x₁ κ₁ κ₂ R (s y) := fun y => add_sub_cancel_left _ _
    have e : ∀ y, u (1, y) = -1 * F 0 (1, y) := fun y => by
      apply Complex.ext
      · simp only [hF, wv, hu]; simp [Vf, hs]; ring
      · simp only [hF, wv, hu]; simp [Vf, hs]
    have := first.smul (c := -1) (by norm_num)
    simp only [← e] at this
    convert this using 1
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : F 0 (1, y) = 0 := by have := e y; rw [h1] at this; simpa using this.symm
      refine ⟨h3, ?_⟩
      rw [wv]
      have x0 := xi_nonneg (xm := xm) (κ₁ := κ₁) (κ₂ := κ₂) (l := P4 f₁ f₂ f₃ f₄ (s y)) hm
      show 1 * τ * -(xi x₀ xm x₁ κ₁ κ₂ xm (P4 f₁ f₂ f₃ f₄ (s y)) * Dx f₁ f₂ f₃ f₄ (s y)) ≤ 0
      have := mul_nonneg τp.le (mul_nonneg x0 h2); linarith
    · rintro ⟨h1, h2⟩
      have h3 : u (1, y) = 0 := by rw [e, h1, mul_zero]
      refine ⟨h3, ?_⟩
      rw [wv] at h2
      change 1 * τ * -(xi x₀ xm x₁ κ₁ κ₂ xm (P4 f₁ f₂ f₃ f₄ (s y)) * Dx f₁ f₂ f₃ f₄ (s y)) ≤ 0 at h2
      have x0 := xi_nonneg (xm := xm) (κ₁ := κ₁) (κ₂ := κ₂) (l := P4 f₁ f₂ f₃ f₄ (s y)) hm
      by_contra! q
      have z := u0 _ h3
      have l := T.lm _ _ z.1 z.2
      have x1 : xi x₀ xm x₁ κ₁ κ₂ xm (P4 f₁ f₂ f₃ f₄ (s y)) ≠ 0 := fun k => by
        rcases xi_zero k with k | k | ⟨-, k | k⟩
        · exact absurd k T.o₀.ne'
        · exact absurd k T.o₁.ne
        · exact absurd l.1 (not_lt.2 k)
        · exact absurd l.2 (not_lt.2 k)
      have := mul_neg_of_pos_of_neg (mul_pos τp (lt_of_le_of_ne x0 x1.symm)) q
      linarith
  have fin := Rem.transport' (Z := {p | u p = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (s p.2)}) (Z' := {p | u p = 0 ∧ Dx f₁ f₂ f₃ f₄ (s p.2) ≤ 0}) cu ((isClosed_eq cu continuous_const).inter (isClosed_le continuous_const (cx.comp (cs.comp continuous_snd)))) ((isClosed_eq cu continuous_const).inter (isClosed_le (cx.comp (cs.comp continuous_snd)) continuous_const))
    (disjoint_left.2 fun p h1 h2 => T.N xm hm _ _ (u0 p h1.1).1 (u0 p h1.1).2 (le_antisymm h2.2 h1.2)) (fun p hp => (le_total 0 (Dx f₁ f₂ f₃ f₄ (s p.2))).imp (fun q => ⟨hp, q⟩) fun q => ⟨hp, q⟩) kB (fun p hp => mem_int (small _ (u0 p hp.1).1 (u0 p hp.1).2).1 (small _ (u0 p hp.1).1 (u0 p hp.1).2).2) 1 0 st
  have uE : ∀ y, u (0, y) = Eq2 f₂ f₃ f₄ xm (cl R' y) := fun y => by apply Complex.ext <;> simp [hu, Eq2, hs]
  have cE : Continuous (Eq2 f₂ f₃ f₄ xm) := cc (ca.comp (by fun_prop)) (cb.comp (by fun_prop))
  have KE : {y | u (0, y) = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (s y)} = {y | Eq2 f₂ f₃ f₄ xm y = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (xm, y.1, y.2)} := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      have q := small y (u0 (0, y) h1).1 (u0 (0, y) h1).2
      have e := cl_id q.1.le q.2.le
      rw [uE, e] at h1; simp only [hs, e] at h2; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have e1 : Da f₂ f₃ (xm, y.1, y.2) = 0 := congrArg Complex.re h1
      have e2 : Db f₃ f₄ (xm, y.1, y.2) = 0 := congrArg Complex.im h1
      have e : cl R' y = y := by
        simp only [Da, Db] at e1 e2
        have r2 := T.r₂ (xm + y.1); have r3 := T.r₃ (xm + y.1 - y.2); have r4 := T.r₄ (xm - y.2)
        exact cl_id (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      exact ⟨by rw [uE, e]; exact h1, by simp only [hs, e]; exact h2⟩
  change Rem (fun y => u (0, y)) {y | u (0, y) = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (s y)} B at fin
  have KB : {y | u (0, y) = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (s y)} ⊆ interior B := fun y hy => mem_int (small _ (u0 (0, y) hy.1).1 (u0 (0, y) hy.1).2).1 (small _ (u0 (0, y) hy.1).1 (u0 (0, y) hy.1).2).2
  have := fin.congr cE (((isClosed_eq (cu.comp (continuous_const.prodMk continuous_id)) continuous_const).inter (isClosed_le continuous_const (cx.comp cs)))) KB fun y hy => by
    rw [uE, cl_id (mem_cb hy).1 (mem_cb hy).2]
  rwa [KE] at this

end AreaRem

section AreaRule

open ParW368 (P4 Al Dx Da Db Pr Pr_cont P4_line P4_cont near_level P4_near)

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {H h x₀ xm x₁ t R' : ℝ}

/-- Four continuous functions with values in `[h, h + H]`. -/
structure Four (f₁ f₂ f₃ f₄ : ℝ → ℝ) (H h : ℝ) : Prop where
  H0 : 0 < H
  c₁ : Continuous f₁
  c₂ : Continuous f₂
  c₃ : Continuous f₃
  c₄ : Continuous f₄
  r₁ : ∀ x, h ≤ f₁ x ∧ f₁ x ≤ h + H
  r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H
  r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H
  r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H

/-- No joint square with `A` over `[u, v]`. -/
def NJ (f₁ f₂ f₃ f₄ : ℝ → ℝ) (u v : ℝ) : Prop := ∀ x ∈ Icc u v, ∀ a b, Da f₂ f₃ (x, a, b) = 0 → Db f₃ f₄ (x, a, b) = 0 → Dx f₁ f₂ f₃ f₄ (x, a, b) ≠ 0

lemma Four.rot (F : Four f₁ f₂ f₃ f₄ H h) : Four f₂ f₃ f₄ f₁ H h := ⟨F.H0, F.c₂, F.c₃, F.c₄, F.c₁, F.r₂, F.r₃, F.r₄, F.r₁⟩

lemma far_alg {P A m R H L δ b c d : ℝ} (p : P - A + R ^ 2 / 2 - b ^ 2 / 2 ≤ H / 2 * (R + c + d)) (q : A ≤ m) (s2 : b ^ 2 ≤ H ^ 2) (s3 : H / 2 * (R + c + d) ≤ H / 2 * (R + (R + H) + H)) (s4 : R * 1 ≤ R * (R / 2 - H)) (k : L + δ + m + 2 * H ^ 2 < R) (H2 : 0 < H ^ 2) : P < -L - δ := by
  have e1 : R * (R / 2 - H) = R ^ 2 / 2 - H * R := by ring
  have e2 : H / 2 * (R + (R + H) + H) = H * R + H ^ 2 := by ring
  linarith
lemma low_alg {P A m a b c R' H L δ : ℝ} (p : -(H / 2 * (|a| + c + |b|)) ≤ P - A + a ^ 2 / 2 - b ^ 2 / 2) (q : -m ≤ A) (s1 : a ^ 2 ≤ R' ^ 2) (s3 : H / 2 * (|a| + c + |b|) ≤ H / 2 * (R' + (R' + |b|) + |b|)) (k : m + R' ^ 2 / 2 + H * R' + H ^ 2 / 2 + δ < L) : -L + δ < P := by
  have s4 := sq_nonneg (|b| - H)
  have e1 : (|b| - H) ^ 2 = b ^ 2 - 2 * (H * |b|) + H ^ 2 := by rw [← sq_abs b]; ring
  have e2 : H / 2 * (R' + (R' + |b|) + |b|) = H * R' + H * |b| := by ring
  linarith

/-- A fall by more than `3H²` on both sides of `xm`. -/
theorem Four.rem_mid (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ f₁ f₂ f₃ f₄ x₀ x₁) (o₀ : x₀ < xm) (o₁ : xm < x₁) (g₀ : Al f₁ f₂ f₃ f₄ xm + 3 * H ^ 2 < Al f₁ f₂ f₃ f₄ x₀) (g₁ : Al f₁ f₂ f₃ f₄ x₁ + 3 * H ^ 2 < Al f₁ f₂ f₃ f₄ xm) (hR : 2 * H < R') :
    Rem (Eq2 f₂ f₃ f₄ xm) {y | Eq2 f₂ f₃ f₄ xm y = 0 ∧ 0 ≤ Dx f₁ f₂ f₃ f₄ (xm, y.1, y.2)} (Metric.closedBall 0 R') := by
  have H0 := F.H0
  have cA : Continuous (Al f₁ f₂ f₃ f₄) := ((Pr_cont F.c₁).sub (Pr_cont F.c₂)).add (Pr_cont F.c₃) |>.sub (Pr_cont F.c₄)
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := x₀) (b := x₁)).exists_bound_of_continuousOn cA.continuousOn
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm x₀ ⟨le_rfl, by linarith⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R') (b := R')).prod (isCompact_Icc (a := -R') (b := R')) |>.exists_bound_of_continuousOn ((P4_cont F.c₁ F.c₂ F.c₃ F.c₄).comp (continuous_const.prodMk continuous_id : Continuous fun y : ℝ × ℝ => (xm, y))).continuousOn
  set A := Al f₁ f₂ f₃ f₄ with hA
  obtain ⟨δ, δ0, d₀, d₁⟩ : ∃ δ > 0, A xm + 3 * H ^ 2 + 4 * δ ≤ A x₀ ∧ A x₁ + 3 * H ^ 2 + 4 * δ ≤ A xm :=
    ⟨min (A x₀ - A xm - 3 * H ^ 2) (A xm - A x₁ - 3 * H ^ 2) / 4, by have := lt_min (by linarith : 0 < A x₀ - A xm - 3 * H ^ 2) (by linarith : 0 < A xm - A x₁ - 3 * H ^ 2); linarith,
      by linarith [min_le_left (A x₀ - A xm - 3 * H ^ 2) (A xm - A x₁ - 3 * H ^ 2)], by linarith [min_le_right (A x₀ - A xm - 3 * H ^ 2) (A xm - A x₁ - 3 * H ^ 2)]⟩
  have H2 : 0 < H ^ 2 := by positivity
  set κ₁ := A xm + 3 / 2 * H ^ 2 + δ with hκ₁
  set κ₂ := A xm - 3 / 2 * H ^ 2 - δ with hκ₂
  set L := m + R' ^ 2 / 2 + H * R' + H ^ 2 / 2 + δ + 1 + |κ₂| with hL
  set R := 2 * H + 2 + R' + L + δ + m + 3 * H ^ 2 with hR'
  have R0 : 0 < R' := by linarith
  have L0 : 0 < L := by have := abs_nonneg κ₂; have := mul_pos H0 R0; positivity
  have nl := fun (x a b : ℝ) h1 h2 => abs_le.1 (near_level (f₁ := f₁) F.c₂ F.c₃ F.c₄ F.r₂ F.r₃ F.r₄ (x := x) (a := a) (b := b) h1 h2)
  have pn := fun (x a b : ℝ) => abs_le.1 (P4_near (f₁ := f₁) F.c₂ F.c₃ F.c₄ F.r₂ F.r₃ F.r₄ x a b)
  have T : Slab f₁ f₂ f₃ f₄ H h x₀ xm x₁ κ₁ κ₂ δ L R R' (max κ₁ M) := by
    refine ⟨H0, F.c₁, F.c₂, F.c₃, F.c₄, F.r₁, F.r₂, F.r₃, F.r₄, N, o₀, o₁, δ0, by linarith, fun a b h1 h2 => ?_, fun a b h1 h2 => ?_, fun a b h1 h2 => ?_, hR, by linarith, fun x hx a b h1 h2 => ?_, fun x hx a b h1 => ?_, ?_, fun a b h1 h2 => ?_, le_max_left _ _⟩
    · linarith [(nl x₀ a b h1 h2).1]
    · constructor <;> linarith [(nl xm a b h1 h2).1, (nl xm a b h1 h2).2]
    · linarith [(nl x₁ a b h1 h2).2]
    · have p := (pn x a b).2
      have q := (abs_le.1 (hm x hx)).2
      have t1 : |a - b| ≤ R + H := (abs_sub a b).trans (by linarith)
      have s1 : a ^ 2 = R ^ 2 := by rw [← sq_abs, h1]
      have s2 : b ^ 2 ≤ H ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [s1, h1] at p
      have s3 : H / 2 * (R + |a - b| + |b|) ≤ H / 2 * (R + (R + H) + H) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have s4 : R * 1 ≤ R * (R / 2 - H) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact far_alg p q s2 s3 s4 (by linarith) H2
    · have p := (pn x a b).1
      have q := (abs_le.1 (hm x hx)).1
      have t1 : |a - b| ≤ R' + |b| := (abs_sub a b).trans (by linarith)
      have s1 : a ^ 2 ≤ R' ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have s3 : H / 2 * (|a| + |a - b| + |b|) ≤ H / 2 * (R' + (R' + |b|) + |b|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have := abs_nonneg κ₂
      exact low_alg p q s1 s3 (by linarith)
    · have := neg_abs_le κ₂
      have := mul_pos H0 R0
      have := sq_nonneg R'
      linarith
    · exact ((le_abs_self _).trans (hM (a, b) ⟨abs_le.1 h1, abs_le.1 h2⟩)).trans (le_max_right _ _)
  exact T.rem

/-- **The equations with any corner free and any place fixed.** The place of `A` is `x = t - μa + νb` (`μ = ν = 0`: `A` is over `t`; `μ = 1, ν = 0`: `B`; `μ = 0, ν = 1`: `D`; `μ = ν = 1`: `C`), and the deviations of the corners from their graphs are shares of `D` (`l = k = 0`: `A` is free; `l = 1, k = 0`: `B`; `l = k = 1`: `C`; `l = 0, k = 1`: `D`). -/
noncomputable def EqG (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t μ ν l k : ℝ) (y : ℝ × ℝ) : ℂ :=
  ⟨Da f₂ f₃ (t - μ * y.1 + ν * y.2, y.1, y.2) - l * Dx f₁ f₂ f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2), Db f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2) + k * Dx f₁ f₂ f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2)⟩
/-- `D` at such a square. -/
noncomputable def DG (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t μ ν : ℝ) (y : ℝ × ℝ) : ℝ := Dx f₁ f₂ f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2)

/-- The near-squares with `D ≥ 0` (`e = 1`) or `D ≤ 0` (`e = -1`) are removable. -/
def RemG (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t μ ν l k e R' : ℝ) : Prop :=
  Rem (EqG f₁ f₂ f₃ f₄ t μ ν l k) {y | EqG f₁ f₂ f₃ f₄ t μ ν l k y = 0 ∧ 0 ≤ e * DG f₁ f₂ f₃ f₄ t μ ν y} (Metric.closedBall 0 R')

lemma EqG_small (F : Four f₁ f₂ f₃ f₄ H h) {μ ν l k : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ} (e : EqG f₁ f₂ f₃ f₄ t μ ν l k y = 0) : |y.1| ≤ H ∧ |y.2| ≤ H := by
  have e1 : Da f₂ f₃ (t - μ * y.1 + ν * y.2, y.1, y.2) - l * Dx f₁ f₂ f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2) = 0 := congrArg Complex.re e
  have e2 : Db f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2) + k * Dx f₁ f₂ f₃ f₄ (t - μ * y.1 + ν * y.2, y.1, y.2) = 0 := congrArg Complex.im e
  simp only [Da, Db, Dx] at e1 e2
  set x := t - μ * y.1 + ν * y.2
  have r1 := F.r₁ x; have r2 := F.r₂ (x + y.1); have r3 := F.r₃ (x + y.1 - y.2); have r4 := F.r₄ (x - y.2)
  set u₁ := f₁ x; set u₂ := f₂ (x + y.1); set u₃ := f₃ (x + y.1 - y.2); set u₄ := f₄ (x - y.2)
  have l0 : 0 ≤ 1 - l := by linarith [hl.2]
  have k0 : 0 ≤ 1 - k := by linarith [hk.2]
  constructor <;> rw [abs_le] <;> constructor
  · linarith [mul_nonneg l0 (by linarith : 0 ≤ u₃ - u₂ + H), mul_nonneg hl.1 (by linarith : 0 ≤ u₄ - u₁ + H)]
  · linarith [mul_nonneg l0 (by linarith : 0 ≤ H - (u₃ - u₂)), mul_nonneg hl.1 (by linarith : 0 ≤ H - (u₄ - u₁))]
  · linarith [mul_nonneg k0 (by linarith : 0 ≤ u₃ - u₄ + H), mul_nonneg hk.1 (by linarith : 0 ≤ u₂ - u₁ + H)]
  · linarith [mul_nonneg k0 (by linarith : 0 ≤ H - (u₃ - u₄)), mul_nonneg hk.1 (by linarith : 0 ≤ H - (u₂ - u₁))]

/-- **The place and the free corner do not matter.** -/
theorem Four.moveG (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ f₁ f₂ f₃ f₄ (x₀ - 2 * H) (x₁ + 2 * H)) (hR : 2 * H < R') {t t' μ μ' ν ν' l l' k k' e : ℝ} (he : e = 1 ∨ e = -1) (ht : t ∈ Icc x₀ x₁) (ht' : t' ∈ Icc x₀ x₁) (hμ : μ ∈ Icc (0 : ℝ) 1) (hμ' : μ' ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1) (hν' : ν' ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) (hl' : l' ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) (hk' : k' ∈ Icc (0 : ℝ) 1) (h : RemG f₁ f₂ f₃ f₄ t μ ν l k e R') : RemG f₁ f₂ f₃ f₄ t' μ' ν' l' k' e R' := by
  have H0 := F.H0
  -- all parameters at once along a segment
  set c : ℝ → ℝ → unitInterval → ℝ := fun u v s => u + s * (v - u) with hc
  have cc : ∀ u v, Continuous (c u v) := fun u v => by simp only [hc]; fun_prop
  have cm : ∀ {u v p q : ℝ} (s : unitInterval), u ∈ Icc p q → v ∈ Icc p q → c u v s ∈ Icc p q := fun {u v p q} s hu hv => by
    have e : c u v s = (1 - s) * u + s * v := by simp only [hc]; ring
    have s0 := s.2.1; have s1 : 0 ≤ 1 - (s : ℝ) := by linarith [s.2.2]
    rw [e]; constructor
    · linarith [mul_le_mul_of_nonneg_left hu.1 s1, mul_le_mul_of_nonneg_left hv.1 s0, (by ring : (1 - (s : ℝ)) * p + s * p = p)]
    · linarith [mul_le_mul_of_nonneg_left hu.2 s1, mul_le_mul_of_nonneg_left hv.2 s0, (by ring : (1 - (s : ℝ)) * q + s * q = q)]
  set E : unitInterval × (ℝ × ℝ) → ℂ := fun p => EqG f₁ f₂ f₃ f₄ (c t t' p.1) (c μ μ' p.1) (c ν ν' p.1) (c l l' p.1) (c k k' p.1) p.2 with hE
  set D : unitInterval × (ℝ × ℝ) → ℝ := fun p => e * DG f₁ f₂ f₃ f₄ (c t t' p.1) (c μ μ' p.1) (c ν ν' p.1) p.2 with hD
  have q1 := F.c₁; have q2 := F.c₂; have q3 := F.c₃; have q4 := F.c₄
  have k1 := cc t t'; have k2 := cc μ μ'; have k3 := cc ν ν'; have k4 := cc l l'; have k5 := cc k k'
  have cE : Continuous E := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;> simp only [Da, Db, Dx] <;> fun_prop
  have cD : Continuous D := by simp only [hD, DG, Dx]; fun_prop
  have sm := fun p (h : E p = 0) => EqG_small F (cm p.1 hl hl') (cm p.1 hk hk') h
  have nz : ∀ p, E p = 0 → D p ≠ 0 := fun p h0 hd => by
    obtain ⟨a1, b1⟩ := sm p h0
    have m1 := cm p.1 hμ hμ'; have m2 := cm p.1 hν hν'; have m3 := cm p.1 ht ht'
    have d0 : DG f₁ f₂ f₃ f₄ (c t t' p.1) (c μ μ' p.1) (c ν ν' p.1) p.2 = 0 := by
      rcases he with rfl | rfl <;> simp only [hD] at hd <;> linarith
    have e1 : Da f₂ f₃ (c t t' p.1 - c μ μ' p.1 * p.2.1 + c ν ν' p.1 * p.2.2, p.2.1, p.2.2) - c l l' p.1 * DG f₁ f₂ f₃ f₄ (c t t' p.1) (c μ μ' p.1) (c ν ν' p.1) p.2 = 0 := congrArg Complex.re h0
    have e2 : Db f₃ f₄ (c t t' p.1 - c μ μ' p.1 * p.2.1 + c ν ν' p.1 * p.2.2, p.2.1, p.2.2) + c k k' p.1 * DG f₁ f₂ f₃ f₄ (c t t' p.1) (c μ μ' p.1) (c ν ν' p.1) p.2 = 0 := congrArg Complex.im h0
    rw [d0, mul_zero, sub_zero] at e1; rw [d0, mul_zero, add_zero] at e2
    have b2 : ∀ {w y : ℝ}, w ∈ Icc (0 : ℝ) 1 → |y| ≤ H → |w * y| ≤ H := fun hw hy => by
      rw [abs_mul, abs_of_nonneg hw.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans hy
    have b3 := abs_le.1 (b2 m1 a1); have b4 := abs_le.1 (b2 m2 b1)
    exact N _ ⟨by linarith [m3.1, b3.2, b4.1], by linarith [m3.2, b3.1, b4.2]⟩ _ _ e1 e2 d0
  have := Rem.transport' (Z := {p | E p = 0 ∧ 0 ≤ D p}) (Z' := {p | E p = 0 ∧ D p ≤ 0}) cE ((isClosed_eq cE continuous_const).inter (isClosed_le continuous_const cD)) ((isClosed_eq cE continuous_const).inter (isClosed_le cD continuous_const))
    (disjoint_left.2 fun p h1 h2 => nz p h1.1 (le_antisymm h2.2 h1.2)) (fun p hp => (le_total 0 (D p)).imp (fun q => ⟨hp, q⟩) fun q => ⟨hp, q⟩) (isCompact_closedBall (0 : ℝ × ℝ) R') (fun p hp => mem_int ((sm p hp.1).1.trans_lt (by linarith)) ((sm p hp.1).2.trans_lt (by linarith))) 0 1
  have v0 : ∀ u v, c u v 0 = u := fun u v => by simp [hc]
  have v1 : ∀ u v, c u v 1 = v := fun u v => by simp [hc]
  have E0 : ∀ y, E (0, y) = EqG f₁ f₂ f₃ f₄ t μ ν l k y := fun y => by simp only [hE, v0]
  have D0 : ∀ y, D (0, y) = e * DG f₁ f₂ f₃ f₄ t μ ν y := fun y => by simp only [hD, v0]
  have E1 : ∀ y, E (1, y) = EqG f₁ f₂ f₃ f₄ t' μ' ν' l' k' y := fun y => by simp only [hE, v1]
  have D1 : ∀ y, D (1, y) = e * DG f₁ f₂ f₃ f₄ t' μ' ν' y := fun y => by simp only [hD, v1]
  have r := this (by
    show Rem (fun y => E (0, y)) {y | E (0, y) = 0 ∧ 0 ≤ D (0, y)} _
    simp only [E0, D0]; exact h)
  change Rem (fun y => E (1, y)) {y | E (1, y) = 0 ∧ 0 ≤ D (1, y)} _ at r
  simp only [E1, D1] at r; exact r

/-- **The area rule, first half:** a fall of the area by more than `6H²` over `[x₀, x₁]` makes the near-squares with `D > 0` removable, over every place and with every corner free. -/
theorem Four.fall (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ f₁ f₂ f₃ f₄ (x₀ - 2 * H) (x₁ + 2 * H)) (hR : 2 * H < R') (h01 : x₀ ≤ x₁) (A : ∫ x in x₀..x₁, (f₁ x - f₂ x + f₃ x - f₄ x) < -(6 * H ^ 2))
    {t μ ν l k : ℝ} (ht : t ∈ Icc x₀ x₁) (hμ : μ ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1) (hl : l ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) : RemG f₁ f₂ f₃ f₄ t μ ν l k 1 R' := by
  have H0 := F.H0
  have H2 : 0 < H ^ 2 := by positivity
  have cA : Continuous (Al f₁ f₂ f₃ f₄) := ((Pr_cont F.c₁).sub (Pr_cont F.c₂)).add (Pr_cont F.c₃) |>.sub (Pr_cont F.c₄)
  have eA : ∫ x in x₀..x₁, (f₁ x - f₂ x + f₃ x - f₄ x) = Al f₁ f₂ f₃ f₄ x₁ - Al f₁ f₂ f₃ f₄ x₀ := by
    have i := fun {f : ℝ → ℝ} (c : Continuous f) (u v : ℝ) => c.intervalIntegrable (μ := volume) u v
    have p := fun {f : ℝ → ℝ} (c : Continuous f) => (intervalIntegral.integral_interval_sub_left (i c 0 x₁) (i c 0 x₀)).symm
    rw [intervalIntegral.integral_sub (((i F.c₁ _ _).sub (i F.c₂ _ _)).add (i F.c₃ _ _)) (i F.c₄ _ _), intervalIntegral.integral_add ((i F.c₁ _ _).sub (i F.c₂ _ _)) (i F.c₃ _ _), intervalIntegral.integral_sub (i F.c₁ _ _) (i F.c₂ _ _), p F.c₁, p F.c₂, p F.c₃, p F.c₄]
    simp only [Al, Pr]; ring
  rw [eA] at A
  obtain ⟨xm, hm, em⟩ := intermediate_value_Icc' h01 cA.continuousOn (show (Al f₁ f₂ f₃ f₄ x₀ + Al f₁ f₂ f₃ f₄ x₁) / 2 ∈ Icc (Al f₁ f₂ f₃ f₄ x₁) (Al f₁ f₂ f₃ f₄ x₀) from ⟨by linarith, by linarith⟩)
  have o0 : x₀ < xm := lt_of_le_of_ne hm.1 fun q => by rw [← q] at em; linarith
  have o1 : xm < x₁ := lt_of_le_of_ne hm.2 fun q => by rw [q] at em; linarith
  have r := F.rem_mid (xm := xm) (R' := R') (fun x hx => N x ⟨by linarith [hx.1], by linarith [hx.2]⟩) o0 o1 (by linarith) (by linarith) hR
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine F.moveG (t := xm) (μ := 0) (ν := 0) (l := 0) (k := 0) N hR (Or.inl rfl) hm ht z hμ z hν z hl z hk ?_
  have e1 : EqG f₁ f₂ f₃ f₄ xm 0 0 0 0 = Eq2 f₂ f₃ f₄ xm := by funext y; simp [EqG, Eq2]
  have e2 : ∀ y, DG f₁ f₂ f₃ f₄ xm 0 0 y = Dx f₁ f₂ f₃ f₄ (xm, y.1, y.2) := fun y => by simp [DG]
  simpa only [RemG, e1, e2, one_mul] using r

end AreaRule

section Signs

open ParW368 (P4 Al Dx Da Db)

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {H h x₀ x₁ t R' : ℝ}

/-- `(a, b) ↦ (-b, a)`. -/
def quarter : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))
@[simp] lemma quarter_apply (y : ℝ × ℝ) : quarter y = (-y.2, y.1) := rfl

lemma ball_pre (φ : ℝ × ℝ ≃ₜ ℝ × ℝ) (h : ∀ y, ‖φ y‖ = ‖y‖) : φ ⁻¹' Metric.closedBall 0 R' = Metric.closedBall 0 R' := by
  ext y; simp only [mem_preimage, mem_closedBall_zero_iff, h]

lemma I_mul_mk (p q : ℝ) : I * (⟨p, q⟩ : ℂ) = ⟨-q, p⟩ := by apply Complex.ext <;> simp

lemma mul_mem_K {c : ℂ} (c0 : c ≠ 0) {z : ℂ} : c * z = 0 ↔ z = 0 := by simp [c0]

/-- **A rotation of the names changes the sign.** -/
lemma RemG.rot {e : ℝ} (h : RemG f₂ f₃ f₄ f₁ t 0 0 0 0 e R') : RemG f₁ f₂ f₃ f₄ t 1 0 1 0 (-e) R' := by
  have k := (h.comp quarter).smul (c := I) Complex.I_ne_zero
  rw [ball_pre quarter fun y => by simp [Prod.norm_def, max_comm]] at k
  have e1 : ∀ y, I * (EqG f₂ f₃ f₄ f₁ t 0 0 0 0 ∘ quarter) y = EqG f₁ f₂ f₃ f₄ t 1 0 1 0 y := fun y => by
    simp only [Function.comp, EqG, quarter_apply, I_mul_mk, Da, Db, Dx]
    apply Complex.ext <;> simp only <;> ring_nf
  have e2 : ∀ y, DG f₂ f₃ f₄ f₁ t 0 0 (quarter y) = -DG f₁ f₂ f₃ f₄ t 1 0 y := fun y => by
    simp only [DG, quarter_apply, Dx]; ring_nf
  simp only [e1] at k
  unfold RemG
  convert k using 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage, e2, ← e1, mul_mem_K Complex.I_ne_zero, Function.comp, neg_mul_comm]

/-- **The half turn changes the sign.** -/
lemma RemG.turn {e : ℝ} (h : RemG (fun x => -f₁ (-x)) (fun x => -f₂ (-x)) (fun x => -f₃ (-x)) (fun x => -f₄ (-x)) (-t) 0 0 0 0 e R') : RemG f₁ f₂ f₃ f₄ t 0 0 0 0 (-e) R' := by
  have k := (h.comp (Homeomorph.neg (ℝ × ℝ))).smul (c := -1) (by norm_num)
  rw [ball_pre (Homeomorph.neg (ℝ × ℝ)) fun y => by simp] at k
  have e1 : ∀ y, -1 * (EqG (fun x => -f₁ (-x)) (fun x => -f₂ (-x)) (fun x => -f₃ (-x)) (fun x => -f₄ (-x)) (-t) 0 0 0 0 ∘ Homeomorph.neg (ℝ × ℝ)) y = EqG f₁ f₂ f₃ f₄ t 0 0 0 0 y := fun y => by
    apply Complex.ext <;> simp [EqG, Da, Db, Dx] <;> ring_nf
  have e2 : ∀ y, DG (fun x => -f₁ (-x)) (fun x => -f₂ (-x)) (fun x => -f₃ (-x)) (fun x => -f₄ (-x)) (-t) 0 0 (Homeomorph.neg (ℝ × ℝ) y) = -DG f₁ f₂ f₃ f₄ t 0 0 y := fun y => by
    simp [DG, Dx]; ring_nf
  simp only [e1] at k
  unfold RemG
  convert k using 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage, e2, ← e1, mul_mem_K (by norm_num : (-1 : ℂ) ≠ 0), Function.comp, neg_mul e, mul_neg e]

lemma NJ.rot (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ f₁ f₂ f₃ f₄ (x₀ - H) (x₁ + H)) : NJ f₂ f₃ f₄ f₁ x₀ x₁ := fun x hx a b h1 h2 h3 => by
  simp only [Da, Db, Dx] at h1 h2 h3
  have r1 := F.r₁ (x - b); have r4 := F.r₄ (x + a - b)
  refine N (x - b) ⟨by linarith [hx.1], by linarith [hx.2]⟩ b (-a) ?_ ?_ ?_ <;> simp only [Da, Db, Dx, sub_add_cancel, sub_neg_eq_add]
  · linarith
  · rw [show x - b + a = x + a - b by ring]; linarith
  · rw [show x - b + a = x + a - b by ring]; linarith

/-- **The area rule, second half:** a rise by more than `6H²` makes the near-squares with `D < 0` removable. -/
theorem Four.rise (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ f₁ f₂ f₃ f₄ (x₀ - 3 * H) (x₁ + 3 * H)) (hR : 2 * H < R') (h01 : x₀ ≤ x₁) (A : 6 * H ^ 2 < ∫ x in x₀..x₁, (f₁ x - f₂ x + f₃ x - f₄ x))
    {μ ν l k : ℝ} (ht : t ∈ Icc x₀ x₁) (hμ : μ ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1) (hl : l ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) : RemG f₁ f₂ f₃ f₄ t μ ν l k (-1) R' := by
  have H0 := F.H0
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have N' : NJ f₂ f₃ f₄ f₁ (x₀ - 2 * H) (x₁ + 2 * H) := NJ.rot F fun x hx => N x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have A' : ∫ x in x₀..x₁, (f₂ x - f₃ x + f₄ x - f₁ x) < -(6 * H ^ 2) := by
    rw [show (∫ x in x₀..x₁, (f₂ x - f₃ x + f₄ x - f₁ x)) = -∫ x in x₀..x₁, (f₁ x - f₂ x + f₃ x - f₄ x) by rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring]
    linarith
  exact F.moveG (fun x hx => N x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (Or.inr rfl) ht ht o hμ z hν o hl z hk (F.rot.fall N' hR h01 A' ht z z z z).rot

/-- **Not both parts are removable.** -/
theorem Four.not_both (F : Four f₁ f₂ f₃ f₄ H h) (nj : NJ f₁ f₂ f₃ f₄ t t) (hR : 2 * H < R') (h₁ : RemG f₁ f₂ f₃ f₄ t 0 0 0 0 1 R') (h₂ : RemG f₁ f₂ f₃ f₄ t 0 0 0 0 (-1) R') : False := by
  have H0 := F.H0
  have c1 := F.c₁; have c2 := F.c₂; have c3 := F.c₃; have c4 := F.c₄
  set E := EqG f₁ f₂ f₃ f₄ t 0 0 0 0 with hE
  have cE : Continuous E := Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by simp only [Da, Dx]; fun_prop) (by simp only [Db, Dx]; fun_prop))
  have cD : Continuous (DG f₁ f₂ f₃ f₄ t 0 0) := by unfold DG Dx; fun_prop
  have ev : ∀ y, E y = ⟨Da f₂ f₃ (t, y.1, y.2), Db f₃ f₄ (t, y.1, y.2)⟩ := fun y => by simp [hE, EqG]
  have cl : ∀ e : ℝ, IsClosed {y | E y = 0 ∧ 0 ≤ e * DG f₁ f₂ f₃ f₄ t 0 0 y} := fun e => (isClosed_eq cE continuous_const).inter (isClosed_le continuous_const (continuous_const.mul cD))
  obtain ⟨k, ck, k0, ke⟩ := (h₁.union h₂ (cl 1) (cl (-1)) (disjoint_left.2 fun y a b => by
    have e : E y = 0 := a.1
    rw [ev] at e
    refine nj t ⟨le_rfl, le_rfl⟩ y.1 y.2 (congrArg Complex.re e) (congrArg Complex.im e) ?_
    have q : DG f₁ f₂ f₃ f₄ t 0 0 y = 0 := le_antisymm (by linarith [b.2]) (by linarith [a.2])
    simpa [DG] using q)).all fun y hy => (le_total 0 (DG f₁ f₂ f₃ f₄ t 0 0 y)).imp (fun q => ⟨hy, by linarith⟩) fun q => ⟨hy, by linarith⟩
  -- on the boundary of a larger square `k` is the old function
  set ρ := R' + 1 with hρ
  have bd : ∀ y : ℝ × ℝ, |y.1| = ρ ∨ |y.2| = ρ → k y = E y := fun y hy => by
    have o : y ∉ Metric.closedBall (0 : ℝ × ℝ) R' := fun h => by
      obtain ⟨a, b⟩ := mem_cb h
      rcases hy with q | q <;> linarith
    have z : E y ≠ 0 := fun h => by
      obtain ⟨a, b⟩ := EqG_small F ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ h
      rcases hy with q | q <;> linarith
    exact ke y o (by rintro (h | h) <;> exact z h.1)
  have r0 : 0 < ρ := by linarith
  obtain ⟨y, hy, e⟩ := Gap.Miranda.poincareMiranda 2 (fun _ => -ρ) (fun _ => ρ) (fun _ => by linarith) (fun y => ![-(k (y 0, y 1)).re, (k (y 0, y 1)).im]) (by
    refine continuousOn_pi.2 fun i => ?_
    have : Continuous fun y : Fin 2 → ℝ => k (y 0, y 1) := ck.comp (by fun_prop)
    fin_cases i
    · exact (Complex.continuous_re.comp this).neg.continuousOn
    · exact (Complex.continuous_im.comp this).continuousOn) (by
    intro y hy i hi
    fin_cases i
    · have hi : y 0 = -ρ := hi
      show -(k (y 0, y 1)).re ≤ 0
      rw [bd _ (Or.inl (by show |y 0| = ρ; rw [hi, abs_neg, abs_of_pos r0])), ev, hi]
      simp only [Da]; linarith [(F.r₂ (t + -ρ)).2, (F.r₃ (t + -ρ - y 1)).1]
    · have hi : y 1 = -ρ := hi
      show (k (y 0, y 1)).im ≤ 0
      rw [bd _ (Or.inr (by show |y 1| = ρ; rw [hi, abs_neg, abs_of_pos r0])), ev, hi]
      simp only [Db]; linarith [(F.r₄ (t - -ρ)).2, (F.r₃ (t + y 0 - -ρ)).1]) (by
    intro y hy i hi
    fin_cases i
    · have hi : y 0 = ρ := hi
      show 0 ≤ -(k (y 0, y 1)).re
      rw [bd _ (Or.inl (by show |y 0| = ρ; rw [hi, abs_of_pos r0])), ev, hi]
      simp only [Da]; linarith [(F.r₂ (t + ρ)).1, (F.r₃ (t + ρ - y 1)).2]
    · have hi : y 1 = ρ := hi
      show 0 ≤ (k (y 0, y 1)).im
      rw [bd _ (Or.inr (by show |y 1| = ρ; rw [hi, abs_of_pos r0])), ev, hi]
      simp only [Db]; linarith [(F.r₄ (t - ρ)).1, (F.r₃ (t + y 0 - ρ)).2])
  refine k0 (y 0, y 1) (Complex.ext ?_ ?_)
  · have := congrFun e 0; simpa using this
  · have := congrFun e 1; simpa using this

end Signs

end Gap.ParW371
