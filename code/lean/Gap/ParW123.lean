import Mathlib

/-!
# ParW123: components of `{F < M}` in an interval

Used for step (2) of `ParW471`. Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem 3.1.

`IsComp`: a component of the set where `F < M`; `Deep`: a component on which `F` reaches a given lower value. `comp_disj`, `comp_eq`, `comp_around`: different components are disjoint, and every point of the set lies in one.
`first_level`, `last_level`: the first and the last point at a level.
-/

namespace Gap.ParW123

open Set

noncomputable section

/-! ## Components and first/last level points -/

/-- A bounded component `(a, b)` of `{F < M}`: `F(a) = F(b) = M` and `F < M` on `(a, b)`. -/
def IsComp (F : ℝ → ℝ) (M a b : ℝ) : Prop :=
  a < b ∧ F a = M ∧ F b = M ∧ ∀ t ∈ Ioo a b, F t < M

/-- `(a, b)` is `c`-deep: it contains a point with `F ≤ c`. -/
def Deep (F : ℝ → ℝ) (c a b : ℝ) : Prop := ∃ t ∈ Ioo a b, F t ≤ c

lemma comp_disj {F : ℝ → ℝ} {M a b a' b' : ℝ} (h : IsComp F M a b) (h' : IsComp F M a' b')
    (hlt : a < a') : b ≤ a' := by
  by_contra hh
  push Not at hh
  have := h.2.2.2 a' ⟨hlt, hh⟩
  linarith [h'.2.1]

lemma comp_eq {F : ℝ → ℝ} {M a b b' : ℝ} (h : IsComp F M a b) (h' : IsComp F M a b') :
    b = b' := by
  rcases lt_trichotomy b b' with e | e | e
  · have := h'.2.2.2 b ⟨h.1, e⟩; linarith [h.2.2.1]
  · exact e
  · have := h.2.2.2 b' ⟨h'.1, e⟩; linarith [h'.2.2.1]

/-- The component of `{F < M}` through `t`, inside `[p, q]` when `F ≥ M` at `p` and `q`. -/
lemma comp_around {F : ℝ → ℝ} (hF : Continuous F) {M p t q : ℝ} (hpt : p < t) (htq : t < q)
    (hp : M ≤ F p) (hq : M ≤ F q) (ht : F t < M) :
    ∃ l r, p ≤ l ∧ l < t ∧ t < r ∧ r ≤ q ∧ IsComp F M l r := by
  set S := Icc p t ∩ {s | M ≤ F s}
  set T := Icc t q ∩ {s | M ≤ F s}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hF)
  have hTc : IsClosed T := isClosed_Icc.inter (isClosed_le continuous_const hF)
  have hSne : S.Nonempty := ⟨p, ⟨le_rfl, hpt.le⟩, hp⟩
  have hTne : T.Nonempty := ⟨q, ⟨htq.le, le_rfl⟩, hq⟩
  have hSb : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  have hTb : BddBelow T := ⟨t, fun s hs => hs.1.1⟩
  set l := sSup S
  set r := sInf T
  have hl : l ∈ S := hSc.csSup_mem hSne hSb
  have hr : r ∈ T := hTc.csInf_mem hTne hTb
  have hlt : l < t := lt_of_le_of_ne hl.1.2 (by
    rintro e; have : M ≤ F l := hl.2; rw [e] at this; linarith)
  have htr : t < r := lt_of_le_of_ne hr.1.1 (by
    rintro e; have : M ≤ F r := hr.2; rw [← e] at this; linarith)
  have hFl : F l = M := by
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc' hlt.le hF.continuousOn ⟨ht.le, hl.2⟩
    have : s ≤ l := le_csSup hSb ⟨⟨hl.1.1.trans hs.1, hs.2⟩, hFs.ge⟩
    rw [← le_antisymm this hs.1]; exact hFs
  have hFr : F r = M := by
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc htr.le hF.continuousOn ⟨ht.le, hr.2⟩
    have : r ≤ s := csInf_le hTb ⟨⟨hs.1, hs.2.trans hr.1.2⟩, hFs.ge⟩
    rw [← le_antisymm hs.2 this]; exact hFs
  refine ⟨l, r, hl.1.1, hlt, htr, hr.1.2, hlt.trans htr, hFl, hFr, fun s hs => ?_⟩
  by_contra hle
  push Not at hle
  rcases le_total s t with hst | hst
  · have : s ≤ l := le_csSup hSb ⟨⟨hl.1.1.trans hs.1.le, hst⟩, hle⟩
    linarith [hs.1]
  · have : r ≤ s := csInf_le hTb ⟨⟨hst, hs.2.le.trans hr.1.2⟩, hle⟩
    linarith [hs.2]

/-- The first point of `[a, b]` at level `c`, when `F(a) > c` and `F(t) ≤ c` for some `t`. -/
lemma first_level {F : ℝ → ℝ} (hF : Continuous F) {a t b c : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : c < F a) (ht : F t ≤ c) :
    ∃ x, a < x ∧ x ≤ t ∧ F x = c ∧ ∀ s ∈ Ico a x, c < F s := by
  set S := Icc a b ∩ {s | F s ≤ c}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hF continuous_const)
  have hSne : S.Nonempty := ⟨t, ⟨hat, htb⟩, ht⟩
  have hSb : BddBelow S := ⟨a, fun s hs => hs.1.1⟩
  set x := sInf S
  have hx : x ∈ S := hSc.csInf_mem hSne hSb
  have hxt : x ≤ t := csInf_le hSb ⟨⟨hat, htb⟩, ht⟩
  have hax : a < x := lt_of_le_of_ne hx.1.1 (by
    rintro e; have : F x ≤ c := hx.2; rw [← e] at this; linarith)
  have hFx : F x = c := by
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc' hax.le hF.continuousOn ⟨hx.2, ha.le⟩
    have : x ≤ s := csInf_le hSb ⟨⟨hs.1, hs.2.trans hx.1.2⟩, hFs.le⟩
    rw [← le_antisymm hs.2 this]; exact hFs
  refine ⟨x, hax, hxt, hFx, fun s hs => ?_⟩
  by_contra hle
  push Not at hle
  have : x ≤ s := csInf_le hSb ⟨⟨hs.1, hs.2.le.trans hx.1.2⟩, hle⟩
  linarith [hs.2]

/-- The last point of `[a, b]` at level `c`, when `F(b) > c` and `F(t) ≤ c` for some `t`. -/
lemma last_level {F : ℝ → ℝ} (hF : Continuous F) {a t b c : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hb : c < F b) (ht : F t ≤ c) :
    ∃ y, t ≤ y ∧ y < b ∧ F y = c ∧ ∀ s ∈ Ioc y b, c < F s := by
  set S := Icc a b ∩ {s | F s ≤ c}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hF continuous_const)
  have hSne : S.Nonempty := ⟨t, ⟨hat, htb⟩, ht⟩
  have hSb : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  set y := sSup S
  have hy : y ∈ S := hSc.csSup_mem hSne hSb
  have hty : t ≤ y := le_csSup hSb ⟨⟨hat, htb⟩, ht⟩
  have hyb : y < b := lt_of_le_of_ne hy.1.2 (by
    rintro e; have : F y ≤ c := hy.2; rw [e] at this; linarith)
  have hFy : F y = c := by
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc hyb.le hF.continuousOn ⟨hy.2, hb.le⟩
    have : s ≤ y := le_csSup hSb ⟨⟨hy.1.1.trans hs.1, hs.2⟩, hFs.le⟩
    rw [← le_antisymm this hs.1]; exact hFs
  refine ⟨y, hty, hyb, hFy, fun s hs => ?_⟩
  by_contra hle
  push Not at hle
  have : s ≤ y := le_csSup hSb ⟨⟨hy.1.1.trans hs.1.le, hs.2⟩, hle⟩
  linarith [hs.1]

/-! ## First and last points at a level -/

lemma floor_lt_of_add_le {x y δ : ℝ} (hδ : 0 < δ) (h : x + δ ≤ y) : ⌊x / δ⌋ < ⌊y / δ⌋ := by
  have h1 : x / δ + 1 ≤ y / δ := by
    rw [div_add_one hδ.ne']; exact div_le_div_of_nonneg_right h hδ.le
  have := Int.floor_mono h1
  rw [Int.floor_add_one] at this
  omega

/-! ## Known answer and negative cases -/

end

end Gap.ParW123
