import Mathlib
import Gap.ParW120

/-!
# ParW122: two components of a level set at different distances give a tube

Used for step (2) of `ParW471`. Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem 3.1. The definitions are in `ParW120`.

* `limitData_of_bounds`: bounds for the values at the two end widths give limit data.
* `outer`: the tube of the chords that contain a given interval; `OH`, `IH`: conditions on a function outside and inside an interval, `IH_of_hillChord`; `outer_signCond`, `outer_fibre_le`, `inner_signCond`, `inner_fibre_gt`, `inner_fibre_le`: signs and bounds for such tubes.
* `hill_around`: a chord under a hill around a point.
-/

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

/-! ## The one inequality -/

/-- Limit data from four bounds on fibre heights (`q_s = 0`): `F ≤ U₁` on `B`-fibres at `s₁`,
`F ≥ L₁` on `A`-fibres at `s₁`, `F ≥ L₂` on `B`-fibres at `s₂`, `F ≤ U₂` on `A`-fibres at `s₂`,
and `U₁ − L₁ < L₂ − U₂`. -/
theorem limitData_of_bounds {F : ℝ → ℝ} {A B : Tube} {s₁ s₂ U₁ L₁ L₂ U₂ : ℝ}
    (h0 : 0 < s₁) (h12 : s₁ < s₂) (hA : A.Admissible s₁ s₂) (hB : B.Admissible s₁ s₂)
    (hSA : SignCond F A s₁ s₂) (hSB : SignCond F B s₁ s₂)
    (hU₁ : ∀ b ∈ Icc (B.lo s₁) (B.hi s₁), q F s₁ b = 0 → F b ≤ U₁)
    (hL₁ : ∀ a ∈ Icc (A.lo s₁) (A.hi s₁), q F s₁ a = 0 → L₁ ≤ F a)
    (hL₂ : ∀ b ∈ Icc (B.lo s₂) (B.hi s₂), q F s₂ b = 0 → L₂ ≤ F b)
    (hU₂ : ∀ a ∈ Icc (A.lo s₂) (A.hi s₂), q F s₂ a = 0 → F a ≤ U₂)
    (hsep : U₁ - L₁ < L₂ - U₂) : IsLimitData F A B s₁ s₂ := by
  refine ⟨h0, h12, hA, hB, hSA, hSB, (L₂ - U₂) - (U₁ - L₁), by linarith, Or.inl ?_⟩
  rintro _ ⟨a, ha, b, hb, hqa, hqb, rfl⟩ _ ⟨a', ha', b', hb', hqa', hqb', rfl⟩
  linarith [hU₁ b hb hqb, hL₁ a ha hqa, hL₂ b' hb' hqb', hU₂ a' ha' hqa']

/-- On a fibre `F(b + s) = F(b)`. -/
lemma fibre_eq {F : ℝ → ℝ} {s b : ℝ} (h : q F s b = 0) : F (b + s) = F b := by
  unfold q at h; linarith

/-- The outer tube of a pair `(x, y)`: `T_s = [y − s, x]`. -/
def outer (x y : ℝ) : Tube := ⟨fun s => y - s, fun _ => x⟩

lemma outer_admissible {x y s₁ s₂ : ℝ} (h : y - x < s₁) : (outer x y).Admissible s₁ s₂ :=
  ⟨by simp only [outer]; fun_prop, continuousOn_const, fun s hs => by
    simp only [outer]; linarith [hs.1]⟩

lemma inner_admissible {x y s₁ s₂ : ℝ} (h : s₂ < y - x) : (corner x y).Admissible s₁ s₂ :=
  corner_admissible h

/-- A positive margin on a compact interval. -/
lemma compact_margin {g : ℝ → ℝ} (hg : Continuous g) {u v c : ℝ} (huv : u ≤ v)
    (h : ∀ t ∈ Icc u v, c < g t) : ∃ δ > 0, ∀ t ∈ Icc u v, c + δ ≤ g t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv) hg.continuousOn
  refine ⟨g t₀ - c, by linarith [h t₀ ht₀], fun t ht => ?_⟩
  have : g t₀ ≤ g t := hmin ht
  linarith

/-- Continuity at a point, in the form used for the collapsing ends. -/
lemma near_le {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ σ > 0, ∀ t, |t - x| < σ → F x - η < F t ∧ F t < F x + η := by
  obtain ⟨σ, hσ, h⟩ := Metric.continuous_iff.1 hF x η hη
  refine ⟨σ, hσ, fun t ht => ?_⟩
  have := h t (by rw [Real.dist_eq]; exact ht)
  rw [Real.dist_eq, abs_lt] at this
  constructor <;> linarith [this.1, this.2]

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

/-! ## Pairs of points at one level -/

/-- Outer-high pair of reach `ε`: `F(x) = F(y) = c`, `x ≤ y`, `F > c` on `[x − ε, x) ∪ (y, y + ε]`. -/
def OH (F : ℝ → ℝ) (x y ε : ℝ) : Prop :=
  x ≤ y ∧ F x = F y ∧ 0 < ε ∧ (∀ t, x - ε ≤ t → t < x → F x < F t) ∧
    (∀ t, y < t → t ≤ y + ε → F x < F t)

/-- Inner-high pair of reach `ε ≤ d` (open rims): `F > c` on `(x, x + ε) ∪ (y − ε, y)`. -/
def IH (F : ℝ → ℝ) (x y ε : ℝ) : Prop :=
  x < y ∧ F x = F y ∧ 0 < ε ∧ ε ≤ y - x ∧ (∀ t, x < t → t < x + ε → F x < F t) ∧
    (∀ t, y - ε < t → t < y → F x < F t)

/-- An exact hill chord is an (open-rim) IH pair of reach equal to its width. -/
lemma IH_of_hillChord {F : ℝ → ℝ} {b₁ c₂ : ℝ} (h : HillChord F b₁ c₂) : IH F b₁ c₂ (c₂ - b₁) :=
  ⟨h.1, h.2.1, by linarith [h.1], le_rfl, fun t h1 h2 => h.2.2 t ⟨h1, by linarith⟩,
    fun t h1 h2 => h.2.2 t ⟨by linarith, h2⟩⟩

/-- **Signs for an outer pair.** For an OH pair and tilts in `(d, d + ε]`:
`q_s(y − s) < 0 < q_s(x)` on the outer tube. -/
lemma outer_signCond {F : ℝ → ℝ} {x y ε s₁ s₂ : ℝ} (h : OH F x y ε) (h1 : y - x < s₁)
    (h2 : s₂ ≤ y - x + ε) : SignCond F (outer x y) s₁ s₂ := by
  intro s hs
  left
  simp only [outer, q]
  constructor
  · have := h.2.2.2.1 (y - s) (by linarith [hs.2]) (by linarith [hs.1])
    rw [show y - s + s = y by ring, ← h.2.1]; linarith
  · have := h.2.2.2.2 (x + s) (by linarith [hs.1]) (by linarith [hs.2]); linarith

/-- An outer pair: fibre heights tend to `c` as `s ↓ d` (uniformly in the tube). -/
lemma outer_fibre_le {F : ℝ → ℝ} (hF : Continuous F) (x y : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ σ > 0, ∀ s, s - (y - x) < σ → ∀ b ∈ Icc (y - s) x, F b < F x + η := by
  obtain ⟨σ, hσ, h⟩ := near_le hF x hη
  refine ⟨σ, hσ, fun s hs b hb => (h b ?_).2⟩
  rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]

/-- **Signs for an inner pair.** For an IH pair and tilts in `(d − ε, d)`, `s > 0`:
`q_s(x) > 0 > q_s(y − s)` on the inner tube `[x, y − s]`. -/
lemma inner_signCond {F : ℝ → ℝ} {x y ε s₁ s₂ : ℝ} (h : IH F x y ε) (h1 : y - x - ε < s₁)
    (h2 : s₂ < y - x) : SignCond F (corner x y) s₁ s₂ := by
  intro s hs
  right
  simp only [corner, q]
  constructor
  · have := h.2.2.2.2.2 (x + s) (by linarith [hs.1]) (by linarith [hs.2]); linarith
  · have := h.2.2.2.2.1 (y - s) (by linarith [hs.2]) (by linarith [hs.1])
    rw [show y - s + s = y by ring, ← h.2.1]; linarith

/-- An inner pair, lower bound: on the inner tube every pair maximum is `> c`. -/
lemma inner_pairmax_gt {F : ℝ → ℝ} {x y ε s b : ℝ} (h : IH F x y ε) (hs1 : y - x - ε < s)
    (hs2 : s < y - x) (hb : b ∈ Icc x (y - s)) : F x < max (F b) (F (b + s)) := by
  rcases eq_or_lt_of_le hb.1 with e | e
  · rw [← e]; exact (h.2.2.2.2.2 (x + s) (by linarith) (by linarith)).trans_le (le_max_right _ _)
  · exact (h.2.2.2.2.1 b e (by linarith [hb.2])).trans_le (le_max_left _ _)

lemma inner_fibre_gt {F : ℝ → ℝ} {x y ε s b : ℝ} (h : IH F x y ε) (hs1 : y - x - ε < s)
    (hs2 : s < y - x) (hb : b ∈ Icc x (y - s)) (hq : q F s b = 0) : F x < F b := by
  have := inner_pairmax_gt h hs1 hs2 hb
  rwa [fibre_eq hq, max_self] at this

/-- An inner pair: fibre heights tend to `c` as `s ↑ d`. -/
lemma inner_fibre_le {F : ℝ → ℝ} (hF : Continuous F) (x y : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ σ > 0, ∀ s, (y - x) - s < σ → ∀ b ∈ Icc x (y - s), F b < F x + η := by
  obtain ⟨σ, hσ, h⟩ := near_le hF x hη
  refine ⟨σ, hσ, fun s hs b hb => (h b ?_).2⟩
  rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

/-! ## Bounds near a chord under a hill -/

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

/-- An exact hill chord containing `[p, q]`, inside `[x, z]`, when `F < h` at `x`, `z` and `F > h`
on `[p, q]`. -/
lemma hill_around {F : ℝ → ℝ} (hF : Continuous F) {x p q z h : ℝ} (hxp : x < p) (hpq : p ≤ q)
    (hqz : q < z) (hx : F x < h) (hz : F z < h) (hin : ∀ t ∈ Icc p q, h < F t) :
    ∃ b₁ c₂, x < b₁ ∧ b₁ < p ∧ q < c₂ ∧ c₂ < z ∧ F b₁ = h ∧ HillChord F b₁ c₂ := by
  set S := Icc x p ∩ {t | F t ≤ h}
  set T := Icc q z ∩ {t | F t ≤ h}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hF continuous_const)
  have hTc : IsClosed T := isClosed_Icc.inter (isClosed_le hF continuous_const)
  have hSne : S.Nonempty := ⟨x, ⟨le_rfl, hxp.le⟩, hx.le⟩
  have hTne : T.Nonempty := ⟨z, ⟨hqz.le, le_rfl⟩, hz.le⟩
  have hSb : BddAbove S := ⟨p, fun t ht => ht.1.2⟩
  have hTb : BddBelow T := ⟨q, fun t ht => ht.1.1⟩
  set b₁ := sSup S
  set c₂ := sInf T
  have hb₁ : b₁ ∈ S := hSc.csSup_mem hSne hSb
  have hc₂ : c₂ ∈ T := hTc.csInf_mem hTne hTb
  have hp : h < F p := hin p ⟨le_rfl, hpq⟩
  have hq : h < F q := hin q ⟨hpq, le_rfl⟩
  have hb₁p : b₁ < p := lt_of_le_of_ne hb₁.1.2 (by
    rintro e; have : F b₁ ≤ h := hb₁.2; rw [e] at this; linarith)
  have hqc₂ : q < c₂ := lt_of_le_of_ne hc₂.1.1 (by
    rintro e; have : F c₂ ≤ h := hc₂.2; rw [← e] at this; linarith)
  have hFb : F b₁ = h := by
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hb₁p.le hF.continuousOn ⟨hb₁.2, hp.le⟩
    have : t ≤ b₁ := le_csSup hSb ⟨⟨hb₁.1.1.trans ht.1, ht.2⟩, hFt.le⟩
    rw [← le_antisymm this ht.1]; exact hFt
  have hFc : F c₂ = h := by
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' hqc₂.le hF.continuousOn ⟨hc₂.2, hq.le⟩
    have : c₂ ≤ t := csInf_le hTb ⟨⟨ht.1, ht.2.trans hc₂.1.2⟩, hFt.le⟩
    rw [← le_antisymm ht.2 this]; exact hFt
  have hxb : x < b₁ := lt_of_le_of_ne hb₁.1.1 (by rintro e; rw [← e] at hFb; linarith)
  have hcz : c₂ < z := lt_of_le_of_ne hc₂.1.2 (by rintro e; rw [e] at hFc; linarith)
  refine ⟨b₁, c₂, hxb, hb₁p, hqc₂, hcz, hFb, by linarith, hFb.trans hFc.symm, fun t ht => ?_⟩
  rw [hFb]
  by_contra hle
  push Not at hle
  rcases le_or_gt t p with htp | htp
  · have : t ≤ b₁ := le_csSup hSb ⟨⟨hb₁.1.1.trans ht.1.le, htp⟩, hle⟩
    linarith [ht.1]
  rcases le_or_gt q t with hqt | hqt
  · have : c₂ ≤ t := csInf_le hTb ⟨⟨hqt, ht.2.le.trans hc₂.1.2⟩, hle⟩
    linarith [ht.2]
  · linarith [hin t ⟨htp.le, hqt.le⟩]

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120

noncomputable section

variable {F : ℝ → ℝ}

end

end Gap.ParW122

namespace Gap.ParW122

open Set Gap.ParW120 BoundedContinuousFunction

noncomputable section

/-! ## (E2) Existence of Example E (Banach fixed point on `{G : ℝ →ᵇ ℝ | G 1 − G 0 = 1}`) -/

end

end Gap.ParW122
