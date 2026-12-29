import Mathlib

/-!
# ParW120: chords of a function of one variable, definitions

Used for step (2) of `ParW471`. Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem 3.1.

`q F x s = F(x + s) - F(x)` is the difference of the function `F` along the chord `[x, x + s]`. A `Tube` is a pair of functions `lo < hi` of the width `s` on an interval `[s₁, s₂]`; its chords are those with `lo s ≤ x ≤ hi s`. `SignCond`: the difference has opposite signs at the two sides of the tube.
`Phi`: the values of `F` at the zeros of the difference, for one width. `IsLimitData`: a tube with `SignCond` whose values `Phi` for the two end widths are separated by a gap.
`HillChord`, `StrictMinReach`, `StrictMaxReach`: chords under a hill and strict extrema. `NowhereMonotoneOn`: monotone on no subinterval; `peak_triple`: such a function has a strict peak between two points.
-/

namespace Gap.ParW120

open Set

noncomputable section

/-! ## Limit data -/

/-- `q_s(x) = F(x + s) − F(x)`. -/
def q (F : ℝ → ℝ) (s x : ℝ) : ℝ := F (x + s) - F x

/-- Two non-zero numbers of opposite signs. -/
def OppSign (u v : ℝ) : Prop := (u < 0 ∧ 0 < v) ∨ (0 < u ∧ v < 0)

/-- A tube of chords: `X_s = [lo s, hi s]` (left ends of chords `(x, x + s)`). -/
structure Tube where
  lo : ℝ → ℝ
  hi : ℝ → ℝ

/-- A tube: continuous ends with `lo < hi` over the tilt range. -/
def Tube.Admissible (T : Tube) (s₁ s₂ : ℝ) : Prop :=
  ContinuousOn T.lo (Icc s₁ s₂) ∧ ContinuousOn T.hi (Icc s₁ s₂) ∧ ∀ s ∈ Icc s₁ s₂, T.lo s < T.hi s

/-- The sign condition: `q_s` is non-zero with opposite signs at the two ends of the tube, for every tilt. -/
def SignCond (F : ℝ → ℝ) (T : Tube) (s₁ s₂ : ℝ) : Prop :=
  ∀ s ∈ Icc s₁ s₂, OppSign (q F s (T.lo s)) (q F s (T.hi s))

/-- `Φ(s) = {F(b) − F(a) : a ∈ A_s, b ∈ B_s, q_s(a) = q_s(b) = 0}`. -/
def Phi (F : ℝ → ℝ) (A B : Tube) (s : ℝ) : Set ℝ :=
  {d | ∃ a ∈ Icc (A.lo s) (A.hi s), ∃ b ∈ Icc (B.lo s) (B.hi s),
    q F s a = 0 ∧ q F s b = 0 ∧ d = F b - F a}

/-- The two sets are ordered, with a positive gap (either order). -/
def Separated (X Y : Set ℝ) : Prop :=
  ∃ δ > 0, (∀ x ∈ X, ∀ y ∈ Y, x + δ ≤ y) ∨ (∀ x ∈ X, ∀ y ∈ Y, y + δ ≤ x)

/-- Limit data: two admissible tubes over `[s₁, s₂]`, `0 < s₁ < s₂`, with the sign condition and separated values. -/
def IsLimitData (F : ℝ → ℝ) (A B : Tube) (s₁ s₂ : ℝ) : Prop :=
  0 < s₁ ∧ s₁ < s₂ ∧ A.Admissible s₁ s₂ ∧ B.Admissible s₁ s₂ ∧
    SignCond F A s₁ s₂ ∧ SignCond F B s₁ s₂ ∧ Separated (Phi F A B s₁) (Phi F A B s₂)

/-- The mirror: limit data for `F` are limit data for `−F` (Φ changes sign, the order flips). -/
lemma isLimitData_neg {F : ℝ → ℝ} {A B : Tube} {s₁ s₂ : ℝ} (h : IsLimitData F A B s₁ s₂) :
    IsLimitData (fun x => -F x) A B s₁ s₂ := by
  obtain ⟨h1, h2, hA, hB, hSA, hSB, δ, hδ, hsep⟩ := h
  have hq : ∀ s x, q (fun x => -F x) s x = -q F s x := by intro s x; unfold q; ring
  have hopp : ∀ u v, OppSign u v → OppSign (-u) (-v) := by
    intro u v h; rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  have hphi : ∀ s d, d ∈ Phi (fun x => -F x) A B s → -d ∈ Phi F A B s := by
    rintro s d ⟨a, ha, b, hb, hqa, hqb, rfl⟩
    refine ⟨a, ha, b, hb, ?_, ?_, by ring⟩
    · have := hq s a; rw [hqa] at this; linarith
    · have := hq s b; rw [hqb] at this; linarith
  refine ⟨h1, h2, hA, hB, fun s hs => ?_, fun s hs => ?_, δ, hδ, ?_⟩
  · rw [hq, hq]; exact hopp _ _ (hSA s hs)
  · rw [hq, hq]; exact hopp _ _ (hSB s hs)
  · rcases hsep with h | h
    · right; intro x hx y hy; have := h _ (hphi _ _ hx) _ (hphi _ _ hy); linarith
    · left; intro x hx y hy; have := h _ (hphi _ _ hx) _ (hphi _ _ hy); linarith

/-! ## Tubes at a chord -/

/-- The tube at the right end of the chord `[b₁, c₂]`: `A_s = [b₁, c₂ − s]`. -/
def corner (b₁ c₂ : ℝ) : Tube := ⟨fun _ => b₁, fun s => c₂ - s⟩

lemma corner_admissible {b₁ c₂ s₁ s₂ : ℝ} (h : s₂ < c₂ - b₁) : (corner b₁ c₂).Admissible s₁ s₂ :=
  ⟨continuousOn_const, by simp only [corner]; fun_prop, fun s hs => by
    simp only [corner]; linarith [hs.2]⟩

/-! ## Extrema and chords under a hill -/

/-- A strict local minimum of two-sided reach `R`. -/
def StrictMinReach (F : ℝ → ℝ) (m R : ℝ) : Prop :=
  0 < R ∧ ∀ x, 0 < |x - m| → |x - m| ≤ R → F m < F x

/-- An exact hill chord `[b₁, c₂]`: `F(b₁) = F(c₂) = h < F` on `(b₁, c₂)`. -/
def HillChord (F : ℝ → ℝ) (b₁ c₂ : ℝ) : Prop :=
  b₁ < c₂ ∧ F b₁ = F c₂ ∧ ∀ x ∈ Ioo b₁ c₂, F b₁ < F x

/-- Strict local maximum of reach `R`. -/
def StrictMaxReach (F : ℝ → ℝ) (p R : ℝ) : Prop :=
  0 < R ∧ ∀ x, 0 < |x - p| → |x - p| ≤ R → F x < F p

lemma continuous_q {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) : Continuous (q F s) := by
  unfold q; fun_prop

/-- A continuous function with opposite signs of `q F s` at the two ends of `[lo, hi]` has a chord of width `s` with equal heights at its ends. -/
lemma exists_zero_of_oppSign {F : ℝ → ℝ} (hF : Continuous F) {s lo hi : ℝ} (hlt : lo ≤ hi)
    (h : OppSign (q F s lo) (q F s hi)) : ∃ a ∈ Icc lo hi, q F s a = 0 := by
  have hc := (continuous_q hF s).continuousOn (s := Icc lo hi)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc hlt hc ⟨h1.le, h2.le⟩
  · exact intermediate_value_Icc' hlt hc ⟨h2.le, h1.le⟩

end

end Gap.ParW120

namespace Gap.ParW120

open Set

noncomputable section

/-! ## Peaks -/

/-- `F` is monotone (non-decreasing) and antitone on no non-degenerate subinterval of `[u, v]`. -/
def NowhereMonotoneOn (F : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ a b, u ≤ a → a < b → b ≤ v → ¬ MonotoneOn F (Icc a b) ∧ ¬ AntitoneOn F (Icc a b)

/-- A continuous function monotone on no subinterval of `[u, v]` has a peak triple there
Proof: otherwise `F` is quasi-convex on `[u, v]`, hence antitone up to a minimum point
and monotone after it. -/
lemma peak_triple {F : ℝ → ℝ} (hF : Continuous F) {u v : ℝ} (huv : u < v)
    (hNM : NowhereMonotoneOn F u v) :
    ∃ x y z, u ≤ x ∧ x < y ∧ y < z ∧ z ≤ v ∧ max (F x) (F z) < F y := by
  by_contra hno
  push Not at hno
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv.le) hF.continuousOn
  have hm : ∀ y ∈ Icc u v, F x₀ ≤ F y := fun y hy => hmin hy
  rcases eq_or_lt_of_le hx₀.1 with h | h
  · apply (hNM u v le_rfl huv le_rfl).1
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with e | e
    · rw [e]
    rcases eq_or_lt_of_le ha.1 with e' | e'
    · rw [← e', h]; exact hm b hb
    have hFu : F u ≤ F b := by rw [h]; exact hm b hb
    exact (hno u a b le_rfl e' e hb.2).trans (max_le hFu le_rfl)
  · apply (hNM u x₀ le_rfl h hx₀.2).2
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with e | e
    · rw [e]
    rcases eq_or_lt_of_le hb.2 with e' | e'
    · rw [e']; exact hm a ⟨ha.1, ha.2.trans hx₀.2⟩
    exact (hno a b x₀ ha.1 e e' hx₀.2).trans (max_le le_rfl (hm a ⟨ha.1, ha.2.trans hx₀.2⟩))

lemma nowhereMonotoneOn_neg {F : ℝ → ℝ} {u v : ℝ} (h : NowhereMonotoneOn F u v) :
    NowhereMonotoneOn (fun x => -F x) u v := fun a b ha hab hb =>
  ⟨fun hm => (h a b ha hab hb).2 fun x hx y hy hxy => by have := hm hx hy hxy; simp at this; linarith,
   fun hm => (h a b ha hab hb).1 fun x hx y hy hxy => by have := hm hx hy hxy; simp at this; linarith⟩

end

end Gap.ParW120
