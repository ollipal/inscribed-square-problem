import Mathlib
import Gap.ParW120
import Gap.ParW122
import Gap.ParW123

/-!
# ParW125: a function that is monotone on no interval

Used for step (2) of `ParW471`. Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem 3.1. The definitions are in `ParW120`.

* `IsZeroClass`: limit data whose two sets of values lie on different sides of `0`, with a margin; `InWindow`: every chord of the tube lies in `[u, v]`; `HasZeroClassOn`: both.
* `zero41_left`, `zero41_right` and the versions for the other side of the level: two neighbouring components at one level, the distance smaller than one of them, give such data.
* `SigmaMax`, `SigmaMin`: the values at strict local extrema; they are countable.
* `core3_zero`, `select3`, `thm3V0`: three components below one level give such data.
* **`thmU0`**: a continuous function that is monotone on no subinterval of `[u, v]` has such data, with all chords in `[u, v]`.
-/

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-! ## The zero class, windows -/

/-- `0` lies strictly inside the class gap: `X < 0 < Y` or `X > 0 > Y`, with a margin. -/
def ZeroGap (X Y : Set ℝ) : Prop :=
  ∃ δ > 0, ((∀ x ∈ X, x + δ ≤ 0) ∧ ∀ y ∈ Y, δ ≤ y) ∨ ((∀ x ∈ X, δ ≤ x) ∧ ∀ y ∈ Y, y + δ ≤ 0)

/-- Zero-class limit data: limit data whose class gap contains `0`. -/
def IsZeroClass (F : ℝ → ℝ) (A B : Tube) (s₁ s₂ : ℝ) : Prop :=
  IsLimitData F A B s₁ s₂ ∧ ZeroGap (Phi F A B s₁) (Phi F A B s₂)

/-- Every chord `[x, x + s]`, `x ∈ T_s`, `s ∈ [s₁, s₂]`, lies in `[u, v]`. -/
def InWindow (T : Tube) (s₁ s₂ u v : ℝ) : Prop :=
  ∀ s ∈ Icc s₁ s₂, u ≤ T.lo s ∧ T.hi s + s ≤ v

/-- Zero-class limit data with all tubes in the window `[u, v]`. -/
def HasZeroClassOn (F : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ A B : Tube, ∃ s₁ s₂ : ℝ, IsZeroClass F A B s₁ s₂ ∧ InWindow A s₁ s₂ u v ∧ InWindow B s₁ s₂ u v

lemma InWindow.mono {T : Tube} {s₁ s₂ u v u' v' : ℝ} (h : InWindow T s₁ s₂ u v) (hu : u' ≤ u)
    (hv : v ≤ v') : InWindow T s₁ s₂ u' v' :=
  fun s hs => ⟨hu.trans (h s hs).1, (h s hs).2.trans hv⟩

lemma HasZeroClassOn.mono {F : ℝ → ℝ} {u v u' v' : ℝ} (h : HasZeroClassOn F u v) (hu : u' ≤ u)
    (hv : v ≤ v') : HasZeroClassOn F u' v' := by
  obtain ⟨A, B, s₁, s₂, h, hA, hB⟩ := h
  exact ⟨A, B, s₁, s₂, h, hA.mono hu hv, hB.mono hu hv⟩

/-- Zero-class data from four fibre-height bounds with `U₁ − L₁ < 0 < L₂ − U₂`
(the zero-class form of `limitData_of_bounds`). -/
theorem zeroClass_of_bounds {F : ℝ → ℝ} {A B : Tube} {s₁ s₂ U₁ L₁ L₂ U₂ : ℝ}
    (h0 : 0 < s₁) (h12 : s₁ < s₂) (hA : A.Admissible s₁ s₂) (hB : B.Admissible s₁ s₂)
    (hSA : SignCond F A s₁ s₂) (hSB : SignCond F B s₁ s₂)
    (hU₁ : ∀ b ∈ Icc (B.lo s₁) (B.hi s₁), q F s₁ b = 0 → F b ≤ U₁)
    (hL₁ : ∀ a ∈ Icc (A.lo s₁) (A.hi s₁), q F s₁ a = 0 → L₁ ≤ F a)
    (hL₂ : ∀ b ∈ Icc (B.lo s₂) (B.hi s₂), q F s₂ b = 0 → L₂ ≤ F b)
    (hU₂ : ∀ a ∈ Icc (A.lo s₂) (A.hi s₂), q F s₂ a = 0 → F a ≤ U₂)
    (hz1 : U₁ - L₁ < 0) (hz2 : 0 < L₂ - U₂) : IsZeroClass F A B s₁ s₂ := by
  refine ⟨limitData_of_bounds h0 h12 hA hB hSA hSB hU₁ hL₁ hL₂ hU₂ (by linarith),
    min (-(U₁ - L₁)) (L₂ - U₂), lt_min (by linarith) hz2, Or.inl ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, ha, b, hb, hqa, hqb, rfl⟩
    linarith [hU₁ b hb hqb, hL₁ a ha hqa, min_le_left (-(U₁ - L₁)) (L₂ - U₂)]
  · rintro _ ⟨a, ha, b, hb, hqa, hqb, rfl⟩
    linarith [hL₂ b hb hqb, hU₂ a ha hqa, min_le_right (-(U₁ - L₁)) (L₂ - U₂)]

/-- Mirror: zero-class data for `F` are zero-class data for `−F` (same tubes). -/
lemma isZeroClass_neg {F : ℝ → ℝ} {A B : Tube} {s₁ s₂ : ℝ} (h : IsZeroClass F A B s₁ s₂) :
    IsZeroClass (fun x => -F x) A B s₁ s₂ := by
  refine ⟨isLimitData_neg h.1, ?_⟩
  have hq : ∀ s x, q (fun x => -F x) s x = -q F s x := by intro s x; unfold q; ring
  have hphi : ∀ s d, d ∈ Phi (fun x => -F x) A B s → -d ∈ Phi F A B s := by
    rintro s d ⟨a, ha, b, hb, hqa, hqb, rfl⟩
    refine ⟨a, ha, b, hb, ?_, ?_, by ring⟩
    · have := hq s a; rw [hqa] at this; linarith
    · have := hq s b; rw [hqb] at this; linarith
  obtain ⟨δ, hδ, hz⟩ := h.2
  refine ⟨δ, hδ, ?_⟩
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨fun x hx => by linarith [h1 _ (hphi _ _ hx)],
      fun y hy => by linarith [h2 _ (hphi _ _ hy)]⟩
  · left; exact ⟨fun x hx => by linarith [h1 _ (hphi _ _ hx)],
      fun y hy => by linarith [h2 _ (hphi _ _ hy)]⟩

lemma hasZeroClassOn_neg {F : ℝ → ℝ} {u v : ℝ} (h : HasZeroClassOn (fun x => -F x) u v) :
    HasZeroClassOn F u v := by
  obtain ⟨A, B, s₁, s₂, h, hA, hB⟩ := h
  have := isZeroClass_neg h
  simp only [neg_neg] at this
  exact ⟨A, B, s₁, s₂, this, hA, hB⟩

/-- The reflected tube (for `x ↦ F(−x)`): the chord `[x, x + s]` goes to `[−x − s, −x]`. -/
def reflT (T : Tube) : Tube := ⟨fun s => -T.hi s - s, fun s => -T.lo s - s⟩

lemma q_refl (F : ℝ → ℝ) (s a : ℝ) : q (fun x => F (-x)) s (-a - s) = -q F s a := by
  show F (-(-a - s + s)) - F (-(-a - s)) = -(F (a + s) - F a)
  rw [show -(-a - s + s) = a by ring, show -(-a - s) = a + s by ring]; ring

lemma oppSign_swap_neg {u v : ℝ} (h : OppSign u v) : OppSign (-v) (-u) := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

lemma phi_refl_sub {F : ℝ → ℝ} {A B : Tube} {s d : ℝ}
    (hd : d ∈ Phi (fun x => F (-x)) (reflT A) (reflT B) s) : d ∈ Phi F A B s := by
  obtain ⟨a', ha, b', hb, hqa, hqb, rfl⟩ := hd
  simp only [reflT] at ha hb
  have ea : a' = -(-a' - s) - s := by ring
  have eb : b' = -(-b' - s) - s := by ring
  rw [ea, q_refl] at hqa
  rw [eb, q_refl] at hqb
  have hqa' : q F s (-a' - s) = 0 := by linarith
  have hqb' : q F s (-b' - s) = 0 := by linarith
  refine ⟨-a' - s, ⟨by linarith [ha.2], by linarith [ha.1]⟩, -b' - s,
    ⟨by linarith [hb.2], by linarith [hb.1]⟩, hqa', hqb', ?_⟩
  have h1 := fibre_eq hqa'
  have h2 := fibre_eq hqb'
  rw [show -a' - s + s = -a' by ring] at h1
  rw [show -b' - s + s = -b' by ring] at h2
  simp only
  rw [← h1, ← h2]

/-- Reflection: zero-class data for `F` give zero-class data for `x ↦ F(−x)`, window `[−v, −u]`. -/
lemma isZeroClass_refl {F : ℝ → ℝ} {A B : Tube} {s₁ s₂ : ℝ} (h : IsZeroClass F A B s₁ s₂) :
    IsZeroClass (fun x => F (-x)) (reflT A) (reflT B) s₁ s₂ := by
  obtain ⟨⟨h1, h2, hA, hB, hSA, hSB, hsep⟩, δ, hδ, hz⟩ := h
  have hadm : ∀ T : Tube, T.Admissible s₁ s₂ → (reflT T).Admissible s₁ s₂ := by
    intro T hT
    refine ⟨?_, ?_, fun s hs => ?_⟩
    · simp only [reflT]; exact (hT.2.1.neg).sub continuousOn_id
    · simp only [reflT]; exact (hT.1.neg).sub continuousOn_id
    · simp only [reflT]; linarith [hT.2.2 s hs]
  have hsc : ∀ T : Tube, SignCond F T s₁ s₂ → SignCond (fun x => F (-x)) (reflT T) s₁ s₂ := by
    intro T hT s hs
    simp only [reflT]
    rw [q_refl, q_refl]
    exact oppSign_swap_neg (hT s hs)
  refine ⟨⟨h1, h2, hadm A hA, hadm B hB, hsc A hSA, hsc B hSB, ?_⟩, δ, hδ, ?_⟩
  · obtain ⟨ε, hε, hs⟩ := hsep
    refine ⟨ε, hε, ?_⟩
    rcases hs with hs | hs
    · exact Or.inl fun x hx y hy => hs x (phi_refl_sub hx) y (phi_refl_sub hy)
    · exact Or.inr fun x hx y hy => hs x (phi_refl_sub hx) y (phi_refl_sub hy)
  · rcases hz with ⟨z1, z2⟩ | ⟨z1, z2⟩
    · exact Or.inl ⟨fun x hx => z1 x (phi_refl_sub hx), fun y hy => z2 y (phi_refl_sub hy)⟩
    · exact Or.inr ⟨fun x hx => z1 x (phi_refl_sub hx), fun y hy => z2 y (phi_refl_sub hy)⟩

lemma InWindow.refl {T : Tube} {s₁ s₂ u v : ℝ} (h : InWindow T s₁ s₂ u v) :
    InWindow (reflT T) s₁ s₂ (-v) (-u) := by
  intro s hs
  simp only [reflT]
  constructor <;> linarith [(h s hs).1, (h s hs).2]

lemma hasZeroClassOn_refl {F : ℝ → ℝ} {u v : ℝ} (h : HasZeroClassOn (fun x => F (-x)) u v) :
    HasZeroClassOn F (-v) (-u) := by
  obtain ⟨A, B, s₁, s₂, h, hA, hB⟩ := h
  have := isZeroClass_refl h
  simp only [neg_neg] at this
  exact ⟨_, _, s₁, s₂, this, hA.refl, hB.refl⟩

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-! ## Two components at one level -/

/-- **Two components at one level, `A` left of `B`.** `A = (a₁, a₂)` with `F(a₁) ≤ c = F(a₂)` and
`F > c` on `A`; `B = (b₁, b₂)` with `F(b₁) = c`, `F > c` on `B`; `d = b₁ − a₂ ≥ 0`,
`d < |A| < d + |B|`. Then zero-class limit data in the window `[a₁, b₂]` (corner tube of a sub-chord
of `A`, outer tube of the pair `(a₂, b₁)`; `Φ(s₁) < 0 < Φ(s₂)`). Only the facing end of `B` is used;
`F(a₁) ≤ c` suffices at the far end of `A`. -/
theorem zero41_left {F : ℝ → ℝ} (hF : Continuous F) {c a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (h1 : F a₁ ≤ c) (h2 : F a₂ = c) (h3 : F b₁ = c)
    (hA : ∀ t ∈ Ioo a₁ a₂, c < F t) (hB : ∀ t ∈ Ioo b₁ b₂, c < F t)
    (hd : b₁ - a₂ < a₂ - a₁) (hd2 : a₂ - a₁ < b₂ - a₂) : HasZeroClassOn F a₁ b₂ := by
  set A := a₂ - a₁ with hAdef
  set d := b₁ - a₂ with hddef
  have hd0 : 0 ≤ d := by linarith
  set z := a₂ + A with hzdef
  have hz1 : b₁ < z := by linarith
  have hz2 : z < b₂ := by linarith
  have hFz : c < F z := hB z ⟨hz1, hz2⟩
  set γ := (F z - c) / 2 with hγ
  have hγ0 : 0 < γ := by linarith
  obtain ⟨σz, hσz, hnz⟩ := near_le hF z hγ0
  set τ := min (σz / 8) ((A - d) / 4) with hτ
  have hτ1 : τ ≤ σz / 8 := min_le_left _ _
  have hτ2 : τ ≤ (A - d) / 4 := min_le_right _ _
  have hτ0 : 0 < τ := lt_min (by linarith) (by linarith)
  obtain ⟨δ, hδ, hmA⟩ := compact_margin hF (show a₁ + τ ≤ a₂ - τ by linarith)
    (fun t ht => hA t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set h := c + min δ γ / 2 with hh
  have hmδ : min δ γ ≤ δ := min_le_left _ _
  have hmγ : min δ γ ≤ γ := min_le_right _ _
  have hm0 : 0 < min δ γ := lt_min hδ hγ0
  obtain ⟨p, q', hp1, hp2, hq1, hq2, hFp, hch⟩ := hill_around hF (h := h)
    (show a₁ < a₁ + τ by linarith) (show a₁ + τ ≤ a₂ - τ by linarith)
    (show a₂ - τ < a₂ by linarith) (by linarith) (by linarith)
    (fun t ht => by linarith [hmA t ht])
  set ω := q' - p with hω
  have hω1 : A - 2 * τ < ω := by linarith
  have hω2 : ω < A := by linarith
  have hωd : d + 2 * τ < ω := by linarith
  have hIH := IH_of_hillChord hch
  have hOH : OH F a₂ b₁ (ω - d) := ⟨hab, h2.trans h3.symm, by linarith,
    fun t t1 t2 => by rw [h2]; exact hA t ⟨by linarith, t2⟩,
    fun t t1 t2 => by rw [h2]; exact hB t ⟨t1, by linarith⟩⟩
  -- the bounds
  obtain ⟨σ₁, hσ₁, hout⟩ := outer_fibre_le hF a₂ b₁ (show 0 < (h - c) / 2 by linarith)
  obtain ⟨δ₁, hδ₁, hm1⟩ := compact_margin hF (show b₁ - ω ≤ q' - τ by linarith)
    (fun t ht => by
      have := hch.2.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hFp] at this; exact this)
  set κ := min δ₁ (γ / 2) with hκ
  have hκ1 : κ ≤ δ₁ := min_le_left _ _
  have hκ2 : κ ≤ γ / 2 := min_le_right _ _
  have hκ0 : 0 < κ := lt_min hδ₁ (by linarith)
  obtain ⟨σ₂, hσ₂, hin⟩ := inner_fibre_le hF p q' (show 0 < κ / 2 by linarith)
  set μ := min (min σ₂ (σz / 4)) (ω - d) with hμ
  have hμ1 : μ ≤ σ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hμ2 : μ ≤ σz / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hμ3 : μ ≤ ω - d := min_le_right _ _
  have hμ0 : 0 < μ := lt_min (lt_min hσ₂ (by linarith)) (by linarith)
  set s₂ := ω - μ / 2 with hs₂
  set s₁ := d + min σ₁ (s₂ - d) / 2 with hs₁
  have hn1 : min σ₁ (s₂ - d) ≤ σ₁ := min_le_left _ _
  have hn2 : min σ₁ (s₂ - d) ≤ s₂ - d := min_le_right _ _
  have hn0 : 0 < min σ₁ (s₂ - d) := lt_min hσ₁ (by linarith)
  have hZ : IsZeroClass F (corner p q') (outer a₂ b₁) s₁ s₂ := by
    refine zeroClass_of_bounds (U₁ := c + (h - c) / 2) (L₁ := h) (L₂ := h + κ) (U₂ := h + κ / 2)
      (by linarith) (by linarith) (inner_admissible (by linarith)) (outer_admissible (by linarith))
      (inner_signCond hIH (by linarith) (by linarith))
      (outer_signCond hOH (by linarith) (by linarith)) ?_ ?_ ?_ ?_ (by linarith) (by linarith)
    · intro b hb _
      simp only [outer] at hb
      have := hout s₁ (by linarith) b hb
      linarith
    · intro a ha hq
      simp only [corner] at ha
      have := inner_fibre_gt hIH (by linarith) (by linarith) ha hq
      linarith
    · intro b hb hq
      simp only [outer] at hb
      have he := fibre_eq hq
      rcases le_or_gt b (q' - τ) with hb' | hb'
      · have := hm1 b ⟨by linarith [hb.1], hb'⟩
        linarith
      · have := (hnz (b + s₂) (by rw [abs_lt]; constructor <;> linarith [hb.2])).1
        rw [he] at this
        linarith
    · intro a ha _
      simp only [corner] at ha
      have := hin s₂ (by linarith) a ha
      linarith
  refine ⟨_, _, s₁, s₂, hZ, fun s hs => ?_, fun s hs => ?_⟩
  · simp only [corner]; constructor <;> linarith
  · simp only [outer]; constructor <;> linarith [hs.1, hs.2]

/-- **The same, `A` right of `B`** (reflection of `zero41_left`): `B = (b₁, b₂)`, `A = (a₁, a₂)`,
`b₂ ≤ a₁`, `F(b₂) = F(a₁) = c ≥ F(a₂)`, `d = a₁ − b₂ < |A| < d + |B|`; window `[b₁, a₂]`. -/
theorem zero41_right {F : ℝ → ℝ} (hF : Continuous F) {c a₁ a₂ b₁ b₂ : ℝ}
    (hba : b₂ ≤ a₁) (ha : a₁ < a₂) (h1 : F a₂ ≤ c) (h2 : F a₁ = c) (h3 : F b₂ = c)
    (hA : ∀ t ∈ Ioo a₁ a₂, c < F t) (hB : ∀ t ∈ Ioo b₁ b₂, c < F t)
    (hd : a₁ - b₂ < a₂ - a₁) (hd2 : a₂ - a₁ < a₁ - b₁) : HasZeroClassOn F b₁ a₂ := by
  have := zero41_left (F := fun x => F (-x)) (c := c) (a₁ := -a₂) (a₂ := -a₁) (b₁ := -b₂)
    (b₂ := -b₁) (hF.comp continuous_neg) (by linarith) (by linarith) (by simpa using h1)
    (by simpa using h2) (by simpa using h3)
    (fun t ht => hA (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => hB (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by linarith) (by linarith)
  have := hasZeroClassOn_refl this
  simpa only [neg_neg] using this

/-- **The same for sublevel sets, `A` left of `B`:** components of `{F < c}`. -/
theorem zero41_left_sub {F : ℝ → ℝ} (hF : Continuous F) {c a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (h1 : c ≤ F a₁) (h2 : F a₂ = c) (h3 : F b₁ = c)
    (hA : ∀ t ∈ Ioo a₁ a₂, F t < c) (hB : ∀ t ∈ Ioo b₁ b₂, F t < c)
    (hd : b₁ - a₂ < a₂ - a₁) (hd2 : a₂ - a₁ < b₂ - a₂) : HasZeroClassOn F a₁ b₂ :=
  hasZeroClassOn_neg (zero41_left (c := -c) hF.neg ha hab (by simpa using h1) (by simp [h2])
    (by simp [h3]) (fun t ht => by have := hA t ht; show -c < -F t; linarith)
    (fun t ht => by have := hB t ht; show -c < -F t; linarith) hd hd2)

/-- **The same for sublevel sets, `A` right of `B`.** -/
theorem zero41_right_sub {F : ℝ → ℝ} (hF : Continuous F) {c a₁ a₂ b₁ b₂ : ℝ}
    (hba : b₂ ≤ a₁) (ha : a₁ < a₂) (h1 : c ≤ F a₂) (h2 : F a₁ = c) (h3 : F b₂ = c)
    (hA : ∀ t ∈ Ioo a₁ a₂, F t < c) (hB : ∀ t ∈ Ioo b₁ b₂, F t < c)
    (hd : a₁ - b₂ < a₂ - a₁) (hd2 : a₂ - a₁ < a₁ - b₁) : HasZeroClassOn F b₁ a₂ :=
  hasZeroClassOn_neg (zero41_right (c := -c) hF.neg hba ha (by simpa using h1) (by simp [h2])
    (by simp [h3]) (fun t ht => by have := hA t ht; show -c < -F t; linarith)
    (fun t ht => by have := hB t ht; show -c < -F t; linarith) hd hd2)

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-! ## Values at strict extrema are countable; three components below a level -/

/-- `Σ_max(F)`: values of `F` at strict local maximum points. -/
def SigmaMax (F : ℝ → ℝ) : Set ℝ := {M | ∃ p R, F p = M ∧ StrictMaxReach F p R}

/-- `Σ_min(F)`: values of `F` at strict local minimum points. -/
def SigmaMin (F : ℝ → ℝ) : Set ℝ := {M | ∃ m R, F m = M ∧ StrictMinReach F m R}

/-- `Σ_max(F)` is countable: a strict local maximum value is the maximum of `F` on an interval with
rational ends. -/
lemma sigmaMax_countable (F : ℝ → ℝ) : (SigmaMax F).Countable := by
  refine (Set.countable_range (fun r : ℚ × ℚ => sSup (F '' Icc (r.1 : ℝ) r.2))).mono ?_
  rintro M ⟨p, R, rfl, hR0, hR⟩
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show p - R < p by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show p < p + R by linarith)
  refine ⟨(q₁, q₂), ?_⟩
  simp only
  refine IsGreatest.csSup_eq ⟨⟨p, ⟨hq₁.2.le, hq₂.1.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_ne t p with e | e
  · rw [e]
  · refine (hR t (abs_pos.2 (sub_ne_zero.2 e)) ?_).le
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hq₁.1, hq₂.2]

lemma sigmaMin_countable (F : ℝ → ℝ) : (SigmaMin F).Countable := by
  refine (Set.countable_range (fun r : ℚ × ℚ => sInf (F '' Icc (r.1 : ℝ) r.2))).mono ?_
  rintro M ⟨p, R, rfl, hR0, hR⟩
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show p - R < p by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show p < p + R by linarith)
  refine ⟨(q₁, q₂), ?_⟩
  simp only
  refine IsLeast.csInf_eq ⟨⟨p, ⟨hq₁.2.le, hq₂.1.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_ne t p with e | e
  · rw [e]
  · refine (hR t (abs_pos.2 (sub_ne_zero.2 e)) ?_).le
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hq₁.1, hq₂.2]

/-- A point of `(a, b)` outside a countable set. -/
lemma exists_not_mem_of_countable {S : Set ℝ} (hS : S.Countable) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ S := by
  obtain ⟨c, hc, hc'⟩ := (hS.dense_compl ℝ).exists_between hab
  exact ⟨c, hc', hc⟩

/-- **Three components, the main step**, with `M ∉ Σ_max(F)` and `c ∉ Σ_min(F)`,
gives zero-class data in the window `[n₁, m₂]`. Case (a): a short bridge has positive length
(`M ∉ Σ_max`), so `zero41_left_sub` applies; case (b): `x < y` (`c ∉ Σ_min`), so `zero41_left`
(superlevel) applies to `T_L`, `T_R`. -/
theorem core3_zero {F : ℝ → ℝ} (hF : Continuous F) {M c n₁ n₂ a₀ b₀ m₁ m₂ : ℝ} (hcM : c < M)
    (hNSM : M ∉ SigmaMax F) (hNSm : c ∉ SigmaMin F)
    (hn : n₁ < n₂) (hna : n₂ ≤ a₀) (hbm : b₀ ≤ m₁) (hm : m₁ < m₂)
    (hFn : F n₂ = M) (hN : ∀ t ∈ Ioo n₁ n₂, F t < M) (hdN : Deep F c n₁ n₂)
    (hW : IsComp F M a₀ b₀) (hdW : Deep F c a₀ b₀)
    (hFm : F m₁ = M) (hP : ∀ t ∈ Ioo m₁ m₂, F t < M) (hdP : Deep F c m₁ m₂)
    (hwN : b₀ - a₀ ≤ n₂ - n₁) (hwP : b₀ - a₀ ≤ m₂ - m₁)
    (hbrL : ∀ t ∈ Ioo n₂ a₀, c < F t) (hbrR : ∀ t ∈ Ioo b₀ m₁, c < F t) :
    HasZeroClassOn F n₁ m₂ := by
  obtain ⟨hab, hFa, hFb, hWlt⟩ := hW
  by_cases hL : a₀ - n₂ < b₀ - a₀
  · -- (a), left bridge short; it has positive length since `M ∉ Σ_max`
    have hpos : n₂ < a₀ := by
      rcases eq_or_lt_of_le hna with e | e
      · exfalso; apply hNSM
        refine ⟨a₀, min (n₂ - n₁) (b₀ - a₀) / 2, hFa, by
          have := lt_min (show 0 < n₂ - n₁ by linarith) (show 0 < b₀ - a₀ by linarith); linarith,
          fun t h1 h2 => ?_⟩
        have hm1 := min_le_left (n₂ - n₁) (b₀ - a₀)
        have hm2 := min_le_right (n₂ - n₁) (b₀ - a₀)
        rw [hFa]
        rcases lt_or_gt_of_ne (show t ≠ a₀ by rintro rfl; simp at h1) with ht | ht
        · rw [abs_of_neg (by linarith)] at h2; exact hN t ⟨by linarith, by linarith⟩
        · rw [abs_of_pos (by linarith)] at h2; exact hWlt t ⟨ht, by linarith⟩
      · exact e
    exact (zero41_right_sub hF hna hab hFb.ge hFa hFn hWlt hN hL (by linarith)).mono le_rfl
      (by linarith)
  by_cases hR : m₁ - b₀ < b₀ - a₀
  · have hpos : b₀ < m₁ := by
      rcases eq_or_lt_of_le hbm with e | e
      · exfalso; apply hNSM
        refine ⟨b₀, min (m₂ - m₁) (b₀ - a₀) / 2, hFb, by
          have := lt_min (show 0 < m₂ - m₁ by linarith) (show 0 < b₀ - a₀ by linarith); linarith,
          fun t h1 h2 => ?_⟩
        have hm1 := min_le_left (m₂ - m₁) (b₀ - a₀)
        have hm2 := min_le_right (m₂ - m₁) (b₀ - a₀)
        rw [hFb]
        rcases lt_or_gt_of_ne (show t ≠ b₀ by rintro rfl; simp at h1) with ht | ht
        · rw [abs_of_neg (by linarith)] at h2; exact hWlt t ⟨by linarith, ht⟩
        · rw [abs_of_pos (by linarith)] at h2; exact hP t ⟨by linarith, by linarith⟩
      · exact e
    exact (zero41_left_sub hF hab hbm hFa.ge hFb hFm hWlt hP hR (by linarith)).mono
      (by linarith) le_rfl
  push Not at hL hR
  obtain ⟨tw, htw, hFtw⟩ := hdW
  obtain ⟨x, hax, hxt, hFx, hx⟩ := first_level hF htw.1.le htw.2.le (by linarith) hFtw
  obtain ⟨y, hty, hyb, hFy, hy⟩ := last_level hF htw.1.le htw.2.le (by linarith) hFtw
  obtain ⟨tn, htn, hFtn⟩ := hdN
  obtain ⟨tL, htL1, htL2, hFtL, htL⟩ := last_level hF htn.1.le htn.2.le (by linarith) hFtn
  obtain ⟨tm, htm, hFtm⟩ := hdP
  obtain ⟨tR, htR1, htR2, hFtR, htR⟩ := first_level hF htm.1.le htm.2.le (by linarith) hFtm
  have hTL : ∀ s ∈ Ioo tL x, c < F s := by
    intro s hs
    rcases le_or_gt s n₂ with h1 | h1
    · exact htL s ⟨hs.1, h1⟩
    rcases lt_or_ge s a₀ with h2 | h2
    · exact hbrL s ⟨h1, h2⟩
    · exact hx s ⟨h2, hs.2⟩
  have hTR : ∀ s ∈ Ioo y tR, c < F s := by
    intro s hs
    rcases le_or_gt s b₀ with h1 | h1
    · exact hy s ⟨hs.1, h1⟩
    rcases lt_or_ge s m₁ with h2 | h2
    · exact hbrR s ⟨h1, h2⟩
    · exact htR s ⟨h2, hs.2⟩
  have hxy : x < y := by
    rcases eq_or_lt_of_le (hxt.trans hty) with e | e
    · exfalso; apply hNSm
      refine ⟨x, min (x - tL) (tR - y) / 2, hFx, by
        have := lt_min (show 0 < x - tL by linarith) (show 0 < tR - y by linarith); linarith,
        fun t h1 h2 => ?_⟩
      have hm1 := min_le_left (x - tL) (tR - y)
      have hm2 := min_le_right (x - tL) (tR - y)
      rw [hFx]
      rcases lt_or_gt_of_ne (show t ≠ x by rintro rfl; simp at h1) with ht | ht
      · rw [abs_of_neg (by linarith)] at h2; exact hTL t ⟨by linarith, ht⟩
      · rw [abs_of_pos (by linarith)] at h2; exact hTR t ⟨by rw [← e]; exact ht, by linarith⟩
    · exact e
  rcases le_total (x - tL) (tR - y) with h | h
  · exact (zero41_left hF (by linarith) hxy.le hFtL.le hFx hFy hTL hTR (by linarith)
      (by linarith)).mono (by linarith [htn.1]) (by linarith [htm.2])
  · exact (zero41_right hF hxy.le (by linarith) hFtR.le hFy hFx hTR hTL (by linarith)
      (by linarith)).mono (by linarith [htn.1]) (by linarith [htm.2])

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-- The selection step of `thm3V0`, for a given level `c < M` at which the
three valleys are `c`-deep: a narrowest `c`-deep component `W = (a₀, b₀)` between `V` and `V′`, its
nearest deep neighbours `N₋ = (n₁, n₂)`, `N₊ = (m₁, m₂)` (or `V`, `V′`), and `F > c` on the bridges;
everything inside `[v₁, u₂]`. -/
theorem select3 {F : ℝ → ℝ} (hF : Continuous F) {M c v₁ v₂ w₁ w₂ u₁ u₂ : ℝ} (hcM : c < M)
    (hv : v₁ < v₂) (hFv : F v₂ = M) (hV : ∀ t ∈ Ioo v₁ v₂, F t < M)
    (hW : IsComp F M w₁ w₂)
    (hu : u₁ < u₂) (hFu : F u₁ = M) (hU : ∀ t ∈ Ioo u₁ u₂, F t < M)
    (h12 : v₂ ≤ w₁) (h23 : w₂ ≤ u₁)
    (hwV : w₂ - w₁ ≤ v₂ - v₁) (hwU : w₂ - w₁ ≤ u₂ - u₁)
    (hdV : Deep F c v₁ v₂) (hdW : Deep F c w₁ w₂) (hdU : Deep F c u₁ u₂) :
    ∃ n₁ n₂ a₀ b₀ m₁ m₂, v₁ ≤ n₁ ∧ m₂ ≤ u₂ ∧ n₁ < n₂ ∧ n₂ ≤ a₀ ∧ b₀ ≤ m₁ ∧ m₁ < m₂ ∧
      F n₂ = M ∧ (∀ t ∈ Ioo n₁ n₂, F t < M) ∧ Deep F c n₁ n₂ ∧ IsComp F M a₀ b₀ ∧
      Deep F c a₀ b₀ ∧ F m₁ = M ∧ (∀ t ∈ Ioo m₁ m₂, F t < M) ∧ Deep F c m₁ m₂ ∧
      b₀ - a₀ ≤ n₂ - n₁ ∧ b₀ - a₀ ≤ m₂ - m₁ ∧ (∀ t ∈ Ioo n₂ a₀, c < F t) ∧
      (∀ t ∈ Ioo b₀ m₁, c < F t) := by
  -- uniform continuity on `[v₂, u₁]`
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc v₂ u₁) hF.continuousOn)
    (M - c) (by linarith)
  -- the `c`-deep components strictly between `V` and `V′`
  set D := {p : ℝ × ℝ | v₂ ≤ p.1 ∧ p.2 ≤ u₁ ∧ IsComp F M p.1 p.2 ∧ Deep F c p.1 p.2} with hD
  have hwidth : ∀ p ∈ D, δ ≤ p.2 - p.1 := by
    rintro p ⟨h1, h2, hcp, t, ht, hFt⟩
    by_contra hlt
    push Not at hlt
    have hp1 : p.1 ∈ Icc v₂ u₁ := ⟨h1, by linarith [hcp.1]⟩
    have hts : t ∈ Icc v₂ u₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hδF t hts p.1 hp1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rw [Real.dist_eq, abs_lt, hcp.2.1] at this
    linarith [this.1]
  have hfin : D.Finite := by
    refine Set.Finite.of_finite_image (f := fun p : ℝ × ℝ => ⌊p.1 / δ⌋) ?_ ?_
    · refine (Set.finite_Icc ⌊v₂ / δ⌋ ⌊u₁ / δ⌋).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hp.1 hδ.le),
        Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hp.2.2.1.1, hp.2.1]) hδ.le)⟩
    · intro p hp q hq hpq
      simp only at hpq
      rcases lt_trichotomy p.1 q.1 with e | e | e
      · have := floor_lt_of_add_le hδ
          (show p.1 + δ ≤ q.1 by linarith [hwidth p hp, comp_disj hp.2.2.1 hq.2.2.1 e])
        omega
      · exact Prod.ext e (comp_eq hp.2.2.1 (by rw [e]; exact hq.2.2.1))
      · have := floor_lt_of_add_le hδ
          (show q.1 + δ ≤ p.1 by linarith [hwidth q hq, comp_disj hq.2.2.1 hp.2.2.1 e])
        omega
  -- `W`: a narrowest one
  have hWD : (w₁, w₂) ∈ D := ⟨h12, h23, hW, hdW⟩
  obtain ⟨⟨a₀, b₀⟩, hW₀, hmin⟩ := Set.exists_min_image D (fun p => p.2 - p.1) hfin ⟨_, hWD⟩
  obtain ⟨hva, hbu, hcW₀, hdW₀⟩ := hW₀
  dsimp only at hva hbu hcW₀ hdW₀ hmin
  have hν : b₀ - a₀ ≤ w₂ - w₁ := hmin _ hWD
  -- `N₋`: the nearest deep one on the left (or `V`)
  set Ls := insert (v₁, v₂) {p | p ∈ D ∧ p.2 ≤ a₀} with hLs
  have hLfin : Ls.Finite := (hfin.subset (fun p hp => hp.1)).insert _
  obtain ⟨⟨n₁, n₂⟩, hNL, hNmax⟩ :=
    Set.exists_max_image Ls (fun p => p.2) hLfin ⟨_, mem_insert _ _⟩
  dsimp only at hNmax
  have hNp : n₁ < n₂ ∧ v₂ ≤ n₂ ∧ n₂ ≤ a₀ ∧ F n₂ = M ∧ (∀ t ∈ Ioo n₁ n₂, F t < M) ∧
      Deep F c n₁ n₂ ∧ b₀ - a₀ ≤ n₂ - n₁ := by
    rw [hLs, Set.mem_insert_iff] at hNL
    rcases hNL with e | ⟨hp, hpa⟩
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hv, le_rfl, hva, hFv, hV, hdV, by linarith⟩
    · have hw := hmin _ hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      dsimp only at h1 h2 h3 h4 hpa hw
      exact ⟨h3.1, by linarith [h3.1], hpa, h3.2.2.1, h3.2.2.2, h4, hw⟩
  obtain ⟨hn, hvn, hna, hFn, hN, hdN, hwN⟩ := hNp
  -- `N₊`: the nearest deep one on the right (or `V′`)
  set Rs := insert (u₁, u₂) {p | p ∈ D ∧ b₀ ≤ p.1} with hRs
  have hRfin : Rs.Finite := (hfin.subset (fun p hp => hp.1)).insert _
  obtain ⟨⟨m₁, m₂⟩, hPR, hPmin⟩ :=
    Set.exists_min_image Rs (fun p => p.1) hRfin ⟨_, mem_insert _ _⟩
  dsimp only at hPmin
  have hPp : m₁ < m₂ ∧ m₁ ≤ u₁ ∧ b₀ ≤ m₁ ∧ F m₁ = M ∧ (∀ t ∈ Ioo m₁ m₂, F t < M) ∧
      Deep F c m₁ m₂ ∧ b₀ - a₀ ≤ m₂ - m₁ := by
    rw [hRs, Set.mem_insert_iff] at hPR
    rcases hPR with e | ⟨hp, hpb⟩
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hu, le_rfl, hbu, hFu, hU, hdU, by linarith⟩
    · have hw := hmin _ hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      dsimp only at h1 h2 h3 h4 hpb hw
      exact ⟨h3.1, by linarith [h3.1], hpb, h3.2.1, h3.2.2.2, h4, hw⟩
  obtain ⟨hm, hmu, hbm, hFm, hP, hdP, hwP⟩ := hPp
  -- the bridges carry no deep component
  have hbrL : ∀ t ∈ Ioo n₂ a₀, c < F t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨l, r, hl, hlt, htr, hr, hcr⟩ :=
      comp_around hF ht.1 ht.2 hFn.ge hcW₀.2.1.ge (by linarith)
    have hmem : (l, r) ∈ Ls := by
      rw [hLs, Set.mem_insert_iff]
      exact Or.inr ⟨⟨by dsimp only; linarith, by dsimp only; linarith [hcW₀.1], hcr, t,
        ⟨hlt, htr⟩, hle⟩, hr⟩
    have := hNmax _ hmem
    dsimp only at this
    linarith
  have hbrR : ∀ t ∈ Ioo b₀ m₁, c < F t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨l, r, hl, hlt, htr, hr, hcr⟩ :=
      comp_around hF ht.1 ht.2 hcW₀.2.2.1.ge hFm.ge (by linarith)
    have hmem : (l, r) ∈ Rs := by
      rw [hRs, Set.mem_insert_iff]
      exact Or.inr ⟨⟨by dsimp only; linarith [hcW₀.1], by dsimp only; linarith, hcr, t,
        ⟨hlt, htr⟩, hle⟩, hl⟩
    have := hPmin _ hmem
    dsimp only at this
    linarith
  have hvn1 : v₁ ≤ n₁ := by
    rw [hLs, Set.mem_insert_iff] at hNL
    rcases hNL with e | ⟨hp, -⟩
    · simp only [Prod.mk.injEq] at e; rw [e.1]
    · have := hp.1; dsimp only at this; linarith [hp.2.2.1.1]
  have hmu2 : m₂ ≤ u₂ := by
    rw [hRs, Set.mem_insert_iff] at hPR
    rcases hPR with e | ⟨hp, -⟩
    · simp only [Prod.mk.injEq] at e; rw [e.2]
    · have := hp.2.1; dsimp only at this; linarith
  exact ⟨n₁, n₂, a₀, b₀, m₁, m₂, hvn1, hmu2, hn, hna, hbm, hm, hFn, hN, hdN, hcW₀, hdW₀, hFm, hP,
    hdP, hwN, hwP, hbrL, hbrR⟩

/-- **Three components of `{F < M}`** (`|V″| ≤ min(|V|, |V′|)`)
at a level `M` that is not a strict local maximum value give zero-class limit data in `[v₁, u₂]`.
The auxiliary level `c` is chosen outside the countable set `Σ_min(F)`. -/
theorem thm3V0 {F : ℝ → ℝ} (hF : Continuous F) {M v₁ v₂ w₁ w₂ u₁ u₂ : ℝ}
    (hNSM : M ∉ SigmaMax F)
    (hv : v₁ < v₂) (hFv : F v₂ = M) (hV : ∀ t ∈ Ioo v₁ v₂, F t < M)
    (hW : IsComp F M w₁ w₂)
    (hu : u₁ < u₂) (hFu : F u₁ = M) (hU : ∀ t ∈ Ioo u₁ u₂, F t < M)
    (h12 : v₂ ≤ w₁) (h23 : w₂ ≤ u₁)
    (hwV : w₂ - w₁ ≤ v₂ - v₁) (hwU : w₂ - w₁ ≤ u₂ - u₁) : HasZeroClassOn F v₁ u₂ := by
  have hpv : (v₁ + v₂) / 2 ∈ Ioo v₁ v₂ := ⟨by linarith, by linarith⟩
  have hpw : (w₁ + w₂) / 2 ∈ Ioo w₁ w₂ := ⟨by linarith [hW.1], by linarith [hW.1]⟩
  have hpu : (u₁ + u₂) / 2 ∈ Ioo u₁ u₂ := ⟨by linarith, by linarith⟩
  set c₁ := max (max (F ((v₁ + v₂) / 2)) (F ((w₁ + w₂) / 2))) (F ((u₁ + u₂) / 2)) with hc₁
  have hc₁M : c₁ < M := max_lt (max_lt (hV _ hpv) (hW.2.2.2 _ hpw)) (hU _ hpu)
  obtain ⟨c, hc, hcS⟩ := exists_not_mem_of_countable (sigmaMin_countable F) hc₁M
  have hdV : Deep F c v₁ v₂ :=
    ⟨_, hpv, ((le_max_left _ _).trans (le_max_left _ _)).trans hc.1.le⟩
  have hdW : Deep F c w₁ w₂ :=
    ⟨_, hpw, ((le_max_right _ _).trans (le_max_left _ _)).trans hc.1.le⟩
  have hdU : Deep F c u₁ u₂ := ⟨_, hpu, (le_max_right _ _).trans hc.1.le⟩
  obtain ⟨n₁, n₂, a₀, b₀, m₁, m₂, hvn, hmu, hn, hna, hbm, hm, hFn, hN, hdN, hW₀, hdW₀, hFm, hP,
    hdP, hwN, hwP, hbrL, hbrR⟩ :=
    select3 hF hc.2 hv hFv hV hW hu hFu hU h12 h23 hwV hwU hdV hdW hdU
  exact (core3_zero hF hc.2 hNSM hcS hn hna hbm hm hFn hN hdN hW₀ hdW₀ hFm hP hdP hwN hwP hbrL
    hbrR).mono hvn hmu

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-! ## A function that is monotone on no interval -/

/-- The maximum is strict: a strict local maximum `P` of reach `R` below two values `F(Q₁)`,
`F(Q₂)` with `Q₁ < P − R`, `P + R < Q₂`: two exact components of `{F < L}` (`L` just below `F(P)`)
at distance `< R/2` and of length `> 3R/4`; `zero41_left_sub`. Window `[Q₁, Q₂]`. -/
theorem u0_strict {F : ℝ → ℝ} (hF : Continuous F) {Q₁ Q₂ P R : ℝ} (hR : StrictMaxReach F P R)
    (hQ1 : Q₁ < P - R) (hQ2 : P + R < Q₂) (hFQ1 : F P < F Q₁) (hFQ2 : F P < F Q₂) :
    HasZeroClassOn F Q₁ Q₂ := by
  obtain ⟨hR0, hRs⟩ := hR
  set M₀ := F P with hM₀
  set r := R / 4 with hr
  have hr0 : 0 < r := by linarith
  have hlt : ∀ t, r ≤ |t - P| → |t - P| ≤ R → -M₀ < -F t := fun t h1 h2 => by
    have := hRs t (by linarith) h2; linarith
  obtain ⟨δ₁, hδ₁, hm1⟩ := compact_margin hF.neg (show P - R ≤ P - r by linarith)
    (fun t ht => hlt t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
      (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]))
  obtain ⟨δ₂, hδ₂, hm2⟩ := compact_margin hF.neg (show P + r ≤ P + R by linarith)
    (fun t ht => hlt t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
      (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]))
  set L := M₀ - min δ₁ δ₂ / 2 with hL
  have hmin1 := min_le_left δ₁ δ₂
  have hmin2 := min_le_right δ₁ δ₂
  have hmin0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hlow1 : ∀ t ∈ Icc (P - R) (P - r), F t < L := fun t ht => by
    have := hm1 t ht; (try simp only [Pi.neg_apply] at this); linarith
  have hlow2 : ∀ t ∈ Icc (P + r) (P + R), F t < L := fun t ht => by
    have := hm2 t ht; (try simp only [Pi.neg_apply] at this); linarith
  -- the inner ends `x′ < P < y′`
  obtain ⟨x', hx1, hx2, hFx, hx⟩ := first_level (F := fun t => -F t) (c := -L) hF.neg
    (show P - R ≤ P by linarith) le_rfl
    (by have := hlow1 (P - R) ⟨le_rfl, by linarith⟩; linarith)
    (by linarith)
  obtain ⟨y', hy1, hy2, hFy, hy⟩ := last_level (F := fun t => -F t) (c := -L) hF.neg
    le_rfl (show P ≤ P + R by linarith)
    (by have := hlow2 (P + R) ⟨by linarith, le_rfl⟩; linarith)
    (by linarith)
  have hFx' : F x' = L := by linarith
  have hFy' : F y' = L := by linarith
  have hx3 : P - r < x' := by
    by_contra h; push Not at h; linarith [hlow1 x' ⟨hx1.le, h⟩]
  have hy3 : y' < P + r := by
    by_contra h; push Not at h; linarith [hlow2 y' ⟨h, hy2.le⟩]
  have hxP : x' < P := lt_of_le_of_ne hx2 (by rintro rfl; linarith)
  have hPy : P < y' := lt_of_le_of_ne hy1 (by rintro rfl; linarith)
  -- the outer ends
  obtain ⟨a₁, ha1, ha2, hFa, ha⟩ := last_level (F := fun t => -F t) (c := -L) hF.neg
    le_rfl (show Q₁ ≤ P - R by linarith)
    (by have := hlow1 (P - R) ⟨le_rfl, by linarith⟩; linarith)
    (by linarith)
  obtain ⟨b₂, hb1, hb2, hFb, hb⟩ := first_level (F := fun t => -F t) (c := -L) hF.neg
    (show P + R ≤ Q₂ by linarith) le_rfl
    (by have := hlow2 (P + R) ⟨by linarith, le_rfl⟩; linarith)
    (by linarith)
  have hFa' : F a₁ = L := by linarith
  have hFb' : F b₂ = L := by linarith
  have hAl : ∀ s ∈ Ioo a₁ x', F s < L := by
    intro s hs
    rcases le_or_gt s (P - R) with h | h
    · have := ha s ⟨hs.1, h⟩; linarith
    · have := hx s ⟨h.le, hs.2⟩; linarith
  have hBr : ∀ s ∈ Ioo y' b₂, F s < L := by
    intro s hs
    rcases le_or_gt (P + R) s with h | h
    · have := hb s ⟨h, hs.2⟩; linarith
    · have := hy s ⟨hs.1, h.le⟩; linarith
  rcases le_total (x' - a₁) (b₂ - y') with h | h
  · exact (zero41_left_sub hF (by linarith) (by linarith) hFa'.ge hFx' hFy' hAl hBr (by linarith)
        (by linarith)).mono ha1 hb2
  · exact (zero41_right_sub hF (by linarith) (by linarith) hFb'.ge hFy' hFx' hBr hAl
      (by linarith) (by linarith)).mono ha1 hb2

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-- The maximum is not strict: the triple at level `M₀`
is moved to a level `M < M₀` close to `M₀` with `M ∉ Σ_max(F)`; `thm3V0`. Window `[x, w]`. -/
theorem u0_nonstrict {F : ℝ → ℝ} (hF : Continuous F) {u v x w v₂ u₁ p₁ p₂ M₀ : ℝ}
    (hNC : ∀ a b, u ≤ a → a < b → b ≤ v → ¬ ∀ s ∈ Icc a b, F s = F a) (hux : u ≤ x) (hwv : w ≤ v)
    (hxv : x < v₂) (hFv : F v₂ = M₀) (hV : ∀ s ∈ Ico x v₂, F s < M₀)
    (huw : u₁ < w) (hFu : F u₁ = M₀) (hU : ∀ s ∈ Ioc u₁ w, F s < M₀)
    (hle : ∀ s ∈ Icc x w, F s ≤ M₀) (hx1 : x ≤ p₁) (h12 : p₁ < p₂) (h2w : p₂ ≤ w)
    (hF1 : F p₁ = M₀) (hF2 : F p₂ = M₀) (hwV : p₂ - p₁ < v₂ - x) (hwU : p₂ - p₁ < w - u₁) :
    HasZeroClassOn F x w := by
  have hvp : v₂ ≤ p₁ := by
    by_contra h; push Not at h; linarith [hV p₁ ⟨hx1, h⟩]
  have hpu : p₂ ≤ u₁ := by
    by_contra h; push Not at h; linarith [hU p₂ ⟨h, h2w⟩]
  obtain ⟨s₀, hs₀, hFs₀⟩ : ∃ s ∈ Ioo p₁ p₂, F s < M₀ := by
    by_contra hno
    push Not at hno
    apply hNC p₁ p₂ (by linarith) h12 (by linarith)
    have hc : ∀ s ∈ Icc p₁ p₂, F s = M₀ := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with e | e
      · rw [← e]; exact hF1
      rcases eq_or_lt_of_le hs.2 with e' | e'
      · rw [e']; exact hF2
      exact le_antisymm (hle s ⟨by linarith, by linarith⟩) (hno s ⟨e, e'⟩)
    intro s hs
    rw [hc s hs, hF1]
  set κ := (min (v₂ - x) (w - u₁) - (p₂ - p₁)) / 4 with hκ
  have hk1 := min_le_left (v₂ - x) (w - u₁)
  have hk2 := min_le_right (v₂ - x) (w - u₁)
  have hκ0 : 0 < κ := by
    have := lt_min hwV hwU; linarith
  obtain ⟨ε₁, hε₁, hm1⟩ := compact_margin hF.neg (show x ≤ v₂ - κ by linarith)
    (fun t ht => by have := hV t ⟨ht.1, by linarith [ht.2]⟩; show -M₀ < -F t; linarith)
  obtain ⟨ε₂, hε₂, hm2⟩ := compact_margin hF.neg (show u₁ + κ ≤ w by linarith)
    (fun t ht => by have := hU t ⟨by linarith [ht.1], ht.2⟩; show -M₀ < -F t; linarith)
  set ε₀ := min ε₁ (min ε₂ (M₀ - F s₀)) with hε₀
  have he1 : ε₀ ≤ ε₁ := min_le_left _ _
  have he2 : ε₀ ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : ε₀ ≤ M₀ - F s₀ := (min_le_right _ _).trans (min_le_right _ _)
  have he0 : 0 < ε₀ := lt_min hε₁ (lt_min hε₂ (by linarith))
  obtain ⟨M, hM, hMS⟩ := exists_not_mem_of_countable (sigmaMax_countable F)
    (show M₀ - ε₀ < M₀ by linarith)
  have hlo1 : ∀ t ∈ Icc x (v₂ - κ), F t < M := fun t ht => by
    have := hm1 t ht; simp only [Pi.neg_apply] at this; linarith [hM.1]
  have hlo2 : ∀ t ∈ Icc (u₁ + κ) w, F t < M := fun t ht => by
    have := hm2 t ht; simp only [Pi.neg_apply] at this; linarith [hM.1]
  -- `V = (x, v₂′)`
  obtain ⟨v₂', hv1, hv2, hFv', hv⟩ := first_level (F := fun t => -F t) (c := -M) hF.neg
    (show v₂ - κ ≤ v₂ by linarith) le_rfl
    (by have := hlo1 (v₂ - κ) ⟨by linarith, le_rfl⟩; linarith) (by linarith [hM.2])
  -- `V′ = (u₁′, w)`
  obtain ⟨u₁', hu1, hu2, hFu', hu⟩ := last_level (F := fun t => -F t) (c := -M) hF.neg
    le_rfl (show u₁ ≤ u₁ + κ by linarith)
    (by have := hlo2 (u₁ + κ) ⟨le_rfl, by linarith⟩; linarith) (by linarith [hM.2])
  -- `V″` inside `[p₁, p₂]`
  obtain ⟨l, r, hl, hls, hsr, hr, hcomp⟩ :=
    comp_around hF (M := M) hs₀.1 hs₀.2 (by linarith [hM.2]) (by linarith [hM.2])
      (by linarith [hM.1])
  have hV' : ∀ t ∈ Ioo x v₂', F t < M := by
    intro t ht
    rcases le_or_gt t (v₂ - κ) with h | h
    · exact hlo1 t ⟨ht.1.le, h⟩
    · have := hv t ⟨h.le, ht.2⟩; linarith
  have hU' : ∀ t ∈ Ioo u₁' w, F t < M := by
    intro t ht
    rcases le_or_gt (u₁ + κ) t with h | h
    · exact hlo2 t ⟨h, ht.2.le⟩
    · have := hu t ⟨ht.1, h.le⟩; linarith
  exact thm3V0 hF hMS (by linarith) (by linarith) hV' hcomp (by linarith) (by linarith) hU'
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- **A function that is monotone on no interval.** `F` continuous and monotone on no subinterval of `[u, v]` ⟹
zero-class limit data with every tube in `[u, v]`. (Applied to subintervals: in every window.) -/
theorem thmU0 {F : ℝ → ℝ} (hF : Continuous F) {u v : ℝ} (huv : u < v)
    (hNM : NowhereMonotoneOn F u v) : HasZeroClassOn F u v := by
  -- a valley triple `Q₁ < z₀ < Q₂`
  obtain ⟨Q₁, z₀, Q₂, huQ, hQz, hzQ, hQv, hp⟩ := peak_triple hF.neg huv (nowhereMonotoneOn_neg hNM)
  simp only [Pi.neg_apply] at hp
  have hz1 : F z₀ < F Q₁ := by have := le_max_left (-F Q₁) (-F Q₂); linarith
  have hz2 : F z₀ < F Q₂ := by have := le_max_right (-F Q₁) (-F Q₂); linarith
  set K := min (F Q₁) (F Q₂) with hK
  have hK1 := min_le_left (F Q₁) (F Q₂)
  have hK2 := min_le_right (F Q₁) (F Q₂)
  have hzK : F z₀ < K := lt_min hz1 hz2
  obtain ⟨σ, hσ, hnear⟩ := near_le hF z₀ (show 0 < (K - F z₀) / 2 by linarith)
  set ρ := min σ (min (z₀ - Q₁) (Q₂ - z₀)) / 2 with hρ
  have hρ1 := min_le_left σ (min (z₀ - Q₁) (Q₂ - z₀))
  have hρ2 := (min_le_right σ (min (z₀ - Q₁) (Q₂ - z₀))).trans (min_le_left _ _)
  have hρ3 := (min_le_right σ (min (z₀ - Q₁) (Q₂ - z₀))).trans (min_le_right _ _)
  have hρ0 : 0 < ρ := by
    have := lt_min hσ (lt_min (show 0 < z₀ - Q₁ by linarith) (show 0 < Q₂ - z₀ by linarith))
    linarith
  have hJK : ∀ t ∈ Icc (z₀ - ρ) (z₀ + ρ), F t < K := fun t ht => by
    have := (hnear t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).2; linarith
  -- a peak triple in `J = [z₀ − ρ, z₀ + ρ]`
  obtain ⟨x, y, w, hx, hxy, hyw, hw, hpk⟩ := peak_triple hF (show z₀ - ρ < z₀ + ρ by linarith)
    (fun a b ha hab hb => hNM a b (by linarith) hab (by linarith))
  obtain ⟨P, hP, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (hxy.trans hyw).le) hF.continuousOn
  have hle : ∀ t ∈ Icc x w, F t ≤ F P := fun t ht => hmax ht
  have hyM : F y ≤ F P := hle y ⟨hxy.le, hyw.le⟩
  have hxM : F x < F P := lt_of_lt_of_le ((le_max_left _ _).trans_lt hpk) hyM
  have hwM : F w < F P := lt_of_lt_of_le ((le_max_right _ _).trans_lt hpk) hyM
  have hxP : x < P := lt_of_le_of_ne hP.1 (by rintro rfl; linarith)
  have hPw : P < w := lt_of_le_of_ne hP.2 (by rintro rfl; linarith)
  have hPK : F P < K := hJK P ⟨by linarith [hP.1], by linarith [hP.2]⟩
  by_cases hs : ∃ R, StrictMaxReach F P R
  · obtain ⟨R, hR⟩ := hs
    set R' := min R (min (P - x) (w - P)) / 2 with hR'
    have hr1 := min_le_left R (min (P - x) (w - P))
    have hr2 := (min_le_right R (min (P - x) (w - P))).trans (min_le_left _ _)
    have hr3 := (min_le_right R (min (P - x) (w - P))).trans (min_le_right _ _)
    have hR'0 : 0 < R' := by
      have := lt_min hR.1 (lt_min (show 0 < P - x by linarith) (show 0 < w - P by linarith))
      linarith
    exact (u0_strict hF ⟨hR'0, fun t h1 h2 => hR.2 t h1 (by linarith)⟩ (by linarith)
      (by linarith) (by linarith) (by linarith)).mono huQ hQv
  push Not at hs
  obtain ⟨v₂, hxv, hvP, hFv, hV⟩ :=
    first_level (F := fun t => -F t) (c := -F P) hF.neg hxP.le hPw.le (by linarith) le_rfl
  obtain ⟨u₁, hPu, huw, hFu, hU⟩ :=
    last_level (F := fun t => -F t) (c := -F P) hF.neg hxP.le hPw.le (by linarith) le_rfl
  have hFv' : F v₂ = F P := by linarith
  have hFu' : F u₁ = F P := by linarith
  have hV' : ∀ s ∈ Ico x v₂, F s < F P := fun s hs => by have := hV s hs; linarith
  have hU' : ∀ s ∈ Ioc u₁ w, F s < F P := fun s hs => by have := hU s hs; linarith
  set ρ' := min (v₂ - x) (w - u₁) with hρ'
  have hρ'1 : ρ' ≤ v₂ - x := min_le_left _ _
  have hρ'2 : ρ' ≤ w - u₁ := min_le_right _ _
  have hρ'0 : 0 < ρ' := lt_min (by linarith) (by linarith)
  have h := hs (ρ' / 2)
  simp only [StrictMaxReach, not_and, not_forall, not_lt] at h
  obtain ⟨t, ht0, ht1, ht2⟩ := h (by linarith)
  rw [abs_le] at ht1
  have htI : t ∈ Icc x w := ⟨by linarith, by linarith⟩
  have hFt : F t = F P := le_antisymm (hle t htI) ht2
  have hux : u ≤ x := by linarith
  have hwv : w ≤ v := by linarith
  have hNC : ∀ a b, u ≤ a → a < b → b ≤ v → ¬ ∀ s ∈ Icc a b, F s = F a :=
    fun a b ha hab hb hc => (hNM a b ha hab hb).1 fun s hs t ht _ => by rw [hc s hs, hc t ht]
  rcases lt_or_gt_of_ne (show t ≠ P by rintro rfl; simp at ht0) with htP | htP
  · exact (u0_nonstrict hF hNC hux hwv hxv hFv' hV' huw hFu' hU' hle htI.1 htP hPw.le hFt rfl
      (by linarith) (by linarith)).mono hux hwv
  · exact (u0_nonstrict hF hNC hux hwv hxv hFv' hV' huw hFu' hU' hle hP.1 htP htI.2 rfl hFt
      (by linarith) (by linarith)).mono hux hwv

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

end

end Gap.ParW125

namespace Gap.ParW125

open Set Gap.ParW120 Gap.ParW122 Gap.ParW123

noncomputable section

/-! ## Known answers and negative cases -/

end

end Gap.ParW125
