import Gap.ParW98
import Gap.ParW126

/-!
# ParW127: squares on four translates of a steep graph; sawtooth series are monotone on no interval

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Uses `Gap.ParW109.tube_exists`, `Gap.ParW126` (`transfer`, `fsaw`, `fsaw_scaling`) and `Gap.ParW98.tri4`.

* (A) `box_core`: the Poincaré–Miranda argument of `ParW109.tube_exists` for any continuous map of `(a, b, s)` (given `PoincareMiranda 3`).
* (B) The map `GG4` for the four graphs `f + c₁, f + c₂, f + c₀, f + c₃`, `square_of_GG4`; `LData`: *level data* with margin `m`; **`transfer4`**: level data of the rescaled window give a square on the four graphs; `LData.shift`.
* (C) `PhiE`, `IsLevelData`; `Tent`: for one tent on flat ground `Φ_e(s)` is one height that decreases strictly in `s`, so there are level data at `(e, e)` (`tent_isLevelData`).
* (D) The symmetric tent `tentT`: `Φ_{1/2}(s) = {(3/2 − s)/2}`, level data with margin 1/32, squares on four translates, an exact square and its uniqueness; affine functions and `x²` have no level data at `(e, e)`.
* (E) `fsawA_scaling`, `faA_scaling`: scaling identities; `fsaw_cell`, `fsaw_gridVar`: the variation on the grid `3^{−N}ℤ`; `fsaw_add_lip_nowhere_monotone`: for `1/3 < a < 1` the sawtooth series plus a Lipschitz function is monotone on no interval; the same at the points with `3ᵐx₀ ∈ 3ℤ`; `shift_needs_grid`, `fsaw_zero_monotone`: the hypotheses are needed.
* (F) **`steep_pair`**: two neighbouring components of `{f > c}` with the conditions (P1)–(P3) give a square on the graph of `f` (given `PoincareMiranda 3`).

Not formalised: the degree (existence only); the variation of `f_a` on the grid.
-/

namespace Gap.ParW127

open Set Filter Topology Gap.ParW105 Gap.ParW120 Gap.ParW126

noncomputable section

/-! ## (A) The box argument for an arbitrary map, either orientation -/

/-- **The Poincaré–Miranda box argument** (as in `ParW109.tube_exists`, given the named `PoincareMiranda 3`), for an
arbitrary continuous map `G(a, b, s) ∈ ℝ³`: moving intervals `[α s, β s]` (for `a`) and `[γ s, δ s]` (for `b`); on the
faces `a = α s`, `a = β s` the component `ε₁·G₁` is `< 0`, resp. `> 0` (for every `b` of the other tube), and likewise
`ε₂·G₂` on the faces of `b`; on the fibre `G₁ = G₂ = 0`, `G₀ > 0` at `s₁` and `G₀ < 0` at `s₂`. Then `G` has a zero
with `s ∈ (s₁, s₂)`, `a`, `b` interior. Existence only (the degree is not formalised). -/
theorem box_core (hPM : Gap.Round40.PoincareMiranda 3)
    {α β γ δ : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) (hδ : Continuous δ)
    {s₁ s₂ ε₁ ε₂ : ℝ} (hs12 : s₁ < s₂)
    (hab : ∀ s ∈ Icc s₁ s₂, α s ≤ β s) (hcd : ∀ s ∈ Icc s₁ s₂, γ s ≤ δ s)
    (G : ℝ → ℝ → ℝ → Fin 3 → ℝ) (hG : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2 i)
    (hA1 : ∀ s ∈ Icc s₁ s₂, ∀ b ∈ Icc (γ s) (δ s), ε₁ * G (α s) b s 1 < 0)
    (hA2 : ∀ s ∈ Icc s₁ s₂, ∀ b ∈ Icc (γ s) (δ s), 0 < ε₁ * G (β s) b s 1)
    (hB1 : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc (α s) (β s), ε₂ * G a (γ s) s 2 < 0)
    (hB2 : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc (α s) (β s), 0 < ε₂ * G a (δ s) s 2)
    (fib1 : ∀ a ∈ Icc (α s₁) (β s₁), ∀ b ∈ Icc (γ s₁) (δ s₁),
      G a b s₁ 1 = 0 → G a b s₁ 2 = 0 → 0 < G a b s₁ 0)
    (fib2 : ∀ a ∈ Icc (α s₂) (β s₂), ∀ b ∈ Icc (γ s₂) (δ s₂),
      G a b s₂ 1 = 0 → G a b s₂ 2 = 0 → G a b s₂ 0 < 0) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo (α s) (β s) ∧ b ∈ Ioo (γ s) (δ s) ∧ G a b s = ![0, 0, 0] := by
  set aO : (Fin 3 → ℝ) → ℝ := fun x => α (x 0) + x 1 * (β (x 0) - α (x 0)) with haO
  set bO : (Fin 3 → ℝ) → ℝ := fun x => γ (x 0) + x 2 * (δ (x 0) - γ (x 0)) with hbO
  have hcA : Continuous aO := by rw [haO]; fun_prop
  have hcB : Continuous bO := by rw [hbO]; fun_prop
  have hP : Continuous fun x : Fin 3 → ℝ => (aO x, bO x, x 0) := by fun_prop
  set g1 : (Fin 3 → ℝ) → ℝ := fun x => G (aO x) (bO x) (x 0) 1 with hg1
  set g2 : (Fin 3 → ℝ) → ℝ := fun x => G (aO x) (bO x) (x 0) 2 with hg2
  set φ : (Fin 3 → ℝ) → ℝ := fun x => G (aO x) (bO x) (x 0) 0 with hφ
  have hc1 : Continuous g1 := (hG 1).comp hP
  have hc2 : Continuous g2 := (hG 2).comp hP
  have hcφ : Continuous φ := (hG 0).comp hP
  set lo : Fin 3 → ℝ := ![s₁, 0, 0] with hlo
  set hi : Fin 3 → ℝ := ![s₂, 1, 1] with hhi
  have hle : lo ≤ hi := by intro i; fin_cases i <;> simp [hlo, hhi] <;> linarith
  have memK : ∀ x ∈ Icc lo hi, x 0 ∈ Icc s₁ s₂ ∧ aO x ∈ Icc (α (x 0)) (β (x 0)) ∧
      bO x ∈ Icc (γ (x 0)) (δ (x 0)) := by
    intro x hx
    have h0 : x 0 ∈ Icc s₁ s₂ := ⟨by simpa [hlo] using hx.1 0, by simpa [hhi] using hx.2 0⟩
    have h1 : x 1 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [hlo] using hx.1 1, by simpa [hhi] using hx.2 1⟩
    have h2 : x 2 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [hlo] using hx.1 2, by simpa [hhi] using hx.2 2⟩
    have wa : 0 ≤ β (x 0) - α (x 0) := by linarith [hab _ h0]
    have wb : 0 ≤ δ (x 0) - γ (x 0) := by linarith [hcd _ h0]
    refine ⟨h0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [haO]; nlinarith [h1.1]
    · simp only [haO]; nlinarith [h1.2]
    · simp only [hbO]; nlinarith [h2.1]
    · simp only [hbO]; nlinarith [h2.2]
  have faceA1 : ∀ x ∈ Icc lo hi, aO x = α (x 0) → ε₁ * g1 x < 0 := by
    intro x hx e
    obtain ⟨hs, -, hb⟩ := memK x hx
    have := hA1 _ hs _ hb; simp only [hg1]; rw [e]; exact this
  have faceA2 : ∀ x ∈ Icc lo hi, aO x = β (x 0) → 0 < ε₁ * g1 x := by
    intro x hx e
    obtain ⟨hs, -, hb⟩ := memK x hx
    have := hA2 _ hs _ hb; simp only [hg1]; rw [e]; exact this
  have faceB1 : ∀ x ∈ Icc lo hi, bO x = γ (x 0) → ε₂ * g2 x < 0 := by
    intro x hx e
    obtain ⟨hs, ha, -⟩ := memK x hx
    have := hB1 _ hs _ ha; simp only [hg2]; rw [e]; exact this
  have faceB2 : ∀ x ∈ Icc lo hi, bO x = δ (x 0) → 0 < ε₂ * g2 x := by
    intro x hx e
    obtain ⟨hs, ha, -⟩ := memK x hx
    have := hB2 _ hs _ ha; simp only [hg2]; rw [e]; exact this
  have fibA : ∀ x ∈ Icc lo hi, x 0 = s₁ → g1 x = 0 → g2 x = 0 → 0 < φ x := by
    intro x hx e e1 e2
    obtain ⟨-, ha, hb⟩ := memK x hx
    simp only [hg1, hg2, hφ] at e1 e2 ⊢
    rw [e] at ha hb e1 e2 ⊢
    exact fib1 _ ha _ hb e1 e2
  have fibB : ∀ x ∈ Icc lo hi, x 0 = s₂ → g1 x = 0 → g2 x = 0 → φ x < 0 := by
    intro x hx e e1 e2
    obtain ⟨-, ha, hb⟩ := memK x hx
    simp only [hg1, hg2, hφ] at e1 e2 ⊢
    rw [e] at ha hb e1 e2 ⊢
    exact fib2 _ ha _ hb e1 e2
  have hZ : ∃ x ∈ Icc lo hi, g1 x = 0 ∧ g2 x = 0 ∧ φ x = 0 := by
    by_contra H
    push Not at H
    set A := (Icc lo hi ∩ {x | g1 x = 0} ∩ {x | g2 x = 0} ∩ {x | 0 ≤ φ x}) ∪ (Icc lo hi ∩ {x | x 0 = s₁})
      with hA
    set B := (Icc lo hi ∩ {x | g1 x = 0} ∩ {x | g2 x = 0} ∩ {x | φ x ≤ 0}) ∪ (Icc lo hi ∩ {x | x 0 = s₂})
      with hB
    have hAc : IsClosed A :=
      (((isClosed_Icc.inter (isClosed_eq hc1 continuous_const)).inter (isClosed_eq hc2 continuous_const)).inter
        (isClosed_le continuous_const hcφ)).union (isClosed_Icc.inter (isClosed_eq (continuous_apply 0)
          continuous_const))
    have hBc : IsClosed B :=
      (((isClosed_Icc.inter (isClosed_eq hc1 continuous_const)).inter (isClosed_eq hc2 continuous_const)).inter
        (isClosed_le hcφ continuous_const)).union (isClosed_Icc.inter (isClosed_eq (continuous_apply 0)
          continuous_const))
    have hdisj : Disjoint B A := by
      rw [Set.disjoint_left]
      rintro x (⟨⟨⟨hK, e1⟩, e2⟩, hp⟩ | ⟨hK, es⟩) (⟨⟨⟨-, e1'⟩, e2'⟩, hq⟩ | ⟨-, es'⟩)
      · exact H x hK e1 e2 (le_antisymm hp hq)
      · have := fibA x hK es' e1 e2; simp only [mem_ofPred_eq] at hp; linarith
      · have := fibB x hK es e1' e2'; simp only [mem_ofPred_eq] at hq; linarith
      · simp only [mem_ofPred_eq] at es es'; linarith
    obtain ⟨ψ, hψB, hψA, -⟩ := exists_continuous_zero_one_of_isClosed hBc hAc hdisj
    obtain ⟨x, hx, hx0⟩ := hPM lo hi hle (fun x => ![1 - 2 * ψ x, ε₁ * g1 x, ε₂ * g2 x])
      (by
        apply Continuous.continuousOn
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp
        · exact continuous_const.sub (continuous_const.mul ψ.continuous)
        · exact continuous_const.mul hc1
        · exact continuous_const.mul hc2)
      (by
        intro x hx i hi'
        fin_cases i
        · have hxA : x ∈ A := Or.inr ⟨hx, by simpa [hlo] using hi'⟩
          have := hψA hxA; simp at this ⊢; rw [this]; norm_num
        · have e : x 1 = 0 := by simpa [hlo] using hi'
          have := faceA1 x hx (by simp only [haO, e]; ring)
          simp; linarith
        · have e : x 2 = 0 := by simpa [hlo] using hi'
          have := faceB1 x hx (by simp only [hbO, e]; ring)
          simp; linarith)
      (by
        intro x hx i hi'
        fin_cases i
        · have hxB : x ∈ B := Or.inr ⟨hx, by simpa [hhi] using hi'⟩
          have := hψB hxB; simp at this ⊢; rw [this]; norm_num
        · have e : x 1 = 1 := by simpa [hhi] using hi'
          have := faceA2 x hx (by simp only [haO, e]; ring)
          simp; linarith
        · have e : x 2 = 1 := by simpa [hhi] using hi'
          have := faceB2 x hx (by simp only [hbO, e]; ring)
          simp; linarith)
    have k0 := congrFun hx0 0; have k1 := congrFun hx0 1; have k2 := congrFun hx0 2
    simp at k0 k1 k2
    have ne1 : ε₁ ≠ 0 := by
      intro h0; obtain ⟨hs, -, hb⟩ := memK x hx; have := hA1 _ hs _ hb; rw [h0] at this; simp at this
    have ne2 : ε₂ ≠ 0 := by
      intro h0; obtain ⟨hs, ha, -⟩ := memK x hx; have := hB1 _ hs _ ha; rw [h0] at this; simp at this
    have k1' : g1 x = 0 := by rcases k1 with h | h; · exact absurd h ne1
                              · exact h
    have k2' : g2 x = 0 := by rcases k2 with h | h; · exact absurd h ne2
                              · exact h
    have hne := H x hx k1' k2'
    rcases lt_or_gt_of_ne hne with hn | hp
    · have := hψB (Or.inl ⟨⟨⟨hx, k1'⟩, k2'⟩, hn.le⟩); simp at this; rw [this] at k0; norm_num at k0
    · have := hψA (Or.inl ⟨⟨⟨hx, k1'⟩, k2'⟩, hp.le⟩); simp at this; rw [this] at k0; norm_num at k0
  obtain ⟨x, hx, e1, e2, e0⟩ := hZ
  obtain ⟨hs, ha, hb⟩ := memK x hx
  have hs1 : x 0 ≠ s₁ := fun e => by have := fibA x hx e e1 e2; linarith
  have hs2 : x 0 ≠ s₂ := fun e => by have := fibB x hx e e1 e2; linarith
  have ha1 : aO x ≠ α (x 0) := fun e => by have := faceA1 x hx e; rw [e1] at this; simp at this
  have ha2 : aO x ≠ β (x 0) := fun e => by have := faceA2 x hx e; rw [e1] at this; simp at this
  have hb1 : bO x ≠ γ (x 0) := fun e => by have := faceB1 x hx e; rw [e2] at this; simp at this
  have hb2 : bO x ≠ δ (x 0) := fun e => by have := faceB2 x hx e; rw [e2] at this; simp at this
  refine ⟨aO x, bO x, x 0, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩,
    ⟨lt_of_le_of_ne ha.1 (Ne.symm ha1), lt_of_le_of_ne ha.2 ha2⟩,
    ⟨lt_of_le_of_ne hb.1 (Ne.symm hb1), lt_of_le_of_ne hb.2 hb2⟩, ?_⟩
  funext i; fin_cases i
  · simpa [hφ] using e0
  · simpa [hg1] using e1
  · simpa [hg2] using e2

/-! ## (B) The four-graph map, level data, the transfer -/

/-- The four-graph map with the class `(γ, e₁, e₂)`: for leaves `f + c_j` with `c₁ − c₀ = γ`,
`c₁ − c₂ = e₁`, `c₀ − c₃ = e₂`, the corners are `(a, f a + c₁)`, `(a + s, f(a + s) + c₂)`, `(b + s, f(b + s) + c₃)`,
`(b, f b + c₀)`. -/
def GG4 (f : ℝ → ℝ) (a b s γ e₁ e₂ : ℝ) : Fin 3 → ℝ :=
  ![f b - f a - s - γ, (b - a) + q f s a - e₁, (b - a) + q f s b - e₂]

lemma GG4_0 (f : ℝ → ℝ) (a b s γ e₁ e₂ : ℝ) : GG4 f a b s γ e₁ e₂ 0 = f b - f a - s - γ := rfl
lemma GG4_1 (f : ℝ → ℝ) (a b s γ e₁ e₂ : ℝ) : GG4 f a b s γ e₁ e₂ 1 = (b - a) + q f s a - e₁ := rfl
lemma GG4_2 (f : ℝ → ℝ) (a b s γ e₁ e₂ : ℝ) : GG4 f a b s γ e₁ e₂ 2 = (b - a) + q f s b - e₂ := rfl

/-- With `γ = e₁ = e₂ = 0` the four-graph map is `𝔊` of one graph. -/
theorem GG4_zero (f : ℝ → ℝ) (a b s : ℝ) : GG4 f a b s 0 0 0 = GG f a b s := by
  funext i; fin_cases i <;> simp [GG4, GG, q]

/-- **A zero of `GG4` is a square on the four leaves** (corner order `1, 2, 3, 0`): `p₀ − p₁` is `p₂ − p₁` turned by
`+90°`, and `p₃ = p₂ + p₀ − p₁`. -/
theorem square_of_GG4 {f : ℝ → ℝ} {a b s c₀ c₁ c₂ c₃ : ℝ}
    (h : GG4 f a b s (c₁ - c₀) (c₁ - c₂) (c₀ - c₃) = ![0, 0, 0]) :
    b - a = -((f (a + s) + c₂) - (f a + c₁)) ∧ (f b + c₀) - (f a + c₁) = s ∧
      (b + s) - (a + s) = b - a ∧ f (b + s) + c₃ = (f (a + s) + c₂) + (f b + c₀) - (f a + c₁) := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [GG4, q] at h0 h1 h2
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

/-- **Level data in robust form**: two tubes over
`[s₁, s₂]` in `K` (diameter `≤ D`); `q_s − e₁` changes sign `(−, +)` along `A_s` and `q_s − e₂` changes sign `(+, −)`
along `B_s`, with margin `m`; on the approximate fibres `|q_s(a) − e₁| ≤ m`, `|q_s(b) − e₂| ≤ m` the height
`F b − F a` is `≥ γ + m` at `s₁` and `≤ γ − m` at `s₂` (so `γ` lies in the gap `G_e`). -/
structure LData (F : ℝ → ℝ) (A B : Tube) (K : Set ℝ) (s₁ s₂ D m γ e₁ e₂ : ℝ) : Prop where
  s1pos : 0 < s₁
  s12 : s₁ < s₂
  cAlo : Continuous A.lo
  cAhi : Continuous A.hi
  cBlo : Continuous B.lo
  cBhi : Continuous B.hi
  Ale : ∀ s ∈ Icc s₁ s₂, A.lo s ≤ A.hi s
  Ble : ∀ s ∈ Icc s₁ s₂, B.lo s ≤ B.hi s
  memA : ∀ s ∈ Icc s₁ s₂, ∀ x ∈ Icc (A.lo s) (A.hi s), x ∈ K ∧ x + s ∈ K
  memB : ∀ s ∈ Icc s₁ s₂, ∀ x ∈ Icc (B.lo s) (B.hi s), x ∈ K ∧ x + s ∈ K
  diam : ∀ x ∈ K, ∀ y ∈ K, |y - x| ≤ D
  sA1 : ∀ s ∈ Icc s₁ s₂, q F s (A.lo s) - e₁ ≤ -m
  sA2 : ∀ s ∈ Icc s₁ s₂, m ≤ q F s (A.hi s) - e₁
  sB1 : ∀ s ∈ Icc s₁ s₂, m ≤ q F s (B.lo s) - e₂
  sB2 : ∀ s ∈ Icc s₁ s₂, q F s (B.hi s) - e₂ ≤ -m
  fib1 : ∀ a ∈ Icc (A.lo s₁) (A.hi s₁), ∀ b ∈ Icc (B.lo s₁) (B.hi s₁),
    |q F s₁ a - e₁| ≤ m → |q F s₁ b - e₂| ≤ m → γ + m ≤ F b - F a
  fib2 : ∀ a ∈ Icc (A.lo s₂) (A.hi s₂), ∀ b ∈ Icc (B.lo s₂) (B.hi s₂),
    |q F s₂ a - e₁| ≤ m → |q F s₂ b - e₂| ≤ m → F b - F a ≤ γ - m

lemma LData.s1_mem {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m γ e₁ e₂ : ℝ}
    (h : LData F A B K s₁ s₂ D m γ e₁ e₂) : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h.s12.le⟩

lemma LData.s2_mem {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m γ e₁ e₂ : ℝ}
    (h : LData F A B K s₁ s₂ D m γ e₁ e₂) : s₂ ∈ Icc s₁ s₂ := ⟨h.s12.le, le_rfl⟩

/-- **An open set of classes** (RIG-top(tr)): level data at `(γ, e₁, e₂)` with margin `m` are level data with margin
`m − η` at every class within `η` (sup-distance). -/
theorem LData.shift {F : ℝ → ℝ} {A B : Tube} {K : Set ℝ} {s₁ s₂ D m γ e₁ e₂ : ℝ}
    (h : LData F A B K s₁ s₂ D m γ e₁ e₂) {η γ' e₁' e₂' : ℝ}
    (hγ : |γ' - γ| ≤ η) (h1 : |e₁' - e₁| ≤ η) (h2 : |e₂' - e₂| ≤ η) :
    LData F A B K s₁ s₂ D (m - η) γ' e₁' e₂' := by
  obtain ⟨g1, g2⟩ := abs_le.1 hγ; obtain ⟨u1, u2⟩ := abs_le.1 h1; obtain ⟨v1, v2⟩ := abs_le.1 h2
  refine ⟨h.s1pos, h.s12, h.cAlo, h.cAhi, h.cBlo, h.cBhi, h.Ale, h.Ble, h.memA, h.memB, h.diam,
    fun s hs => by linarith [h.sA1 s hs], fun s hs => by linarith [h.sA2 s hs],
    fun s hs => by linarith [h.sB1 s hs], fun s hs => by linarith [h.sB2 s hs], ?_, ?_⟩
  · intro a ha b hb qa qb
    have := h.fib1 a ha b hb (by rw [abs_le] at qa ⊢; constructor <;> linarith)
      (by rw [abs_le] at qb ⊢; constructor <;> linarith)
    linarith
  · intro a ha b hb qa qb
    have := h.fib2 a ha b hb (by rw [abs_le] at qa ⊢; constructor <;> linarith)
      (by rw [abs_le] at qb ⊢; constructor <;> linarith)
    linarith

lemma continuous_GG4 {f : ℝ → ℝ} (hf : Continuous f) (γ e₁ e₂ : ℝ) (i : Fin 3) :
    Continuous fun p : ℝ × ℝ × ℝ => GG4 f p.1 p.2.1 p.2.2 γ e₁ e₂ i := by
  fin_cases i <;> simp [GG4, q] <;> fun_prop

/-- **Lemma 7.1 at a fixed scale (transfer of level data)**, given the named
`PoincareMiranda 3`. If `F` has level data at the class `(γ, e₁, e₂)` with margin `m` on `K`, the rescaled window
`(f(x₀ + λξ) − c)/A` is within `ε` of `F` on `K`, and `δ := (λ/A)·max(s₂, D) + 2ε < m`, then the four leaves
`f + c_j` with `c₁ − c₀ = Aγ`, `c₁ − c₂ = Ae₁`, `c₀ − c₃ = Ae₂` carry a square (a zero of `GG4`, see `square_of_GG4`),
tilt `s ∈ (λs₁, λs₂)`, all four abscissae in `x₀ + λK`. -/
theorem transfer4 (hPM : Gap.Round40.PoincareMiranda 3) {f F : ℝ → ℝ} (hf : Continuous f) {A B : Tube}
    {K : Set ℝ} {s₁ s₂ D m γ e₁ e₂ : ℝ} (hL : LData F A B K s₁ s₂ D m γ e₁ e₂)
    {x₀ lam Aa c ε : ℝ} (hlam : 0 < lam) (hAa : 0 < Aa)
    (hclose : ∀ ξ ∈ K, |resc f x₀ lam Aa c ξ - F ξ| ≤ ε)
    (hδ : lam / Aa * max s₂ D + 2 * ε < m) :
    ∃ a b s, s ∈ Ioo (lam * s₁) (lam * s₂) ∧ GG4 f a b s (Aa * γ) (Aa * e₁) (Aa * e₂) = ![0, 0, 0] ∧
      (∃ ξ ∈ K, a = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, a + s = x₀ + lam * ξ) ∧
      (∃ ξ ∈ K, b = x₀ + lam * ξ) ∧ (∃ ξ ∈ K, b + s = x₀ + lam * ξ) := by
  have hM : lam * max s₂ D + 2 * ε * Aa < m * Aa := by
    have h := mul_lt_mul_of_pos_right hδ hAa
    have e : lam / Aa * max s₂ D * Aa = lam * max s₂ D := by field_simp
    rw [add_mul, e] at h; linarith
  have hε : 0 ≤ ε := by
    obtain ⟨hK, -⟩ := hL.memA s₁ hL.s1_mem (A.lo s₁) ⟨le_rfl, hL.Ale _ hL.s1_mem⟩
    exact (abs_nonneg _).trans (hclose _ hK)
  have hs2M : s₂ ≤ max s₂ D := le_max_left _ _
  have hDM : D ≤ max s₂ D := le_max_right _ _
  have hlD : lam * D ≤ lam * max s₂ D := mul_le_mul_of_nonneg_left hDM hlam.le
  have hls2 : lam * s₂ ≤ lam * max s₂ D := mul_le_mul_of_nonneg_left hs2M hlam.le
  have hls1 : lam * s₁ ≤ lam * s₂ := mul_le_mul_of_nonneg_left hL.s12.le hlam.le
  have hls1p : 0 < lam * s₁ := mul_pos hlam hL.s1pos
  have hεA : 0 ≤ ε * Aa := mul_nonneg hε hAa.le
  have hcl : ∀ σ, lam * σ / lam = σ := fun σ => mul_div_cancel_left₀ σ hlam.ne'
  have hσ : ∀ s ∈ Icc (lam * s₁) (lam * s₂), ∃ σ ∈ Icc s₁ s₂, s = lam * σ := fun s hs =>
    ⟨s / lam, ⟨(le_div_iff₀ hlam).2 (by linarith [hs.1]), (div_le_iff₀ hlam).2 (by linarith [hs.2])⟩,
      by field_simp⟩
  set α : ℝ → ℝ := fun s => x₀ + lam * A.lo (s / lam) with hα
  set β : ℝ → ℝ := fun s => x₀ + lam * A.hi (s / lam) with hβ
  set γt : ℝ → ℝ := fun s => x₀ + lam * B.lo (s / lam) with hγt
  set δt : ℝ → ℝ := fun s => x₀ + lam * B.hi (s / lam) with hδt
  have vα : ∀ σ, α (lam * σ) = x₀ + lam * A.lo σ := fun σ => by simp only [hα, hcl]
  have vβ : ∀ σ, β (lam * σ) = x₀ + lam * A.hi σ := fun σ => by simp only [hβ, hcl]
  have vγ : ∀ σ, γt (lam * σ) = x₀ + lam * B.lo σ := fun σ => by simp only [hγt, hcl]
  have vδ : ∀ σ, δt (lam * σ) = x₀ + lam * B.hi σ := fun σ => by simp only [hδt, hcl]
  have cα : Continuous α := by
    have := hL.cAlo.comp (continuous_id.div_const lam); simp only [hα]; fun_prop
  have cβ : Continuous β := by
    have := hL.cAhi.comp (continuous_id.div_const lam); simp only [hβ]; fun_prop
  have cγ : Continuous γt := by
    have := hL.cBlo.comp (continuous_id.div_const lam); simp only [hγt]; fun_prop
  have cδ : Continuous δt := by
    have := hL.cBhi.comp (continuous_id.div_const lam); simp only [hδt]; fun_prop
  have hab : ∀ s ∈ Icc (lam * s₁) (lam * s₂), α s ≤ β s := fun s hs => by
    obtain ⟨σ, hσm, rfl⟩ := hσ s hs
    rw [vα, vβ]; nlinarith [hL.Ale σ hσm]
  have hcd : ∀ s ∈ Icc (lam * s₁) (lam * s₂), γt s ≤ δt s := fun s hs => by
    obtain ⟨σ, hσm, rfl⟩ := hσ s hs
    rw [vγ, vδ]; nlinarith [hL.Ble σ hσm]
  -- the shear `|b − a| ≤ λD` on the tubes
  have shear : ∀ σ ∈ Icc s₁ s₂, ∀ a ∈ Icc (x₀ + lam * A.lo σ) (x₀ + lam * A.hi σ),
      ∀ b ∈ Icc (x₀ + lam * B.lo σ) (x₀ + lam * B.hi σ), |b - a| ≤ lam * max s₂ D := by
    intro σ hσm a ha b hb
    obtain ⟨hξa, ea⟩ := unscale hlam ha
    obtain ⟨hξb, eb⟩ := unscale hlam hb
    have hd := hL.diam _ (hL.memA σ hσm _ hξa).1 _ (hL.memB σ hσm _ hξb).1
    rw [show b - a = lam * ((b - x₀) / lam - (a - x₀) / lam) by conv_lhs => rw [ea, eb]
                                                                ring, abs_mul, abs_of_pos hlam]
    exact (mul_le_mul_of_nonneg_left hd hlam.le).trans hlD
  -- chord bounds at a tube point
  have qb : ∀ σ ∈ Icc s₁ s₂, ∀ ξ, ξ ∈ K → ξ + σ ∈ K →
      Aa * (q F σ ξ - 2 * ε) ≤ q f (lam * σ) (x₀ + lam * ξ) ∧
        q f (lam * σ) (x₀ + lam * ξ) ≤ Aa * (q F σ ξ + 2 * ε) := by
    intro σ _ ξ h1 h2
    have := q_bounds (lam := lam) (x₀ := x₀) (c := c) hAa hclose h1 h2
    unfold q; exact this
  -- height bounds
  have hb2 : ∀ ξa ∈ K, ∀ ξb ∈ K, Aa * (F ξb - F ξa - 2 * ε) ≤ f (x₀ + lam * ξb) - f (x₀ + lam * ξa) ∧
      f (x₀ + lam * ξb) - f (x₀ + lam * ξa) ≤ Aa * (F ξb - F ξa + 2 * ε) := by
    intro ξa ha ξb hb
    have h1 := f_bounds hAa (hclose _ ha); have h2 := f_bounds hAa (hclose _ hb)
    constructor <;> linarith
  have key := box_core (ε₁ := 1) (ε₂ := -1) hPM cα cβ cγ cδ (mul_lt_mul_of_pos_left hL.s12 hlam) hab hcd
    (fun a b s => GG4 f a b s (Aa * γ) (Aa * e₁) (Aa * e₂)) (continuous_GG4 hf _ _ _)
    (by
      intro s hs b hb
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vγ, vδ] at hb
      have hsh := shear σ hσm _ ⟨le_rfl, by nlinarith [hL.Ale σ hσm]⟩ b hb
      rw [vα]
      have k := (qb σ hσm _ (hL.memA σ hσm _ ⟨le_rfl, hL.Ale σ hσm⟩).1
        (hL.memA σ hσm _ ⟨le_rfl, hL.Ale σ hσm⟩).2).2
      have h2 := mul_le_mul_of_nonneg_left (hL.sA1 σ hσm) hAa.le
      have := (abs_le.1 hsh).2
      rw [GG4_1, one_mul]
      linarith)
    (by
      intro s hs b hb
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vγ, vδ] at hb
      have hsh := shear σ hσm _ ⟨by nlinarith [hL.Ale σ hσm], le_rfl⟩ b hb
      rw [vβ]
      have k := (qb σ hσm _ (hL.memA σ hσm _ ⟨hL.Ale σ hσm, le_rfl⟩).1
        (hL.memA σ hσm _ ⟨hL.Ale σ hσm, le_rfl⟩).2).1
      have h2 := mul_le_mul_of_nonneg_left (hL.sA2 σ hσm) hAa.le
      have := (abs_le.1 hsh).1
      rw [GG4_1, one_mul]
      linarith)
    (by
      intro s hs a ha
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vα, vβ] at ha
      have hsh := shear σ hσm a ha _ ⟨le_rfl, by nlinarith [hL.Ble σ hσm]⟩
      rw [vγ]
      have k := (qb σ hσm _ (hL.memB σ hσm _ ⟨le_rfl, hL.Ble σ hσm⟩).1
        (hL.memB σ hσm _ ⟨le_rfl, hL.Ble σ hσm⟩).2).1
      have h2 := mul_le_mul_of_nonneg_left (hL.sB1 σ hσm) hAa.le
      have := (abs_le.1 hsh).1
      rw [GG4_2]
      linarith)
    (by
      intro s hs a ha
      obtain ⟨σ, hσm, rfl⟩ := hσ s hs
      rw [vα, vβ] at ha
      have hsh := shear σ hσm a ha _ ⟨by nlinarith [hL.Ble σ hσm], le_rfl⟩
      rw [vδ]
      have k := (qb σ hσm _ (hL.memB σ hσm _ ⟨hL.Ble σ hσm, le_rfl⟩).1
        (hL.memB σ hσm _ ⟨hL.Ble σ hσm, le_rfl⟩).2).2
      have h2 := mul_le_mul_of_nonneg_left (hL.sB2 σ hσm) hAa.le
      have := (abs_le.1 hsh).2
      rw [GG4_2]
      linarith)
    (by
      intro a ha b hb e1 e2
      rw [vα, vβ] at ha; rw [vγ, vδ] at hb
      have hsh := shear s₁ hL.s1_mem a ha b hb
      obtain ⟨hξa, ea⟩ := unscale hlam ha
      obtain ⟨hξb, eb⟩ := unscale hlam hb
      obtain ⟨ka1, ka2⟩ := hL.memA s₁ hL.s1_mem _ hξa
      obtain ⟨kb1, kb2⟩ := hL.memB s₁ hL.s1_mem _ hξb
      have qa := qb s₁ hL.s1_mem _ ka1 ka2
      have qbb := qb s₁ hL.s1_mem _ kb1 kb2
      rw [← ea] at qa; rw [← eb] at qbb
      rw [GG4_1] at e1; rw [GG4_2] at e2; rw [GG4_0]
      obtain ⟨l1, l2⟩ := abs_le.1 hsh
      have fa : |q F s₁ ((a - x₀) / lam) - e₁| ≤ m := by
        rw [abs_le]; constructor
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
      have fb : |q F s₁ ((b - x₀) / lam) - e₂| ≤ m := by
        rw [abs_le]; constructor
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
      have hF := hL.fib1 _ hξa _ hξb fa fb
      have hh := (hb2 _ ka1 _ kb1).1
      rw [← ea, ← eb] at hh
      have := mul_le_mul_of_nonneg_left hF hAa.le
      linarith)
    (by
      intro a ha b hb e1 e2
      rw [vα, vβ] at ha; rw [vγ, vδ] at hb
      have hsh := shear s₂ hL.s2_mem a ha b hb
      obtain ⟨hξa, ea⟩ := unscale hlam ha
      obtain ⟨hξb, eb⟩ := unscale hlam hb
      obtain ⟨ka1, ka2⟩ := hL.memA s₂ hL.s2_mem _ hξa
      obtain ⟨kb1, kb2⟩ := hL.memB s₂ hL.s2_mem _ hξb
      have qa := qb s₂ hL.s2_mem _ ka1 ka2
      have qbb := qb s₂ hL.s2_mem _ kb1 kb2
      rw [← ea] at qa; rw [← eb] at qbb
      rw [GG4_1] at e1; rw [GG4_2] at e2; rw [GG4_0]
      obtain ⟨l1, l2⟩ := abs_le.1 hsh
      have fa : |q F s₂ ((a - x₀) / lam) - e₁| ≤ m := by
        rw [abs_le]; constructor
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
      have fb : |q F s₂ ((b - x₀) / lam) - e₂| ≤ m := by
        rw [abs_le]; constructor
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
        · by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_left hc hAa]
      have hF := hL.fib2 _ hξa _ hξb fa fb
      have hh := (hb2 _ ka1 _ kb1).2
      rw [← ea, ← eb] at hh
      have := mul_le_mul_of_nonneg_left hF hAa.le
      linarith)
  obtain ⟨a, b, s, hs, ha, hb, hG⟩ := key
  obtain ⟨σ, hσm, rfl⟩ := hσ s (Ioo_subset_Icc_self hs)
  rw [vα, vβ] at ha; rw [vγ, vδ] at hb
  obtain ⟨hξa, ea⟩ := unscale hlam (Ioo_subset_Icc_self ha)
  obtain ⟨hξb, eb⟩ := unscale hlam (Ioo_subset_Icc_self hb)
  obtain ⟨ka1, ka2⟩ := hL.memA σ hσm _ hξa
  obtain ⟨kb1, kb2⟩ := hL.memB σ hσm _ hξb
  refine ⟨a, b, lam * σ, hs, hG, ⟨_, ka1, ea⟩, ⟨_, ka2, ?_⟩, ⟨_, kb1, eb⟩, ⟨_, kb2, ?_⟩⟩
  · rw [mul_add, ← add_assoc, ← ea]
  · rw [mul_add, ← add_assoc, ← eb]


/-! ## (C) Proposition 7.2: one tent on flat ground has level data at `(e, e)` -/

/-- `Φ_e(s)`: heights `F b − F a` over pairs of chords of length `s` with rises `e₁` (in `A_s`) and `e₂`
(in `B_s`). -/
def PhiE (F : ℝ → ℝ) (A B : Tube) (e₁ e₂ s : ℝ) : Set ℝ :=
  {d | ∃ a ∈ Icc (A.lo s) (A.hi s), ∃ b ∈ Icc (B.lo s) (B.hi s), q F s a = e₁ ∧ q F s b = e₂ ∧ d = F b - F a}

/-- **Level data**: admissible tubes over `[s₁, s₂]`, (S^e): `q_s − e₁` resp. `q_s − e₂` non-zero of opposite
signs at the ends of `A_s` resp. `B_s`; (F^e): `Φ_e(s₁)` and `Φ_e(s₂)` separated. -/
def IsLevelData (F : ℝ → ℝ) (A B : Tube) (e₁ e₂ s₁ s₂ : ℝ) : Prop :=
  0 < s₁ ∧ s₁ < s₂ ∧ A.Admissible s₁ s₂ ∧ B.Admissible s₁ s₂ ∧
    (∀ s ∈ Icc s₁ s₂, OppSign (q F s (A.lo s) - e₁) (q F s (A.hi s) - e₁)) ∧
    (∀ s ∈ Icc s₁ s₂, OppSign (q F s (B.lo s) - e₂) (q F s (B.hi s) - e₂)) ∧
    Separated (PhiE F A B e₁ e₂ s₁) (PhiE F A B e₁ e₂ s₂)

/-- Known answer: level data at `(0, 0)` are exactly the limit data of `ParW120`. -/
theorem isLevelData_zero_iff {F : ℝ → ℝ} {A B : Tube} {s₁ s₂ : ℝ} :
    IsLevelData F A B 0 0 s₁ s₂ ↔ IsLimitData F A B s₁ s₂ := by
  have hP : ∀ s, PhiE F A B 0 0 s = Phi F A B s := fun s => rfl
  simp only [IsLevelData, IsLimitData, SignCond, sub_zero, hP]

/-- One tent on flat ground: `F = 0` off `(0, w)`, strictly increasing on `[0, P]`, strictly decreasing on `[P, w]`. -/
structure Tent (F : ℝ → ℝ) (P w : ℝ) : Prop where
  hP : 0 < P
  hPw : P < w
  cont : Continuous F
  left : ∀ x ≤ 0, F x = 0
  right : ∀ x, w ≤ x → F x = 0
  up : StrictMonoOn F (Icc 0 P)
  down : StrictAntiOn F (Icc P w)

/-- The tubes of Proposition 7.2: `A_s = [−s, P − s]`, `B_s = [P − s, P]`. -/
def tA (P : ℝ) : Tube := ⟨fun s => -s, fun s => P - s⟩
def tB (P : ℝ) : Tube := ⟨fun s => P - s, fun _ => P⟩

namespace Tent

variable {F : ℝ → ℝ} {P w : ℝ}

lemma top_pos (T : Tent F P w) : 0 < F P := by
  have := T.up ⟨le_rfl, T.hP.le⟩ ⟨T.hP.le, le_rfl⟩ T.hP
  rwa [T.left 0 le_rfl] at this

lemma nonneg (T : Tent F P w) (x : ℝ) : 0 ≤ F x := by
  rcases le_or_gt x 0 with h | h
  · rw [T.left x h]
  rcases le_or_gt x P with h' | h'
  · have := T.up.monotoneOn ⟨le_rfl, T.hP.le⟩ ⟨h.le, h'⟩ h.le; rwa [T.left 0 le_rfl] at this
  rcases le_or_gt w x with h'' | h''
  · rw [T.right x h'']
  · have := T.down.antitoneOn ⟨h'.le, h''.le⟩ ⟨T.hPw.le, le_rfl⟩ h''.le; rwa [T.right w le_rfl] at this

lemma le_top (T : Tent F P w) (x : ℝ) : F x ≤ F P := by
  rcases le_or_gt x 0 with h | h
  · rw [T.left x h]; exact T.top_pos.le
  rcases le_or_gt x P with h' | h'
  · exact T.up.monotoneOn ⟨h.le, h'⟩ ⟨T.hP.le, le_rfl⟩ h'
  rcases le_or_gt w x with h'' | h''
  · rw [T.right x h'']; exact T.top_pos.le
  · exact T.down.antitoneOn ⟨le_rfl, T.hPw.le⟩ ⟨h'.le, h''.le⟩ h'.le

lemma lt_top_right (T : Tent F P w) {x : ℝ} (h : P < x) : F x < F P := by
  rcases lt_or_ge x w with h' | h'
  · exact T.down ⟨le_rfl, T.hPw.le⟩ ⟨h.le, h'.le⟩ h
  · rw [T.right x h']; exact T.top_pos

lemma anti_right (T : Tent F P w) {x y : ℝ} (hx : P ≤ x) (hxy : x ≤ y) : F y ≤ F x := by
  rcases le_or_gt y w with hy | hy
  · exact T.down.antitoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  rcases le_or_gt w x with hx' | hx'
  · rw [T.right x hx', T.right y hy.le]
  · rw [T.right y hy.le]; exact T.nonneg x

/-- On `A_s` the left end is on the ground (`P ≤ s`). -/
lemma fibA_zero (T : Tent F P w) {s a : ℝ} (hs : P ≤ s) (ha : a ∈ Icc (-s) (P - s)) : F a = 0 :=
  T.left a (by linarith [ha.2])

/-- The `B`-fibre point lies on the rising flank, strictly inside `(0, P)` (uses `s < v_e`). -/
lemma fibB_mem (T : Tent F P w) {e v s b : ℝ} (he : 0 < e) (hv : P < v) (hvw : v < w) (hFv : F v = e)
    (hs : P ≤ s) (hsv : s < v) (hb : b ∈ Icc (P - s) P) (hq : q F s b = e) : 0 < b ∧ b < P := by
  unfold q at hq
  constructor
  · by_contra h0; push Not at h0
    rw [T.left b h0, sub_zero] at hq
    rcases le_or_gt w (b + s) with hw | hw
    · rw [T.right _ hw] at hq; linarith
    · have hbs : b + s = v := T.down.injOn ⟨by linarith [hb.1], hw.le⟩ ⟨hv.le, hvw.le⟩ (by rw [hq, hFv])
      linarith
  · rcases hb.2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at hq; have := T.le_top (P + s); linarith

/-- The `B`-fibre point is unique: `b ↦ q_s(b)` is strictly decreasing on `(0, P)`. -/
lemma fibB_unique (T : Tent F P w) {s b b' : ℝ} (hs : P ≤ s) (hb : b ∈ Ioo 0 P) (hb' : b' ∈ Ioo 0 P)
    (hq : q F s b = q F s b') : b = b' := by
  unfold q at hq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := T.up ⟨hb.1.le, hb.2.le⟩ ⟨hb'.1.le, hb'.2.le⟩ h
    have h2 := T.anti_right (x := b + s) (y := b' + s) (by linarith [hb.1]) (by linarith)
    linarith
  · have h1 := T.up ⟨hb'.1.le, hb'.2.le⟩ ⟨hb.1.le, hb.2.le⟩ h
    have h2 := T.anti_right (x := b' + s) (y := b + s) (by linarith [hb'.1]) (by linarith)
    linarith

end Tent

open Tent in
/-- **Proposition 7.2 (one tent; fibres).** For `0 < e < F P`, `F v = e` on the falling flank, `P ≤ s < v`:
`Φ_e(s) = {t}` for one height `t ∈ (0, F P − e)` (the left end of the chord of length `s` and rise `e` across the apex). -/
theorem tent_phi_singleton {F : ℝ → ℝ} {P w : ℝ} (T : Tent F P w) {e v s : ℝ} (he : 0 < e) (heH : e < F P)
    (hv : P < v) (hvw : v < w) (hFv : F v = e) (hs : P ≤ s) (hsv : s < v) :
    ∃ t, 0 < t ∧ t < F P - e ∧ PhiE F (tA P) (tB P) e e s = {t} := by
  have hcq := continuous_q T.cont s
  have hA0 : q F s (-s) = 0 := by unfold q; rw [neg_add_cancel, T.left 0 le_rfl, T.left (-s) (by linarith [T.hP])]; all_goals ring
  have hAP : q F s (P - s) = F P := by unfold q; rw [sub_add_cancel, T.left (P - s) (by linarith)]; all_goals ring
  have hBP : q F s P ≤ 0 := by unfold q; linarith [T.le_top (P + s)]
  obtain ⟨a, ha, hqa⟩ : ∃ a ∈ Icc (-s) (P - s), q F s a = e :=
    intermediate_value_Icc (by linarith [T.hP]) hcq.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨b, hb, hqb⟩ : ∃ b ∈ Icc (P - s) P, q F s b = e :=
    intermediate_value_Icc' (by linarith [T.hP]) hcq.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨hb0, hbP⟩ := T.fibB_mem he hv hvw hFv hs hsv hb hqb
  refine ⟨F b, ?_, ?_, ?_⟩
  · have := T.up ⟨le_rfl, T.hP.le⟩ ⟨hb0.le, hbP.le⟩ hb0; rwa [T.left 0 le_rfl] at this
  · have h1 := T.lt_top_right (x := b + s) (by linarith)
    unfold q at hqb; linarith
  · ext d; constructor
    · rintro ⟨a', ha', b', hb', -, hqb', rfl⟩
      have hb'm := T.fibB_mem he hv hvw hFv hs hsv hb' hqb'
      have e' : b' = b := T.fibB_unique hs ⟨hb'm.1, hb'm.2⟩ ⟨hb0, hbP⟩ (by rw [hqb', hqb])
      rw [e', T.fibA_zero hs ha', sub_zero]; exact mem_singleton _
    · intro hd; rw [mem_singleton_iff] at hd
      exact ⟨a, ha, b, hb, hqa, hqb, by rw [hd, T.fibA_zero hs ha, sub_zero]⟩

open Tent in
/-- **Proposition 7.2 (strict decrease).** For `P ≤ s < s' < v` every height of `Φ_e(s')` is below every height of
`Φ_e(s)`: `t_e` is strictly decreasing. -/
theorem tent_phi_strictAnti {F : ℝ → ℝ} {P w : ℝ} (T : Tent F P w) {e v s s' : ℝ} (he : 0 < e)
    (hv : P < v) (hvw : v < w) (hFv : F v = e) (hs : P ≤ s) (hss : s < s') (hsv : s' < v) :
    ∀ x ∈ PhiE F (tA P) (tB P) e e s, ∀ y ∈ PhiE F (tA P) (tB P) e e s', y < x := by
  rintro x ⟨a, ha, b, hb, -, hqb, rfl⟩ y ⟨a', ha', b', hb', -, hqb', rfl⟩
  have hbm := T.fibB_mem he hv hvw hFv hs (hss.trans hsv) hb hqb
  have hbm' := T.fibB_mem he hv hvw hFv (hs.trans hss.le) hsv hb' hqb'
  rw [T.fibA_zero hs ha, T.fibA_zero (hs.trans hss.le) ha', sub_zero, sub_zero]
  by_contra hc; push Not at hc
  have hbb : b ≤ b' := by
    by_contra h; push Not at h
    have := T.up ⟨hbm'.1.le, hbm'.2.le⟩ ⟨hbm.1.le, hbm.2.le⟩ h; linarith
  unfold q at hqb hqb'
  rcases le_or_gt w (b' + s') with hw | hw
  · rw [T.right _ hw] at hqb'; linarith [T.nonneg b']
  · have := T.down ⟨by linarith [hbm.1], by linarith⟩ ⟨by linarith [hbm'.1], hw.le⟩
      (show b + s < b' + s' by linarith)
    linarith

open Tent in
/-- **Proposition 7.2.** One tent on flat ground has level data at `(e, e)` with the
tubes `A_s = [−s, P − s]`, `B_s = [P − s, P]`, for every `0 < e < F P` and `P ≤ s₁ < s₂ < v_e`. -/
theorem tent_isLevelData {F : ℝ → ℝ} {P w : ℝ} (T : Tent F P w) {e v s₁ s₂ : ℝ} (he : 0 < e) (heH : e < F P)
    (hv : P < v) (hvw : v < w) (hFv : F v = e) (hs₁ : P ≤ s₁) (hs12 : s₁ < s₂) (hs₂ : s₂ < v) :
    IsLevelData F (tA P) (tB P) e e s₁ s₂ := by
  have hP := T.hP
  refine ⟨by linarith, hs12, ⟨by simp only [tA]; fun_prop, by simp only [tA]; fun_prop,
    fun s _ => show -s < P - s by linarith⟩, ⟨by simp only [tB]; fun_prop, continuousOn_const,
    fun s hs => show P - s < P by linarith [hs.1]⟩, ?_, ?_, ?_⟩
  · intro s hs
    left; simp only [tA]; unfold q
    rw [neg_add_cancel, T.left 0 le_rfl, T.left (-s) (by linarith [hs.1]), sub_add_cancel,
      T.left (P - s) (by linarith [hs.1])]
    constructor <;> linarith
  · intro s hs
    right; simp only [tB]; unfold q
    rw [sub_add_cancel, T.left (P - s) (by linarith [hs.1])]
    constructor
    · linarith
    · linarith [T.le_top (P + s)]
  · obtain ⟨t₁, -, -, h1⟩ := tent_phi_singleton T he heH hv hvw hFv hs₁ (hs12.trans hs₂)
    obtain ⟨t₂, -, -, h2⟩ := tent_phi_singleton T he heH hv hvw hFv (hs₁.trans hs12.le) hs₂
    have hlt := tent_phi_strictAnti T he hv hvw hFv hs₁ hs12 hs₂ t₁ (by rw [h1]; exact mem_singleton _) t₂ (by rw [h2]; exact mem_singleton _)
    refine ⟨t₁ - t₂, by linarith, Or.inr fun x hx y hy => ?_⟩
    rw [h1] at hx; rw [h2] at hy
    rw [mem_singleton_iff] at hx hy; rw [hx, hy]; linarith


/-! ## (D) The symmetric tent: robust level data, four-leaf squares, an exact square, negative cases -/

/-- The symmetric tent `T(ξ) = ξ` on `[0, 1]`, `2 − ξ` on `[1, 2]`, `0` elsewhere. -/
def tentT (x : ℝ) : ℝ := max 0 (min x (2 - x))

lemma tentT_continuous : Continuous tentT := by unfold tentT; fun_prop
lemma tentT_nonpos {x : ℝ} (h : x ≤ 0) : tentT x = 0 := by
  unfold tentT; rw [min_eq_left (by linarith), max_eq_left h]
lemma tentT_up {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : tentT x = x := by
  unfold tentT; rw [min_eq_left (by linarith), max_eq_right h0]
lemma tentT_down {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : tentT x = 2 - x := by
  unfold tentT; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
lemma tentT_ge {x : ℝ} (h : 2 ≤ x) : tentT x = 0 := by
  unfold tentT; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem tentT_tent : Tent tentT 1 2 where
  hP := one_pos
  hPw := one_lt_two
  cont := tentT_continuous
  left := fun _ h => tentT_nonpos h
  right := fun _ h => tentT_ge h
  up := fun x hx y hy hxy => by rw [tentT_up hx.1 hx.2, tentT_up hy.1 hy.2]; exact hxy
  down := fun x hx y hy hxy => by rw [tentT_down hx.1 hx.2, tentT_down hy.1 hy.2]; linarith

/-- **Known answer**: at `e = 1/2`, `Φ_{1/2}(s) = {(3/2 − s)/2}` for
`1 ≤ s < 3/2` (`v_{1/2} = 3/2`). -/
theorem tentT_phi {s : ℝ} (hs : 1 ≤ s) (hs' : s < 3 / 2) :
    PhiE tentT (tA 1) (tB 1) (1 / 2) (1 / 2) s = {(3 / 2 - s) / 2} := by
  obtain ⟨t, -, -, ht⟩ := tent_phi_singleton tentT_tent (e := 1 / 2) (v := 3 / 2) (by norm_num)
    (by rw [tentT_up (by norm_num) le_rfl]; norm_num) (by norm_num) (by norm_num)
    (by rw [tentT_down (by norm_num) (by norm_num)]; norm_num) hs hs'
  have hmem : (3 / 2 - s) / 2 ∈ PhiE tentT (tA 1) (tB 1) (1 / 2) (1 / 2) s := by
    refine ⟨1 / 2 - s, ⟨show -s ≤ 1 / 2 - s by linarith, show 1 / 2 - s ≤ 1 - s by linarith⟩,
      (3 / 2 - s) / 2, ⟨show 1 - s ≤ (3 / 2 - s) / 2 by linarith, show (3 / 2 - s) / 2 ≤ 1 by linarith⟩,
      ?_, ?_, ?_⟩
    · unfold q; rw [show 1 / 2 - s + s = 1 / 2 by ring, tentT_up (by norm_num) (by norm_num),
        tentT_nonpos (by linarith)]; ring
    · unfold q; rw [tentT_down (by linarith) (by linarith), tentT_up (by linarith) (by linarith)]; ring
    · rw [tentT_up (by linarith) (by linarith), tentT_nonpos (by linarith)]; ring
  rw [ht] at hmem ⊢; rw [mem_singleton_iff] at hmem; rw [hmem]

/-- **Robust level data of the symmetric tent** (margin `1/32`): tubes `A_s = [−s, 1 − s]`, `B_s = [1 − s, 1]`,
`s ∈ [1, 5/4]`, rises `e₁ = e₂ = 1/2`, class `γ = 3/16 ∈ G_e = (1/8, 1/4)`, window `K = [−5/4, 9/4]`, `D = 7/2`. -/
theorem tentT_ldata :
    LData tentT (tA 1) (tB 1) (Icc (-5 / 4) (9 / 4)) 1 (5 / 4) (7 / 2) (1 / 32) (3 / 16) (1 / 2) (1 / 2) where
  s1pos := one_pos
  s12 := by norm_num
  cAlo := show Continuous fun s : ℝ => -s by fun_prop
  cAhi := show Continuous fun s : ℝ => 1 - s by fun_prop
  cBlo := show Continuous fun s : ℝ => 1 - s by fun_prop
  cBhi := show Continuous fun _ : ℝ => (1 : ℝ) by fun_prop
  Ale := fun s _ => show -s ≤ 1 - s by linarith
  Ble := fun s hs => show 1 - s ≤ 1 by linarith [hs.1]
  memA := fun s hs x hx => by
    obtain ⟨h1, h2⟩ := hx; change -s ≤ x at h1; change x ≤ 1 - s at h2
    obtain ⟨k1, k2⟩ := hs
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  memB := fun s hs x hx => by
    obtain ⟨h1, h2⟩ := hx; change 1 - s ≤ x at h1; change x ≤ 1 at h2
    obtain ⟨k1, k2⟩ := hs
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  diam := fun x hx y hy => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  sA1 := fun s hs => by
    show tentT (-s + s) - tentT (-s) - 1 / 2 ≤ -(1 / 32)
    rw [neg_add_cancel, tentT_nonpos le_rfl, tentT_nonpos (by linarith [hs.1])]; norm_num
  sA2 := fun s hs => by
    show 1 / 32 ≤ tentT (1 - s + s) - tentT (1 - s) - 1 / 2
    rw [sub_add_cancel, tentT_up zero_le_one le_rfl, tentT_nonpos (by linarith [hs.1])]; norm_num
  sB1 := fun s hs => by
    show 1 / 32 ≤ tentT (1 - s + s) - tentT (1 - s) - 1 / 2
    rw [sub_add_cancel, tentT_up zero_le_one le_rfl, tentT_nonpos (by linarith [hs.1])]; norm_num
  sB2 := fun s hs => by
    show tentT (1 + s) - tentT 1 - 1 / 2 ≤ -(1 / 32)
    rw [tentT_ge (by linarith [hs.1]), tentT_up zero_le_one le_rfl]; norm_num
  fib1 := fun a ha b hb _ qb => by
    obtain ⟨a1, a2⟩ := ha; change -1 ≤ a at a1; change a ≤ 1 - 1 at a2
    obtain ⟨b1, b2⟩ := hb; change 1 - 1 ≤ b at b1; change b ≤ 1 at b2
    unfold q at qb
    rw [tentT_down (by linarith) (by linarith), tentT_up (by linarith) b2] at qb
    rw [tentT_up (by linarith) b2, tentT_nonpos (by linarith)]
    have := (abs_le.1 qb).2; linarith
  fib2 := fun a ha b hb _ qb => by
    obtain ⟨a1, a2⟩ := ha; change -(5 / 4) ≤ a at a1; change a ≤ 1 - 5 / 4 at a2
    obtain ⟨b1, b2⟩ := hb; change 1 - 5 / 4 ≤ b at b1; change b ≤ 1 at b2
    unfold q at qb
    rw [tentT_nonpos (x := a) (by linarith)]
    rcases le_or_gt b 0 with h0 | h0
    · exfalso
      rw [tentT_nonpos h0, tentT_down (by linarith) (by linarith)] at qb
      have := (abs_le.1 qb).2; linarith
    rcases le_or_gt b (3 / 4) with h3 | h3
    · rw [tentT_up h0.le b2, tentT_down (by linarith) (by linarith)] at qb
      rw [tentT_up h0.le b2]
      have := (abs_le.1 qb).2; have := (abs_le.1 qb).1; linarith
    · exfalso
      rw [tentT_up h0.le b2, tentT_ge (by linarith)] at qb
      have := (abs_le.1 qb).1; linarith

/-- **Four-leaf squares over one tent**, given
the named `PoincareMiranda 3`: if the rescaled window `(f(x₀ + λξ) − c)/A` of a continuous `f` is within `ε` of the
symmetric tent on `[−5/4, 9/4]` and `(7/2)(λ/A) + 2ε < 1/32 − η`, then for **every** class `(γ, e₁, e₂)` within `η` of
`(3/16, 1/2, 1/2)` the leaves `f + c_j` with `c₁ − c₀ = Aγ`, `c₁ − c₂ = Ae₁`, `c₀ − c₃ = Ae₂` carry a square. -/
theorem tent_four_leaf_squares (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {x₀ lam Aa c ε η γ e₁ e₂ : ℝ} (hlam : 0 < lam) (hAa : 0 < Aa)
    (hclose : ∀ ξ ∈ Icc (-5 / 4 : ℝ) (9 / 4), |resc f x₀ lam Aa c ξ - tentT ξ| ≤ ε)
    (hγ : |γ - 3 / 16| ≤ η) (h1 : |e₁ - 1 / 2| ≤ η) (h2 : |e₂ - 1 / 2| ≤ η)
    (hδ : lam / Aa * (7 / 2) + 2 * ε < 1 / 32 - η) :
    ∃ a b s, s ∈ Ioo (lam * 1) (lam * (5 / 4)) ∧ GG4 f a b s (Aa * γ) (Aa * e₁) (Aa * e₂) = ![0, 0, 0] ∧
      (∃ ξ ∈ Icc (-5 / 4 : ℝ) (9 / 4), a = x₀ + lam * ξ) ∧ (∃ ξ ∈ Icc (-5 / 4 : ℝ) (9 / 4), a + s = x₀ + lam * ξ) ∧
      (∃ ξ ∈ Icc (-5 / 4 : ℝ) (9 / 4), b = x₀ + lam * ξ) ∧ (∃ ξ ∈ Icc (-5 / 4 : ℝ) (9 / 4), b + s = x₀ + lam * ξ) :=
  transfer4 hPM hf (tentT_ldata.shift hγ h1 h2) hlam hAa hclose
    (by rw [max_eq_right (by norm_num : (5 / 4 : ℝ) ≤ 7 / 2)]; exact hδ)

/-- **Known answer at true scale:** the tent `A·T` itself (`λ = 1`, `ε = 0`) carries four-leaf squares with offsets
`c₁ − c₀ = 3A/16`, `c₁ − c₂ = c₀ − c₃ = A/2` as soon as `A > 112` (the threshold `(7/2)/A < 1/32` of `transfer4`). -/
theorem tent_scaled_square (hPM : Gap.Round40.PoincareMiranda 3) {Aa : ℝ} (hA : 112 < Aa) :
    ∃ a b s, GG4 (fun x => Aa * tentT x) a b s (Aa * (3 / 16)) (Aa * (1 / 2)) (Aa * (1 / 2)) = ![0, 0, 0] := by
  have hA0 : 0 < Aa := by linarith
  obtain ⟨a, b, s, -, h, -⟩ := tent_four_leaf_squares (f := fun x => Aa * tentT x) (x₀ := 0) (lam := 1)
    (c := 0) (ε := 0) (η := 0) (γ := 3 / 16) (e₁ := 1 / 2) (e₂ := 1 / 2) hPM
    (by have := tentT_continuous; fun_prop) one_pos hA0
    (fun ξ _ => by simp only [resc, zero_add, one_mul, sub_zero]; rw [mul_div_cancel_left₀ _ hA0.ne']; simp)
    (by norm_num) (by norm_num) (by norm_num)
    (by
      have h7 : 1 / Aa * (7 / 2) < 1 / 32 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hA0]; linarith
      linarith)
  exact ⟨a, b, s, h⟩

/-- The tent of height `10` used by the exact square. -/
def f10 (x : ℝ) : ℝ := 10 * tentT x

/-- **An exact square** (symmetric tent of width 2, height 10; leaves `c₁ = 0`, `c₂ = −5`, `c₀ = −5/4`,
`c₃ = −25/4`, so class `(c₁ − c₀, c₁ − c₂, c₀ − c₃) = (5/4, 5, 5)`): `a = −139/194`, `b = 23/97`, `s = 435/388` is a
zero of the four-graph map. -/
theorem witness_GG4 : GG4 f10 (-139 / 194) (23 / 97) (435 / 388) (5 / 4) 5 5 = ![0, 0, 0] := by
  have h1 : f10 (-139 / 194) = 0 := by unfold f10; rw [tentT_nonpos (by norm_num)]; norm_num
  have h2 : f10 (-139 / 194 + 435 / 388) = 1570 / 388 := by
    unfold f10; rw [tentT_up (by norm_num) (by norm_num)]; norm_num
  have h3 : f10 (23 / 97) = 920 / 388 := by unfold f10; rw [tentT_up (by norm_num) (by norm_num)]; norm_num
  have h4 : f10 (23 / 97 + 435 / 388) = 2490 / 388 := by
    unfold f10; rw [tentT_down (by norm_num) (by norm_num)]; norm_num
  show ![f10 (23 / 97) - f10 (-139 / 194) - 435 / 388 - 5 / 4,
    (23 / 97 - -139 / 194) + (f10 (-139 / 194 + 435 / 388) - f10 (-139 / 194)) - 5,
    (23 / 97 - -139 / 194) + (f10 (23 / 97 + 435 / 388) - f10 (23 / 97)) - 5] = ![0, 0, 0]
  rw [h1, h2, h3, h4]
  funext i; fin_cases i <;> simp <;> norm_num

/-- The four corners lie on the stated leaves: `p₁ = (−278, 0)/388` on `f + 0`, `p₂ = (157, −370)/388` on `f − 5`,
`p₀ = (92, 435)/388` on `f − 5/4`, `p₃ = (527, 65)/388` on `f − 25/4`. -/
theorem witness_on_leaves :
    f10 (-278 / 388) + 0 = 0 ∧ f10 (157 / 388) + -5 = -370 / 388 ∧
      f10 (92 / 388) + -5 / 4 = 435 / 388 ∧ f10 (527 / 388) + -25 / 4 = 65 / 388 := by
  unfold f10
  rw [tentT_nonpos (by norm_num), tentT_up (by norm_num) (by norm_num), tentT_up (by norm_num) (by norm_num),
    tentT_down (by norm_num) (by norm_num)]
  norm_num

/-- The four points form a square: `p₀ − p₁` is `p₂ − p₁ = (435, −370)/388` turned by `+90°`, `p₃ = p₂ + p₀ − p₁`,
and the side is non-zero (`435² + 370² > 0`); the four leaves are distinct. -/
theorem witness_square :
    let p₁ : ℝ × ℝ := (-278 / 388, 0)
    let p₂ : ℝ × ℝ := (157 / 388, -370 / 388)
    let p₀ : ℝ × ℝ := (92 / 388, 435 / 388)
    let p₃ : ℝ × ℝ := (527 / 388, 65 / 388)
    p₂ - p₁ = (435 / 388, -370 / 388) ∧ p₀ - p₁ = (-(p₂ - p₁).2, (p₂ - p₁).1) ∧ p₃ = p₂ + p₀ - p₁ ∧
      (p₂ - p₁).1 ^ 2 + (p₂ - p₁).2 ^ 2 ≠ 0 ∧ ((0 : ℝ) ≠ -5 ∧ (0 : ℝ) ≠ -5 / 4 ∧ (0 : ℝ) ≠ -25 / 4 ∧
        (-5 : ℝ) ≠ -5 / 4 ∧ (-5 : ℝ) ≠ -25 / 4 ∧ (-5 / 4 : ℝ) ≠ -25 / 4) := by
  intro p₁ p₂ p₀ p₃
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [p₁, p₂, Prod.mk_sub_mk]; norm_num
  · simp only [p₀, p₁, p₂, Prod.mk_sub_mk]; norm_num
  · simp only [p₀, p₁, p₂, p₃, Prod.mk_sub_mk, Prod.mk_add_mk]; norm_num
  · simp only [p₁, p₂, Prod.mk_sub_mk]; norm_num

/-- The corners produced by `square_of_GG4` from `witness_GG4` (consistency of `GG4` with the corner order). -/
theorem witness_corners :
    (23 / 97 : ℝ) - -139 / 194 = -((f10 (-139 / 194 + 435 / 388) + -5) - (f10 (-139 / 194) + 0)) ∧
      (f10 (23 / 97) + -5 / 4) - (f10 (-139 / 194) + 0) = 435 / 388 ∧
      f10 (23 / 97 + 435 / 388) + -25 / 4 =
        (f10 (-139 / 194 + 435 / 388) + -5) + (f10 (23 / 97) + -5 / 4) - (f10 (-139 / 194) + 0) := by
  have h : GG4 f10 (-139 / 194) (23 / 97) (435 / 388) (0 - -5 / 4) (0 - -5) (-5 / 4 - -25 / 4) = ![0, 0, 0] := by
    rw [show (0 : ℝ) - -5 / 4 = 5 / 4 by norm_num, show (0 : ℝ) - -5 = 5 by norm_num,
      show (-5 / 4 : ℝ) - -25 / 4 = 5 by norm_num]
    exact witness_GG4
  obtain ⟨k1, k2, -, k3⟩ := square_of_GG4 h
  exact ⟨k1, k2, k3⟩

/-- **The four-graph map of `A·T` is affine on the piece** used by the witness (`a ≤ 0`, `a + s, b ∈ [0, 1]`,
`b + s ∈ [1, 2]`), with linear part `!![0, A, −1; A − 1, 1, A; −1, 1 − 2A, −A]` in `(a, b, s)`. -/
theorem tent_GG4_affine (Aa : ℝ) {a b s γ e₁ e₂ : ℝ} (ha : a ≤ 0) (h1 : 0 ≤ a + s) (h2 : a + s ≤ 1)
    (h3 : 0 ≤ b) (h4 : b ≤ 1) (h5 : 1 ≤ b + s) (h6 : b + s ≤ 2) :
    GG4 (fun x => Aa * tentT x) a b s γ e₁ e₂ =
      ![Aa * b - s - γ, (Aa - 1) * a + b + Aa * s - e₁, -a + (1 - 2 * Aa) * b - Aa * s + 2 * Aa - e₂] := by
  have k1 := tentT_nonpos ha; have k2 := tentT_up h1 h2; have k3 := tentT_up h3 h4
  have k4 := tentT_down h5 h6
  funext i; fin_cases i <;> simp [GG4, q, k1, k2, k3, k4] <;> ring

/-- The linear part of the witness system. -/
def tentJac (Aa : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, Aa, -1; Aa - 1, 1, Aa; -1, 1 - 2 * Aa, -Aa]

/-- **Transversality**: `det = A³ − 3A`, non-zero for `A > √3`; at `A = 10` it is `970`. -/
theorem tentJac_det (Aa : ℝ) : (tentJac Aa).det = Aa ^ 3 - 3 * Aa := by
  simp [tentJac, Matrix.det_fin_three]; ring

theorem tentJac_det_ne {Aa : ℝ} (h : 3 < Aa ^ 2) (hA : 0 < Aa) : (tentJac Aa).det ≠ 0 := by
  rw [tentJac_det]; intro h0
  have : Aa * (Aa ^ 2 - 3) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 this with h1 | h1 <;> [linarith; linarith]

theorem witness_det : (tentJac 10).det = 970 := by rw [tentJac_det]; norm_num

/-- **The witness is the only square of this combinatorial type** (the zero on the piece is isolated and unique): any
zero of `GG4 f10 · · · (5/4) 5 5` on the piece is `(−139/194, 23/97, 435/388)`. -/
theorem witness_unique {a b s : ℝ} (ha : a ≤ 0) (h1 : 0 ≤ a + s) (h2 : a + s ≤ 1)
    (h3 : 0 ≤ b) (h4 : b ≤ 1) (h5 : 1 ≤ b + s) (h6 : b + s ≤ 2)
    (h : GG4 f10 a b s (5 / 4) 5 5 = ![0, 0, 0]) : a = -139 / 194 ∧ b = 23 / 97 ∧ s = 435 / 388 := by
  have e := tent_GG4_affine 10 (γ := 5 / 4) (e₁ := 5) (e₂ := 5) ha h1 h2 h3 h4 h5 h6
  have hf : (fun x => 10 * tentT x) = f10 := rfl
  rw [hf, h] at e
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
  simp at e0 e1 e2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Negative case: a perturbed point is not a square** (`a ↦ a + 1/388` changes the second component by `9/388`). -/
theorem witness_perturbed_not_square :
    GG4 f10 (-139 / 194 + 1 / 388) (23 / 97) (435 / 388) (5 / 4) 5 5 ≠ ![0, 0, 0] := by
  intro h
  obtain ⟨h1, -, -⟩ := witness_unique (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h
  norm_num at h1

/-- **Negative case: affine `F` has no level data** at any `(e₁, e₂)`: `q_s ≡ σs` is constant along a tube, so it
cannot change sign about `e₁` (so (S^e) fails). -/
theorem affine_no_levelData (σ k : ℝ) {A B : Tube} {e₁ e₂ s₁ s₂ : ℝ} :
    ¬ IsLevelData (fun x => σ * x + k) A B e₁ e₂ s₁ s₂ := by
  rintro ⟨h1, h2, -, -, hSA, -⟩
  have := hSA s₁ ⟨le_rfl, h2.le⟩
  simp only [q] at this
  rcases this with ⟨u, v⟩ | ⟨u, v⟩ <;> nlinarith

/-- **Negative case: no level data on the diagonal when every `q_s` is injective** (e.g. `x²`, where
`q_s(x) = 2sx + s²`): both fibres are the same point, so `Φ_e(s) ⊆ {0}` and `Φ_e(s₁)`, `Φ_e(s₂)` cannot be separated
(they are non-empty by (S^e)). -/
theorem no_levelData_diag {F : ℝ → ℝ} (hF : Continuous F) {A B : Tube} {e s₁ s₂ : ℝ}
    (hinj : ∀ s ∈ Icc s₁ s₂, Function.Injective (q F s)) : ¬ IsLevelData F A B e e s₁ s₂ := by
  rintro ⟨h1, h2, hA, hB, hSA, hSB, δ, hδ, hsep⟩
  have zero : ∀ s ∈ Icc s₁ s₂, ∀ d ∈ PhiE F A B e e s, d = 0 := by
    rintro s hs d ⟨a, -, b, -, ha, hb, rfl⟩
    rw [hinj s hs (ha.trans hb.symm), sub_self]
  have ne : ∀ s ∈ Icc s₁ s₂, (PhiE F A B e e s).Nonempty := by
    intro s hs
    have hcq : Continuous fun x => q F s x - e := (continuous_q hF s).sub continuous_const
    have ivt : ∀ {lo hi : ℝ}, lo ≤ hi → OppSign (q F s lo - e) (q F s hi - e) → ∃ x ∈ Icc lo hi, q F s x = e := by
      intro lo hi hle hop
      rcases hop with ⟨u, v⟩ | ⟨u, v⟩
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hle hcq.continuousOn ⟨u.le, v.le⟩
        exact ⟨x, hx, by simp only at hx0; linarith⟩
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle hcq.continuousOn ⟨v.le, u.le⟩
        exact ⟨x, hx, by simp only at hx0; linarith⟩
    obtain ⟨a, ha, hqa⟩ := ivt (hA.2.2 s hs).le (hSA s hs)
    obtain ⟨b, hb, hqb⟩ := ivt (hB.2.2 s hs).le (hSB s hs)
    exact ⟨_, a, ha, b, hb, hqa, hqb, rfl⟩
  obtain ⟨x, hx⟩ := ne s₁ ⟨le_rfl, h2.le⟩
  obtain ⟨y, hy⟩ := ne s₂ ⟨h2.le, le_rfl⟩
  have ex := zero _ ⟨le_rfl, h2.le⟩ x hx; have ey := zero _ ⟨h2.le, le_rfl⟩ y hy
  rcases hsep with h | h
  · have := h x hx y hy; linarith
  · have := h x hx y hy; linarith

/-- `x²` has injective `q_s` for `s > 0`, hence no level data on the diagonal (it is among
the functions with level data at some `(e₁, e₂)`, necessarily off the diagonal). -/
theorem sq_no_levelData_diag {A B : Tube} {e s₁ s₂ : ℝ} (hs : 0 < s₁) :
    ¬ IsLevelData (fun x => x ^ 2) A B e e s₁ s₂ := by
  refine no_levelData_diag (by fun_prop) fun s hs' x y hxy => ?_
  simp only [q] at hxy
  have hs0 : 0 < s := hs.trans_le hs'.1
  have : 2 * s * (x - y) = 0 := by linear_combination hxy
  rcases mul_eq_zero.1 this with h | h
  · nlinarith
  · linarith


/-! ## (E) Lemma V for general `a`: scaling identities, cells, nowhere monotone tangents -/

/-- `κ_m = Σ_{j=1}^{m} (3a)^{−j}`, written as `Σ_{i<m} (3a)^i/(3a)^m`. -/
def kap (a : ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, (3 * a) ^ i / (3 * a) ^ m

/-- `κ_m = Σ_{j<m} 1/(3a)^{j+1}`. -/
theorem kap_eq_inv {a : ℝ} (ha : 0 < a) (m : ℕ) :
    kap a m = ∑ j ∈ Finset.range m, 1 / (3 * a) ^ (j + 1) := by
  unfold kap
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h3 : (0 : ℝ) < 3 * a := by linarith
  have e : (3 * a) ^ m = (3 * a) ^ (m - 1 - j) * (3 * a) ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [e]; field_simp

/-- At `a = 2/3`: `κ_m = 1 − 2^{−m}` (agrees with `ParW126.fsaw_scaling`). -/
theorem kap_two_thirds (m : ℕ) : kap (2 / 3) m = 1 - (1 / 2) ^ m := by
  unfold kap
  rw [← Finset.sum_div, show (3 : ℝ) * (2 / 3) = 2 by norm_num, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  have : (0 : ℝ) < 2 ^ m := by positivity
  rw [one_div_pow]; field_simp; ring

lemma kap_mul {a : ℝ} (ha : 0 < a) (m : ℕ) :
    a ^ m * kap a m = ∑ i ∈ Finset.range m, a ^ i * (3 ^ i / 3 ^ m) := by
  unfold kap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (0 : ℝ) < a ^ m := by positivity
  rw [mul_pow, mul_pow]; field_simp

/-- **The scaling identity of the sawtooth leaf for every `a ∈ (0, 1)`** (on
`[−3, 6]`): `f(3^{−m}η) = a^m [f(η) + κ_m φ̃(η)]`, i.e. `a^{−m} f(3^{−m}η) = f(η) + κ_m φ̃(η)`. Generalises
`ParW126.fsaw_scaling` (`a = 2/3`). -/
theorem fsawA_scaling {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℕ) {η : ℝ} (h1 : -3 ≤ η) (h2 : η ≤ 6) :
    fsaw a (η / 3 ^ m) = a ^ m * (fsaw a η + kap a m * Gap.ParW117.hinge η) := by
  have hs := summable_fsaw ha0.le ha1 (η / 3 ^ m)
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  unfold fsaw
  rw [← hs.sum_add_tsum_nat_add m]
  have tail : ∀ i : ℕ, a ^ (i + m) * Gap.ParW117.saw (3 ^ (i + m) * (η / 3 ^ m)) =
      a ^ m * (a ^ i * Gap.ParW117.saw (3 ^ i * η)) := by
    intro i
    rw [show (3 : ℝ) ^ (i + m) * (η / 3 ^ m) = 3 ^ i * η by rw [pow_add]; field_simp, pow_add]; ring
  have fin : ∀ i ∈ Finset.range m, a ^ i * Gap.ParW117.saw (3 ^ i * (η / 3 ^ m)) =
      a ^ i * (3 ^ i / 3 ^ m) * Gap.ParW117.hinge η := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : (3 : ℝ) ^ (i + 1) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hi
    have hr0 : 0 ≤ (3 : ℝ) ^ i / 3 ^ m := by positivity
    have hr : (3 : ℝ) ^ i / 3 ^ m ≤ 1 / 3 := by
      rw [div_le_iff₀ h3m]; rw [pow_succ] at hle; linarith
    have e : (3 : ℝ) ^ i * (η / 3 ^ m) = 3 ^ i / 3 ^ m * η := by ring
    rw [e, saw_eq_hinge_small (by nlinarith) (by nlinarith), hinge_mul hr0]; ring
  simp_rw [tail]
  rw [Finset.sum_congr rfl fin, ← Finset.sum_mul, ← kap_mul ha0, tsum_mul_left]
  ring

/-- `tri₄(t) = t` for `|t| ≤ 1`. -/
lemma tri4_small {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : Gap.ParW98.tri4 t = t := by
  unfold Gap.ParW98.tri4
  have hp := Real.pi_pos
  rw [Real.arcsin_sin (by nlinarith) (by nlinarith)]
  field_simp

lemma tri4_abs_le (t : ℝ) : |Gap.ParW98.tri4 t| ≤ 1 := by
  unfold Gap.ParW98.tri4
  have hp := Real.pi_pos
  have h1 := Real.neg_pi_div_two_le_arcsin (Real.sin (Real.pi * t / 2))
  have h2 := Real.arcsin_le_pi_div_two (Real.sin (Real.pi * t / 2))
  rw [abs_le, div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

/-- `f_a(x) = Σ_{n≥0} aⁿ tri₄(3ⁿx)`. -/
def faA (a x : ℝ) : ℝ := ∑' n : ℕ, a ^ n * Gap.ParW98.tri4 (3 ^ n * x)

lemma summable_faA {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℝ) :
    Summable fun n : ℕ => a ^ n * Gap.ParW98.tri4 (3 ^ n * x) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one ha0 ha1) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 n)]
  exact mul_le_of_le_one_right (pow_nonneg ha0 n) (tri4_abs_le _)

/-- **The scaling identity of `f_a`**: for `|η| ≤ 3`,
`f_a(3^{−m}η) = a^m [f_a(η) + κ_m η]`. -/
theorem faA_scaling {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℕ) {η : ℝ} (h1 : -3 ≤ η) (h2 : η ≤ 3) :
    faA a (η / 3 ^ m) = a ^ m * (faA a η + kap a m * η) := by
  have hs := summable_faA ha0.le ha1 (η / 3 ^ m)
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  unfold faA
  rw [← hs.sum_add_tsum_nat_add m]
  have tail : ∀ i : ℕ, a ^ (i + m) * Gap.ParW98.tri4 (3 ^ (i + m) * (η / 3 ^ m)) =
      a ^ m * (a ^ i * Gap.ParW98.tri4 (3 ^ i * η)) := by
    intro i
    rw [show (3 : ℝ) ^ (i + m) * (η / 3 ^ m) = 3 ^ i * η by rw [pow_add]; field_simp, pow_add]; ring
  have fin : ∀ i ∈ Finset.range m, a ^ i * Gap.ParW98.tri4 (3 ^ i * (η / 3 ^ m)) =
      a ^ i * (3 ^ i / 3 ^ m) * η := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : (3 : ℝ) ^ (i + 1) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hi
    have hr0 : 0 ≤ (3 : ℝ) ^ i / 3 ^ m := by positivity
    have hr : (3 : ℝ) ^ i / 3 ^ m ≤ 1 / 3 := by
      rw [div_le_iff₀ h3m]; rw [pow_succ] at hle; linarith
    have e : (3 : ℝ) ^ i * (η / 3 ^ m) = 3 ^ i / 3 ^ m * η := by ring
    rw [e, tri4_small (by nlinarith) (by nlinarith)]; ring
  simp_rw [tail]
  rw [Finset.sum_congr rfl fin, ← Finset.sum_mul, ← kap_mul ha0, tsum_mul_left]
  ring


open Gap.ParW117 in
lemma saw_three : saw 3 = 0 := by
  have := saw_periodic 0 1; norm_num at this; rw [this, saw_zero]

open Gap.ParW117 in
/-- `saw` is affine between consecutive integers (its kinks are at `0, 2 mod 3`). -/
theorem saw_affine (k : ℤ) {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k + 1) :
    saw x = saw k + (x - k) * (saw (k + 1) - saw k) := by
  obtain ⟨q, r, hk, hr0, hr3⟩ : ∃ q r : ℤ, k = 3 * q + r ∧ 0 ≤ r ∧ r < 3 :=
    ⟨k / 3, k % 3, (Int.mul_ediv_add_emod k 3).symm, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hkR : (k : ℝ) = 3 * q + r := by rw [hk]; push_cast; ring
  have ex : saw x = saw (x - 3 * q) := (saw_sub_period' x q).symm
  have ek : saw (k : ℝ) = saw (r : ℝ) := by
    rw [← saw_sub_period' (k : ℝ) q, hkR]; congr 1; ring
  have ek1 : saw ((k : ℝ) + 1) = saw ((r : ℝ) + 1) := by
    rw [← saw_sub_period' ((k : ℝ) + 1) q, hkR]; congr 1; ring
  have hxk : x - (k : ℝ) = (x - 3 * q) - r := by rw [hkR]; ring
  rw [ex, ek, ek1, hxk]
  have hx1 : (r : ℝ) ≤ x - 3 * q := by linarith
  have hx2 : x - 3 * q ≤ r + 1 := by linarith
  generalize x - 3 * (q : ℝ) = y at hx1 hx2 ⊢
  interval_cases r
  · have sy : saw y = y := saw_of_mem y (by push_cast at hx1; linarith) (by push_cast at hx2; linarith)
    have s1 : saw 1 = 1 := saw_of_mem 1 (by norm_num) (by norm_num)
    push_cast; rw [sy]; norm_num [saw_zero, s1] <;> ring
  · have sy : saw y = y := saw_of_mem y (by push_cast at hx1; linarith) (by push_cast at hx2; linarith)
    have s1 : saw 1 = 1 := saw_of_mem 1 (by norm_num) (by norm_num)
    have s2 : saw 2 = 2 := saw_of_mem 2 (by norm_num) (by norm_num)
    push_cast; rw [sy]; norm_num [s1, s2] <;> ring
  · have hy2 : 2 ≤ y := by push_cast at hx1; linarith
    have hy3 : y ≤ 3 := by push_cast at hx2; linarith
    have sy : saw y = 6 - 2 * y := by
      rw [saw_eq_phi26 y hy2 (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]
    have s2 : saw 2 = 2 := saw_of_mem 2 (by norm_num) (by norm_num)
    push_cast; rw [sy]; norm_num [s2, saw_three] <;> ring

/-- The grid points of a cell: `y_t = (3j + t)/3^N` (`t = 0, 1, 2, 3`). -/
def cellPt (N : ℕ) (j : ℤ) (t : ℝ) : ℝ := (3 * j + t) / 3 ^ N

lemma cellPt_succ (N : ℕ) (j : ℤ) : cellPt N j 3 = cellPt N (j + 1) 0 := by
  unfold cellPt; push_cast; ring

lemma cellPt_sub (N : ℕ) (j : ℤ) (t t' : ℝ) : cellPt N j t' - cellPt N j t = (t' - t) / 3 ^ N := by
  unfold cellPt; ring

open Gap.ParW117 in
/-- The lower terms `n < N` are affine on each cell: equal increments over `[y₀, y₁]` and `[y₂, y₃]`. -/
theorem saw_cell_lower {n N : ℕ} (hn : n < N) (j : ℤ) :
    saw (3 ^ n * cellPt N j 1) - saw (3 ^ n * cellPt N j 0) =
      saw (3 ^ n * cellPt N j 3) - saw (3 ^ n * cellPt N j 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = n + r + 1 := ⟨N - n - 1, by omega⟩
  obtain ⟨k, ρ, hj, hρ0, hρ⟩ : ∃ k ρ : ℤ, j = 3 ^ r * k + ρ ∧ 0 ≤ ρ ∧ ρ + 1 ≤ 3 ^ r := by
    refine ⟨j / 3 ^ r, j % 3 ^ r, (Int.mul_ediv_add_emod j _).symm, Int.emod_nonneg _ (by positivity), ?_⟩
    have := Int.emod_lt_of_pos j (show (0 : ℤ) < 3 ^ r by positivity); omega
  have hjR : (j : ℝ) = 3 ^ r * k + ρ := by rw [hj]; push_cast; ring
  have hρ0R : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ0
  have hρR : (ρ : ℝ) + 1 ≤ 3 ^ r := by exact_mod_cast hρ
  have h3r : (0 : ℝ) < 3 ^ r := by positivity
  have e : ∀ t : ℝ, 3 ^ n * cellPt (n + r + 1) j t = k + (ρ + t / 3) / 3 ^ r := by
    intro t; unfold cellPt; rw [hjR, pow_add, pow_add]; field_simp; ring
  have mem : ∀ t : ℝ, 0 ≤ t → t ≤ 3 → (k : ℝ) ≤ k + (ρ + t / 3) / 3 ^ r ∧ k + (ρ + t / 3) / 3 ^ r ≤ k + 1 := by
    intro t ht0 ht3
    have h1 : 0 ≤ (ρ + t / 3) / 3 ^ r := by positivity
    have h2 : (ρ + t / 3) / 3 ^ r ≤ 1 := by rw [div_le_one h3r]; linarith
    constructor <;> linarith
  rw [e, e, e, e]
  have a0 := mem 0 le_rfl (by norm_num); have a1 := mem 1 (by norm_num) (by norm_num)
  have a2 := mem 2 (by norm_num) (by norm_num); have a3 := mem 3 (by norm_num) le_rfl
  rw [saw_affine k a0.1 a0.2, saw_affine k a1.1 a1.2, saw_affine k a2.1 a2.2, saw_affine k a3.1 a3.2]
  field_simp; ring

open Gap.ParW117 in
/-- The value of the sawtooth leaf at a cell point: terms `n > N` vanish, the term `n = N` is `a^N saw(t)`. -/
theorem fsaw_at_cell {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) (j : ℤ) (t : ℕ) :
    fsaw a (cellPt N j t) = ∑ n ∈ Finset.range N, a ^ n * saw (3 ^ n * cellPt N j t) + a ^ N * saw t := by
  have hs := summable_fsaw ha0 ha1 (cellPt N j t)
  unfold fsaw
  rw [← hs.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ]
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  have hN : saw (3 ^ N * cellPt N j t) = saw t := by
    unfold cellPt
    rw [show (3 : ℝ) ^ N * ((3 * j + t) / 3 ^ N) = t + 3 * j by field_simp; ring]
    exact saw_periodic _ _
  have tail : ∀ i : ℕ, a ^ (i + (N + 1)) * saw (3 ^ (i + (N + 1)) * cellPt N j t) = 0 := by
    intro i
    have : (3 : ℝ) ^ (i + (N + 1)) * cellPt N j t = 0 + 3 * ((3 ^ i * (3 * j + t) : ℤ) : ℝ) := by
      unfold cellPt; push_cast; rw [pow_add, pow_succ]; field_simp; all_goals ring
    rw [this, saw_periodic, saw_zero, mul_zero]
  simp_rw [tail, tsum_zero, add_zero, hN]

open Gap.ParW117 in
/-- **The cell identity**: `(f(y₁) − f(y₀)) − (f(y₃) − f(y₂)) = 3a^N` on every cell. -/
theorem fsaw_cell {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) (j : ℤ) :
    (fsaw a (cellPt N j 1) - fsaw a (cellPt N j 0)) - (fsaw a (cellPt N j 3) - fsaw a (cellPt N j 2)) =
      3 * a ^ N := by
  have v0 := fsaw_at_cell ha0 ha1 N j 0; have v1 := fsaw_at_cell ha0 ha1 N j 1
  have v2 := fsaw_at_cell ha0 ha1 N j 2; have v3 := fsaw_at_cell ha0 ha1 N j 3
  push_cast at v0 v1 v2 v3
  rw [v0, v1, v2, v3, saw_zero, saw_of_mem 1 (by norm_num) (by norm_num),
    saw_of_mem 2 (by norm_num) (by norm_num), saw_three]
  have hz : ∑ n ∈ Finset.range N, a ^ n * saw (3 ^ n * cellPt N j 1) -
      ∑ n ∈ Finset.range N, a ^ n * saw (3 ^ n * cellPt N j 0) -
      (∑ n ∈ Finset.range N, a ^ n * saw (3 ^ n * cellPt N j 3) -
        ∑ n ∈ Finset.range N, a ^ n * saw (3 ^ n * cellPt N j 2)) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun n hn => ?_
    have := saw_cell_lower (Finset.mem_range.1 hn) j
    linear_combination a ^ n * this
  linarith

/-- **Grid variation**: the sum of `|Δf|` over the `3^{N+1}` steps of the grid `3^{−N}ℤ ∩ [0, 3]` is
`≥ 3(3a)^N` (`→ ∞` for `a > 1/3`: the leaf is BV on no interval). -/
theorem fsaw_gridVar {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    3 * (3 * a) ^ N ≤ ∑ j ∈ Finset.range (3 ^ N), ∑ t ∈ Finset.range 3,
      |fsaw a (cellPt N j ((t : ℝ) + 1)) - fsaw a (cellPt N j t)| := by
  have key : ∀ j ∈ Finset.range (3 ^ N), 3 * a ^ N ≤ ∑ t ∈ Finset.range 3,
      |fsaw a (cellPt N j ((t : ℝ) + 1)) - fsaw a (cellPt N j t)| := by
    intro j _
    have hc := fsaw_cell ha0 ha1 N j
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add]
    norm_num
    have h1 := le_abs_self (fsaw a (cellPt N j 1) - fsaw a (cellPt N j 0))
    have h2 := neg_abs_le (fsaw a (cellPt N j 3) - fsaw a (cellPt N j 2))
    have h3 := abs_nonneg (fsaw a (cellPt N j 2) - fsaw a (cellPt N j 1))
    linarith
  calc 3 * (3 * a) ^ N = ∑ _j ∈ Finset.range (3 ^ N), 3 * a ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]; push_cast; ring
    _ ≤ _ := Finset.sum_le_sum key


lemma cellPt_mono (N : ℕ) {j j' : ℤ} (h : j ≤ j') (t : ℝ) : cellPt N j t ≤ cellPt N j' t := by
  unfold cellPt
  have : (j : ℝ) ≤ j' := by exact_mod_cast h
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  rw [div_le_div_iff_of_pos_right h3]; linarith

lemma cellPt_le (N : ℕ) (j : ℤ) {t t' : ℝ} (h : t ≤ t') : cellPt N j t ≤ cellPt N j t' := by
  unfold cellPt
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  rw [div_le_div_iff_of_pos_right h3]; linarith

/-- **Cells force non-monotonicity.** If on every cell `(G(y₁) − G(y₀)) − (G(y₃) − G(y₂)) ≥ β_N` and
`3^N β_N → ∞`, then `G` is monotone on no interval. (A monotone `G` gains `≥ β_N` on each cell; there are
`≍ (v − u)3^N` cells in `[u, v]`.) -/
theorem not_monotoneOn_of_cells {G : ℝ → ℝ} {β : ℕ → ℝ}
    (hβ : ∀ (N : ℕ) (j : ℤ), β N ≤ (G (cellPt N j 1) - G (cellPt N j 0)) - (G (cellPt N j 3) - G (cellPt N j 2)))
    (hT : Tendsto (fun N : ℕ => (3 : ℝ) ^ N * β N) atTop atTop) {u v : ℝ} (huv : u < v) :
    ¬ MonotoneOn G (Icc u v) := by
  intro hmono
  have hvu : 0 < v - u := by linarith
  have cell : ∀ (N : ℕ) (j : ℤ), u ≤ cellPt N j 0 → cellPt N j 3 ≤ v →
      β N ≤ G (cellPt N j 3) - G (cellPt N j 0) := by
    intro N j h0 h3
    have l01 := cellPt_le N j (show (0 : ℝ) ≤ 1 by norm_num)
    have l12 := cellPt_le N j (show (1 : ℝ) ≤ 2 by norm_num)
    have l23 := cellPt_le N j (show (2 : ℝ) ≤ 3 by norm_num)
    have m1 := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ l12
    have m2 := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ l23
    have := hβ N j
    linarith
  have tele : ∀ (N : ℕ) (j₀ : ℤ) (M : ℕ), u ≤ cellPt N j₀ 0 → cellPt N (j₀ + M) 0 ≤ v →
      M * β N ≤ G (cellPt N (j₀ + M) 0) - G (cellPt N j₀ 0) := by
    intro N j₀ M
    induction M with
    | zero => intro _ _; simp
    | succ M ih =>
      intro h0 h1
      have hle : cellPt N (j₀ + M) 0 ≤ cellPt N (j₀ + (M + 1 : ℕ)) 0 :=
        cellPt_mono N (by push_cast; linarith) 0
      have ih' := ih h0 (hle.trans h1)
      have hs : cellPt N (j₀ + M) 3 = cellPt N (j₀ + (M + 1 : ℕ)) 0 := by
        rw [cellPt_succ]; congr 1; push_cast; ring
      have hc := cell N (j₀ + M) (h0.trans (cellPt_mono N (by omega) 0)) (by rw [hs]; exact h1)
      rw [hs] at hc
      have hcast : ((M + 1 : ℕ) : ℝ) = M + 1 := by push_cast; ring
      rw [hcast]; linarith
  -- choose the scale
  have hD : 0 ≤ G v - G u := by
    have := hmono ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv.le; linarith
  have e1 := hT.eventually_ge_atTop ((6 * (G v - G u) + 1) / (v - u))
  have e2 := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_ge_atTop (12 / (v - u))
  obtain ⟨N, hN1, hN2⟩ := (e1.and e2).exists
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  have hB : 6 * (G v - G u) + 1 ≤ (v - u) * (3 ^ N * β N) := by
    rw [div_le_iff₀ hvu] at hN1; linarith
  have hβpos : 0 < β N := by
    by_contra hc; push Not at hc
    have : (v - u) * (3 ^ N * β N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hvu.le (mul_nonpos_of_nonneg_of_nonpos h3.le hc)
    linarith
  have h12 : 12 ≤ (v - u) * 3 ^ N := by rw [div_le_iff₀ hvu] at hN2; linarith
  set j₀ : ℤ := ⌈u * 3 ^ N / 3⌉ with hj₀
  set z : ℤ := ⌊v * 3 ^ N / 3⌋ - j₀ with hz
  have c1 : u * 3 ^ N / 3 ≤ j₀ := Int.le_ceil _
  have c2 : (j₀ : ℝ) < u * 3 ^ N / 3 + 1 := Int.ceil_lt_add_one _
  have f1 : (⌊v * 3 ^ N / 3⌋ : ℝ) ≤ v * 3 ^ N / 3 := Int.floor_le _
  have f2 : v * 3 ^ N / 3 - 1 < (⌊v * 3 ^ N / 3⌋ : ℝ) := Int.sub_one_lt_floor _
  have hzR : (v - u) * 3 ^ N / 6 ≤ (z : ℝ) := by rw [hz]; push_cast; nlinarith
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) ≤ z := le_trans (by positivity) hzR
    exact_mod_cast this
  set M : ℕ := z.toNat with hM
  have hMz : (M : ℤ) = z := Int.toNat_of_nonneg hz0
  have hMR : (M : ℝ) = z := by exact_mod_cast hMz
  have hst : u ≤ cellPt N j₀ 0 := by
    unfold cellPt; rw [le_div_iff₀ h3]; linarith
  have hend : cellPt N (j₀ + M) 0 ≤ v := by
    unfold cellPt; rw [div_le_iff₀ h3, hMz, hz]; push_cast; linarith
  have ht := tele N j₀ M hst hend
  have g1 := hmono ⟨hst.trans (cellPt_mono N (by omega) 0), hend⟩ ⟨huv.le, le_rfl⟩ hend
  have g2 := hmono ⟨le_rfl, huv.le⟩ ⟨hst, (cellPt_mono N (by omega) 0).trans hend⟩ hst
  have hzM : (v - u) * 3 ^ N / 6 ≤ (M : ℝ) := by rw [hMR]; exact hzR
  have hk := mul_le_mul_of_nonneg_right hzM hβpos.le
  linarith

/-- The reflected statement: the same cell hypotheses forbid `G` antitone on an interval (the cell expression is
invariant under `x ↦ −x`). -/
theorem not_antitoneOn_of_cells {G : ℝ → ℝ} {β : ℕ → ℝ}
    (hβ : ∀ (N : ℕ) (j : ℤ), β N ≤ (G (cellPt N j 1) - G (cellPt N j 0)) - (G (cellPt N j 3) - G (cellPt N j 2)))
    (hT : Tendsto (fun N : ℕ => (3 : ℝ) ^ N * β N) atTop atTop) {u v : ℝ} (huv : u < v) :
    ¬ AntitoneOn G (Icc u v) := by
  intro hanti
  have refl : ∀ (N : ℕ) (j : ℤ) (t : ℝ), -cellPt N j t = cellPt N (-j - 1) (3 - t) := by
    intro N j t; unfold cellPt; push_cast; ring
  refine not_monotoneOn_of_cells (G := fun x => G (-x)) (β := β) (fun N j => ?_) hT (neg_lt_neg huv) ?_
  · have := hβ N (-j - 1)
    simp only [refl]
    norm_num at this ⊢
    linarith
  · intro x hx y hy hxy
    exact hanti ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-- `φ̃ = hinge` is `2`-Lipschitz. -/
lemma hinge_lip (x y : ℝ) : |Gap.ParW117.hinge x - Gap.ParW117.hinge y| ≤ 2 * |x - y| := by
  unfold Gap.ParW117.hinge
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by linarith [abs_nonneg (x - y)]) ?_)
  rw [show -2 * x - -2 * y = -2 * (x - y) by ring, abs_mul]; norm_num

/-- **Lemma V, conclusion.** For `1/3 < a < 1` the sawtooth leaf plus
any Lipschitz function is monotone on no interval (neither non-decreasing nor non-increasing). -/
theorem fsaw_add_lip_nowhere_monotone {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) {L : ℝ → ℝ} {C : ℝ}
    (hL : ∀ x y, |L x - L y| ≤ C * |x - y|) {u v : ℝ} (huv : u < v) :
    ¬ MonotoneOn (fun x => fsaw a x + L x) (Icc u v) ∧ ¬ AntitoneOn (fun x => fsaw a x + L x) (Icc u v) := by
  have ha0 : 0 ≤ a := by linarith
  set β : ℕ → ℝ := fun N => 3 * a ^ N - 2 * (C / 3 ^ N) with hβd
  have hβ : ∀ (N : ℕ) (j : ℤ), β N ≤
      ((fsaw a (cellPt N j 1) + L (cellPt N j 1)) - (fsaw a (cellPt N j 0) + L (cellPt N j 0))) -
        ((fsaw a (cellPt N j 3) + L (cellPt N j 3)) - (fsaw a (cellPt N j 2) + L (cellPt N j 2))) := by
    intro N j
    have hc := fsaw_cell ha0 ha1 N j
    have h3 : (0 : ℝ) < 3 ^ N := by positivity
    have l1 := hL (cellPt N j 1) (cellPt N j 0)
    have l2 := hL (cellPt N j 3) (cellPt N j 2)
    rw [cellPt_sub, show ((1 : ℝ) - 0) = 1 by norm_num, abs_of_pos (show (0 : ℝ) < 1 / 3 ^ N by positivity)] at l1
    rw [cellPt_sub, show ((3 : ℝ) - 2) = 1 by norm_num, abs_of_pos (show (0 : ℝ) < 1 / 3 ^ N by positivity)] at l2
    have k1 := (abs_le.1 l1).1; have k2 := (abs_le.1 l2).2
    simp only [hβd]
    rw [show C * (1 / 3 ^ N) = C / 3 ^ N by ring] at k1 k2
    linarith
  have hT : Tendsto (fun N : ℕ => (3 : ℝ) ^ N * β N) atTop atTop := by
    have e : ∀ N : ℕ, (3 : ℝ) ^ N * β N = 3 * (3 * a) ^ N + (-2 * C) := by
      intro N; simp only [hβd]; rw [mul_pow]; field_simp; ring
    simp_rw [e]
    refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) ?_)
    exact tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  exact ⟨not_monotoneOn_of_cells hβ hT huv, not_antitoneOn_of_cells hβ hT huv⟩

/-- **The steep tangent of the sawtooth leaf at `0` is monotone on no interval** (`F_∞ = f + κ_∞φ̃`; any
constant `κ` in front of `φ̃`, in particular `κ_∞ = 1/(3a − 1)` and every `κ_m`). -/
theorem tangent_saw_nowhere_monotone {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (κ : ℝ) {u v : ℝ} (huv : u < v) :
    ¬ MonotoneOn (fun x => fsaw a x + κ * Gap.ParW117.hinge x) (Icc u v) ∧
      ¬ AntitoneOn (fun x => fsaw a x + κ * Gap.ParW117.hinge x) (Icc u v) :=
  fsaw_add_lip_nowhere_monotone ha ha1 (C := 2 * |κ|) (fun x y => by
    rw [← mul_sub, abs_mul]; nlinarith [hinge_lip x y, abs_nonneg κ]) huv


open Gap.ParW117 in
/-- **Localisation**: if
`3^m x₀ ∈ 3ℤ`, the terms `n ≥ m` are `3^{−n}`-periodic through `x₀`, so
`f(x₀ + y) = f(y) + Σ_{n<m} aⁿ (saw(3ⁿ(x₀ + y)) − saw(3ⁿy))`. -/
theorem fsaw_shift {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (m : ℕ) {x₀ : ℝ} (hx : ∃ z : ℤ, 3 ^ m * x₀ = 3 * z)
    (y : ℝ) : fsaw a (x₀ + y) =
      fsaw a y + ∑ n ∈ Finset.range m, a ^ n * (saw (3 ^ n * (x₀ + y)) - saw (3 ^ n * y)) := by
  obtain ⟨z, hz⟩ := hx
  have hs1 := summable_fsaw ha0 ha1 (x₀ + y)
  have hs2 := summable_fsaw ha0 ha1 y
  unfold fsaw
  rw [← hs1.sum_add_tsum_nat_add m, ← hs2.sum_add_tsum_nat_add m]
  have tail : ∀ i : ℕ, a ^ (i + m) * saw (3 ^ (i + m) * (x₀ + y)) = a ^ (i + m) * saw (3 ^ (i + m) * y) := by
    intro i
    have : (3 : ℝ) ^ (i + m) * (x₀ + y) = 3 ^ (i + m) * y + 3 * ((3 ^ i * z : ℤ) : ℝ) := by
      have hx' : (3 : ℝ) ^ (i + m) * x₀ = 3 * (3 ^ i * z) := by rw [pow_add, mul_assoc, hz]; ring
      push_cast; rw [mul_add, hx']; ring
    rw [this, saw_periodic]
  simp_rw [tail]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

open Gap.ParW117 in
/-- The correction `D(y) = Σ_{n<m} aⁿ (saw(3ⁿ(x₀ + y)) − saw(3ⁿy))` is Lipschitz with constant `4 Σ_{n<m} (3a)ⁿ`. -/
theorem shift_lip {a : ℝ} (ha0 : 0 ≤ a) (m : ℕ) (x₀ y y' : ℝ) :
    |∑ n ∈ Finset.range m, a ^ n * (saw (3 ^ n * (x₀ + y)) - saw (3 ^ n * y)) -
      ∑ n ∈ Finset.range m, a ^ n * (saw (3 ^ n * (x₀ + y')) - saw (3 ^ n * y'))| ≤
      (∑ n ∈ Finset.range m, 4 * (3 * a) ^ n) * |y - y'| := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have h3 : (0 : ℝ) ≤ 3 ^ n := by positivity
  have han : 0 ≤ a ^ n := pow_nonneg ha0 n
  have l1 := saw_lip (3 ^ n * (x₀ + y)) (3 ^ n * (x₀ + y'))
  have l2 := saw_lip (3 ^ n * y) (3 ^ n * y')
  rw [show 3 ^ n * (x₀ + y) - 3 ^ n * (x₀ + y') = 3 ^ n * (y - y') by ring, abs_mul, abs_of_nonneg h3] at l1
  rw [← mul_sub, abs_mul, abs_of_nonneg h3] at l2
  rw [← mul_sub, abs_mul, abs_of_nonneg han, mul_pow]
  have t2 : |saw (3 ^ n * (x₀ + y)) - saw (3 ^ n * y) - (saw (3 ^ n * (x₀ + y')) - saw (3 ^ n * y'))| ≤
      |saw (3 ^ n * (x₀ + y)) - saw (3 ^ n * (x₀ + y'))| + |saw (3 ^ n * y) - saw (3 ^ n * y')| := by
    rw [show saw (3 ^ n * (x₀ + y)) - saw (3 ^ n * y) - (saw (3 ^ n * (x₀ + y')) - saw (3 ^ n * y')) =
      (saw (3 ^ n * (x₀ + y)) - saw (3 ^ n * (x₀ + y'))) - (saw (3 ^ n * y) - saw (3 ^ n * y')) by ring]
    exact (abs_sub_le _ 0 _).trans (by rw [sub_zero, zero_sub, abs_neg])
  have hy := abs_nonneg (y - y')
  nlinarith [mul_le_mul_of_nonneg_left t2 han, mul_le_mul_of_nonneg_left l1 han, mul_le_mul_of_nonneg_left l2 han]

/-- **Lemma V at the dense points**: at every `x₀` with `3^m x₀ ∈ 3ℤ` (`x₀ ∈ 3^{1−m}ℤ`; that is
`3^{2−k}ℤ` for `m = k − 1`) and for every `κ`, `x ↦ f(x₀ + x) + κφ̃(x)` is monotone on no interval
(`1/3 < a < 1`). -/
theorem fsaw_local_nowhere_monotone {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (m : ℕ) {x₀ : ℝ}
    (hx : ∃ z : ℤ, 3 ^ m * x₀ = 3 * z) (κ : ℝ) {u v : ℝ} (huv : u < v) :
    ¬ MonotoneOn (fun x => fsaw a (x₀ + x) + κ * Gap.ParW117.hinge x) (Icc u v) ∧
      ¬ AntitoneOn (fun x => fsaw a (x₀ + x) + κ * Gap.ParW117.hinge x) (Icc u v) := by
  have ha0 : 0 ≤ a := by linarith
  set D : ℝ → ℝ := fun y => ∑ n ∈ Finset.range m, a ^ n * (Gap.ParW117.saw (3 ^ n * (x₀ + y)) -
    Gap.ParW117.saw (3 ^ n * y)) with hD
  have e : (fun x => fsaw a (x₀ + x) + κ * Gap.ParW117.hinge x) =
      fun x => fsaw a x + (D x + κ * Gap.ParW117.hinge x) := by
    funext x; rw [fsaw_shift ha0 ha1 m hx x]; simp only [hD]; ring
  rw [e]
  refine fsaw_add_lip_nowhere_monotone ha ha1 (C := (∑ n ∈ Finset.range m, 4 * (3 * a) ^ n) + 2 * |κ|)
    (fun x y => ?_) huv
  have h1 := shift_lip ha0 m x₀ x y
  have h2 := hinge_lip x y
  have h3 : |κ * Gap.ParW117.hinge x - κ * Gap.ParW117.hinge y| ≤ 2 * |κ| * |x - y| := by
    rw [← mul_sub, abs_mul]; nlinarith [abs_nonneg κ]
  calc |D x + κ * Gap.ParW117.hinge x - (D y + κ * Gap.ParW117.hinge y)|
      = |(D x - D y) + (κ * Gap.ParW117.hinge x - κ * Gap.ParW117.hinge y)| := by congr 1; ring
    _ ≤ |D x - D y| + |κ * Gap.ParW117.hinge x - κ * Gap.ParW117.hinge y| := abs_add_le _ _
    _ ≤ _ := by simp only [hD]; linarith

open Gap.ParW117 in
lemma fsaw_zero_pt {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : fsaw a 0 = 0 := by
  unfold fsaw; simp [saw_zero]

/-- **The tangent at a dense point is the same `F_∞`**: with `C_D = 4Σ_{n<m}(3a)ⁿ`,
`|(f(x₀ + 3^{−M}η) − f(x₀)) − a^M (f(η) + κ_M φ̃(η))| ≤ C_D |η| 3^{−M}` for `η ∈ [−3, 6]`; divided by `A_M = a^M`
the error is `C_D (3a)^{−M} |η| → 0`. -/
theorem fsaw_tangent_at_grid {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℕ) {x₀ : ℝ}
    (hx : ∃ z : ℤ, 3 ^ m * x₀ = 3 * z) (M : ℕ) {η : ℝ} (h1 : -3 ≤ η) (h2 : η ≤ 6) :
    |(fsaw a (x₀ + η / 3 ^ M) - fsaw a x₀) - a ^ M * (fsaw a η + kap a M * Gap.ParW117.hinge η)| ≤
      (∑ n ∈ Finset.range m, 4 * (3 * a) ^ n) * (|η| / 3 ^ M) := by
  have s1 := fsaw_shift ha0.le ha1 m hx (η / 3 ^ M)
  have s0 := fsaw_shift ha0.le ha1 m hx 0
  rw [show fsaw a x₀ = fsaw a (x₀ + 0) by rw [add_zero], s1, s0, fsaw_zero_pt ha0.le ha1, zero_add,
    fsawA_scaling ha0 ha1 M h1 h2]
  have hl := shift_lip ha0.le m x₀ (η / 3 ^ M) 0
  rw [sub_zero, abs_div, abs_of_pos (show (0 : ℝ) < 3 ^ M by positivity)] at hl
  convert hl using 2; ring

/-- **Negative case:** `x₀ ∈ 3^{1−k}ℤ` is not enough. With `k = 1`, `x₀ = 1`
(`3^0·1 = 1 ∉ 3ℤ`): `f(1 + 0) = 1 ≠ 0 = f(0) + (empty sum)`. -/
theorem shift_needs_grid {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    fsaw a (1 + 0) ≠ fsaw a 0 + ∑ n ∈ Finset.range 0, a ^ n * (Gap.ParW117.saw (3 ^ n * (1 + 0)) -
      Gap.ParW117.saw (3 ^ n * 0)) := by
  have v1 := fsaw_at_cell ha0 ha1 0 0 1
  have h1 : cellPt 0 0 ((1 : ℕ) : ℝ) = 1 + 0 := by unfold cellPt; norm_num
  rw [h1] at v1
  rw [v1, fsaw_zero_pt ha0 ha1]
  simp [Gap.ParW117.saw_of_mem 1 (by norm_num) (by norm_num)]

/-- **Negative case: `a > 1/3` matters.** At `a = 0` the leaf is `saw` itself, monotone on `[0, 1]`. -/
theorem fsaw_zero_monotone : MonotoneOn (fsaw 0) (Icc 0 1) := by
  have e : ∀ x, fsaw 0 x = Gap.ParW117.saw x := by
    intro x; unfold fsaw
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp
  intro x hx y hy hxy
  rw [e, e, Gap.ParW117.saw_of_mem x hx.1 (by linarith [hx.2]), Gap.ParW117.saw_of_mem y hy.1 (by linarith [hy.2])]
  exact hxy


/-! ## (F) Proposition 5.1: the steep pair at true scale -/

/-- **Proposition 5.1 (steep pair)**, given the named `PoincareMiranda 3`. Level `c`; `A = (·, x)` and `B`
components of `{f > c}` with `f x = f y = c`, `x ≤ y`, `d = y − x`; the sub-component `A_h = (p_h, q_h)` of `{f > h}`
(`f = h` at its ends, `f ≥ h` on it), `ω = q_h − p_h`, `Λ = x − p_h`; `d < s₁ < s₂ < ω`. With the margins
(P1) `f > c + Λ` on `[y − s₂, y − s₁]` and `[x + s₁, x + s₂]`, `f > h + Λ` on `[p_h + s₁, p_h + s₂]` and `[q_h − s₂, q_h − s₁]`;
(P2) `min(f b, f(b + s₁)) ≤ hi^B_{s₁} < h − Λ + s₁` on `B_{s₁}`;
(P3) `min(f a, f(a + s₂)) ≤ hi^A_{s₂}`, `lo^B_{s₂} ≤ max(f b, f(b + s₂))`, `lo^B_{s₂} > hi^A_{s₂} + Λ + s₂`,
the graph of `f` has an inscribed square with corners over `a, a + s, b + s, b`, `s ∈ (s₁, s₂)`, `a ∈ (p_h, q_h − s)`,
`b ∈ (y − s, x)`. -/
theorem steep_pair (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {c h ph qh x y s₁ s₂ hiB1 hiA2 loB2 : ℝ}
    (hpq : ph < qh) (hqx : qh ≤ x) (hxy : x ≤ y) (hd : y - x < s₁) (hs12 : s₁ < s₂) (hω : s₂ < qh - ph)
    (hfp : f ph = h) (hfq : f qh = h) (hge : ∀ t ∈ Icc ph qh, h ≤ f t) (hfx : f x = c) (hfy : f y = c)
    (P1a : ∀ t ∈ Icc (y - s₂) (y - s₁), c + (x - ph) < f t) (P1b : ∀ t ∈ Icc (x + s₁) (x + s₂), c + (x - ph) < f t)
    (P1c : ∀ t ∈ Icc (ph + s₁) (ph + s₂), h + (x - ph) < f t)
    (P1d : ∀ t ∈ Icc (qh - s₂) (qh - s₁), h + (x - ph) < f t)
    (P2 : ∀ b ∈ Icc (y - s₁) x, min (f b) (f (b + s₁)) ≤ hiB1) (P2' : hiB1 < h - (x - ph) + s₁)
    (P3a : ∀ a ∈ Icc ph (qh - s₂), min (f a) (f (a + s₂)) ≤ hiA2)
    (P3b : ∀ b ∈ Icc (y - s₂) x, loB2 ≤ max (f b) (f (b + s₂))) (P3 : hiA2 + (x - ph) + s₂ < loB2) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo ph (qh - s) ∧ b ∈ Ioo (y - s) x ∧ GG f a b s = ![0, 0, 0] := by
  set Λ := x - ph with hΛ
  have hΛp : 0 < Λ := by rw [hΛ]; linarith
  -- the shear on the tubes: `0 ≤ b − a ≤ Λ`
  have shear : ∀ s ∈ Icc s₁ s₂, ∀ a ∈ Icc ph (qh - s), ∀ b ∈ Icc (y - s) x, 0 ≤ b - a ∧ b - a ≤ Λ := by
    intro s _ a ha b hb; constructor
    · linarith [ha.2, hb.1]
    · rw [hΛ]; linarith [ha.1, hb.2]
  set G : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun a b s =>
    ![s - (f b - f a), (b - a) + (f (a + s) - f a), (b - a) + (f (b + s) - f b)] with hGd
  have hG : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2 i := by
    intro i; fin_cases i <;> simp [hGd] <;> fun_prop
  have key := box_core (α := fun _ => ph) (β := fun s => qh - s) (γ := fun s => y - s) (δ := fun _ => x)
    (ε₁ := -1) (ε₂ := 1) hPM continuous_const (by fun_prop) (by fun_prop) continuous_const hs12
    (fun s hs => show ph ≤ qh - s by linarith [hs.2]) (fun s hs => show y - s ≤ x by linarith [hs.1]) G hG
    (by
      intro s hs b hb
      have := (shear s hs ph ⟨le_rfl, by linarith [hs.2]⟩ b hb).1
      have p := P1c (ph + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp [hGd, hfp]; linarith)
    (by
      intro s hs b hb
      have := (shear s hs (qh - s) ⟨by linarith [hs.2], le_rfl⟩ b hb).2
      have p := P1d (qh - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp [hGd, hfq]; linarith)
    (by
      intro s hs a ha
      have := (shear s hs a ha (y - s) ⟨le_rfl, by linarith [hs.1]⟩).2
      have p := P1a (y - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp [hGd, hfy]; linarith)
    (by
      intro s hs a ha
      have := (shear s hs a ha x ⟨by linarith [hs.1], le_rfl⟩).1
      have p := P1b (x + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp [hGd, hfx]; linarith)
    (by
      intro a ha b hb e1 e2
      simp [hGd] at e1 e2 ⊢
      obtain ⟨l0, l1⟩ := shear s₁ ⟨le_rfl, hs12.le⟩ a ha b hb
      have hq : f (a + s₁) - f a = f (b + s₁) - f b := by linarith
      have hl : |f (a + s₁) - f a| ≤ Λ := by rw [abs_le]; constructor <;> linarith
      have hA : h ≤ max (f a) (f (a + s₁)) :=
        le_max_of_le_left (hge a ⟨ha.1, by linarith [ha.2]⟩)
      have := Gap.ParW109.avg_hi hq hl hA (P2 b hb)
      linarith)
    (by
      intro a ha b hb e1 e2
      simp [hGd] at e1 e2 ⊢
      obtain ⟨l0, l1⟩ := shear s₂ ⟨hs12.le, le_rfl⟩ a ha b hb
      have hq : f (a + s₂) - f a = f (b + s₂) - f b := by linarith
      have hl : |f (a + s₂) - f a| ≤ Λ := by rw [abs_le]; constructor <;> linarith
      have := Gap.ParW109.avg_lo hq hl (P3a a ha) (P3b b hb)
      linarith)
  obtain ⟨a, b, s, hs, ha, hb, hz⟩ := key
  refine ⟨a, b, s, hs, ha, hb, ?_⟩
  have z0 := congrFun hz 0; have z1 := congrFun hz 1; have z2 := congrFun hz 2
  simp [hGd] at z0 z1 z2
  funext i; fin_cases i <;> simp [GG] <;> linarith


end

/-! ## Axioms -/

#print axioms Gap.ParW127.box_core
#print axioms Gap.ParW127.GG4_0
#print axioms Gap.ParW127.GG4_1
#print axioms Gap.ParW127.GG4_2
#print axioms Gap.ParW127.GG4_zero
#print axioms Gap.ParW127.square_of_GG4
#print axioms Gap.ParW127.LData.s1_mem
#print axioms Gap.ParW127.LData.s2_mem
#print axioms Gap.ParW127.LData.shift
#print axioms Gap.ParW127.continuous_GG4
#print axioms Gap.ParW127.transfer4
#print axioms Gap.ParW127.isLevelData_zero_iff
#print axioms Gap.ParW127.Tent.top_pos
#print axioms Gap.ParW127.Tent.nonneg
#print axioms Gap.ParW127.Tent.le_top
#print axioms Gap.ParW127.Tent.lt_top_right
#print axioms Gap.ParW127.Tent.anti_right
#print axioms Gap.ParW127.Tent.fibA_zero
#print axioms Gap.ParW127.Tent.fibB_mem
#print axioms Gap.ParW127.Tent.fibB_unique
#print axioms Gap.ParW127.tent_phi_singleton
#print axioms Gap.ParW127.tent_phi_strictAnti
#print axioms Gap.ParW127.tent_isLevelData
#print axioms Gap.ParW127.tentT_continuous
#print axioms Gap.ParW127.tentT_nonpos
#print axioms Gap.ParW127.tentT_up
#print axioms Gap.ParW127.tentT_down
#print axioms Gap.ParW127.tentT_ge
#print axioms Gap.ParW127.tentT_tent
#print axioms Gap.ParW127.tentT_phi
#print axioms Gap.ParW127.tentT_ldata
#print axioms Gap.ParW127.tent_four_leaf_squares
#print axioms Gap.ParW127.tent_scaled_square
#print axioms Gap.ParW127.witness_GG4
#print axioms Gap.ParW127.witness_on_leaves
#print axioms Gap.ParW127.witness_square
#print axioms Gap.ParW127.witness_corners
#print axioms Gap.ParW127.tent_GG4_affine
#print axioms Gap.ParW127.tentJac_det
#print axioms Gap.ParW127.tentJac_det_ne
#print axioms Gap.ParW127.witness_det
#print axioms Gap.ParW127.witness_unique
#print axioms Gap.ParW127.witness_perturbed_not_square
#print axioms Gap.ParW127.affine_no_levelData
#print axioms Gap.ParW127.no_levelData_diag
#print axioms Gap.ParW127.sq_no_levelData_diag
#print axioms Gap.ParW127.kap_eq_inv
#print axioms Gap.ParW127.kap_two_thirds
#print axioms Gap.ParW127.kap_mul
#print axioms Gap.ParW127.fsawA_scaling
#print axioms Gap.ParW127.tri4_small
#print axioms Gap.ParW127.tri4_abs_le
#print axioms Gap.ParW127.summable_faA
#print axioms Gap.ParW127.faA_scaling
#print axioms Gap.ParW127.saw_three
#print axioms Gap.ParW127.saw_affine
#print axioms Gap.ParW127.cellPt_succ
#print axioms Gap.ParW127.cellPt_sub
#print axioms Gap.ParW127.saw_cell_lower
#print axioms Gap.ParW127.fsaw_at_cell
#print axioms Gap.ParW127.fsaw_cell
#print axioms Gap.ParW127.fsaw_gridVar
#print axioms Gap.ParW127.cellPt_mono
#print axioms Gap.ParW127.cellPt_le
#print axioms Gap.ParW127.not_monotoneOn_of_cells
#print axioms Gap.ParW127.not_antitoneOn_of_cells
#print axioms Gap.ParW127.hinge_lip
#print axioms Gap.ParW127.fsaw_add_lip_nowhere_monotone
#print axioms Gap.ParW127.tangent_saw_nowhere_monotone
#print axioms Gap.ParW127.fsaw_shift
#print axioms Gap.ParW127.shift_lip
#print axioms Gap.ParW127.fsaw_local_nowhere_monotone
#print axioms Gap.ParW127.fsaw_zero_pt
#print axioms Gap.ParW127.fsaw_tangent_at_grid
#print axioms Gap.ParW127.shift_needs_grid
#print axioms Gap.ParW127.fsaw_zero_monotone
#print axioms Gap.ParW127.steep_pair

end Gap.ParW127
