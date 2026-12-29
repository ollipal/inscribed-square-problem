import Gap.ParW127

/-!
# ParW131: level data (ParW127) of functions with plateaus; monotone chord lengths; valleys

Paper: "Foliations of the plane without stable squares", Section 10: `locMinVals_countable` and `convexOn_of_local_midpoint` are steps of the theorem `theorem3` (ParW639). The other statements are not used by the theorems that the papers name.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Definitions reused: `Gap.ParW120.q`, `Tube`, `OppSign`, `Separated`; `Gap.ParW127.PhiE`, `IsLevelData`, `steep_pair`.

* (A) The ramp (slopes 0, σ, 0) and the plateau in a slope (σ, 0, σ) have no level data, for every `(e₁, e₂)`, every pair of tubes in `ℝ` and every range of `s`: `ramp_no_levelData`, `plat_no_levelData`. So affine functions, corners and logarithms (the list LD′) are not the only functions without level data. `FibreHeights F`: the height of a zero of `q_s − e` in a tube depends only on `e` and the signs at the ends of the tube, not on `s`; then there are no level data (`no_levelData_of_fibreHeights`).
* (B) The staircase with two treads has level data (`stair_isLevelData`).
* (C) `lemmaM`: conditions (C0)–(C4) that imply the hypotheses (P1)–(P3) of `steep_pair` (given `PoincareMiranda 3`).
* (D) `lemmaW_i`, `lemmaW_iii`: from oscillation to depth.
* (E) `lemmaTS`: a tent on a slope.
* (F) **`lemmaB`**: if every `D_e(t) = G(t + e) − G(t)` is monotone, `G` is convex or concave (`le_chord_of_local_midpoint`, `convexOn_of_local_midpoint`: the leftmost maximum of `G − chord`).
* (G) `thmH_b`: a uniform limit of functions with a uniform lower bound `g` for the oscillation, `g(θ)/θ → ∞`, is monotone on no subinterval.
* (H) `lemmaA`: `F` strictly increasing, `r` a continuous chord-length function of rise `e > 0` (`ChordLen`), neither monotone nor antitone on `[u, w]` ⟹ level data at `(e, e)`. `locMinVals_countable`: the values at local minima are countable.
* (I) `valley_of_square`: four points `P, P+v, P+v+Jv, P+Jv`, `v ≠ 0`, of a graph force `a < b < c` with `min (f a) (f c) − f b = c − a`; `no_square_of_NV`: a graph without such a valley has no square.
-/

namespace Gap.ParW131

open Set Filter Topology Gap.ParW105 Gap.ParW120 Gap.ParW127

noncomputable section

/-! ## (A) Ramp and plateau in a slope: no level data -/

/-- **Fibre heights**: for every rise `e` there are two heights `h₋, h₊` such that every zero `x` of
`q_s − e` in an interval `[lo, hi]` (any `s > 0`) has height `h₋` if `q_s − e` has the signs `(−, +)` at `(lo, hi)` and `h₊`
if it has `(+, −)`. -/
def FibreHeights (F : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, ∃ hm hp : ℝ, ∀ s > 0, ∀ lo x hi : ℝ, lo ≤ x → x ≤ hi → q F s x = e →
    (q F s lo < e → e < q F s hi → F x = hm) ∧ (e < q F s lo → q F s hi < e → F x = hp)

lemma continuousOn_q_tube {F : ℝ → ℝ} (hF : Continuous F) {g : ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn g S) :
    ContinuousOn (fun s => q F s (g s)) S := by
  unfold q
  exact (hF.comp_continuousOn (hg.add continuousOn_id)).sub (hF.comp_continuousOn hg)

/-- Along an admissible tube with `(S^e)`, the sign of `q_s − e` at the left end is the same for all tilts. -/
lemma sign_const {F : ℝ → ℝ} (hF : Continuous F) {T : Tube} {e s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) (hT : T.Admissible s₁ s₂)
    (hS : ∀ s ∈ Icc s₁ s₂, OppSign (q F s (T.lo s) - e) (q F s (T.hi s) - e)) :
    (∀ s ∈ Icc s₁ s₂, q F s (T.lo s) < e ∧ e < q F s (T.hi s)) ∨
      (∀ s ∈ Icc s₁ s₂, e < q F s (T.lo s) ∧ q F s (T.hi s) < e) := by
  have hc : ContinuousOn (fun s => q F s (T.lo s) - e) (Icc s₁ s₂) :=
    (continuousOn_q_tube hF hT.1).sub continuousOn_const
  have nz : ∀ s ∈ Icc s₁ s₂, q F s (T.lo s) - e ≠ 0 := fun s hs h0 => by
    rcases hS s hs with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith
  have h₁ : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h12⟩
  have ivt : ∀ s ∈ Icc s₁ s₂, ∀ u v : ℝ, u ∈ Icc s₁ s₂ → v ∈ Icc s₁ s₂ →
      q F u (T.lo u) - e < 0 → 0 < q F v (T.lo v) - e → False := by
    intro _ _ u v hu hv su sv
    obtain ⟨t, ht, ht0⟩ := isPreconnected_Icc.intermediate_value hu hv hc ⟨su.le, sv.le⟩
    exact nz t ht ht0
  rcases hS s₁ h₁ with ⟨a1, -⟩ | ⟨a1, -⟩
  · left; intro s hs
    rcases hS s hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨by linarith, by linarith⟩
    · exact (ivt s hs s₁ s h₁ hs a1 a).elim
  · right; intro s hs
    rcases hS s hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact (ivt s hs s s₁ hs h₁ a a1).elim
    · exact ⟨by linarith, by linarith⟩

/-- The fibre of `q_s − e` in an interval with opposite signs at the ends is non-empty (IVT). -/
lemma fibre_nonempty {F : ℝ → ℝ} (hF : Continuous F) {s e lo hi : ℝ} (hle : lo ≤ hi)
    (hop : OppSign (q F s lo - e) (q F s hi - e)) : ∃ x ∈ Icc lo hi, q F s x = e := by
  have hcq : Continuous fun x => q F s x - e := (continuous_q hF s).sub continuous_const
  rcases hop with ⟨u, v⟩ | ⟨u, v⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hle hcq.continuousOn ⟨u.le, v.le⟩
    exact ⟨x, hx, by simp only at hx0; linarith⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle hcq.continuousOn ⟨v.le, u.le⟩
    exact ⟨x, hx, by simp only at hx0; linarith⟩

/-- Under `FibreHeights`, the fibre of a tube with `(S^e)` has one height over the whole tilt range. -/
lemma tube_height {F : ℝ → ℝ} (hF : Continuous F) (hH : FibreHeights F) {T : Tube} {e s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    (hT : T.Admissible s₁ s₂)
    (hS : ∀ s ∈ Icc s₁ s₂, OppSign (q F s (T.lo s) - e) (q F s (T.hi s) - e)) :
    ∃ H : ℝ, ∀ s ∈ Icc s₁ s₂, ∀ x ∈ Icc (T.lo s) (T.hi s), q F s x = e → F x = H := by
  obtain ⟨hm, hp, hh⟩ := hH e
  rcases sign_const hF h12 hT hS with h | h
  · exact ⟨hm, fun s hs x hx hq => (hh s (hs₁.trans_le hs.1) _ x _ hx.1 hx.2 hq).1 (h s hs).1 (h s hs).2⟩
  · exact ⟨hp, fun s hs x hx hq => (hh s (hs₁.trans_le hs.1) _ x _ hx.1 hx.2 hq).2 (h s hs).1 (h s hs).2⟩

/-- **Fibre heights ⟹ no level data**, for every `(e₁, e₂)`, all tubes and all tilt ranges. -/
theorem no_levelData_of_fibreHeights {F : ℝ → ℝ} (hF : Continuous F) (hH : FibreHeights F)
    (A B : Tube) (e₁ e₂ s₁ s₂ : ℝ) : ¬ IsLevelData F A B e₁ e₂ s₁ s₂ := by
  rintro ⟨h1, h2, hA, hB, hSA, hSB, δ, hδ, hsep⟩
  obtain ⟨HA, hHA⟩ := tube_height hF hH h1 h2.le hA hSA
  obtain ⟨HB, hHB⟩ := tube_height hF hH h1 h2.le hB hSB
  have mem : ∀ s ∈ Icc s₁ s₂, HB - HA ∈ PhiE F A B e₁ e₂ s := by
    intro s hs
    obtain ⟨a, ha, hqa⟩ := fibre_nonempty hF (hA.2.2 s hs).le (hSA s hs)
    obtain ⟨b, hb, hqb⟩ := fibre_nonempty hF (hB.2.2 s hs).le (hSB s hs)
    exact ⟨a, ha, b, hb, hqa, hqb, by rw [hHA s hs a ha hqa, hHB s hs b hb hqb]⟩
  have m1 := mem s₁ ⟨le_rfl, h2.le⟩
  have m2 := mem s₂ ⟨h2.le, le_rfl⟩
  rcases hsep with h | h
  · have := h _ m1 _ m2; linarith
  · have := h _ m1 _ m2; linarith

/-- Scaling: `F ↦ σF` (`σ > 0`) preserves fibre heights (rise `e` for `σF` is rise `e/σ` for `F`). -/
theorem fibreHeights_smul {F : ℝ → ℝ} (hH : FibreHeights F) {σ : ℝ} (hσ : 0 < σ) :
    FibreHeights fun x => σ * F x := by
  intro e
  obtain ⟨hm, hp, hh⟩ := hH (e / σ)
  have key : ∀ s y, q (fun x => σ * F x) s y = σ * q F s y := fun s y => by simp only [q]; ring
  have lt : ∀ u, σ * u < e ↔ u < e / σ := fun u => by rw [lt_div_iff₀ hσ, mul_comm]
  have gt : ∀ u, e < σ * u ↔ e / σ < u := fun u => by rw [div_lt_iff₀ hσ, mul_comm]
  refine ⟨σ * hm, σ * hp, fun s hs lo x hi hlo hhi hq => ?_⟩
  rw [key] at hq
  have hq' : q F s x = e / σ := by rw [eq_div_iff hσ.ne', mul_comm]; exact hq
  obtain ⟨c1, c2⟩ := hh s hs lo x hi hlo hhi hq'
  simp only [key, lt, gt]
  exact ⟨fun a b => by rw [c1 a b], fun a b => by rw [c2 a b]⟩

/-- Translations `F(x − p) + k` preserve fibre heights. -/
theorem fibreHeights_shift {F : ℝ → ℝ} (hH : FibreHeights F) (p k : ℝ) :
    FibreHeights fun x => F (x - p) + k := by
  intro e
  obtain ⟨hm, hp, hh⟩ := hH e
  have key : ∀ s y, q (fun x => F (x - p) + k) s y = q F s (y - p) := fun s y => by
    simp only [q]; rw [show y + s - p = y - p + s by ring]; ring
  refine ⟨hm + k, hp + k, fun s hs lo x hi hlo hhi hq => ?_⟩
  rw [key] at hq
  obtain ⟨c1, c2⟩ := hh s hs (lo - p) (x - p) (hi - p) (by linarith) (by linarith) hq
  simp only [key]
  exact ⟨fun a b => by rw [c1 a b], fun a b => by rw [c2 a b]⟩

/-- The ramp of width `w` and slope 1: `0` for `x ≤ 0`, `x` on `[0, w]`, `w` for `x ≥ w`. -/
def ramp (w x : ℝ) : ℝ := max 0 (min x w)

/-- The plateau in a slope, slope 1: `x` for `x ≤ 0`, `0` on `[0, w]`, `x − w` for `x ≥ w`. -/
def plat (w x : ℝ) : ℝ := x - ramp w x

lemma continuous_ramp (w : ℝ) : Continuous (ramp w) := by unfold ramp; fun_prop
lemma continuous_plat (w : ℝ) : Continuous (plat w) := by unfold plat; exact continuous_id.sub (continuous_ramp w)

lemma ramp_of_nonpos {w x : ℝ} (hw : 0 ≤ w) (hx : x ≤ 0) : ramp w x = 0 := by
  unfold ramp; rw [max_eq_left]; exact (min_le_left _ _).trans hx
lemma ramp_of_ge {w x : ℝ} (hw : 0 ≤ w) (hx : w ≤ x) : ramp w x = w := by
  unfold ramp; rw [min_eq_right hx, max_eq_right hw]
lemma ramp_of_mem {w x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ w) : ramp w x = x := by
  unfold ramp; rw [min_eq_left h1, max_eq_right h0]
lemma ramp_nonneg (w x : ℝ) : 0 ≤ ramp w x := le_max_left _ _
lemma ramp_le {w x : ℝ} (hw : 0 ≤ w) : ramp w x ≤ w := max_le hw (min_le_right _ _)
lemma ramp_mono (w : ℝ) : Monotone (ramp w) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- `0 ≤ q_s ≤ w` for the ramp (`s ≥ 0`). -/
lemma ramp_q_bounds {w s y : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) : 0 ≤ q (ramp w) s y ∧ q (ramp w) s y ≤ w := by
  unfold q
  exact ⟨by linarith [ramp_mono w (show y ≤ y + s by linarith)], by linarith [ramp_le (x := y + s) hw, ramp_nonneg w y]⟩

/-- On `[0, ∞)` the ramp is concave, so `q_s` is non-increasing there. -/
lemma ramp_q_anti {w s y y' : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hy : 0 ≤ y) (hyy : y ≤ y') :
    q (ramp w) s y' ≤ q (ramp w) s y := by
  have e : ∀ x, 0 ≤ x → ramp w x = min x w := fun x hx => by unfold ramp; exact max_eq_right (le_min hx hw)
  unfold q
  rw [e y hy, e y' (by linarith), e (y + s) (by linarith), e (y' + s) (by linarith)]
  simp only [min_def]; split_ifs <;> linarith

/-- On `(−∞, w]` the ramp is convex, so `q_s` is non-decreasing on `(−∞, w − s]`. -/
lemma ramp_q_mono {w s y y' : ℝ} (hs : 0 ≤ s) (hyy : y ≤ y') (hy' : y' + s ≤ w) :
    q (ramp w) s y ≤ q (ramp w) s y' := by
  have e : ∀ x, x ≤ w → ramp w x = max 0 x := fun x hx => by unfold ramp; rw [min_eq_left hx]
  unfold q
  rw [e y (by linarith), e y' (by linarith), e (y + s) (by linarith), e (y' + s) hy']
  simp only [max_def]; split_ifs <;> linarith

/-- Ramp, pattern `(−, +)`: a zero `x` of `q_s − e` left of a point where `q_s > e` lies on the lower plateau. -/
lemma ramp_fibre_left {w s e x hi : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hx : x ≤ hi) (hq : q (ramp w) s x = e)
    (hhi : e < q (ramp w) s hi) : x ≤ 0 ∧ ramp w x = 0 ∧ ramp w (x + s) = e := by
  have x0 : x ≤ 0 := by
    by_contra h; push Not at h
    have := ramp_q_anti hw hs h.le hx; linarith
  have r0 := ramp_of_nonpos hw x0
  refine ⟨x0, r0, ?_⟩
  unfold q at hq; linarith

/-- Ramp, pattern `(+, −)`: a zero `x` of `q_s − e` right of a point where `q_s > e` has `x + s` on the upper plateau. -/
lemma ramp_fibre_right {w s e lo x : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hx : lo ≤ x) (hq : q (ramp w) s x = e)
    (hlo : e < q (ramp w) s lo) : w ≤ x + s ∧ ramp w (x + s) = w ∧ ramp w x = w - e := by
  have x1 : w ≤ x + s := by
    by_contra h; push Not at h
    have := ramp_q_mono hs hx h.le; linarith
  have r1 := ramp_of_ge hw x1
  refine ⟨x1, r1, ?_⟩
  unfold q at hq; linarith

/-- **The ramp has fibre heights**: `h₋ = 0`, `h₊ = w − e`. -/
theorem ramp_fibreHeights {w : ℝ} (hw : 0 ≤ w) : FibreHeights (ramp w) := by
  intro e
  refine ⟨0, w - e, fun s hs lo x hi hlo hhi hq => ⟨fun _ h2 => ?_, fun h1 _ => ?_⟩⟩
  · exact (ramp_fibre_left hw hs.le hhi hq h2).2.1
  · exact (ramp_fibre_right hw hs.le hlo hq h1).2.2

/-- For the plateau in a slope, `q_s = s − q_s(ramp)`. -/
lemma plat_q (w s y : ℝ) : q (plat w) s y = s - q (ramp w) s y := by unfold q plat; ring

/-- **The plateau in a slope has fibre heights**: `h₋ = 0` (the zero lies on the plateau), `h₊ = −e` (its right end does). -/
theorem plat_fibreHeights {w : ℝ} (hw : 0 < w) : FibreHeights (plat w) := by
  intro e
  refine ⟨0, -e, fun s hs lo x hi hlo hhi hq => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · -- pattern `(−,+)` for `plat` is `(+,−)` for the ramp at rise `s − e`
    rw [plat_q] at hq h1 h2
    have hq' : q (ramp w) s x = s - e := by linarith
    obtain ⟨-, -, r⟩ := ramp_fibre_right hw.le hs.le hlo hq' (by linarith)
    have b1 := (ramp_q_bounds (y := lo) hw.le hs.le).2
    have b2 := (ramp_q_bounds (y := hi) hw.le hs.le).1
    -- `0 < ramp x < w`, so `ramp x = x`
    have p0 : 0 < ramp w x := by linarith
    have p1 : ramp w x < w := by linarith
    have hx0 : 0 ≤ x := by
      by_contra h; push Not at h; rw [ramp_of_nonpos hw.le h.le] at p0; exact lt_irrefl _ p0
    have hx1 : x ≤ w := by
      by_contra h; push Not at h; rw [ramp_of_ge hw.le h.le] at p1; exact lt_irrefl _ p1
    unfold plat; rw [ramp_of_mem hx0 hx1, sub_self]
  · rw [plat_q] at hq h1 h2
    have hq' : q (ramp w) s x = s - e := by linarith
    obtain ⟨x0, r0, r⟩ := ramp_fibre_left hw.le hs.le hhi hq' (by linarith)
    have b1 := (ramp_q_bounds (y := lo) hw.le hs.le).1
    have b2 := (ramp_q_bounds (y := hi) hw.le hs.le).2
    have p0 : 0 < ramp w (x + s) := by linarith
    have p1 : ramp w (x + s) < w := by linarith
    have hx0 : 0 ≤ x + s := by
      by_contra h; push Not at h; rw [ramp_of_nonpos hw.le h.le] at p0; exact lt_irrefl _ p0
    have hx1 : x + s ≤ w := by
      by_contra h; push Not at h; rw [ramp_of_ge hw.le h.le] at p1; exact lt_irrefl _ p1
    rw [ramp_of_mem hx0 hx1] at r
    unfold plat; rw [r0]; linarith

/-- **The ramp (slopes 0, σ, 0) has no level data** — `σ·ramp_w(x − p) + k`, `σ > 0`, `w ≥ 0`, any `(e₁, e₂)`,
any tubes in `ℝ`, any tilt range. -/
theorem ramp_no_levelData {σ w : ℝ} (hσ : 0 < σ) (hw : 0 ≤ w) (p k : ℝ) (A B : Tube) (e₁ e₂ s₁ s₂ : ℝ) :
    ¬ IsLevelData (fun x => σ * ramp w (x - p) + k) A B e₁ e₂ s₁ s₂ := by
  refine no_levelData_of_fibreHeights (by have := continuous_ramp w; fun_prop)
    (fibreHeights_shift (F := fun x => σ * ramp w x) (fibreHeights_smul (ramp_fibreHeights hw) hσ) p k) A B e₁ e₂ s₁ s₂

/-- **The plateau in a slope (σ, 0, σ) has no level data** (`σ > 0`, `w > 0`). -/
theorem plat_no_levelData {σ w : ℝ} (hσ : 0 < σ) (hw : 0 < w) (p k : ℝ) (A B : Tube) (e₁ e₂ s₁ s₂ : ℝ) :
    ¬ IsLevelData (fun x => σ * plat w (x - p) + k) A B e₁ e₂ s₁ s₂ := by
  refine no_levelData_of_fibreHeights (by have := continuous_plat w; fun_prop)
    (fibreHeights_shift (F := fun x => σ * plat w x) (fibreHeights_smul (plat_fibreHeights hw) hσ) p k) A B e₁ e₂ s₁ s₂

/-- `F` is affine on `[u, v]`. -/
def IsAffineOn (F : ℝ → ℝ) (u v : ℝ) : Prop := ∃ a b : ℝ, ∀ x ∈ Icc u v, F x = a * x + b

/-- `F` is a corner on `[u, v]` (two affine pieces meeting at `p`; any slopes, `p` anywhere). -/
def IsCornerOn (F : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ p a₁ b₁ a₂ b₂ : ℝ, ∀ x ∈ Icc u v, (x ≤ p → F x = a₁ * x + b₁) ∧ (p ≤ x → F x = a₂ * x + b₂)

/-- `F = κ log|x − p| + c` on `[u, v]` with `p ∉ [u, v]` (any `κ`, including `0`). -/
def IsLogOn (F : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ κ p c : ℝ, p ∉ Icc u v ∧ ∀ x ∈ Icc u v, F x = κ * Real.log |x - p| + c

/-- A logarithm taking one value at two points of the window is constant there. -/
lemma log_const_of_eq {F : ℝ → ℝ} {u v x₁ x₂ : ℝ} (h : IsLogOn F u v) (h1 : x₁ ∈ Icc u v) (h2 : x₂ ∈ Icc u v)
    (h12 : x₁ < x₂) (heq : F x₁ = F x₂) : ∀ x ∈ Icc u v, F x = F x₁ := by
  obtain ⟨κ, p, c, hp, hF⟩ := h
  have ne : |x₁ - p| ≠ |x₂ - p| := by
    intro habs
    have : p < u ∨ v < p := by
      by_contra hc; push Not at hc; exact hp ⟨hc.1, hc.2⟩
    rcases this with hpu | hpv
    · rw [abs_of_pos (by linarith [h1.1]), abs_of_pos (by linarith [h2.1])] at habs; linarith
    · rw [abs_of_neg (by linarith [h1.2]), abs_of_neg (by linarith [h2.2])] at habs; linarith
  have pos : ∀ x ∈ Icc u v, 0 < |x - p| := fun x hx => abs_pos.2 (sub_ne_zero.2 fun e => hp (e ▸ hx))
  have lne : Real.log |x₁ - p| ≠ Real.log |x₂ - p| := fun e =>
    ne (Real.log_injOn_pos (Set.mem_Ioi.2 (pos _ h1)) (Set.mem_Ioi.2 (pos _ h2)) e)
  rw [hF _ h1, hF _ h2] at heq
  have hκ : κ = 0 := by
    have : κ * (Real.log |x₁ - p| - Real.log |x₂ - p|) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) lne
  intro x hx; rw [hF _ hx, hF _ h1, hκ]; ring

/-- **Known answer: the ramp is not in the list of LD′** — on `[−1, w + 1]` it is neither affine, nor a corner, nor a
logarithm (and it has no level data, `ramp_no_levelData`). -/
theorem ramp_not_in_LD' {w : ℝ} (hw : 0 < w) :
    ¬ IsAffineOn (ramp w) (-1) (w + 1) ∧ ¬ IsCornerOn (ramp w) (-1) (w + 1) ∧ ¬ IsLogOn (ramp w) (-1) (w + 1) := by
  have m : ∀ x, -1 ≤ x → x ≤ w + 1 → x ∈ Icc (-1 : ℝ) (w + 1) := fun x h1 h2 => ⟨h1, h2⟩
  have r1 : ramp w (-1) = 0 := ramp_of_nonpos hw.le (by norm_num)
  have r0 : ramp w 0 = 0 := ramp_of_nonpos hw.le le_rfl
  have rw' : ramp w w = w := ramp_of_ge hw.le le_rfl
  have rw1 : ramp w (w + 1) = w := ramp_of_ge hw.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, h⟩
    have e1 := h (-1) (m _ le_rfl (by linarith)); have e2 := h 0 (m _ (by norm_num) (by linarith))
    have e3 := h w (m _ (by linarith) (by linarith))
    rw [r1] at e1; rw [r0] at e2; rw [rw'] at e3
    have : a = 0 := by linarith
    rw [this] at e3; linarith
  · rintro ⟨p, a₁, b₁, a₂, b₂, h⟩
    rcases le_or_gt p 0 with hp | hp
    · have e1 := (h 0 (m _ (by norm_num) (by linarith))).2 hp
      have e2 := (h w (m _ (by linarith) (by linarith))).2 (by linarith)
      have e3 := (h (w + 1) (m _ (by linarith) le_rfl)).2 (by linarith)
      rw [r0] at e1; rw [rw'] at e2; rw [rw1] at e3
      have hb : b₂ = 0 := by linarith
      rw [hb] at e2 e3
      have : a₂ * 1 = 0 := by linarith
      have ha : a₂ = 0 := by linarith
      rw [ha] at e2; linarith
    · have hpw : min p w ≤ p := min_le_left _ _
      have e1 := (h (-1) (m _ le_rfl (by linarith))).1 (by linarith)
      have e2 := (h 0 (m _ (by norm_num) (by linarith))).1 hp.le
      have hq0 : 0 < min p w := lt_min hp hw
      have e3 := (h (min p w) (m _ (by linarith) (by linarith [min_le_right p w]))).1 hpw
      rw [r1] at e1; rw [r0] at e2
      rw [ramp_of_mem hq0.le (min_le_right _ _)] at e3
      have hb : b₁ = 0 := by linarith
      have ha : a₁ = 0 := by linarith
      rw [ha, hb] at e3; linarith
  · intro hl
    have := log_const_of_eq hl (m _ le_rfl (by linarith)) (m 0 (by norm_num) (by linarith)) (by norm_num)
      (by rw [r1, r0]) w (m _ (by linarith) (by linarith))
    rw [rw', r1] at this; linarith

/-- **Known answer: the plateau in a slope is not in the list of LD′** on `[−1, w + 1]`. -/
theorem plat_not_in_LD' {w : ℝ} (hw : 0 < w) :
    ¬ IsAffineOn (plat w) (-1) (w + 1) ∧ ¬ IsCornerOn (plat w) (-1) (w + 1) ∧ ¬ IsLogOn (plat w) (-1) (w + 1) := by
  have m : ∀ x, -1 ≤ x → x ≤ w + 1 → x ∈ Icc (-1 : ℝ) (w + 1) := fun x h1 h2 => ⟨h1, h2⟩
  have r1 : plat w (-1) = -1 := by unfold plat; rw [ramp_of_nonpos hw.le (by norm_num)]; ring
  have r0 : plat w 0 = 0 := by unfold plat; rw [ramp_of_nonpos hw.le le_rfl]; ring
  have rw' : plat w w = 0 := by unfold plat; rw [ramp_of_ge hw.le le_rfl]; ring
  have rw1 : plat w (w + 1) = 1 := by unfold plat; rw [ramp_of_ge hw.le (by linarith)]; ring
  have rmid : ∀ x, 0 ≤ x → x ≤ w → plat w x = 0 := fun x h0 h1 => by unfold plat; rw [ramp_of_mem h0 h1]; ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, h⟩
    have e1 := h (-1) (m _ le_rfl (by linarith)); have e2 := h 0 (m _ (by norm_num) (by linarith))
    have e3 := h w (m _ (by linarith) (by linarith))
    rw [r1] at e1; rw [r0] at e2; rw [rw'] at e3
    have hb : b = 0 := by linarith
    rw [hb] at e3
    have : a * w = 0 := by linarith
    rcases mul_eq_zero.1 this with ha | ha
    · rw [ha, hb] at e1; linarith
    · linarith
  · rintro ⟨p, a₁, b₁, a₂, b₂, h⟩
    rcases le_or_gt p 0 with hp | hp
    · have e1 := (h 0 (m _ (by norm_num) (by linarith))).2 hp
      have e2 := (h w (m _ (by linarith) (by linarith))).2 (by linarith)
      have e3 := (h (w + 1) (m _ (by linarith) le_rfl)).2 (by linarith)
      rw [r0] at e1; rw [rw'] at e2; rw [rw1] at e3
      have hb : b₂ = 0 := by linarith
      rw [hb] at e2 e3
      have : a₂ * w = 0 := by linarith
      rcases mul_eq_zero.1 this with ha | ha
      · rw [ha] at e3; linarith
      · linarith
    · have hq0 : 0 < min p w := lt_min hp hw
      have e1 := (h (-1) (m _ le_rfl (by linarith))).1 (by linarith)
      have e2 := (h 0 (m _ (by norm_num) (by linarith))).1 hp.le
      have e3 := (h (min p w) (m _ (by linarith) (by linarith [min_le_right p w]))).1 (min_le_left _ _)
      rw [r1] at e1; rw [r0] at e2; rw [rmid _ hq0.le (min_le_right _ _)] at e3
      have hb : b₁ = 0 := by linarith
      rw [hb] at e3
      have : a₁ * min p w = 0 := by linarith
      rcases mul_eq_zero.1 this with ha | ha
      · rw [ha, hb] at e1; linarith
      · linarith
  · intro hl
    have := log_const_of_eq hl (m 0 (by norm_num) (by linarith)) (m w (by linarith) (by linarith)) hw
      (by rw [r0, rw']) (-1) (m _ le_rfl (by linarith))
    rw [r1, r0] at this; linarith

/-- Known answer (exact fibres at `w = 1`, `s = 1/2`, `e = 1/4`): the zeros of `q_s − e` are `a₁ = e − s = −1/4`
(height 0) and `a₂ = w − e = 3/4` (height `3/4 = w − e`). -/
theorem ramp_known : q (ramp 1) (1 / 2) (-1 / 4) = 1 / 4 ∧ q (ramp 1) (1 / 2) (3 / 4) = 1 / 4 ∧
    ramp 1 (-1 / 4) = 0 ∧ ramp 1 (3 / 4) = 3 / 4 := by
  unfold q ramp; norm_num [max_def, min_def]

/-- **Negative case: `FibreHeights` fails for the symmetric tent of ParW127** (it has level data, `tent_isLevelData`):
by `no_levelData_of_fibreHeights`, any `F` with level data violates `FibreHeights`. -/
theorem not_fibreHeights_of_levelData {F : ℝ → ℝ} (hF : Continuous F) {A B : Tube} {e₁ e₂ s₁ s₂ : ℝ}
    (h : IsLevelData F A B e₁ e₂ s₁ s₂) : ¬ FibreHeights F := fun hH =>
  no_levelData_of_fibreHeights hF hH A B e₁ e₂ s₁ s₂ h

/-! ## (B) The two-tread staircase has level data -/

/-- The staircase: `x` (`x ≤ 0`), `0` on `[0, 1]`, `x − 1` on `[1, 2]`, `1` on `[2, 3]`, `x − 2` (`x ≥ 3`). -/
def stair (x : ℝ) : ℝ := x - ramp 1 x - ramp 1 (x - 2)

lemma continuous_stair : Continuous stair := by
  unfold stair; have := continuous_ramp 1; fun_prop

lemma stair_p0 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : stair x = 0 := by
  unfold stair; rw [ramp_of_mem h0 h1, ramp_of_nonpos zero_le_one (by linarith)]; ring
lemma stair_p1 {x : ℝ} (h0 : 1 ≤ x) (h1 : x ≤ 2) : stair x = x - 1 := by
  unfold stair; rw [ramp_of_ge zero_le_one h0, ramp_of_nonpos zero_le_one (by linarith)]; ring
lemma stair_p2 {x : ℝ} (h0 : 2 ≤ x) (h1 : x ≤ 3) : stair x = 1 := by
  unfold stair; rw [ramp_of_ge zero_le_one (by linarith), ramp_of_mem (by linarith) (by linarith)]; ring
lemma stair_p3 {x : ℝ} (h0 : 3 ≤ x) : stair x = x - 2 := by
  unfold stair; rw [ramp_of_ge zero_le_one (by linarith), ramp_of_ge zero_le_one (by linarith)]; ring

/-- Values of `stair` on `[1/2, 5/2]` (three pieces) and on `[5/2, 6]` (two pieces), as a disjunction. -/
lemma stair_left {a : ℝ} (h1 : 1 / 2 ≤ a) (h2 : a ≤ 5 / 2) :
    (a ≤ 1 ∧ stair a = 0) ∨ (1 ≤ a ∧ a ≤ 2 ∧ stair a = a - 1) ∨ (2 ≤ a ∧ stair a = 1) := by
  rcases le_total a 1 with h | h
  · exact Or.inl ⟨h, stair_p0 (by linarith) h⟩
  rcases le_total a 2 with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', stair_p1 h h'⟩)
  · exact Or.inr (Or.inr ⟨h', stair_p2 h' (by linarith)⟩)

lemma stair_right {x : ℝ} (h1 : 2 ≤ x) : (x ≤ 3 ∧ stair x = 1) ∨ (3 ≤ x ∧ stair x = x - 2) := by
  rcases le_total x 3 with h | h
  · exact Or.inl ⟨h, stair_p2 h1 h⟩
  · exact Or.inr ⟨h, stair_p3 h⟩

def stA : Tube := ⟨fun _ => 1 / 2, fun _ => 5 / 2⟩
def stB : Tube := ⟨fun _ => 11 / 20, fun _ => 17 / 20⟩

/-- At `s = 12/5` every zero of `q_s − 3/2` in `[1/2, 5/2]` lies on the upper tread (height 1). -/
lemma stair_fibreA_s1 {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) (5 / 2)) (hq : q stair (12 / 5) a = 3 / 2) : stair a = 1 := by
  obtain ⟨h1, h2⟩ := ha
  unfold q at hq
  rcases stair_left h1 h2 with ⟨c1, e1⟩ | ⟨c1, c2, e1⟩ | ⟨c1, e1⟩ <;>
    rcases stair_right (x := a + 12 / 5) (by linarith) with ⟨d1, f1⟩ | ⟨d1, f1⟩ <;>
    rw [e1, f1] at hq <;> first | exact e1 | (exfalso; linarith)

/-- At `s = 13/5` every zero of `q_s − 3/2` in `[1/2, 5/2]` lies on the lower tread (height 0). -/
lemma stair_fibreA_s2 {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) (5 / 2)) (hq : q stair (13 / 5) a = 3 / 2) : stair a = 0 := by
  obtain ⟨h1, h2⟩ := ha
  unfold q at hq
  rcases stair_left h1 h2 with ⟨c1, e1⟩ | ⟨c1, c2, e1⟩ | ⟨c1, e1⟩ <;>
    rcases stair_right (x := a + 13 / 5) (by linarith) with ⟨d1, f1⟩ | ⟨d1, f1⟩ <;>
    rw [e1, f1] at hq <;> first | exact e1 | (exfalso; linarith)

lemma stair_B_zero {b : ℝ} (hb : b ∈ Icc (11 / 20 : ℝ) (17 / 20)) : stair b = 0 :=
  stair_p0 (by linarith [hb.1]) (by linarith [hb.2])

/-- **The two-tread staircase has level data** at `(e₁, e₂) = (3/2, 6/5)`, tubes `[1/2, 5/2]`, `[11/20, 17/20]`,
tilts `[12/5, 13/5]`: `Φ(12/5) = {−1}`, `Φ(13/5) = {0}` (the fibre jumps from the upper to the lower tread). All risers have
slope 1: a monotone function whose non-constant pieces share one slope can have level data. -/
theorem stair_isLevelData : IsLevelData stair stA stB (3 / 2) (6 / 5) (12 / 5) (13 / 5) := by
  refine ⟨by norm_num, by norm_num, ⟨continuousOn_const, continuousOn_const, fun _ _ => by norm_num [stA]⟩,
    ⟨continuousOn_const, continuousOn_const, fun _ _ => by norm_num [stB]⟩, ?_, ?_, ?_⟩
  · rintro s ⟨hs1, hs2⟩
    left
    simp only [stA, q]
    rw [stair_p0 (x := 1 / 2) (by norm_num) (by norm_num), stair_p2 (x := 5 / 2) (by norm_num) (by norm_num)]
    rcases stair_right (x := 1 / 2 + s) (by linarith) with ⟨d1, f1⟩ | ⟨d1, f1⟩ <;>
      rcases stair_right (x := 5 / 2 + s) (by linarith) with ⟨d2, f2⟩ | ⟨d2, f2⟩ <;>
      rw [f1, f2] <;> constructor <;> linarith
  · rintro s ⟨hs1, hs2⟩
    left
    simp only [stB, q]
    rw [stair_p0 (x := 11 / 20) (by norm_num) (by norm_num), stair_p0 (x := 17 / 20) (by norm_num) (by norm_num)]
    rcases stair_right (x := 11 / 20 + s) (by linarith) with ⟨d1, f1⟩ | ⟨d1, f1⟩ <;>
      rcases stair_right (x := 17 / 20 + s) (by linarith) with ⟨d2, f2⟩ | ⟨d2, f2⟩ <;>
      rw [f1, f2] <;> constructor <;> linarith
  · refine ⟨1, one_pos, Or.inl ?_⟩
    rintro x ⟨a, ha, b, hb, hqa, -, rfl⟩ y ⟨a', ha', b', hb', hqa', -, rfl⟩
    simp only [stA, stB] at ha hb ha' hb'
    rw [stair_B_zero hb, stair_B_zero hb', stair_fibreA_s1 ha hqa, stair_fibreA_s2 ha' hqa']
    norm_num

/-- Hence the staircase violates `FibreHeights` (negative control for part (A)). -/
theorem stair_not_fibreHeights : ¬ FibreHeights stair :=
  not_fibreHeights_of_levelData continuous_stair stair_isLevelData

/-- Known answer: the staircase values (the two treads at heights 0 and 1). -/
theorem stair_known : stair (-1) = -1 ∧ stair (1 / 2) = 0 ∧ stair (3 / 2) = 1 / 2 ∧ stair (5 / 2) = 1 ∧ stair 4 = 2 := by
  refine ⟨?_, stair_p0 (by norm_num) (by norm_num), ?_, stair_p2 (by norm_num) (by norm_num), ?_⟩
  · unfold stair; rw [ramp_of_nonpos zero_le_one (by norm_num), ramp_of_nonpos zero_le_one (by norm_num)]; ring
  · rw [stair_p1 (by norm_num) (by norm_num)]; norm_num
  · rw [stair_p3 (by norm_num)]; norm_num

/-! ## (C) Lemma M: the margin conditions (C0)–(C4) give (P1)–(P3) of the steep pair -/

/-- **Lemma M**, given the named `PoincareMiranda 3` (through `ParW127.steep_pair`). Setting of
`steep_pair`: `ph < qh ≤ x ≤ y`, `f = h` at `ph, qh`, `f ≥ h` on `[ph, qh]`, `f x = f y = c`. The first-passage widths
enter only through what the proof uses: `f ≤ c + 2δ` on `[x − σA, x]` and on `[y, y + σB]`, `f ≤ h + 4δ` on
`[ph, ph + τL]` and on `[qh − τR, qh]`; `σ = max σA σB > 0`, `τ = max τL τR > 0`; `s₁ = d + σ`, `s₂ = ω − τ`,
`Λ = x − ph`. Then (C0)–(C4) and `h ≥ c + 3δ` give an inscribed square with corners over `a, a + s, b + s, b`. -/
theorem lemmaM (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f)
    {c h δ ph qh x y σA σB τL τR : ℝ} (hδ : 0 < δ)
    (hpq : ph < qh) (hqx : qh ≤ x) (hxy : x ≤ y)
    (hfp : f ph = h) (hfq : f qh = h) (hge : ∀ t ∈ Icc ph qh, h ≤ f t) (hfx : f x = c) (hfy : f y = c)
    (hσ : 0 < max σA σB) (hτ : 0 < max τL τR)
    (hσA : ∀ t ∈ Icc (x - σA) x, f t ≤ c + 2 * δ) (hσB : ∀ t ∈ Icc y (y + σB), f t ≤ c + 2 * δ)
    (hτL : ∀ t ∈ Icc ph (ph + τL), f t ≤ h + 4 * δ) (hτR : ∀ t ∈ Icc (qh - τR) qh, f t ≤ h + 4 * δ)
    (hh : c + 3 * δ ≤ h)
    (C0 : 2 * (x - ph) ≤ δ)
    (C1 : (y - x) + max σA σB < (qh - ph) - max τL τR)
    (C2a : ∀ t ∈ Icc (x - ((qh - ph) - max τL τR - (y - x))) (x - max σA σB), c + δ < f t)
    (C2b : ∀ t ∈ Icc (y + max σA σB) (y + ((qh - ph) - max τL τR - (y - x))), c + δ < f t)
    (C3 : ∀ t ∈ Icc (ph + min ((y - x) + max σA σB) (max τL τR)) (qh - min ((y - x) + max σA σB) (max τL τR)),
      h + δ < f t)
    (C4 : ∀ b ∈ Icc (y - ((qh - ph) - max τL τR)) x,
      h + 6 * δ ≤ max (f b) (f (b + ((qh - ph) - max τL τR)))) :
    ∃ a b s, s ∈ Ioo ((y - x) + max σA σB) ((qh - ph) - max τL τR) ∧ a ∈ Ioo ph (qh - s) ∧ b ∈ Ioo (y - s) x ∧
      GG f a b s = ![0, 0, 0] := by
  set σ := max σA σB with hσd
  set τ := max τL τR with hτd
  set s₁ := (y - x) + σ with hs₁
  set s₂ := (qh - ph) - τ with hs₂
  have hΛ : 0 < x - ph := by linarith
  have hs2Λ : s₂ ≤ x - ph := by rw [hs₂]; linarith
  have hmin : min s₁ τ ≤ s₁ := min_le_left _ _
  have hmin' : min s₁ τ ≤ τ := min_le_right _ _
  refine steep_pair hPM hf (c := c) (h := h) (hiB1 := c + 2 * δ) (hiA2 := h + 4 * δ) (loB2 := h + 6 * δ)
    hpq hqx hxy (by rw [hs₁]; linarith) C1 (by rw [hs₂]; linarith) hfp hfq hge hfx hfy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht; have := C2a t ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith
  · intro t ht; have := C2b t ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith
  · intro t ht; have := C3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith
  · intro t ht; have := C3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith
  · -- (P2): the end lying in the slow rim
    intro b hb
    rcases le_total σA σB with hAB | hAB
    · have e : σ = σB := max_eq_right hAB
      have := hσB (b + s₁) ⟨by linarith [hb.1], by linarith [hb.2]⟩
      exact (min_le_right _ _).trans this
    · have e : σ = σA := max_eq_left hAB
      have := hσA b ⟨by linarith [hb.1], hb.2⟩
      exact (min_le_left _ _).trans this
  · have : 0 < s₁ := by rw [hs₁]; linarith
    linarith
  · intro a ha
    rcases le_total τL τR with hLR | hLR
    · have e : τ = τR := max_eq_right hLR
      have := hτR (a + s₂) ⟨by linarith [ha.1], by linarith [ha.2]⟩
      exact (min_le_right _ _).trans this
    · have e : τ = τL := max_eq_left hLR
      have := hτL a ⟨ha.1, by linarith [ha.2]⟩
      exact (min_le_left _ _).trans this
  · exact C4
  · linarith

/-! ## (D) Lemma W (i), (iii) -/

/-- **Lemma W (i)**: if `f = M` at `a < a'` and `f < M` on `(a, a')`, every oscillation bound over `[a, a']` is a depth bound:
`f u₁ − f u₂ ≥ m` for some `u₁, u₂ ∈ [a, a']` gives `M − f u₂ ≥ m`. -/
theorem lemmaW_i {f : ℝ → ℝ} {M a a' m : ℝ} (hle : ∀ t ∈ Icc a a', f t ≤ M)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc a a') (hosc : m ≤ f u₁ - f u₂) : m ≤ M - f u₂ := by
  have := hle u₁ hu₁; linarith

/-- **Lemma W (iii)**: if `f` is `δ`-decreasing on `[v, v + τ₀]` (no reverse move of size `≥ δ`) and its oscillation there is
`≥ 4δ` (attained at `u₁, u₂`), then `f(v) − f(v + τ₀) > 2δ`. -/
theorem lemmaW_iii {f : ℝ → ℝ} {v τ₀ δ u₁ u₂ : ℝ} (hδ : 0 < δ)
    (hmono : ∀ t ∈ Icc v (v + τ₀), ∀ t' ∈ Icc v (v + τ₀), t < t' → f t' - f t < δ)
    (hu₁ : u₁ ∈ Icc v (v + τ₀)) (hu₂ : u₂ ∈ Icc v (v + τ₀)) (hosc : 4 * δ ≤ f u₁ - f u₂) :
    2 * δ < f v - f (v + τ₀) := by
  have hv : v ∈ Icc v (v + τ₀) := ⟨le_rfl, hu₁.1.trans hu₁.2⟩
  have hw : v + τ₀ ∈ Icc v (v + τ₀) := ⟨hu₁.1.trans hu₁.2, le_rfl⟩
  have h12 : u₁ < u₂ := by
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with hlt | heq
    · have := hmono u₂ hu₂ u₁ hu₁ hlt; linarith
    · rw [heq] at hosc; linarith
  have a1 : f u₁ - f v < δ := by
    rcases hu₁.1.lt_or_eq with hlt | heq
    · exact hmono v hv u₁ hu₁ hlt
    · rw [← heq]; linarith
  have a2 : f (v + τ₀) - f u₂ < δ := by
    rcases hu₂.2.lt_or_eq with hlt | heq
    · exact hmono u₂ hu₂ _ hw hlt
    · rw [heq]; linarith
  linarith

/-- Negative case for Lemma W (iii): without `δ`-monotonicity the end values can agree (the tent `1 − |2t − 1|` on
`[0, 1]` has oscillation `1 = 4·(1/4)` and `f 0 = f 1`). -/
theorem lemmaW_iii_needs_mono :
    let f : ℝ → ℝ := fun t => 1 - |2 * t - 1|
    4 * (1 / 4 : ℝ) ≤ f (1 / 2) - f 0 ∧ f 0 - f 1 = 0 := by
  norm_num [abs_of_pos]

/-! ## (E) Lemma TS: the tent on a slope, limit statement -/

/-- The tent of height 1 on `[0, 1]`. -/
def tent1 (t : ℝ) : ℝ := max 0 (1 - |2 * t - 1|)

/-- The tent on a slope `F_ρ = ρξ + T(ξ)`. -/
def Frho (ρ t : ℝ) : ℝ := ρ * t + tent1 t

lemma tent1_left {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : tent1 t = 2 * t := by
  unfold tent1; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
lemma tent1_right {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) : tent1 t = 2 - 2 * t := by
  unfold tent1; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
lemma tent1_neg {t : ℝ} (h : t ≤ 0) : tent1 t = 0 := by
  unfold tent1; rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
lemma tent1_big {t : ℝ} (h : 1 ≤ t) : tent1 t = 0 := by
  unfold tent1; rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

/-- **Lemma TS, limit statement.** For `0 < ρ < 2`, `0 < ε`, `16ε ≤ 2 − ρ` and the level `c = ρ(1 + ε)`, on the
window `[−1, 3]` the set `{F_ρ > c}` has the exact component `A = (c/(2+ρ), (2−c)/(2−ρ))` and the component
`B = (1 + ε, 3]` (`c/ρ = 1 + ε`), with `F_ρ < c` before `A` and between `A` and `B`; the gap is `d = 2ε/(2 − ρ)` and
**(ZP)** holds: `d < |A| < d + |B|`. -/
theorem lemmaTS {ρ ε : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 2) (hε : 0 < ε) (hεs : 16 * ε ≤ 2 - ρ) :
    let c := ρ * (1 + ε)
    let aA := c / (2 + ρ)
    let bA := (2 - c) / (2 - ρ)
    (0 < aA ∧ aA < 1 / 2 ∧ 1 / 2 < bA ∧ bA < 1 ∧ 1 + ε < 3) ∧
    (Frho ρ aA = c ∧ Frho ρ bA = c ∧ Frho ρ (1 + ε) = c) ∧
    (∀ t ∈ Ico (-1) aA, Frho ρ t < c) ∧ (∀ t ∈ Ioo aA bA, c < Frho ρ t) ∧
    (∀ t ∈ Ioo bA (1 + ε), Frho ρ t < c) ∧ (∀ t ∈ Ioc (1 + ε) 3, c < Frho ρ t) ∧
    ((1 + ε) - bA = 2 * ε / (2 - ρ) ∧ (1 + ε) - bA < bA - aA ∧ bA - aA < (1 + ε) - bA + (3 - (1 + ε))) := by
  intro c aA bA
  have h2p : 0 < 2 + ρ := by linarith
  have h2m : 0 < 2 - ρ := by linarith
  have hρε : ρ * ε < (2 - ρ) / 8 := by nlinarith
  have hc : 0 < c := by positivity
  have ha : (2 + ρ) * aA = c := by simp only [aA]; field_simp
  have hb : (2 - ρ) * bA = 2 - c := by simp only [bA]; field_simp
  have cpeak : c < 1 + ρ / 2 := by simp only [c]; nlinarith
  have aApos : 0 < aA := by positivity
  have aAh : aA < 1 / 2 := by nlinarith
  have bAh : 1 / 2 < bA := by nlinarith
  have bA1 : bA < 1 := by nlinarith
  have hε3 : 1 + ε < 3 := by linarith
  refine ⟨⟨aApos, aAh, bAh, bA1, hε3⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Frho; rw [tent1_left aApos.le aAh.le]; linarith
  · unfold Frho; rw [tent1_right bAh.le bA1.le]; linarith
  · unfold Frho; rw [tent1_big (by linarith)]; simp only [c, add_zero]
  · rintro t ⟨h1, h2⟩
    unfold Frho
    rcases le_total t 0 with h | h
    · rw [tent1_neg h]; nlinarith
    · rw [tent1_left h (by linarith)]; nlinarith
  · rintro t ⟨h1, h2⟩
    unfold Frho
    rcases le_total t (1 / 2) with h | h
    · rw [tent1_left (by linarith) h]; nlinarith
    · rw [tent1_right h (by linarith)]; nlinarith
  · rintro t ⟨h1, h2⟩
    unfold Frho
    rcases le_total t 1 with h | h
    · rw [tent1_right (by linarith) h]; nlinarith
    · rw [tent1_big h]; simp only [c]; nlinarith
  · rintro t ⟨h1, h2⟩
    unfold Frho; rw [tent1_big (by linarith)]; simp only [c]; nlinarith
  · have hd : (1 + ε) - bA = 2 * ε / (2 - ρ) := by
      simp only [bA, c]; field_simp; ring
    refine ⟨hd, ?_, ?_⟩
    · -- `|A| − d = 1 − ε(2+ρ)/(2−ρ) − ρ(1+ε)/(2+ρ) > 0`
      have e1 : (2 - ρ) * ((1 + ε) - bA) = 2 * ε := by rw [hd]; field_simp
      nlinarith
    · nlinarith

/-- **Negative case**: one tent on flat ground; for `0 < c < 1` the level set `{F_0 > c}`
has no second component in the window: `F_0 < c` on `[1, 3]`. -/
theorem lemmaTS_rho_zero {c : ℝ} (hc : 0 < c) : ∀ t ∈ Icc (1 : ℝ) 3, Frho 0 t < c := by
  rintro t ⟨h1, -⟩; unfold Frho; rw [tent1_big h1]; linarith

/-- Known answer for Lemma TS at `ρ = 1`, `ε = 1/16`: `c = 17/16`, `A = (17/48, 15/16)`, `d = 1/8`, `|A| = 7/12`. -/
theorem lemmaTS_known : (1 : ℝ) * (1 + 1 / 16) / (2 + 1) = 17 / 48 ∧ (2 - 1 * (1 + 1 / 16)) / (2 - 1 : ℝ) = 15 / 16 ∧
    (1 + 1 / 16 : ℝ) - 15 / 16 = 1 / 8 ∧ (15 / 16 : ℝ) - 17 / 48 = 7 / 12 ∧ Frho 1 (17 / 48) = 17 / 16 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold Frho; rw [tent1_left (by norm_num) (by norm_num)]; norm_num

/-! ## (F) Lemma B: monotone chord lengths for every rise ⟹ `G = F⁻¹` convex or concave -/

/-- The maximum argument: a continuous `G` on `[x, y]` with a local midpoint inequality at arbitrarily small steps at
every interior point lies below its chord. (Leftmost maximum point of `G − chord`.) -/
lemma le_chord_of_local_midpoint {G : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hG : ContinuousOn G (Icc x y))
    (hloc : ∀ t ∈ Ioo x y, ∀ η > 0, ∃ e, 0 < e ∧ e < η ∧ G t - G (t - e) ≤ G (t + e) - G t) :
    ∀ z ∈ Icc x y, G z ≤ G x + (G y - G x) / (y - x) * (z - x) := by
  set k := (G y - G x) / (y - x) with hk
  set h : ℝ → ℝ := fun z => G z - (G x + k * (z - x)) with hh
  have hcont : ContinuousOn h (Icc x y) := hG.sub (by fun_prop)
  have hx0 : h x = 0 := by simp [hh]
  have hy0 : h y = 0 := by
    have hne : y - x ≠ 0 := by linarith
    simp only [hh, hk]; field_simp; ring
  by_contra hne; push Not at hne
  obtain ⟨z, hz, hzpos⟩ := hne
  have hzpos' : 0 < h z := by simp only [hh]; linarith
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, ⟨le_rfl, hxy.le⟩⟩ hcont
  set m := h u
  have hm : 0 < m := lt_of_lt_of_le hzpos' (hmax hz)
  set S := Icc x y ∩ h ⁻¹' {m}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn ⟨u, hu, rfl⟩ continuousOn_id
  have hx₀m : h x₀ = m := hx₀.2
  have hx₀x : x < x₀ := by
    rcases hx₀.1.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', hx0] at hx₀m; linarith
  have hx₀y : x₀ < y := by
    rcases hx₀.1.2.lt_or_eq with h' | h'
    · exact h'
    · rw [h', hy0] at hx₀m; linarith
  obtain ⟨e, he, heη, hmid⟩ := hloc x₀ ⟨hx₀x, hx₀y⟩ (min (x₀ - x) (y - x₀)) (lt_min (by linarith) (by linarith))
  have e1 : e < x₀ - x := heη.trans_le (min_le_left _ _)
  have e2 : e < y - x₀ := heη.trans_le (min_le_right _ _)
  have hl : h (x₀ - e) < m := by
    have hle : h (x₀ - e) ≤ m := hmax ⟨by linarith, by linarith⟩
    rcases hle.lt_or_eq with h' | h'
    · exact h'
    · have := hmin ⟨⟨by linarith, by linarith⟩, h'⟩
      have : x₀ ≤ x₀ - e := this
      linarith
  have hr : h (x₀ + e) ≤ m := hmax ⟨by linarith, by linarith⟩
  have : h x₀ - h (x₀ - e) ≤ h (x₀ + e) - h x₀ := by
    have q : h x₀ - h (x₀ - e) - (h (x₀ + e) - h x₀) = (G x₀ - G (x₀ - e)) - (G (x₀ + e) - G x₀) := by
      simp only [hh]; ring
    linarith
  linarith

/-- Local midpoint inequality at arbitrarily small steps at every interior point ⟹ convex on `[T₀, T₁]`. -/
theorem convexOn_of_local_midpoint {G : ℝ → ℝ} {T₀ T₁ : ℝ} (hG : ContinuousOn G (Icc T₀ T₁))
    (hloc : ∀ t ∈ Ioo T₀ T₁, ∀ η > 0, ∃ e, 0 < e ∧ e < η ∧ G t - G (t - e) ≤ G (t + e) - G t) :
    ConvexOn ℝ (Icc T₀ T₁) G := by
  refine ⟨convex_Icc _ _, ?_⟩
  -- the chord inequality for `x < y`
  have chord : ∀ x ∈ Icc T₀ T₁, ∀ y ∈ Icc T₀ T₁, x < y → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      G ((1 - b) * x + b * y) ≤ (1 - b) * G x + b * G y := by
    intro x hx y hy hxy b hb0 hb1
    have hsub : Icc x y ⊆ Icc T₀ T₁ := Icc_subset_Icc hx.1 hy.2
    have := le_chord_of_local_midpoint hxy (hG.mono hsub)
      (fun t ht η hη => hloc t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩ η hη)
      ((1 - b) * x + b * y) ⟨by nlinarith, by nlinarith⟩
    have e : G x + (G y - G x) / (y - x) * ((1 - b) * x + b * y - x) = (1 - b) * G x + b * G y := by
      have : (1 - b) * x + b * y - x = b * (y - x) := by ring
      have hne : y - x ≠ 0 := by linarith
      rw [this]; field_simp; ring
    linarith
  intro x hx y hy a b ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact chord x hx y hy hxy b hb (by linarith)
  · rw [← add_mul, ← add_mul, hab, one_mul, one_mul]
  · have := chord y hy x hx hxy (1 - b) (by linarith) (by linarith)
    rw [show 1 - (1 - b) = b by ring, show b * y + (1 - b) * x = (1 - b) * x + b * y by ring] at this; linarith

/-- `D_e(t) = G(t + e) − G(t)`. -/
def Dinc (G : ℝ → ℝ) (e t : ℝ) : ℝ := G (t + e) - G t

/-- **Lemma B.** If for every rise `e ∈ (0, T₁ − T₀)` the chord length `D_e` is monotone (non-decreasing or
non-increasing) on `[T₀, T₁ − e]`, then `G` is convex or concave on `[T₀, T₁]`. (Only "one of `E₊`, `E₋` contains arbitrarily
small rises" is needed: the leftmost-maximum argument replaces the closure/semigroup step and midpoint convexity.) -/
theorem lemmaB {G : ℝ → ℝ} {T₀ T₁ : ℝ} (hG : ContinuousOn G (Icc T₀ T₁))
    (hD : ∀ e, 0 < e → e < T₁ - T₀ →
      MonotoneOn (Dinc G e) (Icc T₀ (T₁ - e)) ∨ AntitoneOn (Dinc G e) (Icc T₀ (T₁ - e))) :
    ConvexOn ℝ (Icc T₀ T₁) G ∨ ConcaveOn ℝ (Icc T₀ T₁) G := by
  -- the step at an interior point `t`, for a rise `e < min (t − T₀) (T₁ − t)`
  have dom : ∀ t ∈ Ioo T₀ T₁, ∀ e, 0 < e → e < min (t - T₀) (T₁ - t) →
      t - e ∈ Icc T₀ (T₁ - e) ∧ t ∈ Icc T₀ (T₁ - e) ∧ e < T₁ - T₀ ∧ t - e ≤ t := by
    intro t ht e he hlt
    have e1 := hlt.trans_le (min_le_left _ _); have e2 := hlt.trans_le (min_le_right _ _)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht.1], by linarith⟩, by linarith [ht.1, ht.2], by linarith⟩
  by_cases hp : ∀ η > 0, ∃ e, 0 < e ∧ e < η ∧ e < T₁ - T₀ ∧ MonotoneOn (Dinc G e) (Icc T₀ (T₁ - e))
  · left
    refine convexOn_of_local_midpoint hG fun t ht η hη => ?_
    obtain ⟨e, he, heη, -, hmon⟩ := hp (min η (min (t - T₀) (T₁ - t)))
      (lt_min hη (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
    obtain ⟨d1, d2, -, d4⟩ := dom t ht e he (heη.trans_le (min_le_right _ _))
    refine ⟨e, he, heη.trans_le (min_le_left _ _), ?_⟩
    have := hmon d1 d2 d4
    simp only [Dinc, sub_add_cancel] at this; linarith
  · right
    push Not at hp
    obtain ⟨η₀, hη₀, hanti⟩ := hp
    rw [← neg_convexOn_iff]
    refine convexOn_of_local_midpoint hG.neg fun t ht η hη => ?_
    set e := min η₀ (min η (min (t - T₀) (T₁ - t))) / 2 with he_def
    have hpos : 0 < min η₀ (min η (min (t - T₀) (T₁ - t))) :=
      lt_min hη₀ (lt_min hη (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
    have he : 0 < e := by rw [he_def]; linarith
    have hle : e < min η₀ (min η (min (t - T₀) (T₁ - t))) := by rw [he_def]; linarith
    have h1 : e < η₀ := hle.trans_le (min_le_left _ _)
    have h2 : e < min η (min (t - T₀) (T₁ - t)) := hle.trans_le (min_le_right _ _)
    have h3 : e < η := h2.trans_le (min_le_left _ _)
    have h4 : e < min (t - T₀) (T₁ - t) := h2.trans_le (min_le_right _ _)
    obtain ⟨d1, d2, d3, d4⟩ := dom t ht e he h4
    have hmon : AntitoneOn (Dinc G e) (Icc T₀ (T₁ - e)) := by
      rcases hD e he d3 with hm | hm
      · exact absurd hm (hanti e he h1 d3)
      · exact hm
    refine ⟨e, he, h3, ?_⟩
    have := hmon d1 d2 d4
    simp only [Dinc, sub_add_cancel] at this
    simp only [Pi.neg_apply]; linarith

/-- Negative case for Lemma B: `G(t) = t³` on `[−1, 1]` is neither convex nor concave, so some `D_e` is not monotone
(`D_1(t) = 3t² + 3t + 1` on `[−1, 0]` takes the values `1, 1/4, 1` at `−1, −1/2, 0`). -/
theorem lemmaB_neg : Dinc (fun t => t ^ 3) 1 (-1) = 1 ∧ Dinc (fun t => t ^ 3) 1 (-1 / 2) = 1 / 4 ∧
    Dinc (fun t => t ^ 3) 1 0 = 1 := by
  simp only [Dinc]; norm_num

/-! ## (G) Theorem H, part (b): uniform lower oscillation with `g(θ)/θ → ∞` ⟹ monotone on no subinterval -/

/-- Oscillation lower bound on a window `[u, u']` in attained form: `g(θ) ≤ F u₁ − F u₂` for some `u₁, u₂` in every
subinterval `[v, v + θ] ⊂ [u, u']`, `0 < θ ≤ 1`. -/
def OscLower (F : ℝ → ℝ) (g : ℝ → ℝ) (u u' : ℝ) : Prop :=
  ∀ v θ, 0 < θ → θ ≤ 1 → u ≤ v → v + θ ≤ u' → ∃ u₁ ∈ Icc v (v + θ), ∃ u₂ ∈ Icc v (v + θ), g θ ≤ F u₁ - F u₂

/-- Additivity of oscillations along a monotone stretch: `F(v + nθ) − F(v) ≥ n·g(θ)`. -/
lemma mono_sum {F g : ℝ → ℝ} {u u' v w θ : ℝ} (hO : OscLower F g u u') (huv : u ≤ v) (hwu : w ≤ u')
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hmono : MonotoneOn F (Icc v w)) :
    ∀ n : ℕ, v + n * θ ≤ w → n * g θ ≤ F (v + n * θ) - F v := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    push_cast at hn ⊢
    have hn' : v + n * θ ≤ w := by nlinarith
    have hv : v ≤ v + n * θ := by have : (0 : ℝ) ≤ n * θ := by positivity
                                  linarith
    obtain ⟨u₁, hu₁, u₂, hu₂, hg⟩ := hO (v + n * θ) θ hθ hθ1 (by linarith) (by linarith)
    have m1 : F u₁ ≤ F (v + (n + 1) * θ) :=
      hmono ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩ ⟨by nlinarith, hn⟩ (by linarith [hu₁.2])
    have m2 : F (v + n * θ) ≤ F u₂ :=
      hmono ⟨hv, hn'⟩ ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩ hu₂.1
    have := ih hn'
    linarith

/-- **Theorem H (b)**, the counting step: if `|F| ≤ 1` on `[u, u']`, `F` has oscillation `≥ g(θ)` on every
subinterval of length `θ ≤ 1`, and `g(θ)/θ → ∞` (for every `M` there is `θ₀ > 0` with `Mθ ≤ g(θ)` on `(0, θ₀]`), then `F` is
monotone (non-decreasing) on no subinterval `[v, w]`, `v < w`. -/
theorem thmH_b_not_monotone {F g : ℝ → ℝ} {u u' v w : ℝ} (hO : OscLower F g u u') (hB : ∀ t ∈ Icc u u', |F t| ≤ 1)
    (hg : ∀ M : ℝ, ∃ θ₀ > 0, ∀ θ, 0 < θ → θ ≤ θ₀ → M * θ ≤ g θ)
    (huv : u ≤ v) (hvw : v < w) (hwu : w ≤ u') : ¬ MonotoneOn F (Icc v w) := by
  intro hmono
  set ℓ := w - v with hℓ
  have hℓp : 0 < ℓ := by rw [hℓ]; linarith
  obtain ⟨θ₀, hθ₀, hgθ⟩ := hg (6 / ℓ)
  set θ := min θ₀ (min (ℓ / 2) 1) with hθd
  have hθ : 0 < θ := lt_min hθ₀ (lt_min (by linarith) one_pos)
  have hθℓ : θ ≤ ℓ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hgθ' : 6 / ℓ * θ ≤ g θ := hgθ θ hθ (min_le_left _ _)
  set n := ⌊ℓ / θ⌋₊ with hn
  have hn1 : (n : ℝ) ≤ ℓ / θ := Nat.floor_le (by positivity)
  have hn2 : ℓ / θ < n + 1 := Nat.lt_floor_add_one _
  have hnθ : (n : ℝ) * θ ≤ ℓ := by rwa [le_div_iff₀ hθ] at hn1
  have hnθ' : ℓ < (n + 1) * θ := by rwa [div_lt_iff₀ hθ] at hn2
  have key := mono_sum hO huv hwu hθ hθ1 hmono n (by linarith)
  have b1 := hB (v + n * θ) ⟨by nlinarith [show (0 : ℝ) ≤ n * θ by positivity], by linarith⟩
  have b2 := hB v ⟨huv, by linarith⟩
  rw [abs_le] at b1 b2
  -- `n·g(θ) ≥ n·(6/ℓ)θ ≥ (ℓ/2)(6/ℓ) = 3 > 2`
  have hnθ2 : ℓ / 2 ≤ n * θ := by nlinarith
  have hg0 : 0 ≤ g θ := le_trans (by positivity) hgθ'
  have : (n : ℝ) * (6 / ℓ * θ) ≤ n * g θ := mul_le_mul_of_nonneg_left hgθ' (by positivity)
  have e : (n : ℝ) * (6 / ℓ * θ) = 6 / ℓ * (n * θ) := by ring
  have : 3 ≤ 6 / ℓ * (n * θ) := by
    have : 6 / ℓ * (ℓ / 2) = 3 := by field_simp; norm_num
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 6) hℓp]
  linarith

/-- **Theorem H (b)**, antitone half (apply the monotone half to `−F`). -/
theorem thmH_b_not_antitone {F g : ℝ → ℝ} {u u' v w : ℝ} (hO : OscLower F g u u') (hB : ∀ t ∈ Icc u u', |F t| ≤ 1)
    (hg : ∀ M : ℝ, ∃ θ₀ > 0, ∀ θ, 0 < θ → θ ≤ θ₀ → M * θ ≤ g θ)
    (huv : u ≤ v) (hvw : v < w) (hwu : w ≤ u') : ¬ AntitoneOn F (Icc v w) := by
  intro hanti
  have hO' : OscLower (fun t => -F t) g u u' := by
    intro v' θ h1 h2 h3 h4
    obtain ⟨u₁, hu₁, u₂, hu₂, hg'⟩ := hO v' θ h1 h2 h3 h4
    exact ⟨u₂, hu₂, u₁, hu₁, by linarith⟩
  refine thmH_b_not_monotone hO' (fun t ht => by rw [abs_neg]; exact hB t ht) hg huv hvw hwu ?_
  intro a ha b hb hab; have := hanti ha hb hab; simp only; linarith

/-- Negative case for Theorem H (b): with `g(θ) = θ` (so `g(θ)/θ ↛ ∞`) the identity on `[0, 1]` satisfies the oscillation
bound and is monotone: the hypothesis `g(θ)/θ → ∞` cannot be dropped. -/
theorem thmH_b_needs_steep : OscLower (fun t => t) (fun θ => θ) 0 1 ∧ MonotoneOn (fun t : ℝ => t) (Icc 0 1) := by
  refine ⟨fun v θ h1 _ _ _ => ⟨v + θ, ⟨by linarith, le_rfl⟩, v, ⟨le_rfl, by linarith⟩, by simp⟩, fun _ _ _ _ h => h⟩

/-- **Theorem H (b), first half**: the oscillation bound passes to uniform limits. If every `F_n` satisfies `OscLower` with
`g` on `[u, u']`, `F` is continuous on `[u, u']` and `F_n → F` uniformly there (for every `ε > 0` some `F_n` is `ε`-close),
then `F` satisfies `OscLower` with `g`. -/
theorem oscLower_of_uniform_limit {F : ℝ → ℝ} {Fn : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {u u' : ℝ}
    (hF : ContinuousOn F (Icc u u')) (hO : ∀ n, OscLower (Fn n) g u u')
    (hconv : ∀ ε > 0, ∃ n, ∀ t ∈ Icc u u', |Fn n t - F t| ≤ ε) : OscLower F g u u' := by
  intro v θ hθ hθ1 huv hvu
  have hsub : Icc v (v + θ) ⊆ Icc u u' := Icc_subset_Icc huv hvu
  have hne : (Icc v (v + θ)).Nonempty := ⟨v, le_rfl, by linarith⟩
  obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn hne (hF.mono hsub)
  obtain ⟨r, hr, hrmin⟩ := isCompact_Icc.exists_isMinOn hne (hF.mono hsub)
  refine ⟨p, hp, r, hr, ?_⟩
  by_contra hlt; push Not at hlt
  set ε := (g θ - (F p - F r)) / 3 with hε
  have hεp : 0 < ε := by rw [hε]; linarith
  obtain ⟨n, hn⟩ := hconv ε hεp
  obtain ⟨u₁, hu₁, u₂, hu₂, hg⟩ := hO n v θ hθ hθ1 huv hvu
  have a1 := hn u₁ (hsub hu₁); have a2 := hn u₂ (hsub hu₂)
  rw [abs_le] at a1 a2
  have m1 : F u₁ ≤ F p := hpmax hu₁
  have m2 : F r ≤ F u₂ := hrmin hu₂
  linarith

/-- **Theorem H (b)** assembled: a continuous uniform limit of functions with `|F_n| ≤ 1` and uniform lower oscillation
`g` with `g(θ)/θ → ∞` is monotone on no subinterval (either direction). -/
theorem thmH_b {F : ℝ → ℝ} {Fn : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {u u' : ℝ}
    (hF : ContinuousOn F (Icc u u')) (hO : ∀ n, OscLower (Fn n) g u u') (hB : ∀ t ∈ Icc u u', |F t| ≤ 1)
    (hconv : ∀ ε > 0, ∃ n, ∀ t ∈ Icc u u', |Fn n t - F t| ≤ ε)
    (hg : ∀ M : ℝ, ∃ θ₀ > 0, ∀ θ, 0 < θ → θ ≤ θ₀ → M * θ ≤ g θ) {v w : ℝ} (huv : u ≤ v) (hvw : v < w)
    (hwu : w ≤ u') : ¬ MonotoneOn F (Icc v w) ∧ ¬ AntitoneOn F (Icc v w) := by
  have hO' := oscLower_of_uniform_limit hF hO hconv
  exact ⟨thmH_b_not_monotone hO' hB hg huv hvw hwu, thmH_b_not_antitone hO' hB hg huv hvw hwu⟩

/-- **Theorem H (a)**, the normalisation step (inequalities only): with `A = ω⁺(λ)`, an oscillation bound
`|f(x') − f(x)| ≤ ω⁺(θλ) ≤ ε(θ)·ω⁺(λ)` gives `|F(ξ') − F(ξ)| ≤ ε(θ)` for the rescaled `F = (f(x₀ + λ·) − f(x₀))/A`. -/
theorem thmH_a_equicont {f : ℝ → ℝ} {x₀ lam A ξ ξ' w εθ : ℝ} (hA : 0 < A)
    (hosc : |f (x₀ + lam * ξ') - f (x₀ + lam * ξ)| ≤ w) (hw : w ≤ εθ * A) :
    |(f (x₀ + lam * ξ') - f x₀) / A - (f (x₀ + lam * ξ) - f x₀) / A| ≤ εθ := by
  rw [← sub_div, show f (x₀ + lam * ξ') - f x₀ - (f (x₀ + lam * ξ) - f x₀) =
    f (x₀ + lam * ξ') - f (x₀ + lam * ξ) by ring, abs_div, abs_of_pos hA, div_le_iff₀ hA]
  linarith

/-! ## (H) Lemma A, peak case: a hill of `r_e` gives level data at `(e, e)` -/

/-- Values of `r` at (non-strict) local minimum points. -/
def LocMinVals (r : ℝ → ℝ) : Set ℝ := {s | ∃ p R : ℝ, 0 < R ∧ r p = s ∧ ∀ t, |t - p| ≤ R → r p ≤ r t}

/-- Local minimum values are countable (each is the infimum of `r` over an interval with rational ends). -/
lemma locMinVals_countable (r : ℝ → ℝ) : (LocMinVals r).Countable := by
  refine (Set.countable_range (fun q : ℚ × ℚ => sInf (r '' Icc (q.1 : ℝ) q.2))).mono ?_
  rintro s ⟨p, R, hR0, rfl, hR⟩
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show p - R < p by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show p < p + R by linarith)
  refine ⟨(q₁, q₂), ?_⟩
  simp only
  refine IsLeast.csInf_eq ⟨⟨p, ⟨hq₁.2.le, hq₂.1.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine hR t ?_
  rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hq₁.1, hq₂.2]

/-- The chord-length function `r` of rise `e` for an increasing `F`, abstractly: the sign of `q_s(a) − e` is the sign of
`s − r(a)`. (For continuous strictly increasing surjective `F`, `r(a) = F⁻¹(F a + e) − a`; see `chordLen_spec`.) -/
structure ChordLen (F r : ℝ → ℝ) (e : ℝ) : Prop where
  lt_iff : ∀ a s, q F s a < e ↔ s < r a
  gt_iff : ∀ a s, e < q F s a ↔ r a < s

lemma ChordLen.eq_iff {F r : ℝ → ℝ} {e : ℝ} (h : ChordLen F r e) (a s : ℝ) : q F s a = e ↔ s = r a := by
  constructor
  · intro hq
    rcases lt_trichotomy s (r a) with h1 | h1 | h1
    · have := (h.lt_iff a s).2 h1; linarith
    · exact h1
    · have := (h.gt_iff a s).2 h1; linarith
  · intro hs
    rcases lt_trichotomy (q F s a) e with h1 | h1 | h1
    · have := (h.lt_iff a s).1 h1; linarith
    · exact h1
    · have := (h.gt_iff a s).1 h1; linarith

lemma ChordLen.pos {F r : ℝ → ℝ} {e : ℝ} (h : ChordLen F r e) (he : 0 < e) (a : ℝ) : 0 < r a :=
  (h.lt_iff a 0).1 (by simp [q, he])

/-- Last point of `[a₁, m]` with `r ≤ s₁` (`r a₁ < s₁ < r m`): there `r = s₁`, and `r > s₁` after it. -/
lemma last_le {r : ℝ → ℝ} (hr : Continuous r) {a₁ m s₁ : ℝ} (ham : a₁ ≤ m) (h1 : r a₁ < s₁) (h2 : s₁ < r m) :
    ∃ v, a₁ ≤ v ∧ v < m ∧ r v = s₁ ∧ ∀ t, v < t → t ≤ m → s₁ < r t := by
  set S := Icc a₁ m ∩ r ⁻¹' Iic s₁
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Iic.preimage hr)) inter_subset_left
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn ⟨a₁, ⟨le_rfl, ham⟩, h1.le⟩ continuousOn_id
  have after : ∀ t, v < t → t ≤ m → s₁ < r t := by
    intro t hvt htm
    by_contra hc; push Not at hc
    have := hmax ⟨⟨hv.1.1.trans hvt.le, htm⟩, hc⟩
    have : t ≤ v := this
    linarith
  have hvm : v < m := by
    rcases hv.1.2.lt_or_eq with h | h
    · exact h
    · have := hv.2; rw [h] at this; simp only [mem_preimage, mem_Iic] at this; linarith
  refine ⟨v, hv.1.1, hvm, ?_, after⟩
  -- `r v ≤ s₁`, and `r v ≥ s₁` by continuity from the right
  have hle : r v ≤ s₁ := hv.2
  by_contra hne
  have hlt : r v < s₁ := lt_of_le_of_ne hle hne
  have hev : ∀ᶠ t in 𝓝 v, r t < s₁ := hr.continuousAt.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (v + ε / 2) m
  have ht1 : v < t := lt_min (by linarith) hvm
  have ht2 : t ≤ m := min_le_right _ _
  have := hball (show dist t v < ε by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (v + ε / 2) m])
  have := after t ht1 ht2
  linarith

/-- First point of `[m, a₃]` with `r ≤ s₁` (`r m > s₁ > r a₃`): mirror of `last_le`. -/
lemma first_le {r : ℝ → ℝ} (hr : Continuous r) {m a₃ s₁ : ℝ} (hma : m ≤ a₃) (h1 : r a₃ < s₁) (h2 : s₁ < r m) :
    ∃ v', m < v' ∧ v' ≤ a₃ ∧ r v' = s₁ ∧ ∀ t, m ≤ t → t < v' → s₁ < r t := by
  obtain ⟨v, h1', h2', h3, h4⟩ := last_le (r := fun t => r (-t)) (by fun_prop) (a₁ := -a₃) (m := -m) (s₁ := s₁)
    (by linarith) (by simpa using h1) (by simpa using h2)
  refine ⟨-v, by linarith, by linarith, h3, fun t ht1 ht2 => ?_⟩
  have := h4 (-t) (by linarith) (by linarith)
  simpa using this

/-- `r < s₂` on a neighbourhood of a point where `r < s₂`. -/
lemma near_lt {r : ℝ → ℝ} (hr : Continuous r) {v s₂ : ℝ} (h : r v < s₂) :
    ∃ ε > 0, ∀ t, |t - v| < ε → r t < s₂ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hr.continuousAt.eventually (gt_mem_nhds h))
  exact ⟨ε, hε, fun t ht => hball (by rwa [Real.dist_eq])⟩

/-- At a point `v` whose value is not a local minimum value, `r` takes smaller values within any distance `R`. -/
lemma below_near {r : ℝ → ℝ} {v R : ℝ} (hR : 0 < R) (hv : r v ∉ LocMinVals r) :
    ∃ t, |t - v| ≤ R ∧ r t < r v := by
  by_contra hc; push Not at hc
  exact hv ⟨v, R, hR, rfl, fun t ht => hc t ht⟩

/-- **Lemma A, peak case.** `F` continuous and strictly increasing, `r` a continuous chord-length function of
rise `e > 0` (`ChordLen`), and a peak `max (r a₁) (r a₃) < r a₂`, `a₁ < a₂ < a₃`. Then `F` has level data at `(e, e)`, with
constant tubes `A = [α₁, m]`, `B = [m, β₂]` inside `(a₁, a₃)`. -/
theorem lemmaA_peak {F r : ℝ → ℝ} {e : ℝ} (hmono : StrictMono F) (hr : Continuous r) (hC : ChordLen F r e)
    (he : 0 < e) {a₁ a₂ a₃ : ℝ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) (hpk : max (r a₁) (r a₃) < r a₂) :
    ∃ α₁ m β₂ s₁ s₂ : ℝ, a₁ < α₁ ∧ α₁ < m ∧ m < β₂ ∧ β₂ < a₃ ∧
      IsLevelData F ⟨fun _ => α₁, fun _ => m⟩ ⟨fun _ => m, fun _ => β₂⟩ e e s₁ s₂ := by
  have hr1 : r a₁ < r a₂ := (le_max_left _ _).trans_lt hpk
  have hr3 : r a₃ < r a₂ := (le_max_right _ _).trans_lt hpk
  -- 1. the top `m`
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, le_rfl, (h12.trans h23).le⟩ hr.continuousOn
  have hrm : r a₂ ≤ r m := hmax ⟨h12.le, h23.le⟩
  -- 2. the level `s₁`, not a local minimum value
  obtain ⟨s₁, ⟨hs₁a, hs₁b⟩, hs₁S⟩ : ∃ s₁ ∈ Ioo (max (r a₁) (r a₃)) (r a₂), s₁ ∉ LocMinVals r := by
    obtain ⟨c, hc, hc'⟩ := ((locMinVals_countable r).dense_compl ℝ).exists_between hpk
    exact ⟨c, hc', hc⟩
  have l1 : r a₁ < s₁ := (le_max_left _ _).trans_lt hs₁a
  have l3 : r a₃ < s₁ := (le_max_right _ _).trans_lt hs₁a
  have lm : s₁ < r m := hs₁b.trans_le hrm
  -- 3. the crossings `v < m < v'`
  obtain ⟨v, hv1, hvm, hrv, hafter⟩ := last_le hr hm.1 l1 lm
  obtain ⟨v', hmv', hv'3, hrv', hbefore⟩ := first_le hr hm.2 l3 lm
  have hv1' : a₁ < v := lt_of_le_of_ne hv1 fun h => by rw [← h] at hrv; linarith
  have hv3' : v' < a₃ := lt_of_le_of_ne hv'3 fun h => by rw [h] at hrv'; linarith
  -- 4. the level `s₂` and the radius `R`
  set s₂ := (s₁ + r m) / 2 with hs₂
  have h12s : s₁ < s₂ := by rw [hs₂]; linarith
  have h2m : s₂ < r m := by rw [hs₂]; linarith
  obtain ⟨ε₁, hε₁, hn1⟩ := near_lt hr (show r v < s₂ by linarith)
  obtain ⟨ε₂, hε₂, hn2⟩ := near_lt hr (show r v' < s₂ by linarith)
  set R := min (min (ε₁ / 2) (ε₂ / 2)) (min (min ((v - a₁) / 2) ((m - v) / 2)) (min ((v' - m) / 2) ((a₃ - v') / 2)))
    with hRd
  have hR : 0 < R := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have R1 : R < ε₁ := by
    have : R ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have R2 : R < ε₂ := by
    have : R ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have R3 : R ≤ (v - a₁) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have R4 : R ≤ (m - v) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have R5 : R ≤ (v' - m) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have R6 : R ≤ (a₃ - v') / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- 5. the outer tube ends `α₁ < v`, `β₂ > v'`
  obtain ⟨α₁, hα₁, hrα₁⟩ := below_near hR (show r v ∉ LocMinVals r by rwa [hrv])
  obtain ⟨β₂, hβ₂, hrβ₂⟩ := below_near hR (show r v' ∉ LocMinVals r by rwa [hrv'])
  rw [abs_le] at hα₁ hβ₂
  have hαv : α₁ < v := by
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with h | h
    · have := hafter α₁ h (by linarith); linarith
    · rw [h] at hrα₁; linarith
  have hβv : v' < β₂ := by
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with h | h
    · have := hbefore β₂ (by linarith) h; linarith
    · rw [h] at hrβ₂; linarith
  have hs₁pos : 0 < s₁ := (hC.pos he a₁).trans l1
  refine ⟨α₁, m, β₂, s₁, s₂, by linarith, by linarith, by linarith, by linarith,
    hs₁pos, h12s, ⟨continuousOn_const, continuousOn_const, fun _ _ => by simp only; linarith⟩,
    ⟨continuousOn_const, continuousOn_const, fun _ _ => by simp only; linarith⟩, ?_, ?_, ?_⟩
  · rintro s ⟨hs1, hs2⟩
    right
    exact ⟨by have := (hC.gt_iff α₁ s).2 (by linarith); simp only; linarith,
      by have := (hC.lt_iff m s).2 (by linarith); simp only; linarith⟩
  · rintro s ⟨hs1, hs2⟩
    left
    exact ⟨by have := (hC.lt_iff m s).2 (by linarith); simp only; linarith,
      by have := (hC.gt_iff β₂ s).2 (by linarith); simp only; linarith⟩
  · -- 6. the fibres: at `s₁` in `[α₁, v]` and `[v', β₂]`; at `s₂` in `(v + R, m]` and `[m, v' − R)`
    have hδ : 0 < (F v' - F v) - (F (v' - R) - F (v + R)) := by
      have := hmono (show v < v + R by linarith); have := hmono (show v' - R < v' by linarith); linarith
    refine ⟨_, hδ, Or.inr ?_⟩
    rintro x ⟨a, ha, b, hb, hqa, hqb, rfl⟩ y ⟨a', ha', b', hb', hqa', hqb', rfl⟩
    simp only at ha hb ha' hb'
    have ra := (hC.eq_iff a s₁).1 hqa; have rb := (hC.eq_iff b s₁).1 hqb
    have ra' := (hC.eq_iff a' s₂).1 hqa'; have rb' := (hC.eq_iff b' s₂).1 hqb'
    have av : a ≤ v := by
      by_contra hc; push Not at hc; have := hafter a hc ha.2; linarith
    have bv : v' ≤ b := by
      by_contra hc; push Not at hc; have := hbefore b hb.1 hc; linarith
    have av' : v + R < a' := by
      by_contra hc; push Not at hc
      have := hn1 a' (by rw [abs_lt]; constructor <;> linarith [ha'.1]); linarith
    have bv' : b' < v' - R := by
      by_contra hc; push Not at hc
      have := hn2 b' (by rw [abs_lt]; constructor <;> linarith [hb'.2]); linarith
    have m1 := hmono.monotone av; have m2 := hmono.monotone bv
    have m3 := hmono.monotone av'.le; have m4 := hmono.monotone bv'.le
    linarith

/-- **Lemma A, valley case** (`r a₂ < min (r a₁) (r a₃)`): the mirror of `lemmaA_peak` (the level `s₂` is not a local maximum
value; `(v, v')` is the component of `{r < s₂}` around the bottom `m`). -/
theorem lemmaA_valley {F r : ℝ → ℝ} {e : ℝ} (hmono : StrictMono F) (hr : Continuous r) (hC : ChordLen F r e)
    (he : 0 < e) {a₁ a₂ a₃ : ℝ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) (hvl : r a₂ < min (r a₁) (r a₃)) :
    ∃ α₁ m β₂ s₁ s₂ : ℝ, a₁ < α₁ ∧ α₁ < m ∧ m < β₂ ∧ β₂ < a₃ ∧
      IsLevelData F ⟨fun _ => α₁, fun _ => m⟩ ⟨fun _ => m, fun _ => β₂⟩ e e s₁ s₂ := by
  set nr : ℝ → ℝ := fun t => -r t with hnr
  have hnrc : Continuous nr := hr.neg
  have hr1 : r a₂ < r a₁ := hvl.trans_le (min_le_left _ _)
  have hr3 : r a₂ < r a₃ := hvl.trans_le (min_le_right _ _)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a₁, le_rfl, (h12.trans h23).le⟩ hr.continuousOn
  have hrm : r m ≤ r a₂ := hmin ⟨h12.le, h23.le⟩
  obtain ⟨s₂, ⟨hs₂a, hs₂b⟩, hs₂S⟩ : ∃ s₂ ∈ Ioo (r a₂) (min (r a₁) (r a₃)), -s₂ ∉ LocMinVals nr := by
    obtain ⟨c, hc, hc'⟩ := (((locMinVals_countable nr).image (fun t => -t)).dense_compl ℝ).exists_between hvl
    refine ⟨c, hc', fun h => hc ⟨-c, h, by ring⟩⟩
  have l1 : s₂ < r a₁ := hs₂b.trans_le (min_le_left _ _)
  have l3 : s₂ < r a₃ := hs₂b.trans_le (min_le_right _ _)
  have lm : r m < s₂ := hrm.trans_lt hs₂a
  obtain ⟨v, hv1, hvm, hrv, hafter⟩ := last_le hnrc hm.1 (s₁ := -s₂) (by simp only [hnr]; linarith)
    (by simp only [hnr]; linarith)
  obtain ⟨v', hmv', hv'3, hrv', hbefore⟩ := first_le hnrc hm.2 (s₁ := -s₂) (by simp only [hnr]; linarith)
    (by simp only [hnr]; linarith)
  simp only [hnr] at hrv hrv' hafter hbefore
  have hv1' : a₁ < v := lt_of_le_of_ne hv1 fun h => by rw [← h] at hrv; linarith
  have hv3' : v' < a₃ := lt_of_le_of_ne hv'3 fun h => by rw [h] at hrv'; linarith
  set s₁ := (s₂ + r m) / 2 with hs₁
  have h12s : s₁ < s₂ := by rw [hs₁]; linarith
  have h1m : r m < s₁ := by rw [hs₁]; linarith
  obtain ⟨ε₁, hε₁, hn1⟩ := near_lt hnrc (v := v) (s₂ := -s₁) (by simp only [hnr]; linarith)
  obtain ⟨ε₂, hε₂, hn2⟩ := near_lt hnrc (v := v') (s₂ := -s₁) (by simp only [hnr]; linarith)
  simp only [hnr] at hn1 hn2
  set R := min (min (ε₁ / 2) (ε₂ / 2)) (min (min ((v - a₁) / 2) ((m - v) / 2)) (min ((v' - m) / 2) ((a₃ - v') / 2)))
    with hRd
  have hR : 0 < R := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have R1 : R < ε₁ := by
    have : R ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have R2 : R < ε₂ := by
    have : R ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have R3 : R ≤ (v - a₁) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have R4 : R ≤ (m - v) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have R5 : R ≤ (v' - m) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have R6 : R ≤ (a₃ - v') / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨α₁, hα₁, hrα₁⟩ := below_near (r := nr) hR (v := v) (by simp only [hnr]; rw [hrv]; exact hs₂S)
  obtain ⟨β₂, hβ₂, hrβ₂⟩ := below_near (r := nr) hR (v := v') (by simp only [hnr]; rw [hrv']; exact hs₂S)
  simp only [hnr] at hrα₁ hrβ₂
  rw [abs_le] at hα₁ hβ₂
  have hαv : α₁ < v := by
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with h | h
    · have := hafter α₁ h (by linarith); linarith
    · rw [h] at hrα₁; linarith
  have hβv : v' < β₂ := by
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with h | h
    · have := hbefore β₂ (by linarith) h; linarith
    · rw [h] at hrβ₂; linarith
  have hs₁pos : 0 < s₁ := (hC.pos he m).trans h1m
  refine ⟨α₁, m, β₂, s₁, s₂, by linarith, by linarith, by linarith, by linarith,
    hs₁pos, h12s, ⟨continuousOn_const, continuousOn_const, fun _ _ => by simp only; linarith⟩,
    ⟨continuousOn_const, continuousOn_const, fun _ _ => by simp only; linarith⟩, ?_, ?_, ?_⟩
  · rintro s ⟨hs1, hs2⟩
    left
    exact ⟨by have := (hC.lt_iff α₁ s).2 (by linarith); simp only; linarith,
      by have := (hC.gt_iff m s).2 (by linarith); simp only; linarith⟩
  · rintro s ⟨hs1, hs2⟩
    right
    exact ⟨by have := (hC.gt_iff m s).2 (by linarith); simp only; linarith,
      by have := (hC.lt_iff β₂ s).2 (by linarith); simp only; linarith⟩
  · have hδ : 0 < (F v' - F v) - (F (v' - R) - F (v + R)) := by
      have := hmono (show v < v + R by linarith); have := hmono (show v' - R < v' by linarith); linarith
    refine ⟨_, hδ, Or.inl ?_⟩
    rintro x ⟨a', ha', b', hb', hqa', hqb', rfl⟩ y ⟨a, ha, b, hb, hqa, hqb, rfl⟩
    simp only at ha hb ha' hb'
    have ra := (hC.eq_iff a s₂).1 hqa; have rb := (hC.eq_iff b s₂).1 hqb
    have ra' := (hC.eq_iff a' s₁).1 hqa'; have rb' := (hC.eq_iff b' s₁).1 hqb'
    have av : a ≤ v := by
      by_contra hc; push Not at hc; have := hafter a hc ha.2; linarith
    have bv : v' ≤ b := by
      by_contra hc; push Not at hc; have := hbefore b hb.1 hc; linarith
    have av' : v + R < a' := by
      by_contra hc; push Not at hc
      have := hn1 a' (by rw [abs_lt]; constructor <;> linarith [ha'.1]); linarith
    have bv' : b' < v' - R := by
      by_contra hc; push Not at hc
      have := hn2 b' (by rw [abs_lt]; constructor <;> linarith [hb'.2]); linarith
    have m1 := hmono.monotone av; have m2 := hmono.monotone bv
    have m3 := hmono.monotone av'.le; have m4 := hmono.monotone bv'.le
    linarith

/-- A function on `[u, w]` with no peak triple and no valley triple is monotone or antitone there (betweenness). -/
lemma triple_of_not_monotone {r : ℝ → ℝ} {u w : ℝ}
    (hM : ¬ MonotoneOn r (Icc u w)) (hA : ¬ AntitoneOn r (Icc u w)) :
    ∃ a₁ a₂ a₃, u ≤ a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ ≤ w ∧
      (max (r a₁) (r a₃) < r a₂ ∨ r a₂ < min (r a₁) (r a₃)) := by
  by_contra hno
  push Not at hno
  -- betweenness: `min (r a) (r c) ≤ r b ≤ max (r a) (r c)` for `a < b < c` in `[u, w]`
  have btw : ∀ a b c, u ≤ a → a < b → b < c → c ≤ w → r b ≤ max (r a) (r c) ∧ min (r a) (r c) ≤ r b := by
    intro a b c h1 h2 h3 h4
    obtain ⟨p1, p2⟩ := hno a b c h1 h2 h3 h4
    exact ⟨p1, p2⟩
  rcases le_total (r u) (r w) with huw | huw
  · apply hM
    intro a ha b hb hab
    by_contra hlt; push Not at hlt
    have hab' : a < b := lt_of_le_of_ne hab fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have c1 : r a ≤ r u := by
      rcases ha.1.lt_or_eq with h | h
      · have := (btw u a b le_rfl h hab' hb.2).1
        rcases le_total (r u) (r b) with h' | h'
        · rw [max_eq_right h'] at this; linarith
        · rwa [max_eq_left h'] at this
      · rw [h]
    have c2 : r w ≤ r b := by
      rcases hb.2.lt_or_eq with h | h
      · have := (btw a b w ha.1 hab' h le_rfl).2
        rcases le_total (r a) (r w) with h' | h'
        · rw [min_eq_left h'] at this; linarith
        · rwa [min_eq_right h'] at this
      · rw [h]
    linarith
  · apply hA
    intro a ha b hb hab
    by_contra hlt; push Not at hlt
    have hab' : a < b := lt_of_le_of_ne hab fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have c1 : r u ≤ r a := by
      rcases ha.1.lt_or_eq with h | h
      · have := (btw u a b le_rfl h hab' hb.2).2
        rcases le_total (r u) (r b) with h' | h'
        · rwa [min_eq_left h'] at this
        · rw [min_eq_right h'] at this; linarith
      · rw [h]
    have c2 : r b ≤ r w := by
      rcases hb.2.lt_or_eq with h | h
      · have := (btw a b w ha.1 hab' h le_rfl).1
        rcases le_total (r a) (r w) with h' | h'
        · rwa [max_eq_right h'] at this
        · rw [max_eq_left h'] at this; linarith
      · rw [h]
    linarith

/-- **Lemma A.** `F` continuous strictly increasing, `r` a continuous chord-length function of rise `e > 0`.
If `r` is neither monotone nor antitone on `[u, w]`, then `F` has level data at `(e, e)` with constant tubes inside `(u, w)`. -/
theorem lemmaA {F r : ℝ → ℝ} {e : ℝ} (hmono : StrictMono F) (hr : Continuous r) (hC : ChordLen F r e) (he : 0 < e)
    {u w : ℝ} (hM : ¬ MonotoneOn r (Icc u w)) (hA : ¬ AntitoneOn r (Icc u w)) :
    ∃ α₁ m β₂ s₁ s₂ : ℝ, u < α₁ ∧ α₁ < m ∧ m < β₂ ∧ β₂ < w ∧
      IsLevelData F ⟨fun _ => α₁, fun _ => m⟩ ⟨fun _ => m, fun _ => β₂⟩ e e s₁ s₂ := by
  obtain ⟨a₁, a₂, a₃, h1, h12, h23, h3, hpv⟩ := triple_of_not_monotone hM hA
  rcases hpv with hp | hv
  · obtain ⟨α₁, m, β₂, s₁, s₂, k1, k2, k3, k4, hL⟩ := lemmaA_peak hmono hr hC he h12 h23 hp
    exact ⟨α₁, m, β₂, s₁, s₂, by linarith, k2, k3, by linarith, hL⟩
  · obtain ⟨α₁, m, β₂, s₁, s₂, k1, k2, k3, k4, hL⟩ := lemmaA_valley hmono hr hC he h12 h23 hv
    exact ⟨α₁, m, β₂, s₁, s₂, by linarith, k2, k3, by linarith, hL⟩

/-- **The chord-length function exists** for continuous (not needed: implied) strictly increasing surjective `F`:
`r(a) = F⁻¹(F a + e) − a` is continuous and satisfies `ChordLen`. -/
theorem chordLen_spec {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Function.Surjective F) (e : ℝ) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ChordLen F r e := by
  set I := StrictMono.orderIsoOfSurjective F hmono hsurj with hI
  have hIF : ∀ x, I x = F x := fun x => rfl
  refine ⟨fun a => I.symm (F a + e) - a, ?_, ⟨fun a s => ?_, fun a s => ?_⟩⟩
  · have hFc : Continuous F := by rw [← funext hIF]; exact I.continuous
    exact (I.symm.continuous.comp (hFc.add continuous_const)).sub continuous_id
  · simp only [q]
    rw [show (s < I.symm (F a + e) - a) ↔ (a + s < I.symm (F a + e)) by constructor <;> intro h <;> linarith,
      I.lt_symm_apply, hIF]
    constructor <;> intro h <;> linarith
  · simp only [q]
    rw [show (I.symm (F a + e) - a < s) ↔ (I.symm (F a + e) < a + s) by constructor <;> intro h <;> linarith,
      I.symm_apply_lt, hIF]
    constructor <;> intro h <;> linarith

/-- The known instance: slopes `1, 2, 1` (`F₃ = x + ramp₁ x`), strictly increasing and surjective. -/
def F3 (x : ℝ) : ℝ := x + ramp 1 x

lemma F3_strictMono : StrictMono F3 := fun a b h => by
  unfold F3; have := ramp_mono 1 h.le; linarith

lemma F3_surj : Function.Surjective F3 := by
  intro y
  have hc : Continuous F3 := by unfold F3; have := continuous_ramp 1; fun_prop
  have h1 : F3 (y - 1) ≤ y := by unfold F3; have := ramp_le (x := y - 1) zero_le_one; linarith
  have h2 : y ≤ F3 y := by unfold F3; have := ramp_nonneg 1 y; linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show y - 1 ≤ y by linarith) hc.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

/-- **Known answer for Lemma A**: for `F₃` and `e = 1/2` the chord lengths are `r(−1) = 1/2`, `r(1/4) = 1/4`,
`r(2) = 1/2` (a valley), so `F₃` has level data at `(1/2, 1/2)` with tubes inside `(−1, 2)`. -/
theorem F3_levelData : ∃ α₁ m β₂ s₁ s₂ : ℝ, -1 < α₁ ∧ α₁ < m ∧ m < β₂ ∧ β₂ < 2 ∧
    IsLevelData F3 ⟨fun _ => α₁, fun _ => m⟩ ⟨fun _ => m, fun _ => β₂⟩ (1 / 2) (1 / 2) s₁ s₂ := by
  obtain ⟨r, hr, hC⟩ := chordLen_spec F3_strictMono F3_surj (1 / 2)
  have v1 : r (-1) = 1 / 2 := ((hC.eq_iff (-1) (1 / 2)).1 (by
    simp only [q, F3]; rw [ramp_of_nonpos zero_le_one (by norm_num), ramp_of_nonpos zero_le_one (by norm_num)]
    norm_num)).symm
  have v2 : r (1 / 4) = 1 / 4 := ((hC.eq_iff (1 / 4) (1 / 4)).1 (by
    simp only [q, F3]; rw [ramp_of_mem (by norm_num) (by norm_num), ramp_of_mem (by norm_num) (by norm_num)]
    norm_num)).symm
  have v3 : r 2 = 1 / 2 := ((hC.eq_iff 2 (1 / 2)).1 (by
    simp only [q, F3]; rw [ramp_of_ge zero_le_one (by norm_num), ramp_of_ge zero_le_one (by norm_num)]
    norm_num)).symm
  refine lemmaA F3_strictMono hr hC (by norm_num) ?_ ?_
  · intro hM
    have := hM ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (show (-1 : ℝ) ≤ 1 / 4 by norm_num)
    rw [v1, v2] at this; norm_num at this
  · intro hA
    have := hA ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (show (1 / 4 : ℝ) ≤ 2 by norm_num)
    rw [v2, v3] at this; norm_num at this

/-- Negative case for Lemma A: for affine `F = x` the chord length is constant (`r ≡ e`, monotone), and indeed there is no
level data (`ParW127.affine_no_levelData`). -/
theorem lemmaA_affine_neg (e : ℝ) {A B : Tube} {s₁ s₂ : ℝ} :
    ChordLen (fun x => x) (fun _ => e) e ∧ ¬ IsLevelData (fun x => 1 * x + 0) A B e e s₁ s₂ := by
  refine ⟨⟨fun a s => ?_, fun a s => ?_⟩, affine_no_levelData 1 0⟩ <;> simp only [q, add_sub_cancel_left]

/-! ## (I) the Valley Lemma: a square on a graph forces a valley of depth = width -/

/-- `P` lies on the graph of `f`. -/
def OnGraph (f : ℝ → ℝ) (P : ℝ × ℝ) : Prop := f P.1 = P.2

/-- Rotation by `+90°`. -/
def J (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- Core, normal form: corners `(x₀, y₀) + {(0,0), (p,q), (p−q, p+q), (−q, p)}` on the graph, `p > 0`, `q ≥ 0`. Then
`q > 0`, `p ≠ q`, and a valley `a < b < c` with `min (f a) (f c) − f b = c − a` (`(x₀ − q, x₀, x₀ + p − q)` if `p > q`,
`(x₀ + p − q, x₀, x₀ + p)` if `p < q`). -/
theorem valley_core {f : ℝ → ℝ} {x₀ y₀ p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hA : f x₀ = y₀) (hB : f (x₀ + p) = y₀ + q) (hC : f (x₀ + p - q) = y₀ + p + q) (hD : f (x₀ - q) = y₀ + p) :
    ∃ a b c, a < b ∧ b < c ∧ min (f a) (f c) - f b = c - a := by
  rcases hq.lt_or_eq with hq | hq
  · rcases lt_trichotomy q p with h | h | h
    · refine ⟨x₀ - q, x₀, x₀ + p - q, by linarith, by linarith, ?_⟩
      rw [hD, hA, hC, min_eq_left (by linarith)]; ring
    · subst h; rw [show x₀ + q - q = x₀ by ring, hA] at hC; linarith
    · refine ⟨x₀ + p - q, x₀, x₀ + p, by linarith, by linarith, ?_⟩
      rw [hC, hA, hB, min_eq_right (by linarith)]; ring
  · subst hq; rw [sub_zero, hB] at hC; linarith

/-- `valley_core` with the corners as variables tied by linear relations (for the four relabellings). -/
lemma valley_core2 {f : ℝ → ℝ} {xA xB xC xD yA yB yC yD p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (eB : xB = xA + p) (eC : xC = xA + p - q) (eD : xD = xA - q)
    (gB : yB = yA + q) (gC : yC = yA + p + q) (gD : yD = yA + p)
    (hA : f xA = yA) (hB : f xB = yB) (hC : f xC = yC) (hD : f xD = yD) :
    ∃ a b c, a < b ∧ b < c ∧ min (f a) (f c) - f b = c - a := by
  subst eB eC eD gB gC gD
  exact valley_core hp hq hA hB hC hD

/-- **Valley Lemma (1).** If the four corners `P, P + v, P + v + Jv, P + Jv` (`v ≠ 0`; every square, of either
orientation, has this form) lie on the graph of `f`, there are `a < b < c` with `min (f a) (f c) − f b = c − a`. -/
theorem valley_of_square {f : ℝ → ℝ} {P v : ℝ × ℝ} (hv : v ≠ 0) (h1 : OnGraph f P) (h2 : OnGraph f (P + v))
    (h3 : OnGraph f (P + v + J v)) (h4 : OnGraph f (P + J v)) :
    ∃ a b c, a < b ∧ b < c ∧ min (f a) (f c) - f b = c - a := by
  obtain ⟨x₀, y₀⟩ := P
  obtain ⟨p, q⟩ := v
  simp only [OnGraph, J, Prod.fst_add, Prod.snd_add] at h1 h2 h3 h4
  have hv' : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (Prod.ext hc.1 hc.2)
  -- the four relabellings; the side vector with `x > 0`, `y ≥ 0`
  rcases lt_or_ge 0 p with hp | hp
  · rcases le_or_gt 0 q with hq | hq
    · exact valley_core2 hp hq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) h1 h2 h3 h4
    · -- base `P + v`, side `Jv = (−q, p)`
      exact valley_core2 (p := -q) (q := p) (by linarith) hp.le (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) h2 h3 h4 h1
  · rcases lt_or_ge 0 q with hq | hq
    · -- base `P + Jv`, side `J³v = (q, −p)`
      exact valley_core2 (p := q) (q := -p) hq (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) h4 h1 h2 h3
    · rcases hp.lt_or_eq with hp' | hp'
      · -- base `P + v + Jv`, side `J²v = (−p, −q)`
        exact valley_core2 (p := -p) (q := -q) (by linarith) (by linarith) (by ring) (by ring) (by ring) (by ring)
          (by ring) (by ring) h3 h4 h1 h2
      · have hq' : q < 0 := lt_of_le_of_ne hq (hv'.resolve_left (by rw [hp']; simp))
        exact valley_core2 (p := -q) (q := p) (by linarith) (by rw [hp']) (by ring) (by ring) (by ring) (by ring)
          (by ring) (by ring) h2 h3 h4 h1

/-- **(NV) (2).** If `f(b) > min (f a) (f c) − (c − a)` for all `a < b < c`, the graph of `f` has no inscribed square. -/
theorem no_square_of_NV {f : ℝ → ℝ} (hNV : ∀ a b c, a < b → b < c → min (f a) (f c) - (c - a) < f b)
    {P v : ℝ × ℝ} (hv : v ≠ 0) (h1 : OnGraph f P) (h2 : OnGraph f (P + v)) (h3 : OnGraph f (P + v + J v))
    (h4 : OnGraph f (P + J v)) : False := by
  obtain ⟨a, b, c, hab, hbc, h⟩ := valley_of_square hv h1 h2 h3 h4
  have := hNV a b c hab hbc; linarith

/-- Known answers: (NV) holds for constants and for the identity (lines carry no inscribed square). -/
theorem NV_const (k : ℝ) : ∀ a b c : ℝ, a < b → b < c → min ((fun _ => k) a) ((fun _ => k) c) - (c - a) < (fun _ => k) b := by
  intro a b c h1 h2; simp only [min_self]; linarith

theorem NV_id : ∀ a b c : ℝ, a < b → b < c → min ((fun x => x) a) ((fun x => x) c) - (c - a) < (fun x => x) b := by
  intro a b c h1 h2; simp only; rw [min_eq_left (by linarith)]; linarith

/-- **Known answer**: the square with `a = 5794/407`, `b = 6082/407`, `s = 864/407`. Its corners
`P = (6658/407, 28)`, `v = (288/407, 864/407)` are a square `P, P+v, P+v+Jv, P+Jv`; for any `f` through them the valley of
`valley_core` (case `p < q`) is `(b, a + s, b + s)` with depth `= width = s = 864/407`. -/
theorem valley_known {f : ℝ → ℝ}
    (h1 : OnGraph f ((6658 / 407, 28) : ℝ × ℝ)) (h2 : OnGraph f ((6946 / 407, 12260 / 407) : ℝ × ℝ))
    (h3 : OnGraph f ((6082 / 407, 12548 / 407) : ℝ × ℝ)) (h4 : OnGraph f ((5794 / 407, 11684 / 407) : ℝ × ℝ)) :
    ((6658 / 407, 28) : ℝ × ℝ) + (288 / 407, 864 / 407) = (6946 / 407, 12260 / 407) ∧
    ((6658 / 407, 28) : ℝ × ℝ) + (288 / 407, 864 / 407) + J (288 / 407, 864 / 407) = (6082 / 407, 12548 / 407) ∧
    ((6658 / 407, 28) : ℝ × ℝ) + J (288 / 407, 864 / 407) = (5794 / 407, 11684 / 407) ∧
    min (f (6082 / 407)) (f (6946 / 407)) - f (6658 / 407) = 864 / 407 ∧
    (6946 / 407 : ℝ) - 6082 / 407 = 864 / 407 ∧ (6082 / 407 : ℝ) = 5794 / 407 + 288 / 407 := by
  simp only [OnGraph] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · ext <;> norm_num
  · ext <;> norm_num [J]
  · ext <;> norm_num [J]
  · rw [h1, h2, h3, min_eq_right (by norm_num)]; norm_num

/-- **Negative case**: the cubic `g(x) = −(5/3)x³ + (5/2)x² + (13/6)x` passes through the square `(0,0), (2,1), (1,3), (−1,2)`
(`P = 0`, `v = (2, 1)`), and accordingly violates (NV) at `(−1, 0, 1)`: `min (g(−1)) (g 1) − g 0 = 2 = 1 − (−1)`. -/
theorem valley_neg :
    let g : ℝ → ℝ := fun x => -(5 / 3) * x ^ 3 + 5 / 2 * x ^ 2 + 13 / 6 * x
    OnGraph g (0, 0) ∧ OnGraph g ((0, 0) + (2, 1)) ∧ OnGraph g ((0, 0) + (2, 1) + J (2, 1)) ∧
      OnGraph g ((0, 0) + J (2, 1)) ∧ min (g (-1)) (g 1) - g 0 = 1 - (-1) := by
  simp only [OnGraph, J, Prod.mk_add_mk]; norm_num

/-- The non-degeneracy `v ≠ 0` is needed: a degenerate "square" (`v = 0`) lies on the graph of `x ↦ x`, which has no valley. -/
theorem valley_needs_nondeg : OnGraph (fun x => x) ((0, 0) : ℝ × ℝ) ∧
    ¬ ∃ a b c : ℝ, a < b ∧ b < c ∧ min a c - b = c - a := by
  refine ⟨rfl, ?_⟩
  rintro ⟨a, b, c, h1, h2, h⟩
  rw [min_eq_left (by linarith)] at h; linarith

end

end Gap.ParW131

/-! ## Axioms -/

#print axioms Gap.ParW131.continuousOn_q_tube
#print axioms Gap.ParW131.sign_const
#print axioms Gap.ParW131.fibre_nonempty
#print axioms Gap.ParW131.tube_height
#print axioms Gap.ParW131.no_levelData_of_fibreHeights
#print axioms Gap.ParW131.fibreHeights_smul
#print axioms Gap.ParW131.fibreHeights_shift
#print axioms Gap.ParW131.continuous_ramp
#print axioms Gap.ParW131.continuous_plat
#print axioms Gap.ParW131.ramp_of_nonpos
#print axioms Gap.ParW131.ramp_of_ge
#print axioms Gap.ParW131.ramp_of_mem
#print axioms Gap.ParW131.ramp_nonneg
#print axioms Gap.ParW131.ramp_le
#print axioms Gap.ParW131.ramp_mono
#print axioms Gap.ParW131.ramp_q_bounds
#print axioms Gap.ParW131.ramp_q_anti
#print axioms Gap.ParW131.ramp_q_mono
#print axioms Gap.ParW131.ramp_fibre_left
#print axioms Gap.ParW131.ramp_fibre_right
#print axioms Gap.ParW131.ramp_fibreHeights
#print axioms Gap.ParW131.plat_q
#print axioms Gap.ParW131.plat_fibreHeights
#print axioms Gap.ParW131.ramp_no_levelData
#print axioms Gap.ParW131.plat_no_levelData
#print axioms Gap.ParW131.log_const_of_eq
#print axioms Gap.ParW131.ramp_not_in_LD'
#print axioms Gap.ParW131.plat_not_in_LD'
#print axioms Gap.ParW131.ramp_known
#print axioms Gap.ParW131.not_fibreHeights_of_levelData
#print axioms Gap.ParW131.continuous_stair
#print axioms Gap.ParW131.stair_p0
#print axioms Gap.ParW131.stair_p1
#print axioms Gap.ParW131.stair_p2
#print axioms Gap.ParW131.stair_p3
#print axioms Gap.ParW131.stair_left
#print axioms Gap.ParW131.stair_right
#print axioms Gap.ParW131.stair_fibreA_s1
#print axioms Gap.ParW131.stair_fibreA_s2
#print axioms Gap.ParW131.stair_B_zero
#print axioms Gap.ParW131.stair_isLevelData
#print axioms Gap.ParW131.stair_not_fibreHeights
#print axioms Gap.ParW131.stair_known
#print axioms Gap.ParW131.lemmaM
#print axioms Gap.ParW131.lemmaW_i
#print axioms Gap.ParW131.lemmaW_iii
#print axioms Gap.ParW131.lemmaW_iii_needs_mono
#print axioms Gap.ParW131.tent1_left
#print axioms Gap.ParW131.tent1_right
#print axioms Gap.ParW131.tent1_neg
#print axioms Gap.ParW131.tent1_big
#print axioms Gap.ParW131.lemmaTS
#print axioms Gap.ParW131.lemmaTS_rho_zero
#print axioms Gap.ParW131.lemmaTS_known
#print axioms Gap.ParW131.le_chord_of_local_midpoint
#print axioms Gap.ParW131.convexOn_of_local_midpoint
#print axioms Gap.ParW131.lemmaB
#print axioms Gap.ParW131.lemmaB_neg
#print axioms Gap.ParW131.mono_sum
#print axioms Gap.ParW131.thmH_b_not_monotone
#print axioms Gap.ParW131.thmH_b_not_antitone
#print axioms Gap.ParW131.thmH_b_needs_steep
#print axioms Gap.ParW131.oscLower_of_uniform_limit
#print axioms Gap.ParW131.thmH_b
#print axioms Gap.ParW131.thmH_a_equicont
#print axioms Gap.ParW131.locMinVals_countable
#print axioms Gap.ParW131.ChordLen.eq_iff
#print axioms Gap.ParW131.ChordLen.pos
#print axioms Gap.ParW131.last_le
#print axioms Gap.ParW131.first_le
#print axioms Gap.ParW131.near_lt
#print axioms Gap.ParW131.below_near
#print axioms Gap.ParW131.lemmaA_peak
#print axioms Gap.ParW131.lemmaA_valley
#print axioms Gap.ParW131.triple_of_not_monotone
#print axioms Gap.ParW131.lemmaA
#print axioms Gap.ParW131.chordLen_spec
#print axioms Gap.ParW131.F3_strictMono
#print axioms Gap.ParW131.F3_surj
#print axioms Gap.ParW131.F3_levelData
#print axioms Gap.ParW131.lemmaA_affine_neg
#print axioms Gap.ParW131.valley_core
#print axioms Gap.ParW131.valley_core2
#print axioms Gap.ParW131.valley_of_square
#print axioms Gap.ParW131.no_square_of_NV
#print axioms Gap.ParW131.NV_const
#print axioms Gap.ParW131.NV_id
#print axioms Gap.ParW131.valley_known
#print axioms Gap.ParW131.valley_neg
#print axioms Gap.ParW131.valley_needs_nondeg
