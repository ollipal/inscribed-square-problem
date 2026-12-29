import Mathlib
import Gap.ParW522

/-!
# ParW523: the places that are not flat form a lattice or the line; exceptional heights are countable

Not used by the theorems that the papers name; other files here import it.

`FlatAt F y ξ`: some member is `≡ y` near `ξ`. `C F y`: the set of places that are not flat. Families, `Good`, `NoRob`: ParW522.

**Proved, without named hypothesis.**
* `rob_of_cell`: a triangular cell of the five numbers, in any order and with signs, on a continuous image of the 5-cube gives a robust four.
* `flat_of_nocross` (i): no strict crossing of `y` over an open interval ⟹ one member is `≡ y` on it. `cross_near`: strict crossings near each point of `C_y`.
* `C_of_cross`: a member that crosses `y` strictly over `[l, r]` and has no horizontal piece at `y` meets `C_y` in `[l, r]`.
* **`X_countable`**: the heights `X F` at which some member crosses without meeting `C_y` are countable.
* `C_add`, `lattice_or_univ` (ii): without robust four `C_y` is closed under `ξ₀ - ξ₁ + ξ₂`; with two points it is `a + dℤ` or `ℝ`. `two_points` (iii): below a cap `C_y` has two points, except at the heights of horizontal pieces of this member (countable: `flat_countable`). `good_of_univ`.

**Remark.** "`C_y` is lower semicontinuous in `y`" is false: for `F` increasing with plateaus at the heights `1/n` the family `{min(c, F), max(c, F)}` has `C_0 = {0}` and `C_{1/n} = ∅` (at each end of a plateau one of the two members with `c = 1/n` is flat). It holds along heights outside `X F`.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473 Gap.ParW520 Gap.ParW521 Gap.ParW522
namespace Gap.ParW523

/-- **A cell gives a robust four**: a continuous image of the 5-cube on which the five numbers, permuted and with signs, form a triangular cell. -/
theorem rob_of_cell {Y : Fin 4 → Mem} {s : Fin 4 → ℝ × ℝ → ℝ} (hs : ∀ j, IsSide (Y j) (s j)) {h : (Fin 5 → ℝ) → (Fin 5 → ℝ)} (ch : Continuous h) {T : Fin 5 → ℝ} (hT : ∀ i, T i = 1 ∨ T i = -1)
    (σ : Equiv.Perm (Fin 5)) (cell : TCell (fun x i => T i * Phi s (h x) (σ i)) (fun _ => 0))
    (ne : ∀ x ∈ Q 5, ¬ (h x 0 = h x 1 ∧ h x 1 = h x 2 ∧ h x 2 = h x 3)) : Rob Y := by
  have Tne : ∀ i, T i ≠ 0 := fun i => by rcases hT i with h | h <;> rw [h] <;> norm_num
  have Tab : ∀ i, |T i| = 1 := fun i => by rcases hT i with h | h <;> rw [h] <;> norm_num
  obtain ⟨ε, ε0, op⟩ := tcell_near cell
  refine ⟨s, hs, h '' Q 5, isCompact_Icc.image ch, ?_, ε, ε0, fun G cG hG => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ne x hx
  obtain ⟨x, hx, ex⟩ := tcell_zero (op (fun x i => T i * G (h x) (σ i)) (continuousOn_pi.2 fun i => continuousOn_const.mul ((continuous_apply (σ i)).comp_continuousOn (cG.comp ch.continuousOn (mapsTo_image _ _)))) (fun x hx i => by
    rw [← mul_sub, abs_mul, Tab, one_mul]; exact hG _ (mem_image_of_mem _ hx) (σ i)))
  refine ⟨h x, mem_image_of_mem _ hx, funext fun i => ?_⟩
  have := (mul_eq_zero.1 (congrFun ex (σ.symm i))).resolve_left (Tne _)
  simpa using this

variable {F : Set Mem} {Y : Mem}

/-! ## Flat places -/

/-- `ξ` is flat at the height `y`: some member is `≡ y` near `ξ`. -/
def FlatAt (F : Set Mem) (y ξ : ℝ) : Prop := ∃ Z ∈ F, ∃ a b : ℝ, a < ξ ∧ ξ < b ∧ ∀ x ∈ Ioo a b, Z.On x y

/-- The set `C_y` of places that are not flat. -/
def C (F : Set Mem) (y : ℝ) : Set ℝ := {ξ | ¬ FlatAt F y ξ}

lemma C_closed (y : ℝ) : IsClosed (C F y) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ξ hξ => ?_)
  obtain ⟨Z, hZ, a, b, h1, h2, H⟩ := not_not.1 hξ
  filter_upwards [Ioo_mem_nhds h1 h2] with x hx
  exact not_not.2 ⟨Z, hZ, a, b, hx.1, hx.2, H⟩

lemma on_eq (mY : ParW521.Mod {Y}) {a b y : ℝ} (h : ∀ x ∈ Ioo a b, Y.On x y) : ∀ x ∈ Ioo a b, Y.lo x = y ∧ Y.hi x = y := fun x hx => by
  refine ⟨le_antisymm (h x hx).1 (not_lt.1 fun k => ?_), le_antisymm (not_lt.1 fun k => ?_) (h x hx).2⟩
  · obtain ⟨c, d, h1, h2, h3, H⟩ := near_bot mY hx k
    exact absurd (h c ⟨h1, h2.trans h3⟩).2 (not_le.2 (H c ⟨le_rfl, h2.le⟩))
  · obtain ⟨c, d, h1, h2, h3, H⟩ := near_top mY hx k
    exact absurd (h c ⟨h1, h2.trans h3⟩).1 (not_le.2 (H c ⟨le_rfl, h2.le⟩))

/-- Beside a flat member no member is on both sides. -/
lemma flat_side (h : Fam F) {Z : Mem} (hZ : Z ∈ F) (hY : Y ∈ F) {A : Set ℝ} {y : ℝ} (H : ∀ x ∈ A, Z.On x y) : (∀ x ∈ A, Y.lo x ≤ y) ∨ ∀ x ∈ A, (y : EReal) ≤ Y.hi x := by
  rcases h.tot Y hY Z hZ with l | l
  · exact Or.inl fun x hx => (l.1 x).trans (H x hx).1
  · exact Or.inr fun x hx => (H x hx).2.trans (l.2 x)

/-- **(i)**: over an interval without strict crossing of `y` some member is `≡ y`. -/
theorem flat_of_nocross (h : Fam F) {a b y : ℝ} (ab : a < b) (nc : ∀ Z ∈ F, ∀ l r : ℝ, a < l → l < r → r < b → ¬ (Up Z l r y ∨ Down Z l r y)) : ∃ U ∈ F, ∀ x ∈ Ioo a b, U.On x y := by
  have two : ∀ Z ∈ F, (∀ x ∈ Ioo a b, Z.lo x ≤ y) ∨ ∀ x ∈ Ioo a b, (y : EReal) ≤ Z.hi x := fun Z hZ => by
    by_contra k
    push Not at k
    obtain ⟨⟨r, hr, r1⟩, l, hl, l1⟩ := k
    rcases lt_trichotomy l r with e | e | e
    · exact nc Z hZ l r hl.1 e hr.2 (Or.inl ⟨l1, r1⟩)
    · subst e; exact absurd (r1.trans_le (Z.le l)) (not_lt.2 l1.le)
    · exact nc Z hZ r l hr.1 e hl.2 (Or.inr ⟨r1, l1⟩)
  let S : Set Mem := {Z ∈ F | ∀ x ∈ Ioo a b, (y : EReal) ≤ Z.hi x}
  have nS : S.Nonempty := by
    have hx : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    obtain ⟨Z, hZ, o⟩ := h.cov ((a + b) / 2) (y + 1)
    refine ⟨Z, hZ, (two Z hZ).resolve_left fun k => ?_⟩
    obtain ⟨c, d, h1, h2, h3, H⟩ := near_top (h.m1 hZ) hx ((co (by linarith : y < y + 1)).trans_le o.2)
    exact absurd (k c ⟨h1, h2.trans h3⟩) (not_le.2 (H c ⟨le_rfl, h2.le⟩))
  obtain ⟨U, hU, lb, H⟩ := h.inf S (fun Z hZ => hZ.1) nS
  refine ⟨U, hU, fun x hx => ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩⟩
  · obtain ⟨Z, hZ, l, j⟩ := h.below hU k
    exact absurd (lb Z ⟨hZ, (two Z hZ).resolve_left fun q => absurd (q x hx) (not_le.2 j)⟩) (not_le_of_gt l)
  · obtain ⟨Z, hZ, j⟩ := H x y k
    exact absurd (hZ.2 x hx) (not_le.2 j)

/-- Near a point of `C_y` there are strict crossings of `y`. -/
theorem cross_near (h : Fam F) {y ξ a b : ℝ} (hξ : ξ ∈ C F y) (h1 : a < ξ) (h2 : ξ < b) : ∃ Z ∈ F, ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧ (Up Z l r y ∨ Down Z l r y) := by
  by_contra k
  push Not at k
  obtain ⟨U, hU, H⟩ := flat_of_nocross (F := F) h (h1.trans h2) (y := y) fun Z hZ l r a1 a2 a3 o => by
    have := k Z hZ l r a1 a2 a3
    rcases o with o | o
    · exact this.1 o
    · exact this.2 o
  exact hξ ⟨U, hU, a, b, h1, h2, H⟩

/-- A member that crosses `y` over `[l, r]` and has no horizontal piece at `y` meets `C_y` there. -/
theorem C_of_cross (h : Fam F) (hY : Y ∈ F) {l r y : ℝ} (lr : l < r) (o : Up Y l r y ∨ Down Y l r y) (nf : ¬ Flat Y y) : (C F y ∩ Icc l r).Nonempty := by
  by_contra k
  rw [not_nonempty_iff_eq_empty] at k
  have fl : ∀ ξ ∈ Icc l r, FlatAt F y ξ := fun ξ hξ => not_not.1 fun j => (k ▸ (⟨j, hξ⟩ : ξ ∈ C F y ∩ Icc l r) : ξ ∈ (∅ : Set ℝ))
  let A : Set ℝ := {ξ | ∀ᶠ x in 𝓝 ξ, Y.lo x ≤ y}
  let B : Set ℝ := {ξ | ∀ᶠ x in 𝓝 ξ, (y : EReal) ≤ Y.hi x}
  have oA : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx => (eventually_eventually_nhds.2 hx)
  have oB : IsOpen B := isOpen_iff_mem_nhds.2 fun x hx => (eventually_eventually_nhds.2 hx)
  have cov : Icc l r ⊆ A ∪ B := fun ξ hξ => by
    obtain ⟨Z, hZ, a, b, h1, h2, H⟩ := fl ξ hξ
    rcases flat_side h hZ hY H with q | q
    · exact Or.inl (mem_of_superset (Ioo_mem_nhds h1 h2) q)
    · exact Or.inr (mem_of_superset (Ioo_mem_nhds h1 h2) q)
  have dis : ∀ ξ, ξ ∈ A → ξ ∈ B → False := fun ξ hA hB => by
    obtain ⟨a, b, ⟨h1, h2⟩, H⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hA.and hB)
    exact nf (flat_of_on (h.m1 hY) (h1.trans h2) fun x hx => H hx)
  have lA : ∀ x, Y.hi x < y → x ∉ B := fun x hx hB => absurd hB.self_of_nhds (not_le.2 hx)
  have rB : ∀ x, (y : EReal) < Y.lo x → x ∉ A := fun x hx hA => absurd hA.self_of_nhds (not_le.2 hx)
  have L : l ∈ Icc l r := ⟨le_rfl, lr.le⟩
  have R : r ∈ Icc l r := ⟨lr.le, le_rfl⟩
  obtain ⟨ξ, -, h1, h2⟩ : (Icc l r ∩ (A ∩ B)).Nonempty := by
    rcases o with o | o
    · exact isPreconnected_Icc A B oA oB cov ⟨l, L, (cov L).resolve_right (lA l o.1)⟩ ⟨r, R, (cov R).resolve_left (rB r o.2)⟩
    · exact isPreconnected_Icc A B oA oB cov ⟨r, R, (cov R).resolve_right (lA r o.2)⟩ ⟨l, L, (cov L).resolve_left (rB l o.1)⟩
  exact dis ξ h1 h2

/-- The heights of the horizontal pieces of one member are countable. -/
lemma flat_countable (Y : Mem) : {y | Flat Y y}.Countable := by
  have : ∀ y : {y | Flat Y y}, ∃ q : ℚ, Y.lo (q : ℝ) = (y : ℝ) := fun ⟨y, a, b, ab, H⟩ => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ab
    exact ⟨q, (H q ⟨h1, h2⟩).1⟩
  choose q hq using this
  refine countable_coe_iff.1 (Function.Injective.countable (f := q) fun y z e => Subtype.ext (EReal.coe_injective ?_))
  rw [← hq y, ← hq z, e]

/-! ## Strict crossings are open -/

lemma up_open {l r y : ℝ} (o : Up Y l r y) : ∃ ε > 0, ∀ y', |y' - y| < ε → Up Y l r y' := by
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 o.1
  obtain ⟨d, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 o.2
  have h2 := EReal.coe_lt_coe_iff.1 h2; have h3 := EReal.coe_lt_coe_iff.1 h3
  refine ⟨min (y - c) (d - y), lt_min (by linarith) (by linarith), fun y' hy => ?_⟩
  have a := abs_lt.1 hy
  exact ⟨h1.trans (co (by linarith [min_le_left (y - c) (d - y)])), (co (by linarith [min_le_right (y - c) (d - y)])).trans h4⟩

lemma up_flipY {l r y : ℝ} : Up (flipY Y) l r (-y) ↔ Down Y l r y := by simp only [Up, Down, flipY_hi_lt, flipY_lt_lo]
lemma down_flipY {l r y : ℝ} : Down (flipY Y) l r (-y) ↔ Up Y l r y := by simp only [Up, Down, flipY_hi_lt, flipY_lt_lo]

lemma down_open {l r y : ℝ} (o : Down Y l r y) : ∃ ε > 0, ∀ y', |y' - y| < ε → Down Y l r y' := by
  obtain ⟨ε, ε0, H⟩ := up_open (up_flipY.2 o)
  exact ⟨ε, ε0, fun y' hy => up_flipY.1 (H (-y') (by rw [show -y' - -y = -(y' - y) by ring, abs_neg]; exact hy))⟩

lemma cross_open {l r y : ℝ} (o : Up Y l r y ∨ Down Y l r y) : ∃ ε > 0, ∀ y', |y' - y| < ε → Up Y l r y' ∨ Down Y l r y' := by
  rcases o with o | o
  · obtain ⟨ε, ε0, H⟩ := up_open o; exact ⟨ε, ε0, fun y' hy => Or.inl (H y' hy)⟩
  · obtain ⟨ε, ε0, H⟩ := down_open o; exact ⟨ε, ε0, fun y' hy => Or.inr (H y' hy)⟩

/-- A crossing stays one over a slightly smaller interval with rational ends. -/
lemma cross_rat {l r y : ℝ} (lr : l < r) (o : Up Y l r y ∨ Down Y l r y) : ∃ p q : ℚ, l < p ∧ (p : ℝ) < q ∧ (q : ℝ) < r ∧ (Up Y p q y ∨ Down Y p q y) := by
  have g : ∀ {P : ℝ → ℝ → Prop}, (∀ᶠ x in 𝓝 l, ∀ᶠ z in 𝓝 r, P x z) → ∃ p q : ℚ, l < p ∧ (p : ℝ) < q ∧ (q : ℝ) < r ∧ P p q := fun {P} H => by
    obtain ⟨u, hu, Hu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (mem_nhdsWithin_of_mem_nhds H : _ ∈ 𝓝[≥] l)
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show l < min u ((l + r) / 2) from lt_min hu (by linarith))
    rw [lt_min_iff] at p2
    obtain ⟨v, hv, Hv⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (mem_nhdsWithin_of_mem_nhds (Hu ⟨p1.le, p2.1⟩) : _ ∈ 𝓝[≤] r)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show max v ((l + r) / 2) < r from max_lt hv (by linarith))
    rw [max_lt_iff] at q1
    exact ⟨p, q, p1, by linarith [p2.2, q1.2], q2, Hv ⟨q1.1, q2.le⟩⟩
  rcases o with o | o
  · obtain ⟨p, q, a, b, c, d⟩ := g (P := fun x z => Up Y x z y) ((Y.usc l y o.1).mono fun x hx => (Y.lsc r y o.2).mono fun z hz => ⟨hx, hz⟩)
    exact ⟨p, q, a, b, c, Or.inl d⟩
  · obtain ⟨p, q, a, b, c, d⟩ := g (P := fun x z => Down Y x z y) ((Y.lsc l y o.1).mono fun x hx => (Y.usc r y o.2).mono fun z hz => ⟨hx, hz⟩)
    exact ⟨p, q, a, b, c, Or.inr d⟩

/-- **The exceptional heights**: a member crosses `y` over `[l, r]` without meeting `C_y`. -/
def X (F : Set Mem) : Set ℝ := {y | ∃ Y ∈ F, ∃ l r : ℝ, l < r ∧ (Up Y l r y ∨ Down Y l r y) ∧ C F y ∩ Icc l r = ∅}

/-- **The exceptional heights are countable.** -/
theorem X_countable (h : Fam F) : (X F).Countable := by
  let E : ℚ × ℚ → Set ℝ := fun t => {y | ∃ Y ∈ F, (t.1 : ℝ) < t.2 ∧ (Up Y t.1 t.2 y ∨ Down Y t.1 t.2 y) ∧ C F y ∩ Icc (t.1 : ℝ) t.2 = ∅}
  have sub : X F ⊆ ⋃ t, E t := by
    rintro y ⟨Y, hY, l, r, lr, o, e⟩
    obtain ⟨p, q, a, b, c, d⟩ := cross_rat lr o
    refine mem_iUnion.2 ⟨(p, q), Y, hY, b, d, ?_⟩
    exact subset_empty_iff.1 (e ▸ inter_subset_inter_right _ (Icc_subset_Icc a.le c.le))
  refine (countable_iUnion fun t => ?_).mono sub
  -- near each of its points `E t` is countable
  have loc : ∀ y ∈ E t, ∃ U ∈ 𝓝 y, (E t ∩ U).Countable := by
    rintro y ⟨Y, hY, b, d, e⟩
    obtain ⟨ε, ε0, H⟩ := cross_open d
    refine ⟨Metric.ball y ε, Metric.ball_mem_nhds _ ε0, (flat_countable Y).mono ?_⟩
    rintro y' ⟨⟨-, -, -, -, e'⟩, hy'⟩
    by_contra nf
    have := C_of_cross h hY b (H y' hy') nf
    rw [e'] at this; exact not_nonempty_empty this
  choose! U hU cU using loc
  obtain ⟨T, hT, cT, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := E t) (f := U) fun y hy => mem_nhdsWithin_of_mem_nhds (hU y hy)
  refine (cT.biUnion fun y hy => cU y (hT hy)).mono fun y hy => ?_
  obtain ⟨z, hz, k⟩ := mem_iUnion₂.1 (hc hy)
  exact mem_iUnion₂.2 ⟨z, hz, hy, k⟩

/-! ## (ii): `C_y` is closed under `ξ₀ - ξ₁ + ξ₂` -/

lemma cross_sgn {l r y : ℝ} (o : Up Y l r y ∨ Down Y l r y) {s} (hs : IsSide Y s) : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ ε > 0, ∀ y', |y' - y| < ε → τ * s (l, y') < 0 ∧ 0 < τ * s (r, y') := by
  rcases o with o | o
  · obtain ⟨ε, ε0, H⟩ := up_open o
    refine ⟨-1, Or.inr rfl, ε, ε0, fun y' hy => ?_⟩
    have a1 := (hs.pos l y').2 (H y' hy).1; have a2 := (hs.neg r y').2 (H y' hy).2
    constructor <;> linarith
  · obtain ⟨ε, ε0, H⟩ := down_open o
    refine ⟨1, Or.inl rfl, ε, ε0, fun y' hy => ?_⟩
    have a1 := (hs.neg l y').2 (H y' hy).1; have a2 := (hs.pos r y').2 (H y' hy).2
    constructor <;> linarith

lemma Phi0 (s) (z) : Phi s z 0 = s 0 (z 0, z 4) := rfl
lemma Phi1 (s) (z) : Phi s z 1 = s 1 (z 1, z 4) := rfl
lemma Phi2 (s) (z) : Phi s z 2 = s 2 (z 2, z 4) := rfl
lemma Phi3 (s) (z) : Phi s z 3 = s 3 (z 3, z 4) := rfl
lemma Phi4 (s) (z) : Phi s z 4 = z 0 - z 1 + z 2 - z 3 := rfl

theorem C_add (h : Fam F) (nr : NoRob F) {y ξ₀ ξ₁ ξ₂ : ℝ} (h0 : ξ₀ ∈ C F y) (h1 : ξ₁ ∈ C F y) (h2 : ξ₂ ∈ C F y) : ξ₀ - ξ₁ + ξ₂ ∈ C F y := by
  by_cases q : ξ₀ = ξ₁
  · rwa [q, sub_self, zero_add]
  by_contra k
  obtain ⟨Z, hZ, a, b, k1, k2, H⟩ := not_not.1 k
  have H := on_eq (h.m1 hZ) H
  obtain ⟨δ, δ0, d1, d2, d3⟩ : ∃ δ > 0, 4 * δ ≤ ξ₀ - ξ₁ + ξ₂ - a ∧ 4 * δ ≤ b - (ξ₀ - ξ₁ + ξ₂) ∧ 4 * δ ≤ |ξ₀ - ξ₁| := by
    have := abs_pos.2 (sub_ne_zero.2 q)
    refine ⟨min (min (ξ₀ - ξ₁ + ξ₂ - a) (b - (ξ₀ - ξ₁ + ξ₂))) |ξ₀ - ξ₁| / 4, by have := lt_min (lt_min (sub_pos.2 k1) (sub_pos.2 k2)) this; positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min (ξ₀ - ξ₁ + ξ₂ - a) (b - (ξ₀ - ξ₁ + ξ₂))) |ξ₀ - ξ₁|).trans (min_le_left _ _); linarith
    · have := (min_le_left (min (ξ₀ - ξ₁ + ξ₂ - a) (b - (ξ₀ - ξ₁ + ξ₂))) |ξ₀ - ξ₁|).trans (min_le_right _ _); linarith
    · have := min_le_right (min (ξ₀ - ξ₁ + ξ₂ - a) (b - (ξ₀ - ξ₁ + ξ₂))) |ξ₀ - ξ₁|; linarith
  obtain ⟨Y₀, hY₀, l₀, r₀, a0, b0, c0, o0⟩ := cross_near h h0 (show ξ₀ - δ < ξ₀ by linarith) (show ξ₀ < ξ₀ + δ by linarith)
  obtain ⟨Y₁, hY₁, l₁, r₁, a1, b1, c1, o1⟩ := cross_near h h1 (show ξ₁ - δ < ξ₁ by linarith) (show ξ₁ < ξ₁ + δ by linarith)
  obtain ⟨Y₂, hY₂, l₂, r₂, a2, b2, c2, o2⟩ := cross_near h h2 (show ξ₂ - δ < ξ₂ by linarith) (show ξ₂ < ξ₂ + δ by linarith)
  let W : Fin 4 → Mem := ![Y₀, Y₁, Y₂, Z]
  refine nr W (fun j => by fin_cases j <;> assumption) ?_
  choose s hs using fun j => (W j).side
  obtain ⟨τ₀, t0, e0, e0', S0⟩ := cross_sgn o0 (hs 0)
  obtain ⟨τ₁, t1, e1, e1', S1⟩ := cross_sgn o1 (hs 1)
  obtain ⟨τ₂, t2, e2, e2', S2⟩ := cross_sgn o2 (hs 2)
  set e := min (min e0 e1) e2 / 2 with he
  have e' : 0 < e := by have := lt_min (lt_min e0' e1') e2'; rw [he]; positivity
  have ee : 2 * e = min (min e0 e1) e2 := by rw [he]; ring
  have q0 : e < e0 := by have := (min_le_left (min e0 e1) e2).trans (min_le_left _ _); linarith
  have q1 : e < e1 := by have := (min_le_left (min e0 e1) e2).trans (min_le_right _ _); linarith
  have q2 : e < e2 := by have := min_le_right (min e0 e1) e2; linarith
  set c := ξ₀ - ξ₁ + ξ₂ with hc
  let g : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun x => ![l₀ + x 0 * (r₀ - l₀), l₁ + x 1 * (r₁ - l₁), l₂ + x 2 * (r₂ - l₂), c + (2 * x 3 - 1) * (7 / 2 * δ), y + (2 * x 4 - 1) * e]
  have cg : Continuous g := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [g] <;> fun_prop
  have m : ∀ x ∈ Q 5, ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun x hx i => ⟨hx.1 i, hx.2 i⟩
  have r0 : ∀ x ∈ Q 5, l₀ ≤ g x 0 ∧ g x 0 ≤ r₀ := fun x hx => by
    have := m x hx 0; show l₀ ≤ l₀ + x 0 * (r₀ - l₀) ∧ l₀ + x 0 * (r₀ - l₀) ≤ r₀; constructor <;> nlinarith
  have r1 : ∀ x ∈ Q 5, l₁ ≤ g x 1 ∧ g x 1 ≤ r₁ := fun x hx => by
    have := m x hx 1; show l₁ ≤ l₁ + x 1 * (r₁ - l₁) ∧ l₁ + x 1 * (r₁ - l₁) ≤ r₁; constructor <;> nlinarith
  have r2 : ∀ x ∈ Q 5, l₂ ≤ g x 2 ∧ g x 2 ≤ r₂ := fun x hx => by
    have := m x hx 2; show l₂ ≤ l₂ + x 2 * (r₂ - l₂) ∧ l₂ + x 2 * (r₂ - l₂) ≤ r₂; constructor <;> nlinarith
  have r3 : ∀ x ∈ Q 5, g x 3 ∈ Ioo a b := fun x hx => by
    have := m x hx 3; show c + (2 * x 3 - 1) * (7 / 2 * δ) ∈ Ioo a b; constructor <;> nlinarith
  have r4 : ∀ x ∈ Q 5, |g x 4 - y| ≤ e := fun x hx => by
    have := m x hx 4; show |y + (2 * x 4 - 1) * e - y| ≤ e; rw [abs_le]; constructor <;> nlinarith
  refine rob_of_cell hs cg (T := ![τ₀, τ₁, τ₂, -1, 1]) (fun i => by fin_cases i <;> simp [t0, t1, t2]) (Equiv.swap 3 4) ⟨?_, fun i x hx _ e0 => ?_, fun i x hx _ e0 => ?_⟩ fun x hx => ?_
  · exact (continuous_pi fun i => continuous_const.mul ((continuous_apply _).comp ((Phi_cont fun j => (hs j).cont).comp cg))).continuousOn
  · have p0 := r0 x hx; have p1 := r1 x hx; have p2 := r2 x hx; have p4 := r4 x hx
    fin_cases i
    · have : g x 0 = l₀ := by show l₀ + x 0 * (r₀ - l₀) = _; rw [show x 0 = 0 from e0]; ring
      show τ₀ * Phi s (g x) 0 < 0
      rw [Phi0, this]; exact (S0 _ (by linarith)).1
    · have : g x 1 = l₁ := by show l₁ + x 1 * (r₁ - l₁) = _; rw [show x 1 = 0 from e0]; ring
      show τ₁ * Phi s (g x) 1 < 0
      rw [Phi1, this]; exact (S1 _ (by linarith)).1
    · have : g x 2 = l₂ := by show l₂ + x 2 * (r₂ - l₂) = _; rw [show x 2 = 0 from e0]; ring
      show τ₂ * Phi s (g x) 2 < 0
      rw [Phi2, this]; exact (S2 _ (by linarith)).1
    · have : g x 3 = c - 7 / 2 * δ := by show c + (2 * x 3 - 1) * (7 / 2 * δ) = _; rw [show x 3 = 0 from e0]; ring
      show -1 * Phi s (g x) 4 < 0
      rw [Phi4, this]; linarith
    · have : g x 4 = y - e := by show y + (2 * x 4 - 1) * e = _; rw [show x 4 = 0 from e0]; ring
      show 1 * Phi s (g x) 3 < 0
      rw [Phi3, this, one_mul, (hs 3).neg]
      show _ < Z.lo _
      rw [(H _ (r3 x hx)).1]; exact co (by linarith)
  · have p0 := r0 x hx; have p1 := r1 x hx; have p2 := r2 x hx; have p4 := r4 x hx
    fin_cases i
    · have : g x 0 = r₀ := by show l₀ + x 0 * (r₀ - l₀) = _; rw [show x 0 = 1 from e0]; ring
      show 0 < τ₀ * Phi s (g x) 0
      rw [Phi0, this]; exact (S0 _ (by linarith)).2
    · have : g x 1 = r₁ := by show l₁ + x 1 * (r₁ - l₁) = _; rw [show x 1 = 1 from e0]; ring
      show 0 < τ₁ * Phi s (g x) 1
      rw [Phi1, this]; exact (S1 _ (by linarith)).2
    · have : g x 2 = r₂ := by show l₂ + x 2 * (r₂ - l₂) = _; rw [show x 2 = 1 from e0]; ring
      show 0 < τ₂ * Phi s (g x) 2
      rw [Phi2, this]; exact (S2 _ (by linarith)).2
    · have : g x 3 = c + 7 / 2 * δ := by show c + (2 * x 3 - 1) * (7 / 2 * δ) = _; rw [show x 3 = 1 from e0]; ring
      show 0 < -1 * Phi s (g x) 4
      rw [Phi4, this]; linarith
    · have : g x 4 = y + e := by show y + (2 * x 4 - 1) * e = _; rw [show x 4 = 1 from e0]; ring
      show 0 < 1 * Phi s (g x) 3
      rw [Phi3, this, one_mul, (hs 3).pos]
      show Z.hi _ < _
      rw [(H _ (r3 x hx)).2]; exact co (by linarith)
  · rintro ⟨k, -⟩
    have p0 := r0 x hx; have p1 := r1 x hx
    rcases abs_cases (ξ₀ - ξ₁) with ⟨u, -⟩ | ⟨u, -⟩ <;> linarith

/-- **(iii)**: below a cap `C_y` has two points, at every height at which the member has no horizontal piece. -/
theorem two_points (h : Fam F) (hY : Y ∈ F) {L M y : ℝ} (hc : Cap Y L M) (hy : y ∈ Ioo L M) (nf : ¬ Flat Y y) : ∃ a ∈ C F y, ∃ b ∈ C F y, a < b := by
  obtain ⟨p, m, q, pm, mq, h1, h2, h3⟩ := hc
  obtain ⟨u, v, ⟨a1, a2⟩, H⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Y.lsc m y ((co hy.2).trans h2))
  have b1 := max_lt a1 pm; have b2 := lt_min a2 mq
  have c1 := le_max_left u p; have c2 := le_max_right u p; have c3 := min_le_left v q; have c4 := min_le_right v q
  obtain ⟨a, ha, ha'⟩ := C_of_cross h hY (l := p) (r := (max u p + m) / 2) (y := y) (by linarith) (Or.inl ⟨h1.trans (co hy.1), H ⟨by linarith, by linarith⟩⟩) nf
  obtain ⟨b, hb, hb'⟩ := C_of_cross h hY (l := (m + min v q) / 2) (r := q) (y := y) (by linarith) (Or.inr ⟨H ⟨by linarith, by linarith⟩, h3.trans (co hy.1)⟩) nf
  exact ⟨a, ha, b, hb, by linarith [ha'.2, hb'.1]⟩

/-- **(ii)**: if `C_y` has two points, it is a lattice `v + dℤ` or the whole line. -/
theorem lattice_or_univ (h : Fam F) (nr : NoRob F) {y a b : ℝ} (ha : a ∈ C F y) (hb : b ∈ C F y) (ab : a < b) : C F y = univ ∨ ∃ d > 0, ∀ x, x ∈ C F y ↔ ∃ n : ℤ, x = a + n * d := by
  let G : AddSubgroup ℝ := {
    carrier := {t | a + t ∈ C F y}
    zero_mem' := by simpa using ha
    add_mem' := fun {s t} hs ht => by
      have := C_add h nr hs ha ht
      show a + (s + t) ∈ C F y
      convert this using 1; ring
    neg_mem' := fun {s} hs => by
      have := C_add h nr ha hs ha
      show a + -s ∈ C F y
      convert this using 1; ring }
  have mG : ∀ x, x ∈ C F y ↔ x - a ∈ G := fun x => by show _ ↔ a + (x - a) ∈ C F y; rw [add_sub_cancel]
  rcases G.dense_or_cyclic with D | ⟨d, hd⟩
  · left
    refine (C_closed y).closure_eq ▸ eq_univ_of_forall fun x => ?_
    rw [Metric.mem_closure_iff]
    intro ε ε0
    obtain ⟨t, ht, k⟩ := Metric.dense_iff.1 D (x - a) ε ε0
    refine ⟨a + t, k, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [Real.dist_eq, ← abs_neg]
    convert ht using 2; ring
  · right
    have d0 : d ≠ 0 := by
      rintro rfl
      have := (mG b).1 hb
      rw [hd, AddSubgroup.mem_closure_singleton] at this
      obtain ⟨n, hn⟩ := this
      rw [smul_zero] at hn; linarith
    refine ⟨|d|, abs_pos.2 d0, fun x => ?_⟩
    rw [mG, hd, AddSubgroup.mem_closure_singleton]
    simp only [zsmul_eq_mul]
    rcases abs_cases d with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact exists_congr fun n => ⟨fun k => by linarith, fun k => by linarith⟩
    · constructor
      · rintro ⟨n, k⟩; exact ⟨-n, by push_cast; linarith⟩
      · rintro ⟨n, k⟩; exact ⟨-n, by push_cast; linarith⟩

/-- `C_y = ℝ` means that the height is good. -/
theorem good_of_univ (h : Fam F) {y : ℝ} (e : C F y = univ) : Good F y := by
  refine ⟨fun Z hZ ⟨a, b, ab, H⟩ => ?_, fun a b ab => cross_near h (ξ := (a + b) / 2) (e ▸ mem_univ _) (by linarith) (by linarith)⟩
  have : (a + b) / 2 ∈ C F y := e ▸ mem_univ _
  exact this ⟨Z, hZ, a, b, by linarith, by linarith, fun x hx => ⟨(H x hx).1.le, (H x hx).2.ge⟩⟩

#print axioms flat_of_nocross
#print axioms X_countable
#print axioms C_add
#print axioms two_points
#print axioms lattice_or_univ
#print axioms good_of_univ
end Gap.ParW523
