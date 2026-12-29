import Mathlib
import Gap.ParW521

/-!
# ParW522: families of members: no gaps, the lowest member that reaches a height, caps and wells (Lemma N)

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

**`Fam F`**: `F` is totally ordered (`Y ≤ Z`: `lo` and `hi` pointwise), covers the plane, satisfies (M), and is closed in the form used: every non-empty part `S` has a member `U` above it such that a point strictly below `U` is strictly below some member of `S`, and the same downwards. (In a closed family `U` is the limit of an increasing sequence in `S`; its "on or above" is the intersection.)
**`Cap Y L M`, `Well Y L M`**: with range `(L, M)`. `Flat Y y`: `Y ≡ y` on an interval. `Good F y`: no member is flat at `y`, and strict crossings of `y` lie in every interval; this is `C_y = ℝ`. `NoRob F`: no robust four.

**Proved without named hypothesis.**
* `Fam.below`, `Fam.above` (1.1): a point strictly below a member is strictly below a lower member.
* **`Fam.lowest` (1.2)**: the lowest member `U` that reaches `M` over `[p, q]` exists, it is `≤ M` over `(p, q)`, all lower members are `< M` over `[p, q]`.
* `baire_pick`: the Baire step.

**Proved with named hypotheses.** **`lemmaN`**: no robust four ⟹ the ranges of a cap and of a well are disjoint. Hypotheses:
* `Rec F` (1.3): in the range of a cap all heights outside a meagre set are good;
* `LemT F` and `LemT (flipY '' F)`: at a good height the place of contact of the lowest member of (1.2) is isolated, and the mirror image of this.

Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW520 Gap.ParW521
namespace Gap.ParW522

/-- **The families**: totally ordered, covering the plane, closed (order-complete, with the sides of a limit), with (M). -/
structure Fam (F : Set Mem) : Prop where
  tot : ∀ Y ∈ F, ∀ Z ∈ F, Y ≤ Z ∨ Z ≤ Y
  cov : ∀ x y : ℝ, ∃ Y ∈ F, Y.On x y
  sup : ∀ S ⊆ F, S.Nonempty → ∃ U ∈ F, (∀ Y ∈ S, Y ≤ U) ∧ ∀ x y : ℝ, (y : EReal) < U.lo x → ∃ Y ∈ S, (y : EReal) < Y.lo x
  inf : ∀ S ⊆ F, S.Nonempty → ∃ U ∈ F, (∀ Y ∈ S, U ≤ Y) ∧ ∀ x y : ℝ, U.hi x < y → ∃ Y ∈ S, Y.hi x < y
  mod : ParW521.Mod F

lemma co {x y : ℝ} (h : x < y) : (x : EReal) < y := EReal.coe_lt_coe_iff.2 h

lemma flipY_hi_lt {Y : Mem} {x y : ℝ} : (flipY Y).hi x < ((-y : ℝ) : EReal) ↔ (y : EReal) < Y.lo x := by
  show -Y.lo x < _ ↔ _
  rw [EReal.coe_neg, EReal.neg_lt_neg_iff]
lemma flipY_lt_lo {Y : Mem} {x y : ℝ} : ((-y : ℝ) : EReal) < (flipY Y).lo x ↔ Y.hi x < y := by
  show _ < -Y.hi x ↔ _
  rw [EReal.coe_neg, EReal.neg_lt_neg_iff]
lemma flipY_on {Y : Mem} {x y : ℝ} : (flipY Y).On x (-y) ↔ Y.On x y := by
  simp only [Mem.On, ← not_lt, flipY_hi_lt, flipY_lt_lo]; exact and_comm

lemma Fam.flipY {F : Set Mem} (h : Fam F) : Fam (flipY '' F) where
  tot := by
    rintro _ ⟨Y, hY, rfl⟩ _ ⟨Z, hZ, rfl⟩
    rw [flipY_le, flipY_le]; exact (h.tot Y hY Z hZ).symm
  cov x y := by
    obtain ⟨Y, hY, o⟩ := h.cov x (-y)
    exact ⟨_, mem_image_of_mem _ hY, by have := flipY_on.2 o; rwa [neg_neg] at this⟩
  sup S hS nS := by
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hS
    obtain ⟨U, hU, a, b⟩ := h.inf T hT (image_nonempty.1 nS)
    refine ⟨_, mem_image_of_mem _ hU, ?_, fun x y hy => ?_⟩
    · rintro _ ⟨Y, hY, rfl⟩; exact flipY_le.2 (a Y hY)
    · obtain ⟨Y, hY, k⟩ := b x (-y) (flipY_lt_lo.1 (by rwa [neg_neg]))
      exact ⟨_, mem_image_of_mem _ hY, by have := flipY_lt_lo.2 k; rwa [neg_neg] at this⟩
  inf S hS nS := by
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hS
    obtain ⟨U, hU, a, b⟩ := h.sup T hT (image_nonempty.1 nS)
    refine ⟨_, mem_image_of_mem _ hU, ?_, fun x y hy => ?_⟩
    · rintro _ ⟨Y, hY, rfl⟩; exact flipY_le.2 (a Y hY)
    · obtain ⟨Y, hY, k⟩ := b x (-y) (flipY_hi_lt.1 (by rwa [neg_neg]))
      exact ⟨_, mem_image_of_mem _ hY, by have := flipY_hi_lt.2 k; rwa [neg_neg] at this⟩
  mod := h.mod.flipY

lemma Fam.flipX {F : Set Mem} (h : Fam F) : Fam (flipX '' F) where
  tot := by
    rintro _ ⟨Y, hY, rfl⟩ _ ⟨Z, hZ, rfl⟩
    rw [flipX_le, flipX_le]; exact h.tot Y hY Z hZ
  cov x y := by
    obtain ⟨Y, hY, o⟩ := h.cov (-x) y
    exact ⟨_, mem_image_of_mem _ hY, o⟩
  sup S hS nS := by
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hS
    obtain ⟨U, hU, a, b⟩ := h.sup T hT (image_nonempty.1 nS)
    refine ⟨_, mem_image_of_mem _ hU, ?_, fun x y hy => ?_⟩
    · rintro _ ⟨Y, hY, rfl⟩; exact flipX_le.2 (a Y hY)
    · obtain ⟨Y, hY, k⟩ := b (-x) y hy
      exact ⟨_, mem_image_of_mem _ hY, k⟩
  inf S hS nS := by
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.1 hS
    obtain ⟨U, hU, a, b⟩ := h.inf T hT (image_nonempty.1 nS)
    refine ⟨_, mem_image_of_mem _ hU, ?_, fun x y hy => ?_⟩
    · rintro _ ⟨Y, hY, rfl⟩; exact flipX_le.2 (a Y hY)
    · obtain ⟨Y, hY, k⟩ := b (-x) y hy
      exact ⟨_, mem_image_of_mem _ hY, k⟩
  mod := h.mod.flipX

variable {F : Set Mem}

lemma Fam.m1 (h : Fam F) {Y : Mem} (hY : Y ∈ F) : ParW521.Mod {Y} := h.mod.mono (singleton_subset_iff.2 hY)

/-- **(1.1) No gaps**, from below: strictly below a member there is a lower member. -/
theorem Fam.below (h : Fam F) {Y : Mem} (hY : Y ∈ F) {x y : ℝ} (hy : (y : EReal) < Y.lo x) : ∃ Z ∈ F, Z < Y ∧ (y : EReal) < Z.lo x := by
  by_contra k
  push Not at k
  -- a covering member at a point strictly below `Y` is lower than `Y`
  have low : ∀ {x' y' : ℝ}, (y' : EReal) < Y.lo x' → ∃ Z ∈ F, Z < Y ∧ Z.On x' y' := fun {x' y'} hy' => by
    obtain ⟨Z, hZ, o⟩ := h.cov x' y'
    have n : ¬ Y ≤ Z := fun l => absurd ((l.1 x').trans o.1) (not_le.2 hy')
    exact ⟨Z, hZ, lt_of_le_not_ge ((h.tot Z hZ Y hY).resolve_right n) n, o⟩
  obtain ⟨Z₀, hZ₀, l₀, -⟩ := low hy
  obtain ⟨U, hU, ub, lU⟩ := h.sup {Z ∈ F | Z < Y} (fun Z hZ => hZ.1) ⟨Z₀, hZ₀, l₀⟩
  have Ux : U.lo x ≤ y := not_lt.1 fun j => by
    obtain ⟨Z, hZ, j⟩ := lU x y j
    exact absurd j (not_lt.2 (k Z hZ.1 hZ.2))
  obtain ⟨y', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  -- a point strictly between `U` and `Y`
  obtain ⟨x', a, b⟩ : ∃ x' : ℝ, U.hi x' < y' ∧ (y' : EReal) < Y.lo x' := by
    have near := Y.lsc x y' h2
    rcases nospike' (h.m1 hU) (Ux.trans_lt h1) with ⟨u, hu, H⟩ | ⟨u, hu, H⟩
    · obtain ⟨x', a, b⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds near : ∀ᶠ x' in 𝓝[>] x, (y' : EReal) < Y.lo x').and (Ioo_mem_nhdsGT hu)).exists
      exact ⟨x', H x' b, a⟩
    · obtain ⟨x', a, b⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds near : ∀ᶠ x' in 𝓝[<] x, (y' : EReal) < Y.lo x').and (Ioo_mem_nhdsLT hu)).exists
      exact ⟨x', H x' b, a⟩
  obtain ⟨Z, hZ, l, o⟩ := low b
  exact absurd (o.2.trans ((ub Z ⟨hZ, l⟩).2 x')) (not_le.2 a)

theorem Fam.above (h : Fam F) {Y : Mem} (hY : Y ∈ F) {x y : ℝ} (hy : Y.hi x < y) : ∃ Z ∈ F, Y < Z ∧ Z.hi x < y := by
  obtain ⟨_, ⟨Z, hZ, rfl⟩, l, k⟩ := h.flipY.below (mem_image_of_mem _ hY) (flipY_lt_lo.2 hy)
  exact ⟨Z, hZ, lt_of_le_not_ge (flipY_le.1 l.le) fun j => absurd (flipY_le.2 j) (not_le_of_gt l), flipY_lt_lo.1 k⟩

/-- **(1.2) The lowest member that reaches `M` over `[p, q]`.** -/
theorem Fam.lowest (h : Fam F) {Y₀ : Mem} (h₀ : Y₀ ∈ F) {p q M : ℝ} (r₀ : ∃ m ∈ Icc p q, (M : EReal) ≤ Y₀.hi m) :
    ∃ U ∈ F, U ≤ Y₀ ∧ (∃ m ∈ Icc p q, (M : EReal) ≤ U.hi m) ∧ (∀ x ∈ Ioo p q, U.hi x ≤ M) ∧ ∀ Z ∈ F, Z < U → ∀ x ∈ Icc p q, Z.hi x < M := by
  let S : Set Mem := {Y ∈ F | ∃ m ∈ Icc p q, (M : EReal) ≤ Y.hi m}
  obtain ⟨U, hU, lb, H⟩ := h.inf S (fun Y hY => hY.1) ⟨Y₀, h₀, r₀⟩
  refine ⟨U, hU, lb Y₀ ⟨h₀, r₀⟩, ?_, fun x hx => not_lt.1 fun k => ?_, fun Z hZ l x hx => not_le.1 fun k => absurd (lb Z ⟨hZ, x, hx, k⟩) (not_le_of_gt l)⟩
  · by_contra k
    push Not at k
    obtain ⟨Y, hY, a⟩ := (isCompact_Icc (a := p) (b := q)).induction_on (p := fun A => ∃ Y ∈ S, ∀ x ∈ A, Y.hi x < M) ⟨Y₀, ⟨h₀, r₀⟩, by simp⟩
      (fun A B AB ⟨Y, hY, a⟩ => ⟨Y, hY, fun x hx => a x (AB hx)⟩)
      (fun A B ⟨Y, hY, a⟩ ⟨Z, hZ, b⟩ => by
        rcases h.tot Y hY.1 Z hZ.1 with l | l
        · exact ⟨Y, hY, fun x hx => hx.elim (a x) fun j => (l.2 x).trans_lt (b x j)⟩
        · exact ⟨Z, hZ, fun x hx => hx.elim (fun j => (l.2 x).trans_lt (a x j)) (b x)⟩)
      (fun x hx => by
        obtain ⟨Y, hY, a⟩ := H x M (k x hx)
        exact ⟨{x' | Y.hi x' < M}, mem_nhdsWithin_of_mem_nhds (Y.usc x M a), Y, hY, fun _ j => j⟩)
    obtain ⟨m, hm, j⟩ := hY.2
    exact absurd (a m hm) (not_lt.2 j)
  · obtain ⟨c, d, pc, cd, dq, G⟩ := near_top (h.m1 hU) hx k
    obtain ⟨Z, hZ, l, j⟩ := h.below hU (G c ⟨le_rfl, cd.le⟩)
    exact absurd (lb Z ⟨hZ, c, ⟨pc.le, (cd.trans dq).le⟩, j.le.trans (Z.le c)⟩) (not_le_of_gt l)

/-! ## Caps, wells, horizontal pieces -/

/-- A cap with range `(L, M)`. -/
def Cap (Y : Mem) (L M : ℝ) : Prop := ∃ p m q : ℝ, p < m ∧ m < q ∧ Y.hi p < L ∧ (M : EReal) < Y.lo m ∧ Y.hi q < L
/-- A well with range `(L, M)`. -/
def Well (Y : Mem) (L M : ℝ) : Prop := ∃ p m q : ℝ, p < m ∧ m < q ∧ (M : EReal) < Y.lo p ∧ Y.hi m < L ∧ (M : EReal) < Y.lo q
/-- A horizontal piece at the height `y`. -/
def Flat (Y : Mem) (y : ℝ) : Prop := ∃ a b : ℝ, a < b ∧ ∀ x ∈ Ioo a b, Y.lo x = y ∧ Y.hi x = y
/-- A strict crossing of the height `y`, upwards over `[l, r]`. -/
def Up (Y : Mem) (l r y : ℝ) : Prop := Y.hi l < y ∧ (y : EReal) < Y.lo r
def Down (Y : Mem) (l r y : ℝ) : Prop := (y : EReal) < Y.lo l ∧ Y.hi r < y

lemma cap_flipY {Y : Mem} {L M : ℝ} : Cap (flipY Y) (-M) (-L) ↔ Well Y L M := by
  simp only [Cap, Well, flipY_hi_lt, flipY_lt_lo]
lemma well_flipY {Y : Mem} {L M : ℝ} : Well (flipY Y) (-M) (-L) ↔ Cap Y L M := by
  simp only [Cap, Well, flipY_hi_lt, flipY_lt_lo]
lemma flat_flipY {Y : Mem} {y : ℝ} : Flat (flipY Y) (-y) ↔ Flat Y y := by
  have e : ∀ a : EReal, -a = ((-y : ℝ) : EReal) ↔ a = y := fun a => by rw [EReal.coe_neg, neg_inj]
  simp only [Flat, flipY, e]
  exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => and_comm

/-- A height taken on a whole interval gives a horizontal piece. -/
lemma flat_of_on {Y : Mem} (mY : ParW521.Mod {Y}) {a b y : ℝ} (ab : a < b) (h : ∀ x ∈ Ioo a b, Y.On x y) : Flat Y y := by
  refine ⟨a, b, ab, fun x hx => ⟨le_antisymm (h x hx).1 (not_lt.1 fun k => ?_), le_antisymm (not_lt.1 fun k => ?_) (h x hx).2⟩⟩
  · obtain ⟨c, d, h1, h2, h3, H⟩ := near_bot mY hx k
    exact absurd (h c ⟨h1, h2.trans h3⟩).2 (not_le.2 (H c ⟨le_rfl, h2.le⟩))
  · obtain ⟨c, d, h1, h2, h3, H⟩ := near_top mY hx k
    exact absurd (h c ⟨h1, h2.trans h3⟩).1 (not_le.2 (H c ⟨le_rfl, h2.le⟩))

/-- No robust four with corners on members of `F`. -/
def NoRob (F : Set Mem) : Prop := ∀ Y : Fin 4 → Mem, (∀ j, Y j ∈ F) → ¬ Rob Y

lemma NoRob.flipY (h : NoRob F) : NoRob (flipY '' F) := fun Y hY r => by
  choose Z hZ e using hY
  exact h Z hZ (rob_flipY (by simpa only [e] using r))
lemma NoRob.flipX (h : NoRob F) : NoRob (flipX '' F) := fun Y hY r => by
  choose Z hZ e using hY
  exact h Z hZ (rob_flipX (by simpa only [e] using r))

/-- **A good height**: no member has a horizontal piece there, and strict crossings lie in every interval (`C_y = ℝ`). -/
def Good (F : Set Mem) (y : ℝ) : Prop := (∀ Z ∈ F, ¬ Flat Z y) ∧ ∀ a b : ℝ, a < b → ∃ Z ∈ F, ∃ l r : ℝ, a < l ∧ l < r ∧ r < b ∧ (Up Z l r y ∨ Down Z l r y)

lemma Good.flipY {y : ℝ} (h : Good F y) : Good (flipY '' F) (-y) := by
  refine ⟨?_, fun a b ab => ?_⟩
  · rintro _ ⟨Z, hZ, rfl⟩; rw [flat_flipY]; exact h.1 Z hZ
  · obtain ⟨Z, hZ, l, r, a1, a2, a3, o⟩ := h.2 a b ab
    refine ⟨_, mem_image_of_mem _ hZ, l, r, a1, a2, a3, ?_⟩
    simp only [Up, Down, flipY_hi_lt, flipY_lt_lo] at o ⊢
    exact o.symm

/-- **Hypothesis (1.3)**: at almost every height of the range of a cap no member has a horizontal piece, and strict crossings lie in every interval. -/
def Rec (F : Set Mem) : Prop := ∀ Y ∈ F, ∀ L M : ℝ, L < M → Cap Y L M → ∃ N : Set ℝ, IsMeagre N ∧ ∀ y ∈ Ioo L M, y ∉ N → Good F y

/-- **Hypothesis `LemT`**: at a good height `M` the lowest member that reaches `M` over `[p, q]` has an isolated place of contact. -/
def LemT (F : Set Mem) : Prop := ∀ M : ℝ, Good F M → ∀ U ∈ F, ∀ p q : ℝ, U.hi p < M → U.hi q < M → (∀ x ∈ Ioo p q, U.hi x ≤ M) → (∀ Z ∈ F, Z < U → ∀ x ∈ Icc p q, Z.hi x < M) →
  (∃ m ∈ Ioo p q, (M : EReal) ≤ U.hi m) → ∃ z ∈ Ioo p q, (M : EReal) ≤ U.hi z ∧ ∃ ε > 0, ∀ x ∈ Ioo (z - ε) (z + ε), (M : EReal) ≤ U.hi x → x = z

/-! ## Lemma N -/

/-- A single top of height `M` over `[t.1, t.2.1]`, base below `t.2.2`. -/
def Top (F : Set Mem) (t : ℚ × ℚ × ℚ) (M : ℝ) : Prop := ∃ U ∈ F, ∃ z ∈ Ioo (t.1 : ℝ) (t.2.1 : ℝ), U.hi (t.1 : ℝ) < ((t.2.2 : ℝ) : EReal) ∧ U.hi (t.2.1 : ℝ) < ((t.2.2 : ℝ) : EReal) ∧ (t.2.2 : ℝ) < M ∧
  (M : EReal) ≤ U.hi z ∧ ∀ x ∈ Icc (t.1 : ℝ) (t.2.1 : ℝ), (M : EReal) ≤ U.hi x → x = z

lemma top_exists (h : Fam F) (hT : LemT F) {Y : Mem} (hY : Y ∈ F) {L M₀ M : ℝ} (hc : Cap Y L M₀) (hM : M ∈ Ioo L M₀) (gM : Good F M) : ∃ t, Top F t M := by
  obtain ⟨p, m, q, pm, mq, h1, h2, h3⟩ := hc
  obtain ⟨U, hU, UY, ⟨m', hm', r⟩, le, lst⟩ := h.lowest hY (p := p) (q := q) (M := M) ⟨m, ⟨pm.le, mq.le⟩, (co hM.2).le.trans (h2.le.trans (Y.le m))⟩
  have Up : U.hi p < M := ((UY.2 p).trans_lt h1).trans (co hM.1)
  have Uq : U.hi q < M := ((UY.2 q).trans_lt h3).trans (co hM.1)
  have hm'' : m' ∈ Ioo p q := ⟨lt_of_le_of_ne hm'.1 fun e => absurd r (not_le.2 (e ▸ Up)), lt_of_le_of_ne hm'.2 fun e => absurd r (not_le.2 (e ▸ Uq))⟩
  obtain ⟨z, hz, rz, ε, ε0, iso⟩ := hT M gM U hU p q Up Uq le lst ⟨m', hm'', r⟩
  obtain ⟨p₁, a1, a2⟩ := exists_rat_btwn (show max p (z - ε) < z from max_lt hz.1 (by linarith))
  obtain ⟨q₁, b1, b2⟩ := exists_rat_btwn (show z < min q (z + ε) from lt_min hz.2 (by linarith))
  rw [max_lt_iff] at a1
  rw [lt_min_iff] at b2
  have uniq : ∀ x ∈ Icc (p₁ : ℝ) (q₁ : ℝ), (M : EReal) ≤ U.hi x → x = z := fun x hx => iso x ⟨by linarith [hx.1, a1.2], by linarith [hx.2, b2.2]⟩
  have c1 : U.hi (p₁ : ℝ) < M := not_le.1 fun k => a2.ne (uniq _ ⟨le_rfl, (a2.trans b1).le⟩ k)
  have c2 : U.hi (q₁ : ℝ) < M := not_le.1 fun k => b1.ne' (uniq _ ⟨(a2.trans b1).le, le_rfl⟩ k)
  obtain ⟨L₁, d1, d2⟩ := EReal.lt_iff_exists_rat_btwn.1 (max_lt c1 c2)
  rw [max_lt_iff] at d1
  exact ⟨(p₁, q₁, L₁), U, hU, z, ⟨a2, b1⟩, d1.1, d1.2, EReal.coe_lt_coe_iff.1 d2, rz, uniq⟩

/-- **The Baire step**: one of countably many properties holds on a dense part of an interval. -/
lemma baire_pick {ι : Type*} [Countable ι] {P : ι → ℝ → Prop} {a b : ℝ} (ab : a < b) {N : Set ℝ} (hN : IsMeagre N) (h : ∀ y ∈ Ioo a b, y ∉ N → ∃ t, P t y) :
    ∃ t c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ c' d', c ≤ c' → c' < d' → d' ≤ d → ∃ y ∈ Ioo c' d', P t y := by
  by_contra k
  push Not at k
  have nd : ∀ t, IsNowhereDense {y ∈ Ioo a b | P t y} := fun t => by
    by_contra j
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 j
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 (interior_subset hx) _ isOpen_interior hx
    obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) y ⟨y1, y2.1⟩
    rw [Real.ball_eq_Ioo] at he
    have sub : ∀ x ∈ Ioo (y - e) (y + e), x ∈ closure {y ∈ Ioo a b | P t y} := fun x hx => interior_subset (he hx).1
    have ac : a ≤ y - e / 2 := (he (show y - e / 2 ∈ _ from ⟨by linarith, by linarith⟩)).2.1.le
    have db : y + e / 2 ≤ b := (he (show y + e / 2 ∈ _ from ⟨by linarith, by linarith⟩)).2.2.le
    obtain ⟨c', d', h1, h2, h3, H⟩ := k t (y - e / 2) (y + e / 2) ac (by linarith) db
    obtain ⟨u, u1, u2⟩ := mem_closure_iff.1 (sub ((c' + d') / 2) ⟨by linarith, by linarith⟩) _ isOpen_Ioo (show (c' + d') / 2 ∈ Ioo c' d' from ⟨by linarith, by linarith⟩)
    exact H u u1 u2.2
  have me : IsMeagre (N ∪ ⋃ t, {y ∈ Ioo a b | P t y}) := hN.union (isMeagre_iUnion fun t => (nd t).isMeagre)
  obtain ⟨y, y1, y2⟩ := (dense_of_mem_residual me).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 ab)
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at y1 y2
  obtain ⟨t, ht⟩ := h y y1 y2.1
  exact y2.2 t ⟨y1, ht⟩

/-- **Lemma N: a cap and a well never share heights.** -/
theorem lemmaN (h : Fam F) (nr : NoRob F) (hR : Rec F) (hT : LemT F) (hT' : LemT (flipY '' F)) {Y Z : Mem} (hY : Y ∈ F) (hZ : Z ∈ F) {L M L' M' : ℝ}
    (hc : Cap Y L M) (hw : Well Z L' M') : Ioo L M ∩ Ioo L' M' = ∅ := by
  rw [Ioo_inter_Ioo]
  by_contra k
  have k : max L L' < min M M' := nonempty_Ioo.1 (nonempty_iff_ne_empty.2 k)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ : (L < min M M' ∧ L' < min M M') ∧ max L L' < M ∧ max L L' < M' := ⟨max_lt_iff.1 k, lt_min_iff.1 k⟩
  have l1 := le_max_left L L'; have l2 := le_max_right L L'; have r1 := min_le_left M M'; have r2 := min_le_right M M'
  obtain ⟨N, hN, H⟩ := hR Y hY L M (by linarith) hc
  obtain ⟨t, c, d, h1, h2, h3, D⟩ := baire_pick (P := Top F) k hN fun y hy n =>
    top_exists h hT hY hc ⟨by linarith [hy.1], by linarith [hy.2]⟩ (H y ⟨by linarith [hy.1], by linarith [hy.2]⟩ n)
  obtain ⟨t', c', d', h1', h2', h3', D'⟩ := baire_pick (P := fun t y => Top (flipY '' F) t (-y)) h2 hN fun y hy n =>
    top_exists h.flipY hT' (mem_image_of_mem _ hZ) (cap_flipY.2 hw) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (H y ⟨by linarith [hy.1], by linarith [hy.2]⟩ n).flipY
  set e := (d' - c') / 4 with he
  have e0 : 0 < e := by rw [he]; linarith
  obtain ⟨M₀, hM₀, -, -, -, -, -, -, i1, -, -⟩ := D c' (c' + e) h1' (by linarith) (by linarith)
  obtain ⟨l, hl, _, ⟨V, hV, rfl⟩, n, hn, V1, V2, -, Vn, Vu⟩ := D' (c' + e) (c' + 2 * e) (by linarith) (by linarith) (by linarith)
  obtain ⟨m, hm, U, hU, z, hz, U1, U2, -, Uz, Uu⟩ := D (c' + 2 * e) (c' + 3 * e) (by linarith) (by linarith) (by linarith)
  obtain ⟨l₀, hl₀, -, -, -, -, -, -, i2, -, -⟩ := D' (c' + 3 * e) d' (by linarith) (by linarith) le_rfl
  have b1 : ((t.2.2 : ℝ) : EReal) < l := co (by linarith [hM₀.2, hl.1, i1])
  have b2 : ((t'.2.2 : ℝ) : EReal) < ((-m : ℝ) : EReal) := co (by linarith [hm.2, hl₀.1, i2])
  have g : ∀ x : ℝ, ((-l : ℝ) : EReal) ≤ (flipY V).hi x ↔ V.lo x ≤ l := fun x => by rw [← not_lt, flipY_hi_lt, not_lt]
  exact nr ![U, U, V, V] (fun j => by fin_cases j <;> assumption) (cap_well (h.m1 hU) (h.m1 hV) (l := l) (M := m) (by linarith [hl.2, hm.1]) hz hn
    (U1.trans b1) (U2.trans b1) Uz Uu (flipY_hi_lt.1 (V1.trans b2)) (flipY_hi_lt.1 (V2.trans b2)) ((g n).1 Vn) fun x hx k => Vu x hx ((g x).2 k))

#print axioms Fam.below
#print axioms Fam.lowest
#print axioms lemmaN
end Gap.ParW522
