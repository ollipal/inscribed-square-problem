import Mathlib
import Gap.ParW552

/-!
# ParW553: robust squares are open; enlargement; slopes in a box

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). "No robust square" passes to the limit; the blow-up; the slope bound for leaves.

**`RobSqOn B Y`**: a robust square (ParW550) whose squares have all corners in `B`.
**Proved.**
* **`robSq_ulim`**: a robust square on limits `ulim 𝒰 (Z j)` gives robust squares on `Z j n` for almost all `n`, in one fixed box. So "no robust square" passes to limits. (The side functions of `Z j n` are changed far from the corners only.)
* `zoom p c c0 Y`: `Y` seen from `p` in the scale `c > 0`; `robSqOn_zoom`: a robust square on `zoom`ed members is one on the members, at the corresponding place.
* **`graph_slope`**: for a continuous function, the bound for true chords in a box gives `SlopeAt` (the form with "on or above", "on or below" used in ParW550) in every smaller box.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW520 Gap.ParW521 Gap.ParW522 Gap.ParW550 Gap.ParW551 Gap.ParW552
namespace Gap.ParW553

/-! ## Robust squares with a place -/

/-- A robust square all of whose squares have their corners in `B`. -/
def RobSqOn (B : Set (ℝ × ℝ)) (Y : Fin 4 → Mem) : Prop :=
  ∃ s : Fin 4 → ℝ × ℝ → ℝ, (∀ j, IsSide (Y j) (s j)) ∧ ∃ K : Set (Fin 4 → ℝ), IsCompact K ∧ (∀ z ∈ K, ¬ (z 2 = 0 ∧ z 3 = 0)) ∧ (∀ z ∈ K, ∀ j, Sq z j ∈ B) ∧
    ∃ ε > 0, ∀ G : (Fin 4 → ℝ) → (Fin 4 → ℝ), ContinuousOn G K → (∀ z ∈ K, ∀ i, |G z i - Psi s z i| ≤ ε) → ∃ z ∈ K, G z = 0

lemma RobSqOn.robSq {B : Set (ℝ × ℝ)} {Y : Fin 4 → Mem} (h : RobSqOn B Y) : RobSq Y := by
  obtain ⟨s, hs, K, cK, ne, -, r⟩ := h; exact ⟨s, hs, K, cK, ne, r⟩
lemma RobSqOn.mono {B B' : Set (ℝ × ℝ)} {Y : Fin 4 → Mem} (h : RobSqOn B Y) (BB : B ⊆ B') : RobSqOn B' Y := by
  obtain ⟨s, hs, K, cK, ne, b, r⟩ := h; exact ⟨s, hs, K, cK, ne, fun z hz j => BB (b z hz j), r⟩

/-- The closed box. -/
def Cb (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {q | |q.1 - p.1| ≤ r ∧ |q.2 - p.2| ≤ r}

lemma same_side {Y : Mem} {s t : ℝ × ℝ → ℝ} (ht : IsSide Y t) (cs : Continuous s) (p : ∀ q, 0 < t q → 0 < s q) (z : ∀ q, t q = 0 → s q = 0) (n : ∀ q, t q < 0 → s q < 0) : IsSide Y s where
  cont := cs
  pos x y := by
    rw [← ht.pos]
    refine ⟨fun h => ?_, p _⟩
    rcases lt_trichotomy (t (x, y)) 0 with k | k | k
    · linarith [n _ k]
    · linarith [z _ k]
    · exact k
  neg x y := by
    rw [← ht.neg]
    refine ⟨fun h => ?_, n _⟩
    rcases lt_trichotomy (t (x, y)) 0 with k | k | k
    · exact k
    · linarith [z _ k]
    · linarith [p _ k]

/-- **Robust squares are open**: a robust square on limits of members gives robust squares, at a bounded place, on almost all members of the sequences. -/
theorem robSq_ulim {𝒰 : Ultrafilter ℕ} {Z : Fin 4 → ℕ → Mem} (h : RobSq fun j => ulim 𝒰 (Z j)) : ∃ R : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), RobSqOn (Cb (0, 0) R) fun j => Z j n := by
  obtain ⟨s, hs, K, cK, ne, ε, ε0, H⟩ := h
  have K0 : K.Nonempty := by
    obtain ⟨z, hz, -⟩ := H (Psi s) (Psi_cont fun j => (hs j).cont).continuousOn (fun z _ i => by simp [ε0.le]); exact ⟨z, hz⟩
  let I : Fin 4 → Set (ℝ × ℝ) := fun j => (fun z => Sq z j) '' K
  have cI : ∀ j, IsCompact (I j) := fun j => cK.image (Sq_cont j)
  have I0 : ∀ j, (I j).Nonempty := fun j => K0.image _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ j, I j ⊆ Metric.closedBall (0, 0) R := by
    have : IsCompact (⋃ j, I j) := isCompact_iUnion cI
    obtain ⟨R, hR⟩ := this.isBounded.subset_closedBall ((0 : ℝ), (0 : ℝ))
    exact ⟨R, fun j => (subset_iUnion I j).trans hR⟩
  have key : ∀ j, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ p ∈ Metric.cthickening 1 (I j), (ε / 2 ≤ s j p → (Z j n).hi p.1 < p.2) ∧ (s j p ≤ -(ε / 2) → (p.2 : EReal) < (Z j n).lo p.1) := fun j => by
    have cp : IsCompact (Metric.cthickening 1 (I j)) := (cI j).cthickening
    have e1 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ p ∈ Metric.cthickening 1 (I j) ∩ {p | ε / 2 ≤ s j p}, (Z j n).hi p.1 < p.2 :=
      ev_compact (cp.inter_right (isClosed_le continuous_const (hs j).cont)) fun p hp => abv_iff.1 (((hs j).pos p.1 p.2).1 (lt_of_lt_of_le (by positivity) hp.2))
    have e2 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ p ∈ Metric.cthickening 1 (I j) ∩ {p | s j p ≤ -(ε / 2)}, (p.2 : EReal) < (Z j n).lo p.1 :=
      ev_compact (cp.inter_right (isClosed_le (hs j).cont continuous_const)) fun p hp => bel_iff.1 (((hs j).neg p.1 p.2).1 (lt_of_le_of_lt hp.2 (by linarith)))
    filter_upwards [e1, e2] with n h1 h2 p hp
    exact ⟨fun h => h1 p ⟨hp, h⟩, fun h => h2 p ⟨hp, h⟩⟩
  refine ⟨R, ?_⟩
  filter_upwards [eventually_all.2 key] with n hn
  choose t ht using fun j => (Z j n).side
  let r : Fin 4 → ℝ × ℝ → ℝ := fun j p => max (s j p - ε / 2) (min (s j p + ε / 2) (t j p))
  have cr : ∀ j, Continuous (r j) := fun j => ((hs j).cont.sub continuous_const).max (((hs j).cont.add continuous_const).min (ht j).cont)
  let φ : Fin 4 → ℝ × ℝ → ℝ := fun j p => max 0 (1 - Metric.infDist p (I j))
  have cφ : ∀ j, Continuous (φ j) := fun j => continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt _))
  have φ0 : ∀ j p, 0 ≤ φ j p := fun j p => le_max_left _ _
  have φ1 : ∀ j p, φ j p ≤ 1 := fun j p => max_le zero_le_one (by linarith [Metric.infDist_nonneg (x := p) (s := I j)])
  -- the clamp has the sign of `t` near the corners
  have sg : ∀ j p, p ∈ Metric.cthickening 1 (I j) → (0 < t j p → 0 < r j p) ∧ (t j p = 0 → r j p = 0) ∧ (t j p < 0 → r j p < 0) := fun j p hp => by
    obtain ⟨n1, n2⟩ := hn j p hp
    have q1 : t j p ≤ 0 → s j p < ε / 2 := fun h => not_le.1 fun k => by linarith [((ht j).pos p.1 p.2).2 (n1 k)]
    have q2 : 0 ≤ t j p → -(ε / 2) < s j p := fun h => not_le.1 fun k => by linarith [((ht j).neg p.1 p.2).2 (n2 k)]
    refine ⟨fun h => lt_of_lt_of_le (lt_min (by linarith [q2 h.le]) h) (le_max_right _ _), fun h => ?_, fun h => max_lt (by linarith [q1 h.le]) (lt_of_le_of_lt (min_le_right _ _) h)⟩
    show max (s j p - ε / 2) (min (s j p + ε / 2) (t j p)) = 0
    rw [h, min_eq_right (by linarith [q2 h.ge]), max_eq_right (by linarith [q1 h.le])]
  have far : ∀ j p, p ∉ Metric.cthickening 1 (I j) → φ j p = 0 := fun j p hp => max_eq_left (by
    obtain ⟨y, hy, e⟩ := (cI j).exists_infDist_eq_dist (I0 j) p
    have : 1 < Metric.infDist p (I j) := not_le.1 fun k => hp (Metric.mem_cthickening_of_dist_le p y 1 _ hy (e ▸ k))
    linarith)
  let t' : Fin 4 → ℝ × ℝ → ℝ := fun j p => φ j p * r j p + (1 - φ j p) * t j p
  have ht' : ∀ j, IsSide (Z j n) (t' j) := fun j => by
    have e : ∀ q, t' j q = φ j q * r j q + (1 - φ j q) * t j q := fun _ => rfl
    have out : ∀ q, q ∉ Metric.cthickening 1 (I j) → t' j q = t j q := fun q hq => by rw [e, far j q hq]; ring
    refine same_side (ht j) (((cφ j).mul (cr j)).add ((continuous_const.sub (cφ j)).mul (ht j).cont)) (fun q h => ?_) (fun q h => ?_) fun q h => ?_
    all_goals
      by_cases hq : q ∈ Metric.cthickening 1 (I j)
      swap; · rw [out q hq]; exact h
      have a := φ0 j q; have b := φ1 j q
      rw [e]
    · have c := (sg j q hq).1 h
      rcases a.eq_or_lt with k | k
      · rw [← k]; linarith
      · nlinarith [mul_pos k c, mul_nonneg (sub_nonneg.2 b) h.le]
    · rw [(sg j q hq).2.1 h, h]; ring
    · have c := (sg j q hq).2.2 h
      rcases a.eq_or_lt with k | k
      · rw [← k]; linarith
      · nlinarith [mul_pos k (neg_pos.2 c), mul_nonneg (sub_nonneg.2 b) (neg_pos.2 h).le]
  have on1 : ∀ j, ∀ z ∈ K, t' j (Sq z j) = r j (Sq z j) := fun j z hz => by
    have : φ j (Sq z j) = 1 := by
      show max 0 (1 - Metric.infDist (Sq z j) (I j)) = 1
      rw [Metric.infDist_zero_of_mem (show Sq z j ∈ I j from mem_image_of_mem (fun z => Sq z j) hz)]; norm_num
    show φ j (Sq z j) * r j (Sq z j) + (1 - φ j (Sq z j)) * t j (Sq z j) = _
    rw [this]; ring
  refine ⟨t', ht', K, cK, ne, fun z hz j => ?_, ε / 2, by linarith, fun G cG hG => H G cG fun z hz j => ?_⟩
  · have := hR j (mem_image_of_mem _ hz)
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at this
    exact this
  · have h1 := abs_le.1 (hG z hz j)
    have h2 : Psi t' z j = r j (Sq z j) := on1 j z hz
    have a : s j (Sq z j) - ε / 2 ≤ r j (Sq z j) := le_max_left _ _
    have b : r j (Sq z j) ≤ s j (Sq z j) + ε / 2 := max_le (by linarith) (min_le_left _ _)
    rw [h2] at h1
    show |G z j - s j (Sq z j)| ≤ ε
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-! ## Enlargement -/

lemma zoom_lt {u : EReal} {b c y : ℝ} (c0 : 0 < c) : (y : EReal) < (u - b) * ((c⁻¹ : ℝ) : EReal) ↔ ((b + c * y : ℝ) : EReal) < u := by
  have ci : 0 < c⁻¹ := inv_pos.2 c0
  induction u with
  | bot => rw [EReal.bot_sub, EReal.bot_mul_coe_of_pos ci]; simp
  | top => rw [EReal.top_sub_coe, EReal.top_mul_coe_of_pos ci]; exact ⟨fun _ => EReal.coe_lt_top _, fun _ => EReal.coe_lt_top _⟩
  | coe u =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, ← div_eq_mul_inv, lt_div_iff₀ c0]
    constructor <;> intro h <;> linarith
lemma lt_zoom {u : EReal} {b c y : ℝ} (c0 : 0 < c) : (u - b) * ((c⁻¹ : ℝ) : EReal) < (y : EReal) ↔ u < ((b + c * y : ℝ) : EReal) := by
  have ci : 0 < c⁻¹ := inv_pos.2 c0
  induction u with
  | bot => rw [EReal.bot_sub, EReal.bot_mul_coe_of_pos ci]; exact ⟨fun _ => EReal.bot_lt_coe _, fun _ => EReal.bot_lt_coe _⟩
  | top => rw [EReal.top_sub_coe, EReal.top_mul_coe_of_pos ci]; simp
  | coe u =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, ← div_eq_mul_inv, div_lt_iff₀ c0]
    constructor <;> intro h <;> linarith

/-- The map `(x, y) ↦ (a + c x, b + c y)`. -/
def mv (p : ℝ × ℝ) (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (p.1 + c * q.1, p.2 + c * q.2)

/-- **The member seen from `p` in the scale `c`**: `(x, y)` stands for the point `p + c (x, y)`. -/
noncomputable def zoom (p : ℝ × ℝ) (c : ℝ) (c0 : 0 < c) (Y : Mem) : Mem where
  lo x := (Y.lo (p.1 + c * x) - (p.2 : EReal)) * ((c⁻¹ : ℝ) : EReal)
  hi x := (Y.hi (p.1 + c * x) - (p.2 : EReal)) * ((c⁻¹ : ℝ) : EReal)
  le x := le_of_real fun y hy => (zoom_lt c0).2 (((zoom_lt c0).1 hy).trans_le (Y.le _))
  lsc x t ht := by
    obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 ht
    have ct : Continuous fun x : ℝ => p.1 + c * x := by fun_prop
    exact (ct.continuousAt.eventually (Y.lsc _ _ ((zoom_lt c0).1 h2))).mono fun x' h => h1.trans ((zoom_lt c0).2 h)
  usc x t ht := by
    obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 ht
    have ct : Continuous fun x : ℝ => p.1 + c * x := by fun_prop
    exact (ct.continuousAt.eventually (Y.usc _ _ ((lt_zoom c0).1 h1))).mono fun x' h => ((lt_zoom c0).2 h).trans h2

variable {p : ℝ × ℝ} {c : ℝ} {c0 : 0 < c} {Y Y' : Mem}

lemma lt_zoom_lo {x y : ℝ} : (y : EReal) < (zoom p c c0 Y).lo x ↔ ((p.2 + c * y : ℝ) : EReal) < Y.lo (p.1 + c * x) := zoom_lt c0
lemma zoom_hi_lt {x y : ℝ} : (zoom p c c0 Y).hi x < (y : EReal) ↔ Y.hi (p.1 + c * x) < ((p.2 + c * y : ℝ) : EReal) := lt_zoom c0
lemma zoom_lo_le {x y : ℝ} : (zoom p c c0 Y).lo x ≤ (y : EReal) ↔ Y.lo (p.1 + c * x) ≤ ((p.2 + c * y : ℝ) : EReal) := by rw [← not_lt, lt_zoom_lo, not_lt]
lemma le_zoom_hi {x y : ℝ} : (y : EReal) ≤ (zoom p c c0 Y).hi x ↔ ((p.2 + c * y : ℝ) : EReal) ≤ Y.hi (p.1 + c * x) := by rw [← not_lt, zoom_hi_lt, not_lt]
lemma zoom_on {x y : ℝ} : (zoom p c c0 Y).On x y ↔ Y.On (p.1 + c * x) (p.2 + c * y) := and_congr zoom_lo_le le_zoom_hi

lemma zoom_mono (h : Y ≤ Y') : zoom p c c0 Y ≤ zoom p c c0 Y' :=
  ⟨fun x => le_of_real fun y hy => lt_zoom_lo.2 ((lt_zoom_lo.1 hy).trans_le (h.1 _)), fun x => le_of_real' fun y hy => zoom_hi_lt.2 ((h.2 _).trans_lt (zoom_hi_lt.1 hy))⟩

/-- A robust square on enlarged members is one on the members, at the corresponding place. -/
theorem robSqOn_zoom {B : Set (ℝ × ℝ)} {Y : Fin 4 → Mem} (h : RobSqOn B fun j => zoom p c c0 (Y j)) : RobSqOn (mv p c '' B) Y := by
  obtain ⟨s, hs, K, cK, ne, hB, ε, ε0, H⟩ := h
  let L : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun z => ![p.1 + c * z 0, p.2 + c * z 1, c * z 2, c * z 3]
  have cL : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun z : Fin 4 → ℝ => p.1 + c * z 0; fun_prop
    · show Continuous fun z : Fin 4 → ℝ => p.2 + c * z 1; fun_prop
    · show Continuous fun z : Fin 4 → ℝ => c * z 2; fun_prop
    · show Continuous fun z : Fin 4 → ℝ => c * z 3; fun_prop
  have eL : ∀ z j, Sq (L z) j = mv p c (Sq z j) := fun z j => by
    fin_cases j
    · rfl
    · show (p.1 + c * z 0 + c * z 2, p.2 + c * z 1 + c * z 3) = (p.1 + c * (z 0 + z 2), p.2 + c * (z 1 + z 3)); congr 1 <;> ring
    · show (p.1 + c * z 0 + c * z 2 - c * z 3, p.2 + c * z 1 + c * z 3 + c * z 2) = (p.1 + c * (z 0 + z 2 - z 3), p.2 + c * (z 1 + z 3 + z 2)); congr 1 <;> ring
    · show (p.1 + c * z 0 - c * z 3, p.2 + c * z 1 + c * z 2) = (p.1 + c * (z 0 - z 3), p.2 + c * (z 1 + z 2)); congr 1 <;> ring
  let s' : Fin 4 → ℝ × ℝ → ℝ := fun j q => s j ((q.1 - p.1) / c, (q.2 - p.2) / c)
  have back : ∀ a t : ℝ, a + c * ((t - a) / c) = t := fun a t => by field_simp; ring
  have hs' : ∀ j, IsSide (Y j) (s' j) := fun j => ⟨(hs j).cont.comp (by fun_prop), fun x y => by
      show 0 < s j ((x - p.1) / c, (y - p.2) / c) ↔ _
      rw [(hs j).pos, zoom_hi_lt, back, back], fun x y => by
      show s j ((x - p.1) / c, (y - p.2) / c) < 0 ↔ _
      rw [(hs j).neg, lt_zoom_lo, back, back]⟩
  have e' : ∀ j q, s' j (mv p c q) = s j q := fun j q => by
    show s j ((p.1 + c * q.1 - p.1) / c, (p.2 + c * q.2 - p.2) / c) = s j q
    congr 1; ext <;> simp [c0.ne']
  refine ⟨s', hs', L '' K, cK.image cL, ?_, ?_, ε, ε0, fun G cG hG => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨a, b⟩
    have a : c * z 2 = 0 := a
    have b : c * z 3 = 0 := b
    exact ne z hz ⟨(mul_eq_zero.1 a).resolve_left c0.ne', (mul_eq_zero.1 b).resolve_left c0.ne'⟩
  · rintro _ ⟨z, hz, rfl⟩ j
    rw [eL]; exact mem_image_of_mem _ (hB z hz j)
  · obtain ⟨z, hz, e⟩ := H (fun z => G (L z)) (cG.comp cL.continuousOn (mapsTo_image _ _)) fun z hz j => by
      have := hG (L z) (mem_image_of_mem _ hz) j
      rwa [show Psi s' (L z) j = Psi s z j by show s' j (Sq (L z) j) = s j (Sq z j); rw [eL, e']] at this
    exact ⟨L z, mem_image_of_mem _ hz, e⟩

/-! ## Slopes in a box -/

/-- Chord slopes `≤ Λ` in the box of radius `r` about `p`. -/
def SlopeAt (Λ : ℝ) (p : ℝ × ℝ) (r : ℝ) (Y : Mem) : Prop := ∀ x x' y y' : ℝ, x < x' → (x, y) ∈ Cb p r → (x', y') ∈ Cb p r → Y.lo x ≤ y → (y' : EReal) ≤ Y.hi x' → y' - y ≤ Λ * (x' - x)

/-- **For a continuous function** the bound for true chords in a box gives `SlopeAt` in every smaller box. -/
theorem graph_slope {f : ℝ → ℝ} (cf : Continuous f) {Λ r r' : ℝ} (rr : r' < r) (H : ∀ x x' : ℝ, x < x' → (x, f x) ∈ Cb p r → (x', f x') ∈ Cb p r → f x' - f x ≤ Λ * (x' - x)) : SlopeAt Λ p r' (Mem.graph f cf) := by
  intro x x' y y' xx hx hx' a b
  have a : f x ≤ y := EReal.coe_le_coe_iff.1 a
  have b : y' ≤ f x' := EReal.coe_le_coe_iff.1 b
  by_contra k
  push Not at k
  have D0 : 0 < x' - x := by linarith
  set m := (y' - y) / (x' - x) with hm
  have mL : Λ < m := by rw [hm, lt_div_iff₀ D0]; exact k
  have my : m * (x' - x) = y' - y := div_mul_cancel₀ _ D0.ne'
  let l : ℝ → ℝ := fun t => y + m * (t - x)
  have lx : l x = y := by show y + m * (x - x) = y; ring
  have lx' : l x' = y' := by show y + m * (x' - x) = y'; linarith
  have cl : Continuous l := by fun_prop
  -- the segment lies in the smaller box
  have seg : ∀ t ∈ Icc x x', |t - p.1| ≤ r' ∧ |l t - p.2| ≤ r' := fun t ht => by
    obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hx'
    simp only at h1 h2 h3 h4
    rw [abs_le] at h1 h2 h3 h4
    refine ⟨abs_le.2 ⟨by linarith [ht.1, h1.1], by linarith [ht.2, h3.2]⟩, ?_⟩
    have lt : l t = y + m * (t - x) := rfl
    rw [lt, abs_le]
    rcases le_total 0 m with q | q
    · have := mul_nonneg q (sub_nonneg.2 ht.1); have := mul_nonneg q (sub_nonneg.2 ht.2)
      constructor <;> nlinarith [h2.1, h4.2]
    · have := mul_nonneg (neg_nonneg.2 q) (sub_nonneg.2 ht.1); have := mul_nonneg (neg_nonneg.2 q) (sub_nonneg.2 ht.2)
      constructor <;> nlinarith [h4.1, h2.2]
  have inb : ∀ t ∈ Icc x x', f t = l t → (t, f t) ∈ Cb p r := fun t ht e => ⟨(seg t ht).1.trans rr.le, by show |f t - p.2| ≤ r; rw [e]; exact (seg t ht).2.trans rr.le⟩
  have nr : ∀ t ∈ Icc x x', f t = l t → ∀ᶠ t' in 𝓝 t, (t', f t') ∈ Cb p r := fun t ht e => by
    have c1 : Continuous fun t : ℝ => |t - p.1| := by fun_prop
    have c2 : Continuous fun t : ℝ => |f t - p.2| := by fun_prop
    filter_upwards [c1.continuousAt.eventually (gt_mem_nhds ((seg t ht).1.trans_lt rr)), c2.continuousAt.eventually (gt_mem_nhds (show |f t - p.2| < r by rw [e]; exact (seg t ht).2.trans_lt rr))] with t' h1 h2 using ⟨h1.le, h2.le⟩
  have steep : ∀ t t' : ℝ, t < t' → (t, f t) ∈ Cb p r → (t', f t') ∈ Cb p r → f t ≤ l t → l t' ≤ f t' → False := fun t t' tt h1 h2 h3 h4 => by
    have := H t t' tt h1 h2
    have e : l t' - l t = m * (t' - t) := by show y + m * (t' - x) - (y + m * (t - x)) = _; ring
    nlinarith [mul_pos (sub_pos.2 mL) (sub_pos.2 tt)]
  -- the first place where `f ≥ l`
  have cA : IsCompact (Icc x x' ∩ {t | l t ≤ f t}) := isCompact_Icc.inter_right (isClosed_le cl cf)
  obtain ⟨t₂, h2, m2⟩ := cA.exists_isLeast ⟨x', ⟨xx.le, le_rfl⟩, by show l x' ≤ f x'; rw [lx']; exact b⟩
  have cB : IsCompact (Icc x x' ∩ {t | f t ≤ l t}) := isCompact_Icc.inter_right (isClosed_le cf cl)
  obtain ⟨t₁, h1, m1⟩ := cB.exists_isGreatest ⟨x, ⟨le_rfl, xx.le⟩, by show f x ≤ l x; rw [lx]; exact a⟩
  have lt2 : ∀ t ∈ Ico x t₂, f t < l t := fun t ht => not_le.1 fun q => absurd (m2 ⟨⟨ht.1, ht.2.le.trans h2.1.2⟩, q⟩) (not_le.2 ht.2)
  have gt1 : ∀ t ∈ Ioc t₁ x', l t < f t := fun t ht => not_le.1 fun q => absurd (m1 ⟨⟨h1.1.1.trans ht.1.le, ht.2⟩, q⟩) (not_le.2 ht.1)
  rcases h2.1.1.eq_or_lt with e2 | e2
  · have e2' : f x = l x := le_antisymm (by rw [lx]; exact a) (e2 ▸ h2.2)
    rcases h1.1.2.eq_or_lt with e1 | e1
    · have e1' : f x' = l x' := le_antisymm (e1 ▸ h1.2) (by rw [lx']; exact b)
      exact steep x x' xx (inb x ⟨le_rfl, xx.le⟩ e2') (inb x' ⟨xx.le, le_rfl⟩ e1') e2'.le e1'.ge
    · have eq : f t₁ = l t₁ := le_antisymm h1.2 (le_of_tendsto_of_tendsto (cl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [Ioo_mem_nhdsGT e1] with t ht using (gt1 t ⟨ht.1, ht.2.le⟩).le : l ≤ᶠ[𝓝[>] t₁] f))
      obtain ⟨t, h3, h4⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds (nr t₁ h1.1 eq) : ∀ᶠ t in 𝓝[>] t₁, (t, f t) ∈ Cb p r).and (Ioo_mem_nhdsGT e1)).exists
      exact steep t₁ t h4.1 (inb t₁ h1.1 eq) h3 eq.le (gt1 t ⟨h4.1, h4.2.le⟩).le
  · have eq : f t₂ = l t₂ := le_antisymm (le_of_tendsto_of_tendsto (cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (cl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [Ioo_mem_nhdsLT e2] with t ht using (lt2 t ⟨ht.1.le, ht.2⟩).le : f ≤ᶠ[𝓝[<] t₂] l)) h2.2
    obtain ⟨t, h3, h4⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds (nr t₂ h2.1 eq) : ∀ᶠ t in 𝓝[<] t₂, (t, f t) ∈ Cb p r).and (Ioo_mem_nhdsLT e2)).exists
    exact steep t t₂ h4.2 h3 (inb t₂ h2.1 eq) (lt2 t ⟨h4.1.le, h4.2⟩).le eq.ge

#print axioms robSq_ulim
#print axioms robSqOn_zoom
#print axioms graph_slope
end Gap.ParW553
