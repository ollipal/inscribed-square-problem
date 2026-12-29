import Mathlib
import Gap.ParW520

/-!
# ParW521: hypothesis (M), one-sided limits (J), and a cap and a well with single extreme points (P3)

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

**Hypothesis (M)** `Mod F`: for `L < M` there is one `w > 0` such that in every member of the family `F` caps and wells of height `M - L` have width `≥ w`. The heights are read on the closed fibres (`lo p ≤ L`, `M ≤ hi m`, `lo q ≤ L`). `mod_of_limit`: this holds for limits of continuous functions whose caps and wells of width `≤ w` have height `≤ ω(w) → 0`.

**Proved.**
* `rob_flipY`, `rob_flipX`: robust fours under `y ↦ -y` and `ξ ↦ -ξ`.
* `nospike`, `nospike'` (J): if a member reaches more than `L` at `m`, it is `> L` on a whole interval on one side of `m`.
* `sep`, `top_near`: near a single top, compactness.
* **`cap_well` (P3)**: `U < l` at `p₁`, `q₁`, and `U` reaches `M > l` over `[p₁, q₁]` at one place only; `V > M` at `p₂`, `q₂`, and `V` comes down to `l` over `[p₂, q₂]` at one place only ⟹ the four `(U, U, V, V)` is robust. `U = V` is allowed.

**The proof.** Two places `c < d` near the single top are used, so that the abscissae are never all equal on the whole compact set. "`U ≤ M` over `[p₁, q₁]`" is not needed, only that `M` is reached at one place.
**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW520
namespace Gap.ParW521

/-! ## Order and reflections -/

instance : PartialOrder Mem where
  le Y Z := (∀ x, Y.lo x ≤ Z.lo x) ∧ ∀ x, Y.hi x ≤ Z.hi x
  le_refl Y := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans X Y Z h k := ⟨fun x => (h.1 x).trans (k.1 x), fun x => (h.2 x).trans (k.2 x)⟩
  le_antisymm Y Z h k := Mem.ext (funext fun x => le_antisymm (h.1 x) (k.1 x)) (funext fun x => le_antisymm (h.2 x) (k.2 x))

/-- Reflection `y ↦ -y`. -/
noncomputable def flipY (Y : Mem) : Mem where
  lo x := -Y.hi x
  hi x := -Y.lo x
  le x := EReal.neg_le_neg_iff.2 (Y.le x)
  lsc x c hc := (Y.usc x (-c) (EReal.lt_neg_comm.1 hc)).mono fun z hz => EReal.lt_neg_comm.1 hz
  usc x c hc := (Y.lsc x (-c) (EReal.neg_lt_comm.1 hc)).mono fun z hz => EReal.neg_lt_comm.1 hz

/-- Reflection `ξ ↦ -ξ`. -/
def flipX (Y : Mem) : Mem where
  lo x := Y.lo (-x)
  hi x := Y.hi (-x)
  le x := Y.le (-x)
  lsc x c hc := (continuous_neg.continuousAt (x := x)).eventually (Y.lsc (-x) c hc)
  usc x c hc := (continuous_neg.continuousAt (x := x)).eventually (Y.usc (-x) c hc)

lemma flipY_flipY (Y : Mem) : flipY (flipY Y) = Y := by ext x <;> simp [flipY]
lemma flipX_flipX (Y : Mem) : flipX (flipX Y) = Y := by ext x <;> simp [flipX]
lemma flipY_le {Y Z : Mem} : flipY Y ≤ flipY Z ↔ Z ≤ Y :=
  ⟨fun h => ⟨fun x => EReal.neg_le_neg_iff.1 (h.2 x), fun x => EReal.neg_le_neg_iff.1 (h.1 x)⟩, fun h => ⟨fun x => EReal.neg_le_neg_iff.2 (h.2 x), fun x => EReal.neg_le_neg_iff.2 (h.1 x)⟩⟩
lemma flipX_le {Y Z : Mem} : flipX Y ≤ flipX Z ↔ Y ≤ Z :=
  ⟨fun h => ⟨fun x => by simpa [flipX] using h.1 (-x), fun x => by simpa [flipX] using h.2 (-x)⟩, fun h => ⟨fun x => h.1 (-x), fun x => h.2 (-x)⟩⟩

lemma rob_refl {Y Y' : Fin 4 → Mem} (R : (Fin 5 → ℝ) → (Fin 5 → ℝ)) (T : Fin 5 → ℝ) (cR : Continuous R) (hT : ∀ i, |T i| = 1)
    (hY : ∀ s : Fin 4 → ℝ × ℝ → ℝ, (∀ j, IsSide (Y j) (s j)) → ∃ s' : Fin 4 → ℝ × ℝ → ℝ, (∀ j, IsSide (Y' j) (s' j)) ∧ ∀ z i, Phi s' (R z) i = T i * Phi s z i)
    (ne : ∀ z, (R z 0 = R z 1 ∧ R z 1 = R z 2 ∧ R z 2 = R z 3) → z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3) (h : Rob Y) : Rob Y' := by
  obtain ⟨s, hs, K, cK, nK, ε, ε0, H⟩ := h
  obtain ⟨s', hs', e⟩ := hY s hs
  have T0 : ∀ i, T i ≠ 0 := fun i h => by have := hT i; rw [h, abs_zero] at this; exact zero_ne_one this
  have TT : ∀ i, T i * T i = 1 := fun i => by rw [← abs_mul_abs_self, hT, one_mul]
  refine ⟨s', hs', R '' K, cK.image cR, ?_, ε, ε0, fun G cG hG => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ k
    exact nK z hz (ne z k)
  · obtain ⟨z, hz, ez⟩ := H (fun z i => T i * G (R z) i) (continuousOn_pi.2 fun i => continuousOn_const.mul ((continuous_apply i).comp_continuousOn (cG.comp cR.continuousOn (mapsTo_image _ _)))) (fun z hz i => by
      have := hG _ (mem_image_of_mem R hz) i
      rw [e] at this
      have q : T i * G (R z) i - Phi s z i = T i * (G (R z) i - T i * Phi s z i) := by linear_combination (Phi s z i) * TT i
      rw [q, abs_mul, hT, one_mul]; exact this)
    exact ⟨R z, mem_image_of_mem _ hz, funext fun i => (mul_eq_zero.1 (congrFun ez i)).resolve_left (T0 i)⟩

theorem rob_flipY {Y : Fin 4 → Mem} (h : Rob fun j => flipY (Y j)) : Rob Y := by
  refine rob_refl (fun z => Fin.snoc (α := fun _ => ℝ) (fun j : Fin 4 => z j.castSucc) (-z (Fin.last 4))) (Fin.snoc (α := fun _ => ℝ) (fun _ => -1) 1) ?_ ?_ ?_ ?_ h
  · refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; fun_prop
    | cast j => simp only [Fin.snoc_castSucc]; fun_prop
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, abs_one]
    | cast j => simp only [Fin.snoc_castSucc, abs_neg, abs_one]
  · intro s hs
    refine ⟨fun j p => -s j (p.1, -p.2), fun j => ⟨((hs j).cont.comp (by fun_prop)).neg, fun x y => ?_, fun x y => ?_⟩, fun z i => ?_⟩
    · show 0 < -s j (x, -y) ↔ _
      rw [neg_pos, (hs j).neg]
      show ((-y : ℝ) : EReal) < -(Y j).hi x ↔ _
      rw [EReal.coe_neg, EReal.neg_lt_neg_iff]
    · show -s j (x, -y) < 0 ↔ _
      rw [neg_lt_zero, (hs j).pos]
      show -(Y j).lo x < ((-y : ℝ) : EReal) ↔ _
      rw [EReal.coe_neg, EReal.neg_lt_neg_iff]
    · induction i using Fin.lastCases with
      | last => simp only [Phi, Fin.snoc_last, Fin.snoc_castSucc, one_mul]
      | cast j => simp only [Phi, Fin.snoc_last, Fin.snoc_castSucc, neg_neg, neg_mul, one_mul]
  · exact fun z hz => hz

theorem rob_flipX {Y : Fin 4 → Mem} (h : Rob fun j => flipX (Y j)) : Rob Y := by
  refine rob_refl (fun z => Fin.snoc (α := fun _ => ℝ) (fun j : Fin 4 => -z j.castSucc) (z (Fin.last 4))) (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (-1)) ?_ ?_ ?_ ?_ h
  · refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; fun_prop
    | cast j => simp only [Fin.snoc_castSucc]; fun_prop
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, abs_neg, abs_one]
    | cast j => simp only [Fin.snoc_castSucc, abs_one]
  · intro s hs
    refine ⟨fun j p => s j (-p.1, p.2), fun j => ⟨(hs j).cont.comp (by fun_prop), fun x y => ?_, fun x y => ?_⟩, fun z i => ?_⟩
    · show 0 < s j (-x, y) ↔ _
      rw [(hs j).pos]; simp [flipX]
    · show s j (-x, y) < 0 ↔ _
      rw [(hs j).neg]; simp [flipX]
    · induction i using Fin.lastCases with
      | last => simp only [Phi, Fin.snoc_last, Fin.snoc_castSucc, Del]; ring
      | cast j => simp only [Phi, Fin.snoc_last, Fin.snoc_castSucc, neg_neg, one_mul]
  · rintro z ⟨a, b, c⟩
    exact ⟨neg_injective a, neg_injective b, neg_injective c⟩

/-! ## Hypothesis (M), and (J) -/

/-- **Hypothesis (M)**, in the form used: caps and wells of height `M - L` have width `≥ w`, one `w` for all members of the family. -/
def Mod (F : Set Mem) : Prop := ∀ L M : ℝ, L < M → ∃ w > 0, ∀ Y ∈ F, ∀ p m q : ℝ, p < m → m < q →
  (Y.lo p ≤ L → (M : EReal) ≤ Y.hi m → Y.lo q ≤ L → w ≤ q - p) ∧ ((M : EReal) ≤ Y.hi p → Y.lo m ≤ L → (M : EReal) ≤ Y.hi q → w ≤ q - p)

lemma Mod.mono {F G : Set Mem} (h : Mod G) (hF : F ⊆ G) : Mod F := fun L M hL => by
  obtain ⟨w, w0, H⟩ := h L M hL
  exact ⟨w, w0, fun Y hY => H Y (hF hY)⟩

lemma Mod.flipY {F : Set Mem} (h : Mod F) : Mod (flipY '' F) := fun L M hL => by
  obtain ⟨w, w0, H⟩ := h (-M) (-L) (by linarith)
  refine ⟨w, w0, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩ p m q pm mq
  have a : ∀ x, (ParW521.flipY Y).lo x ≤ L → ((-L : ℝ) : EReal) ≤ Y.hi x := fun x hx => by rw [EReal.coe_neg]; exact EReal.neg_le.1 hx
  have b : ∀ x, (M : EReal) ≤ (ParW521.flipY Y).hi x → Y.lo x ≤ ((-M : ℝ) : EReal) := fun x hx => by rw [EReal.coe_neg]; exact EReal.le_neg.1 hx
  exact ⟨fun h1 h2 h3 => (H Y hY p m q pm mq).2 (a _ h1) (b _ h2) (a _ h3), fun h1 h2 h3 => (H Y hY p m q pm mq).1 (b _ h1) (a _ h2) (b _ h3)⟩

lemma Mod.flipX {F : Set Mem} (h : Mod F) : Mod (flipX '' F) := fun L M hL => by
  obtain ⟨w, w0, H⟩ := h L M hL
  refine ⟨w, w0, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩ p m q pm mq
  have := H Y hY (-q) (-m) (-p) (by linarith) (by linarith)
  exact ⟨fun h1 h2 h3 => by have := this.1 h3 h2 h1; linarith, fun h1 h2 h3 => by have := this.2 h3 h2 h1; linarith⟩

variable {Y : Mem}

/-- **(J), no spike upwards**: a height reached at `m` is nearly reached on a whole interval beside `m`. -/
theorem nospike (hY : Mod {Y}) {m L : ℝ} (h : (L : EReal) < Y.hi m) : (∃ u > m, ∀ x ∈ Ioo m u, (L : EReal) < Y.lo x) ∨ ∃ u < m, ∀ x ∈ Ioo u m, (L : EReal) < Y.lo x := by
  by_contra k
  push Not at k
  obtain ⟨M, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨w, w0, H⟩ := hY L M (EReal.coe_lt_coe_iff.1 h1)
  obtain ⟨q, hq, lq⟩ := k.1 (m + w / 2) (by linarith)
  obtain ⟨p, hp, lp⟩ := k.2 (m - w / 2) (by linarith)
  have := (H Y rfl p m q hp.2 hq.1).1 lp h2.le lq
  linarith [hq.2, hp.1]

theorem nospike' (hY : Mod {Y}) {m M : ℝ} (h : Y.lo m < M) : (∃ u > m, ∀ x ∈ Ioo m u, Y.hi x < M) ∨ ∃ u < m, ∀ x ∈ Ioo u m, Y.hi x < M := by
  have hY' : Mod {flipY Y} := by simpa using hY.flipY
  have := nospike hY' (m := m) (L := -M) (by rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 h)
  have e : ∀ x, ((-M : ℝ) : EReal) < (flipY Y).lo x → Y.hi x < M := fun x hx => by rw [EReal.coe_neg] at hx; exact EReal.neg_lt_neg_iff.1 hx
  exact this.imp (fun ⟨u, hu, H⟩ => ⟨u, hu, fun x hx => e x (H x hx)⟩) (fun ⟨u, hu, H⟩ => ⟨u, hu, fun x hx => e x (H x hx)⟩)

/-- Near a high place inside `(p, q)` there is an interval on which the member is strictly above `L`. -/
lemma near_top (hY : Mod {Y}) {p m q L : ℝ} (hm : m ∈ Ioo p q) (h : (L : EReal) < Y.hi m) : ∃ c d, p < c ∧ c < d ∧ d < q ∧ ∀ x ∈ Icc c d, (L : EReal) < Y.lo x := by
  rcases nospike hY h with ⟨u, hu, H⟩ | ⟨u, hu, H⟩
  · have a : m < min u q := lt_min hu hm.2
    have b1 := min_le_left u q; have b2 := min_le_right u q
    exact ⟨m + (min u q - m) / 3, m + (min u q - m) / 2, by linarith [hm.1], by linarith, by linarith, fun x hx => H x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · have a : max u p < m := max_lt hu hm.1
    have b1 := le_max_left u p; have b2 := le_max_right u p
    exact ⟨m - (m - max u p) / 2, m - (m - max u p) / 3, by linarith, by linarith, by linarith [hm.2], fun x hx => H x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

lemma near_bot (hY : Mod {Y}) {p m q M : ℝ} (hm : m ∈ Ioo p q) (h : Y.lo m < M) : ∃ c d, p < c ∧ c < d ∧ d < q ∧ ∀ x ∈ Icc c d, Y.hi x < M := by
  have hY' : Mod {flipY Y} := by simpa using hY.flipY
  obtain ⟨c, d, a, b, e, H⟩ := near_top hY' (L := -M) hm (by rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 h)
  exact ⟨c, d, a, b, e, fun x hx => by have := H x hx; rw [EReal.coe_neg] at this; exact EReal.neg_lt_neg_iff.1 this⟩

/-- A compact set of places at which the member stays below `M`: it stays below some `y < M`. -/
lemma sep {C : Set ℝ} (cC : IsCompact C) {M : ℝ} (h : ∀ x ∈ C, Y.hi x < M) : ∀ᶠ y : ℝ in 𝓝[<] M, ∀ x ∈ C, Y.hi x < y := by
  refine ev_compact cC fun x hx => ?_
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (h x hx)
  have a : ∀ᶠ y : ℝ in 𝓝[<] M, c < y := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (EReal.coe_lt_coe_iff.1 h2))
  filter_upwards [a.prod_mk (Y.usc x c h1)] with p hp
  exact hp.2.trans (EReal.coe_lt_coe_iff.2 hp.1)

lemma sep' {C : Set ℝ} (cC : IsCompact C) {M : ℝ} (h : ∀ x ∈ C, (M : EReal) < Y.lo x) : ∀ᶠ y : ℝ in 𝓝[>] M, ∀ x ∈ C, (y : EReal) < Y.lo x := by
  refine ev_compact cC fun x hx => ?_
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (h x hx)
  have a : ∀ᶠ y : ℝ in 𝓝[>] M, y < c := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (EReal.coe_lt_coe_iff.1 h1))
  filter_upwards [a.prod_mk (Y.lsc x c h2)] with p hp
  exact (EReal.coe_lt_coe_iff.2 hp.1).trans hp.2

lemma compact_off (p q m w : ℝ) : IsCompact (Icc p q ∩ {x | w ≤ |x - m|}) := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))

/-- A single top: places of height `≥ y` are near it. -/
lemma top_near {p q m M w : ℝ} (w0 : 0 < w) (h : ∀ x ∈ Icc p q, (M : EReal) ≤ Y.hi x → x = m) : ∀ᶠ y : ℝ in 𝓝[<] M, ∀ x ∈ Icc p q, (y : EReal) ≤ Y.hi x → |x - m| < w := by
  filter_upwards [sep (Y := Y) (compact_off p q m w) (M := M) fun x hx => not_le.1 fun k => by
    have : w ≤ |x - m| := hx.2
    rw [h x hx.1 k, sub_self, abs_zero] at this; linarith] with y hy x hx k
  exact not_le.1 fun j => absurd k (not_le.2 (hy x ⟨hx, j⟩))

lemma bot_near {p q m M w : ℝ} (w0 : 0 < w) (h : ∀ x ∈ Icc p q, Y.lo x ≤ M → x = m) : ∀ᶠ y : ℝ in 𝓝[>] M, ∀ x ∈ Icc p q, Y.lo x ≤ y → |x - m| < w := by
  filter_upwards [sep' (Y := Y) (compact_off p q m w) (M := M) fun x hx => not_le.1 fun k => by
    have : w ≤ |x - m| := hx.2
    rw [h x hx.1 k, sub_self, abs_zero] at this; linarith] with y hy x hx k
  exact not_le.1 fun j => absurd k (not_le.2 (hy x ⟨hx, j⟩))

/-! ## (P3) -/

/-- **(P3), a cap and a well with single extreme points.** -/
theorem cap_well {U V : Mem} (mU : Mod {U}) (mV : Mod {V}) {l M : ℝ} (lM : l < M) {p₁ m q₁ p₂ n q₂ : ℝ} (hm : m ∈ Ioo p₁ q₁) (hn : n ∈ Ioo p₂ q₂)
    (U1 : U.hi p₁ < l) (U2 : U.hi q₁ < l) (Um : (M : EReal) ≤ U.hi m) (Uu : ∀ x ∈ Icc p₁ q₁, (M : EReal) ≤ U.hi x → x = m)
    (V1 : (M : EReal) < V.lo p₂) (V2 : (M : EReal) < V.lo q₂) (Vn : V.lo n ≤ l) (Vu : ∀ x ∈ Icc p₂ q₂, V.lo x ≤ l → x = n) : Rob ![U, U, V, V] := by
  set a := l + (M - l) / 3 with ha
  set b := M - (M - l) / 3 with hb
  obtain ⟨w₁, w1, HU⟩ := mU a b (by linarith)
  obtain ⟨w₂, w2, HV⟩ := mV a b (by linarith)
  have HU := HU U rfl; have HV := HV V rfl
  have w0 : 0 < min w₁ w₂ / 4 := by have := lt_min w1 w2; positivity
  have k1 := min_le_left w₁ w₂; have k2 := min_le_right w₁ w₂
  obtain ⟨y₂, ⟨N2, b2⟩, l2⟩ := (((top_near w0 Uu).and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show b < M by linarith)))).and self_mem_nhdsWithin).exists
  obtain ⟨y₁, ⟨N1, b1⟩, l1⟩ := (((bot_near w0 Vu).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show l < a by linarith)))).and self_mem_nhdsWithin).exists
  have b2 : b < y₂ := b2
  have b1 : y₁ < a := b1
  have l2 : y₂ < M := l2
  have l1 : l < y₁ := l1
  have co : ∀ {x y : ℝ}, x < y → (x : EReal) < y := fun h => EReal.coe_lt_coe_iff.2 h
  obtain ⟨c, d, pc, cd, dq, Hc⟩ := near_top mU hm ((co l2).trans_le Um)
  obtain ⟨e, f, pe, ef, fq, He⟩ := near_bot mV hn (Vn.trans_lt (co l1))
  have Uc := Hc c ⟨le_rfl, cd.le⟩; have Ud := Hc d ⟨cd.le, le_rfl⟩
  have Ve := He e ⟨le_rfl, ef.le⟩; have Vf := He f ⟨ef.le, le_rfl⟩
  have y12 : y₁ < y₂ := by linarith
  refine four_crossings (a := ![p₁, d, f, p₂]) (b := ![c, q₁, q₂, e]) y12 ?_ ?_ ?_ (Or.inl ⟨?_, ?_⟩)
  · intro j; fin_cases j
    · exact pc.le
    · exact dq.le
    · exact fq.le
    · exact pe.le
  · intro j; fin_cases j
    · exact Or.inl ⟨U1.trans (co l1), Uc⟩
    · exact Or.inr ⟨Ud, U2.trans (co l1)⟩
    · exact Or.inl ⟨Vf, (co l2).trans V2⟩
    · exact Or.inr ⟨(co l2).trans V1, Ve⟩
  · rintro ξ h ⟨k, -⟩
    have h0 : ξ 0 ≤ c := (h 0).2
    have h1 : d ≤ ξ 1 := (h 1).1
    linarith
  all_goals
    rintro ξ ⟨h, o⟩
    have h0 : p₁ ≤ ξ 0 ∧ ξ 0 ≤ c := h 0
    have h1 : d ≤ ξ 1 ∧ ξ 1 ≤ q₁ := h 1
    have h2 : f ≤ ξ 2 ∧ ξ 2 ≤ q₂ := h 2
    have h3 : p₂ ≤ ξ 3 ∧ ξ 3 ≤ e := h 3
    have o0 : U.On (ξ 0) _ := o 0
    have o1 : U.On (ξ 1) _ := o 1
    have o2 : V.On (ξ 2) _ := o 2
    have o3 : V.On (ξ 3) _ := o 3
    unfold Del
  · have n2 := abs_lt.1 (N1 (ξ 2) ⟨by linarith, h2.2⟩ o2.1)
    have n3 := abs_lt.1 (N1 (ξ 3) ⟨h3.1, by linarith⟩ o3.1)
    have ne : ξ 0 ≠ c := fun k => by
      have := Uc.trans_le (k ▸ o0.1)
      linarith [EReal.coe_lt_coe_iff.1 this]
    have := (HU (ξ 0) c (ξ 1) (lt_of_le_of_ne h0.2 ne) (by linarith)).1 (o0.1.trans (co b1).le) ((co b2).le.trans (Uc.le.trans (U.le _))) (o1.1.trans (co b1).le)
    linarith
  · have n0 := abs_lt.1 (N2 (ξ 0) ⟨h0.1, by linarith⟩ o0.2)
    have n1 := abs_lt.1 (N2 (ξ 1) ⟨by linarith, h1.2⟩ o1.2)
    have ne : ξ 3 ≠ e := fun k => by
      have := (k ▸ o3.2).trans_lt Ve
      linarith [EReal.coe_lt_coe_iff.1 this]
    have := (HV (ξ 3) e (ξ 2) (lt_of_le_of_ne h3.2 ne) (by linarith)).2 ((co b2).le.trans o3.2) ((V.le _).trans (Ve.le.trans (co b1).le)) ((co b2).le.trans o2.2)
    linarith

/-- Limits of continuous functions satisfy `Mod`: each member is such a limit (both closed sets, "on or below" and "on or above", are approached), and the caps and wells of width `w` of the functions have height `≤ ω w`. -/
theorem mod_of_limit {F : Set Mem} {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ Y ∈ F, ∃ f : ℕ → ℝ → ℝ, (∀ n p m q, p < m → m < q → f n m - max (f n p) (f n q) ≤ ω (q - p) ∧ min (f n p) (f n q) - f n m ≤ ω (q - p)) ∧
      (∀ x (y : ℝ), (y : EReal) ≤ Y.hi x → ∀ ε > 0, ∀ᶠ n in atTop, ∃ x', |x' - x| < ε ∧ y - ε < f n x') ∧
      ∀ x (y : ℝ), Y.lo x ≤ y → ∀ ε > 0, ∀ᶠ n in atTop, ∃ x', |x' - x| < ε ∧ f n x' < y + ε) : Mod F := by
  intro L M hL
  obtain ⟨w, w0, hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hω.eventually (gt_mem_nhds (show 0 < (M - L) / 2 by linarith)))
  have w0 : 0 < w := w0
  refine ⟨w / 2, by linarith, fun Y hY p m q pm mq => ?_⟩
  obtain ⟨f, hf, up, dn⟩ := h Y hY
  obtain ⟨ε, ε0, e1, e2, e3, e4⟩ : ∃ ε > 0, ε ≤ (M - L) / 4 ∧ ε ≤ (m - p) / 2 ∧ ε ≤ (q - m) / 2 ∧ ε ≤ w / 8 := by
    refine ⟨min (min ((M - L) / 4) ((m - p) / 2)) (min ((q - m) / 2) (w / 8)), lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  constructor <;> intro h1 h2 h3 <;> by_contra k
  · obtain ⟨n, ⟨p', a1, a2⟩, ⟨m', b1, b2⟩, ⟨q', c1, c2⟩⟩ := ((dn p L h1 ε ε0).and ((up m M h2 ε ε0).and (dn q L h3 ε ε0))).exists
    rw [abs_lt] at a1 b1 c1
    have := (hf n p' m' q' (by linarith) (by linarith)).1
    have g : ω (q' - p') < (M - L) / 2 := hw ⟨by linarith, by linarith⟩
    have : max (f n p') (f n q') < L + ε := max_lt a2 c2
    linarith
  · obtain ⟨n, ⟨p', a1, a2⟩, ⟨m', b1, b2⟩, ⟨q', c1, c2⟩⟩ := ((up p M h1 ε ε0).and ((dn m L h2 ε ε0).and (up q M h3 ε ε0))).exists
    rw [abs_lt] at a1 b1 c1
    have := (hf n p' m' q' (by linarith) (by linarith)).2
    have g : ω (q' - p') < (M - L) / 2 := hw ⟨by linarith, by linarith⟩
    have : M - ε < min (f n p') (f n q') := lt_min a2 c2
    linarith

#print axioms mod_of_limit
#print axioms rob_flipY
#print axioms rob_flipX
#print axioms nospike
#print axioms cap_well
end Gap.ParW521
