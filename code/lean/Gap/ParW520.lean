import Mathlib
import Gap.ParW473

/-!
# ParW520: members with vertical pieces, robust fours at one height, four crossings

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

**Member** `Mem`: a pair of functions `lo ≤ hi : ℝ → [-∞, ∞]`, `lo` lower and `hi` upper semicontinuous. "On or above" is `{lo ξ ≤ y}`, "on or below" is `{y ≤ hi ξ}`: two closed sets that cover the plane; the fibre at `ξ` is `[lo ξ, hi ξ]`. Curves `x = φ(y)`, vertical lines, vertical pieces and merging are included. That the fibre is the segment between the one-sided limits (J) is not part of the definition; it follows from (M), see ParW521. `Mem.graph`: continuous functions.
**Side function** `IsSide`: continuous on the plane, `> 0` strictly above, `< 0` strictly below, `0` on the member. It exists (`Mem.side`).
**Robust four** `Rob Y`: on a compact set `K` of points `(ξ₀, ξ₁, ξ₂, ξ₃, y)`, on which the abscissae are never all equal, EVERY continuous map near `(side₀, …, side₃, Δ)`, `Δ = ξ₀ - ξ₁ + ξ₂ - ξ₃`, has a zero.
*Relation to the degree.* "Stable" (degree `≠ 0` on a bounded open set) implies "robust". So "no robust four" is the stronger hypothesis, but it is what a limit of families without squares has, by `Rob.near`. In the proof of `four_crossings` the map is a triangular cell `TCell` (ParW470), of degree `±1`.

**Proved.**
* `Rob.four`: a robust four is a four, not on one vertical line.
* `Rob.near`: members whose sides are near those of `Y` on compact sets, and an equation near `Δ = 0` (for true squares in a steep window), still have a four.
* **`four_crossings` (P1)**: four members cross `[y₁, y₂]` strictly over `[a_j, b_j]`, `Δ < 0` at all end quadruples at one height, `Δ > 0` at the other, and the four intervals have no common point: the four is robust. `four_crossings_fun`: the same for continuous functions.

**The proof.** With the five unknowns `(ξ₀, …, ξ₃, y)` the four sides and `Δ` form a triangular cell, also for members with vertical pieces.
**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473
namespace Gap.ParW520

/-- **A member**: a pair of closed sets, "on or above" `{lo ξ ≤ y}` and "on or below" `{y ≤ hi ξ}`; the fibre at `ξ` is `[lo ξ, hi ξ]`, ends in `[-∞, ∞]`. -/
@[ext] structure Mem where
  lo : ℝ → EReal
  hi : ℝ → EReal
  le : ∀ x, lo x ≤ hi x
  lsc : LowerSemicontinuous lo
  usc : UpperSemicontinuous hi

/-- The member takes the height `y` at `x`. -/
def Mem.On (Y : Mem) (x y : ℝ) : Prop := Y.lo x ≤ y ∧ (y : EReal) ≤ Y.hi x

/-- The graph of a continuous function. -/
def Mem.graph (f : ℝ → ℝ) (hf : Continuous f) : Mem where
  lo x := f x
  hi x := f x
  le _ := le_rfl
  lsc := (continuous_coe_real_ereal.comp hf).lowerSemicontinuous
  usc := (continuous_coe_real_ereal.comp hf).upperSemicontinuous

lemma Mem.graph_on {f : ℝ → ℝ} {hf : Continuous f} {x y : ℝ} : (Mem.graph f hf).On x y ↔ f x = y := by
  simp only [Mem.On, Mem.graph, EReal.coe_le_coe_iff]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

lemma Mem.open_above (Y : Mem) : IsOpen {p : ℝ × ℝ | Y.hi p.1 < p.2} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (show Y.hi p.1 < p.2 from hp)
  have e1 := (continuous_fst.continuousAt (x := p)).eventually (Y.usc p.1 c h1)
  have e2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, c < q.2 := continuous_snd.continuousAt.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.1 h2))
  filter_upwards [e1, e2] with q a b
  exact lt_trans a (EReal.coe_lt_coe_iff.2 b)

lemma Mem.open_below (Y : Mem) : IsOpen {p : ℝ × ℝ | (p.2 : EReal) < Y.lo p.1} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (show (p.2 : EReal) < Y.lo p.1 from hp)
  have e1 := (continuous_fst.continuousAt (x := p)).eventually (Y.lsc p.1 c h2)
  have e2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < c := continuous_snd.continuousAt.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.1 h1))
  filter_upwards [e1, e2] with q a b
  exact lt_trans (EReal.coe_lt_coe_iff.2 b) a

/-- **A side function**: positive strictly above, negative strictly below the member, zero on it. -/
structure IsSide (Y : Mem) (s : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous s
  pos : ∀ x y : ℝ, 0 < s (x, y) ↔ Y.hi x < y
  neg : ∀ x y : ℝ, s (x, y) < 0 ↔ (y : EReal) < Y.lo x

lemma IsSide.zero {Y : Mem} {s} (h : IsSide Y s) (x y : ℝ) : s (x, y) = 0 ↔ Y.On x y := by
  constructor
  · intro e
    exact ⟨not_lt.1 fun k => by linarith [(h.neg x y).2 k], not_lt.1 fun k => by linarith [(h.pos x y).2 k]⟩
  · rintro ⟨a, b⟩
    exact le_antisymm (not_lt.1 fun k => (not_lt.2 b) ((h.pos x y).1 k)) (not_lt.1 fun k => (not_lt.2 a) ((h.neg x y).1 k))

lemma bump {U : Set (ℝ × ℝ)} (oU : IsOpen U) : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ (∀ p, 0 ≤ f p) ∧ ∀ p, 0 < f p ↔ p ∈ U := by
  rcases (Uᶜ).eq_empty_or_nonempty with e | e
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun p => ⟨fun _ => by
      have : p ∉ Uᶜ := by rw [e]; exact notMem_empty p
      exact not_not.1 this, fun _ => one_pos⟩⟩
  · refine ⟨fun p => Metric.infDist p Uᶜ, Metric.continuous_infDist_pt _, fun p => Metric.infDist_nonneg, fun p => ?_⟩
    rw [← oU.isClosed_compl.notMem_iff_infDist_pos e]
    simp

/-- Every member has a side function. -/
lemma Mem.side (Y : Mem) : ∃ s, IsSide Y s := by
  obtain ⟨f, cf, f0, hf⟩ := bump Y.open_above
  obtain ⟨g, cg, g0, hg⟩ := bump Y.open_below
  have dis : ∀ p, 0 < f p → 0 < g p → False := fun p a b => by
    have a : Y.hi p.1 < p.2 := (hf p).1 a
    have b : (p.2 : EReal) < Y.lo p.1 := (hg p).1 b
    exact absurd (a.trans b) (not_lt.2 (Y.le _))
  refine ⟨fun p => f p - g p, cf.sub cg, fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hf (x, y)).1 (by linarith [g0 (x, y)])
  · have a : 0 < f (x, y) := (hf (x, y)).2 h
    have : g (x, y) = 0 := le_antisymm (not_lt.1 fun b => dis _ a b) (g0 _)
    show 0 < f (x, y) - g (x, y)
    linarith
  · exact (hg (x, y)).1 (by linarith [f0 (x, y)])
  · have a : 0 < g (x, y) := (hg (x, y)).2 h
    have : f (x, y) = 0 := le_antisymm (not_lt.1 fun b => dis _ b a) (f0 _)
    show f (x, y) - g (x, y) < 0
    linarith

/-- `Δ`. -/
def Del (ξ : Fin 4 → ℝ) : ℝ := ξ 0 - ξ 1 + ξ 2 - ξ 3

/-- The five numbers of `z = (ξ₀, ξ₁, ξ₂, ξ₃, y)`: four sides and `Δ`. -/
def Phi (s : Fin 4 → ℝ × ℝ → ℝ) (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => s j (z j.castSucc, z (Fin.last 4))) (Del fun j => z j.castSucc)

/-- **A robust steep four**: a stable zero of the five numbers on a compact set on which the abscissae are never all equal. -/
def Rob (Y : Fin 4 → Mem) : Prop :=
  ∃ s : Fin 4 → ℝ × ℝ → ℝ, (∀ j, IsSide (Y j) (s j)) ∧ ∃ K : Set (Fin 5 → ℝ), IsCompact K ∧
    (∀ z ∈ K, ¬ (z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3)) ∧
    ∃ ε > 0, ∀ G : (Fin 5 → ℝ) → (Fin 5 → ℝ), ContinuousOn G K → (∀ z ∈ K, ∀ i, |G z i - Phi s z i| ≤ ε) → ∃ z ∈ K, G z = 0

lemma Phi_cont {s : Fin 4 → ℝ × ℝ → ℝ} (h : ∀ j, Continuous (s j)) : Continuous (Phi s) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [Phi, Fin.snoc_last, Del]; fun_prop
  | cast j => simp only [Phi, Fin.snoc_castSucc]; exact (h j).comp (by fun_prop)

/-- A robust four is a four. -/
theorem Rob.four {Y : Fin 4 → Mem} (h : Rob Y) : ∃ (y : ℝ) (ξ : Fin 4 → ℝ), (∀ j, (Y j).On (ξ j) y) ∧ Del ξ = 0 ∧ ¬ (ξ 0 = ξ 1 ∧ ξ 1 = ξ 2 ∧ ξ 2 = ξ 3) := by
  obtain ⟨s, hs, K, cK, ne, ε, ε0, H⟩ := h
  obtain ⟨z, hz, ez⟩ := H (Phi s) (Phi_cont fun j => (hs j).cont).continuousOn (fun z _ i => by simp [ε0.le])
  refine ⟨z (Fin.last 4), fun j => z j.castSucc, fun j => ((hs j).zero _ _).1 ?_, ?_, ne z hz⟩
  · have := congrFun ez j.castSucc
    simpa [-Fin.reduceLast, Phi] using this
  · have := congrFun ez (Fin.last 4)
    simpa [-Fin.reduceLast, Phi] using this

lemma ev_compact {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {K : Set X} (cK : IsCompact K) {P : ι → X → Prop} (h : ∀ p ∈ K, ∀ᶠ q in l ×ˢ 𝓝 p, P q.1 q.2) : ∀ᶠ n in l, ∀ p ∈ K, P n p := by
  refine cK.induction_on (p := fun S => ∀ᶠ n in l, ∀ p ∈ S, P n p) (by simp) (fun A B hAB hB => hB.mono fun n hn p hp => hn p (hAB hp)) (fun A B hA hB => (hA.and hB).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p hp => ?_
  obtain ⟨pa, ha, pb, hb, H⟩ := eventually_prod_iff.1 (h p hp)
  exact ⟨{x | pb x}, mem_nhdsWithin_of_mem_nhds hb, ha.mono fun n hn x hx => H hn hx⟩

/-- **Stability**: all quadruples of members near the given ones (near on compact sets, in the sense of the sides only), and all near equations in place of `Δ = 0`, have a four. -/
theorem Rob.near {Y : Fin 4 → Mem} (h : Rob Y) {ι : Type*} {l : Filter ι} [l.NeBot] {Z : ι → Fin 4 → Mem} {D : ι → (Fin 5 → ℝ) → ℝ}
    (up : ∀ j x (y : ℝ), (Y j).hi x < y → ∀ᶠ p in l ×ˢ 𝓝 (x, y), (Z p.1 j).hi p.2.1 < p.2.2)
    (dn : ∀ j x (y : ℝ), (y : EReal) < (Y j).lo x → ∀ᶠ p in l ×ˢ 𝓝 (x, y), (p.2.2 : EReal) < (Z p.1 j).lo p.2.1)
    (cD : ∀ n, Continuous (D n)) (hD : ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ K, |D n z - Del fun j => z j.castSucc| ≤ ε) :
    ∀ᶠ n in l, ∃ z : Fin 5 → ℝ, (∀ j, (Z n j).On (z j.castSucc) (z (Fin.last 4))) ∧ D n z = 0 ∧ ¬ (z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3) := by
  obtain ⟨s, hs, K, cK, ne, ε, ε0, H⟩ := h
  -- the compact sets of the plane met by `K`
  let π : Fin 4 → (Fin 5 → ℝ) → ℝ × ℝ := fun j z => (z j.castSucc, z (Fin.last 4))
  have cπ : ∀ j, Continuous (π j) := fun j => by fun_prop
  have key : ∀ j, ∀ᶠ n in l, ∀ p ∈ π j '' K, (ε / 2 ≤ s j p → (Z n j).hi p.1 < p.2) ∧ (s j p ≤ -(ε / 2) → (p.2 : EReal) < (Z n j).lo p.1) := fun j => by
    have cp : IsCompact (π j '' K) := cK.image (cπ j)
    have c1 : IsCompact (π j '' K ∩ {p | ε / 2 ≤ s j p}) := cp.inter_right (isClosed_le continuous_const (hs j).cont)
    have c2 : IsCompact (π j '' K ∩ {p | s j p ≤ -(ε / 2)}) := cp.inter_right (isClosed_le (hs j).cont continuous_const)
    have e1 : ∀ᶠ n in l, ∀ p ∈ π j '' K ∩ {p | ε / 2 ≤ s j p}, (Z n j).hi p.1 < p.2 :=
      ev_compact c1 fun p hp => up j p.1 p.2 (((hs j).pos _ _).1 (lt_of_lt_of_le (by positivity) hp.2))
    have e2 : ∀ᶠ n in l, ∀ p ∈ π j '' K ∩ {p | s j p ≤ -(ε / 2)}, (p.2 : EReal) < (Z n j).lo p.1 :=
      ev_compact c2 fun p hp => dn j p.1 p.2 (((hs j).neg _ _).1 (lt_of_le_of_lt hp.2 (by linarith)))
    filter_upwards [e1, e2] with n h1 h2 p hp
    exact ⟨fun h => h1 p ⟨hp, h⟩, fun h => h2 p ⟨hp, h⟩⟩
  filter_upwards [eventually_all.2 key, hD K cK ε ε0] with n hn hDn
  choose t ht using fun j => (Z n j).side
  let r : Fin 4 → ℝ × ℝ → ℝ := fun j p => max (s j p - ε / 2) (min (s j p + ε / 2) (t j p))
  have cr : ∀ j, Continuous (r j) := fun j => ((hs j).cont.sub continuous_const).max (((hs j).cont.add continuous_const).min (ht j).cont)
  obtain ⟨z, hz, ez⟩ := H (fun z => Fin.snoc (α := fun _ => ℝ) (fun j => r j (π j z)) (D n z)) (by
    refine (continuous_pi fun i => ?_).continuousOn
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using cD n
    | cast j => simp only [Fin.snoc_castSucc]; exact (cr j).comp (cπ j)) (fun z hz i => by
    induction i using Fin.lastCases with
    | last => simpa only [Phi, Fin.snoc_last] using hDn z hz
    | cast j =>
      simp only [Phi, Fin.snoc_castSucc]
      show |r j (π j z) - s j (π j z)| ≤ ε
      have a : s j (π j z) - ε / 2 ≤ r j (π j z) := le_max_left _ _
      have b : r j (π j z) ≤ s j (π j z) + ε / 2 := max_le (by linarith) (min_le_left _ _)
      rw [abs_le]; constructor <;> linarith)
  refine ⟨z, fun j => ((ht j).zero _ _).1 ?_, ?_, ne z hz⟩
  · have e : r j (π j z) = 0 := by have := congrFun ez j.castSucc; simpa [-Fin.reduceLast] using this
    show t j (π j z) = 0
    obtain ⟨n1, n2⟩ := hn j (π j z) (mem_image_of_mem _ hz)
    have q1 : ε / 2 ≤ s j (π j z) → 0 < t j (π j z) := fun h => ((ht j).pos _ _).2 (n1 h)
    have q2 : s j (π j z) ≤ -(ε / 2) → t j (π j z) < 0 := fun h => ((ht j).neg _ _).2 (n2 h)
    have m1 : min (s j (π j z) + ε / 2) (t j (π j z)) ≤ 0 := e ▸ le_max_right _ _
    have m2 : s j (π j z) - ε / 2 ≤ 0 := e ▸ le_max_left _ _
    rcases lt_trichotomy (t j (π j z)) 0 with h | h | h
    · exfalso
      have : s j (π j z) < ε / 2 := not_le.1 fun k => by linarith [q1 k]
      have : r j (π j z) < 0 := max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) h)
      linarith
    · exact h
    · exfalso
      have : -(ε / 2) < s j (π j z) := not_le.1 fun k => by linarith [q2 k]
      have : 0 < min (s j (π j z) + ε / 2) (t j (π j z)) := lt_min (by linarith) h
      linarith
  · have := congrFun ez (Fin.last 4); simpa [-Fin.reduceLast] using this

/-! ## (P1) -/

/-- The member crosses `[y₁, y₂]` strictly over `[a, b]`. -/
def Cross (Y : Mem) (a b y₁ y₂ : ℝ) : Prop := (Y.hi a < y₁ ∧ (y₂ : EReal) < Y.lo b) ∨ ((y₂ : EReal) < Y.lo a ∧ Y.hi b < y₁)

lemma Cross.sgn {Y : Mem} {a b y₁ y₂ : ℝ} (h : Cross Y a b y₁ y₂) {s} (hs : IsSide Y s) : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ y ∈ Icc y₁ y₂, τ * s (a, y) < 0 ∧ 0 < τ * s (b, y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
    have a1 := (hs.pos a y).2 (h1.trans_le (EReal.coe_le_coe_iff.2 hy.1))
    have a2 := (hs.neg b y).2 ((EReal.coe_le_coe_iff.2 hy.2).trans_lt h2)
    constructor <;> linarith
  · refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
    have a1 := (hs.pos b y).2 (h2.trans_le (EReal.coe_le_coe_iff.2 hy.1))
    have a2 := (hs.neg a y).2 ((EReal.coe_le_coe_iff.2 hy.2).trans_lt h1)
    constructor <;> linarith

/-- An end quadruple at the height `y`. -/
def EndQ (Y : Fin 4 → Mem) (a b : Fin 4 → ℝ) (y : ℝ) (ξ : Fin 4 → ℝ) : Prop := (∀ j, ξ j ∈ Icc (a j) (b j)) ∧ ∀ j, (Y j).On (ξ j) y

/-- **(P1), four crossings.** -/
theorem four_crossings {Y : Fin 4 → Mem} {a b : Fin 4 → ℝ} {y₁ y₂ : ℝ} (hy : y₁ < y₂) (hab : ∀ j, a j ≤ b j) (cr : ∀ j, Cross (Y j) (a j) (b j) y₁ y₂)
    (ne : ∀ ξ : Fin 4 → ℝ, (∀ j, ξ j ∈ Icc (a j) (b j)) → ¬ (ξ 0 = ξ 1 ∧ ξ 1 = ξ 2 ∧ ξ 2 = ξ 3))
    (E : ((∀ ξ, EndQ Y a b y₁ ξ → Del ξ < 0) ∧ ∀ ξ, EndQ Y a b y₂ ξ → 0 < Del ξ) ∨ ((∀ ξ, EndQ Y a b y₁ ξ → 0 < Del ξ) ∧ ∀ ξ, EndQ Y a b y₂ ξ → Del ξ < 0)) : Rob Y := by
  choose s hs using fun j => (Y j).side
  choose τ hτ sτ using fun j => (cr j).sgn (hs j)
  obtain ⟨κ, hκ, E1, E2⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ (∀ ξ, EndQ Y a b y₁ ξ → κ * Del ξ < 0) ∧ ∀ ξ, EndQ Y a b y₂ ξ → 0 < κ * Del ξ := by
    rcases E with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, Or.inl rfl, fun ξ h => by linarith [h1 ξ h], fun ξ h => by linarith [h2 ξ h]⟩
    · exact ⟨-1, Or.inr rfl, fun ξ h => by linarith [h1 ξ h], fun ξ h => by linarith [h2 ξ h]⟩
  let A : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) a y₁
  let B : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) b y₂
  let T : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) τ κ
  have hT : ∀ i, T i = 1 ∨ T i = -1 := fun i => by
    induction i using Fin.lastCases with
    | last => simpa [-Fin.reduceLast, T] using hκ
    | cast j => simpa [-Fin.reduceLast, T] using hτ j
  have Tne : ∀ i, T i ≠ 0 := fun i => by rcases hT i with h | h <;> rw [h] <;> norm_num
  have Tab : ∀ i, |T i| = 1 := fun i => by rcases hT i with h | h <;> rw [h] <;> norm_num
  have AB : ∀ i, A i ≤ B i := fun i => by
    induction i using Fin.lastCases with
    | last => simpa [-Fin.reduceLast, A, B] using hy.le
    | cast j => simpa [-Fin.reduceLast, A, B] using hab j
  let h : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun x i => A i + x i * (B i - A i)
  have ch : Continuous h := by fun_prop
  have mh : ∀ x ∈ Q 5, h x ∈ Icc A B := fun x hx => ⟨fun i => by
      have : 0 ≤ x i := hx.1 i
      show A i ≤ A i + x i * (B i - A i)
      nlinarith [AB i], fun i => by
      have : x i ≤ 1 := hx.2 i
      show A i + x i * (B i - A i) ≤ B i
      nlinarith [AB i]⟩
  have box : ∀ z ∈ Icc A B, (∀ j : Fin 4, z j.castSucc ∈ Icc (a j) (b j)) ∧ z (Fin.last 4) ∈ Icc y₁ y₂ := fun z hz => ⟨fun j => ⟨by simpa [-Fin.reduceLast, A] using hz.1 j.castSucc, by simpa [-Fin.reduceLast, B] using hz.2 j.castSucc⟩, by simpa [-Fin.reduceLast, A] using hz.1 (Fin.last 4), by simpa [-Fin.reduceLast, B] using hz.2 (Fin.last 4)⟩
  have h0 : ∀ x i, x i = 0 → h x i = A i := fun x i e => by simp [h, e]
  have h1 : ∀ x i, x i = 1 → h x i = B i := fun x i e => by simp [h, e]
  have cell : TCell (fun x i => T i * Phi s (h x) i) (fun _ => 0) := by
    have endq : ∀ x ∈ Q 5, (∀ j < Fin.last 4, T j * Phi s (h x) j = 0) → ∀ y, h x (Fin.last 4) = y → EndQ Y a b y (fun j => h x j.castSucc) := fun x hx e y ey => ⟨(box _ (mh x hx)).1, fun j => ((hs j).zero _ _).1 (by
      have := (mul_eq_zero.1 (e j.castSucc (Fin.castSucc_lt_last j))).resolve_left (Tne _)
      rw [← ey]; simpa [-Fin.reduceLast, Phi] using this)⟩
    refine ⟨(continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp ((Phi_cont fun j => (hs j).cont).comp ch))).continuousOn, fun i x hx e e0 => ?_, fun i x hx e e0 => ?_⟩
    · have hh := h0 x i e0
      induction i using Fin.lastCases with
      | last =>
        have := E1 _ (endq x hx e y₁ (by rw [hh]; simp [-Fin.reduceLast, A]))
        simpa [-Fin.reduceLast, T, Phi] using this
      | cast j =>
        have := (sτ j _ (box _ (mh x hx)).2).1
        simp only [T, Phi, Fin.snoc_castSucc, hh]
        simpa [-Fin.reduceLast, A] using this
    · have hh := h1 x i e0
      induction i using Fin.lastCases with
      | last =>
        have := E2 _ (endq x hx e y₂ (by rw [hh]; simp [-Fin.reduceLast, B]))
        simpa [-Fin.reduceLast, T, Phi] using this
      | cast j =>
        have := (sτ j _ (box _ (mh x hx)).2).2
        simp only [T, Phi, Fin.snoc_castSucc, hh]
        simpa [-Fin.reduceLast, B] using this
  obtain ⟨ε, ε0, op⟩ := tcell_near cell
  refine ⟨s, hs, Icc A B, isCompact_Icc, fun z hz => ne _ (box z hz).1, ε, ε0, fun G cG hG => ?_⟩
  obtain ⟨x, hx, ex⟩ := tcell_zero (op (fun x i => T i * G (h x) i) (continuousOn_pi.2 fun i => continuousOn_const.mul ((continuous_apply i).comp_continuousOn (cG.comp ch.continuousOn mh))) (fun x hx i => by
    rw [← mul_sub, abs_mul, Tab, one_mul]; exact hG _ (mh x hx) i))
  exact ⟨h x, mh x hx, funext fun i => (mul_eq_zero.1 (congrFun ex i)).resolve_left (Tne i)⟩

/-- (P1) for continuous functions, without members: the zero alone. -/
theorem four_crossings_fun {f : Fin 4 → ℝ → ℝ} (cf : ∀ j, Continuous (f j)) {a b : Fin 4 → ℝ} {y₁ y₂ : ℝ} (hy : y₁ < y₂) (hab : ∀ j, a j ≤ b j)
    (cr : ∀ j, (f j (a j) < y₁ ∧ y₂ < f j (b j)) ∨ (y₂ < f j (a j) ∧ f j (b j) < y₁))
    (ne : ∀ ξ : Fin 4 → ℝ, (∀ j, ξ j ∈ Icc (a j) (b j)) → ¬ (ξ 0 = ξ 1 ∧ ξ 1 = ξ 2 ∧ ξ 2 = ξ 3))
    (E1 : ∀ ξ : Fin 4 → ℝ, (∀ j, ξ j ∈ Icc (a j) (b j) ∧ f j (ξ j) = y₁) → Del ξ < 0) (E2 : ∀ ξ : Fin 4 → ℝ, (∀ j, ξ j ∈ Icc (a j) (b j) ∧ f j (ξ j) = y₂) → 0 < Del ξ) :
    Rob (fun j => Mem.graph (f j) (cf j)) :=
  four_crossings hy hab (fun j => by simpa only [Cross, Mem.graph, EReal.coe_lt_coe_iff] using cr j) ne
    (Or.inl ⟨fun ξ h => E1 ξ fun j => ⟨h.1 j, Mem.graph_on.1 (h.2 j)⟩, fun ξ h => E2 ξ fun j => ⟨h.1 j, Mem.graph_on.1 (h.2 j)⟩⟩)

#print axioms Rob.four
#print axioms Rob.near
#print axioms four_crossings
#print axioms four_crossings_fun
end Gap.ParW520
