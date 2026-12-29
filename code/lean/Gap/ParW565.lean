import Mathlib
import Gap.ParW563
import Gap.ParW564


/-!
# ParW565: a disc on which all members are calm at all scales

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

**`BoxFlat 𝒮 c R ε`**: two points of one member in the box of radius `R` about `c` differ in height by at most `ε R` (conclusion of `flat_boxes` in ParW554).
**`disc`**: for each `η ≤ 1 / (2 (K + 1))` there are `ε`, `κ > 0`, depending on `K` and `η` only, such that in a box with `BoxFlat 𝒮 c R ε` every member through every point `p` with `|p - c| ≤ κ R` is `(η, κ R)`-calm at `p`. So flatness at one scale gives it at all smaller scales; no compactness is used.

**Proof.** `good_points`: on the member through `c` the places that are not calm project to a set `N` of small measure, the others lie on a graph with small Lipschitz constant. `three` gives `z`, `a`, `b` calm on this member with `2 p = (1 - i) z + i a + b`. Then `q = p + i (z - p)` is a corner of the square with diagonal `a b`, hence calm (`Sys.scales`), and `p` is a corner of the square with diagonal `q z`, hence calm.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open Gap.ParW561 Gap.ParW562 Gap.ParW563 Gap.ParW564
namespace Gap.ParW565

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ : ℝ × ℝ → ℝ} {c z : ℝ × ℝ} {R ε η r : ℝ}

/-- Points on both sides at all scales give calmness. -/
lemma calm_sides (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) (hz : σ z = 0) (η0 : 0 < η) (η1 : 3 * (K + 1) * η ≤ 1)
    (R' : ∀ ρ, 0 < ρ → ρ ≤ 2 * r → ∃ q, σ q = 0 ∧ uu K z ≤ uu K q ∧ q.1 = z.1 + ρ ∧ z.2 - q.2 ≤ η * ρ)
    (L' : ∀ ρ, 0 < ρ → ρ ≤ 2 * r → ∃ q, σ q = 0 ∧ uu K q ≤ uu K z ∧ q.1 = z.1 - ρ ∧ q.2 - z.2 ≤ η * ρ) : Calm σ z (3 * η) r := by
  have K0 := H.K0
  refine ⟨hz, fun ρ ρ1 ρ2 x hx => ?_⟩
  rw [abs_le] at hx
  have pp : 0 < η * ρ := by positivity
  have sm : K * (3 * η * ρ) < ρ := by
    have := mul_le_mul_of_nonneg_right η1 ρ1.le
    nlinarith
  constructor
  · obtain ⟨q, a, b, c, d⟩ := L' (2 * ρ) (by linarith) (by linarith)
    have q3 : z.2 ≤ q.2 := (H.chain hσ a hz b).1
    refine H.up' hσ a.ge (by simp only []; nlinarith) ?_
    have : K * (z.2 + 3 * η * ρ - q.2) ≤ K * (3 * η * ρ) := mul_le_mul_of_nonneg_left (by linarith) K0
    simp only []; linarith
  · obtain ⟨q, a, b, c, d⟩ := R' (2 * ρ) (by linarith) (by linarith)
    have q3 : q.2 ≤ z.2 := (H.chain hσ hz a b).1
    refine H.dn' hσ a.le (by simp only []; nlinarith) ?_
    have : K * (q.2 - (z.2 - 3 * η * ρ)) ≤ K * (3 * η * ρ) := mul_le_mul_of_nonneg_left (by linarith) K0
    simp only []; linarith

/-- The points of one member in the box differ in height by at most `ε R`. -/
def BoxFlat (𝒮 : Set (ℝ × ℝ → ℝ)) (c : ℝ × ℝ) (R ε : ℝ) : Prop := ∀ σ ∈ 𝒮, ∀ p q : ℝ × ℝ, σ p = 0 → σ q = 0 → |p.1 - c.1| ≤ R → |p.2 - c.2| ≤ R → |q.1 - c.1| ≤ R → |q.2 - c.2| ≤ R → |p.2 - q.2| ≤ ε * R

/-- In a flat box a member goes on to both sides. -/
lemma box_side (H : Sys K 𝒮) (B : BoxFlat 𝒮 c R ε) (hσ : σ ∈ 𝒮) (hz : σ z = 0) (R0 : 0 < R) (ε0 : 0 < ε) (z1 : |z.1 - c.1| ≤ R / 2) (z2 : |z.2 - c.2| ≤ R / 2) {ρ : ℝ} (ρ1 : 2 * (K + 1) * (ε * R) ≤ ρ) (ρ2 : ρ ≤ R / 4) :
    (∃ q, σ q = 0 ∧ uu K z ≤ uu K q ∧ q.1 = z.1 + ρ ∧ z.2 - q.2 ≤ 2 * (ε * R)) ∧ ∃ q, σ q = 0 ∧ uu K q ≤ uu K z ∧ q.1 = z.1 - ρ ∧ q.2 - z.2 ≤ 2 * (ε * R) := by
  have K0 := H.K0
  set κ := 2 * (ε * R) with hκ
  have κ0 : 0 < κ := by positivity
  have Kκ : 0 ≤ K * κ := by positivity
  have ρκ : K * κ + κ ≤ ρ := by rw [hκ]; linarith
  rw [abs_le] at z1 z2
  have line : ∀ s t t' : ℝ, σ (t, s) ≤ 0 → 0 ≤ σ (t', s) → ∃ x ∈ uIcc t t', σ (x, s) = 0 := fun s t t' h h' => by
    have c : Continuous fun x : ℝ => σ (x, s) := (H.cont _ hσ).comp (by fun_prop)
    exact intermediate_value_uIcc c.continuousOn ⟨(min_le_left _ _).trans h, h'.trans (le_max_right _ _)⟩
  have no : ∀ x s : ℝ, |x - z.1| ≤ R / 4 → |s - z.2| = κ → σ (x, s) ≠ 0 := fun x s hx hs e => by
    have hs' := hs.le
    rw [abs_le] at hx hs'
    have := B σ hσ (x, s) z e hz (by rw [abs_le]; constructor <;> simp only [] <;> linarith) (by rw [abs_le]; constructor <;> simp only [] <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    simp only [hs] at this; linarith
  have a1 : 0 < σ (z.1 + ρ, z.2 + κ) := H.up' hσ hz.ge (by simpa using κ0) (by simp only [add_sub_cancel_left]; linarith)
  have a2 : σ (z.1 - ρ, z.2 - κ) < 0 := H.dn' hσ hz.le (by simpa using κ0) (by simp only [sub_sub_cancel]; linarith)
  have b1 : σ (z.1 + ρ, z.2 - κ) ≤ 0 := not_lt.1 fun k => by
    obtain ⟨x, hx, e⟩ := line _ _ _ a2.le k.le
    rw [uIcc_of_le (by linarith)] at hx
    exact no x _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos κ0]) e
  have b2 : 0 ≤ σ (z.1 - ρ, z.2 + κ) := not_lt.1 fun k => by
    obtain ⟨x, hx, e⟩ := line _ _ _ k.le a1.le
    rw [uIcc_of_le (by linarith)] at hx
    exact no x _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by rw [add_sub_cancel_left, abs_of_pos κ0]) e
  obtain ⟨s, hs, e⟩ := H.zero_vert hσ (by linarith) b1 a1.le
  obtain ⟨s', hs', e'⟩ := H.zero_vert hσ (by linarith) a2.le b2
  refine ⟨⟨_, e, ?_, rfl, by simp only []; linarith [hs.1]⟩, ⟨_, e', ?_, rfl, by simp only []; linarith [hs'.2]⟩⟩
  · have := mul_le_mul_of_nonneg_left (show s - z.2 ≤ κ by linarith [hs.2]) (show 0 ≤ K + 1 by linarith)
    simp only [uu]; linarith
  · have := mul_le_mul_of_nonneg_left (show z.2 - s' ≤ κ by linarith [hs'.1]) (show 0 ≤ K + 1 by linarith)
    simp only [uu]; linarith

/-- **Most points of a member in a flat box are calm at all scales**, and they lie on the graph of a function with a small Lipschitz constant. -/
theorem good_points (H : Sys K 𝒮) (B : BoxFlat 𝒮 c R ε) (hσ : σ ∈ 𝒮) (hc : σ c = 0) (R0 : 0 < R) (ε0 : 0 < ε) {θ : ℝ} (θ0 : 0 < θ) (θ1 : 6 * (K + 1) * θ ≤ 1) (ε1 : 8 * (K + 1) * ε ≤ 1) (ε2 : 40 * (K + 1) * ε ≤ θ) :
    ∃ (f : ℝ → ℝ) (N : Set ℝ), (∀ t t', |f t - f t'| ≤ 2 * θ * |t - t'|) ∧ volume N ≤ ENNReal.ofReal ((K + 1) * (5 * (ε * R / θ))) ∧
      (∀ t, |t - c.1| ≤ R / 8 → t ∉ N → Calm σ (t, f t) (6 * θ) (R / 16)) ∧ ∃ t₀, |t₀ - c.1| ≤ R / 8 ∧ |f t₀ - c.2| ≤ ε * R := by
  have K0 := H.K0
  obtain ⟨⟨b, hb, ub, b1, b2⟩, ⟨a, ha, ua, a1, a2⟩⟩ := box_side H B hσ hc R0 ε0 (by simp; positivity) (by simp; positivity) (ρ := R / 4) (by nlinarith) le_rfl
  have ab := ua.trans ub
  have eR : 2 * (ε * R) ≤ R / 4 := by nlinarith [mul_nonneg (mul_nonneg K0 ε0.le) R0.le]
  have c1 := (H.chain hσ ha hc ua).1
  have c2 := (H.chain hσ hc hb ub).1
  obtain ⟨P, cP, Pa, Pb, hP⟩ := H.curve hσ ha hb ab
  have ch : ∀ u ∈ Icc (uu K a) (uu K b), ∀ v ∈ Icc (uu K a) (uu K b), u ≤ v → (P v).2 ≤ (P u).2 ∧ (P u).1 - K * (P u).2 ≤ (P v).1 - K * (P v).2 := fun u hu v hv uv => H.chain hσ (hP u hu).1 (hP v hv).1 (by rw [(hP u hu).2, (hP v hv).2]; exact uv)
  have ma : uu K a ∈ Icc (uu K a) (uu K b) := ⟨le_rfl, ab⟩
  have mb : uu K b ∈ Icc (uu K a) (uu K b) := ⟨ab, le_rfl⟩
  have hu : ∀ u ∈ Icc (uu K a) (uu K b), (P u).1 - (K + 1) * (P u).2 = u := fun u h => (hP u h).2
  have hs : ∀ u ∈ Icc (uu K a) (uu K b), |(P u).2 - c.2| ≤ ε * R := fun u h => by
    have x := (ch _ ma _ h h.1).1
    have y := (ch _ h _ mb h.2).1
    rw [Pa] at x; rw [Pb] at y
    have ht : |(P u).1 - c.1| ≤ R := by
      have x' := (ch _ ma _ h h.1).2
      have y' := (ch _ h _ mb h.2).2
      rw [Pa] at x'; rw [Pb] at y'
      have k1 : K * (a.2 - (P u).2) ≤ K * (4 * (ε * R)) := mul_le_mul_of_nonneg_left (by linarith) K0
      have k2 : K * ((P u).2 - b.2) ≤ K * (4 * (ε * R)) := mul_le_mul_of_nonneg_left (by linarith) K0
      have k3 : K * (4 * (ε * R)) ≤ R / 2 := by nlinarith [mul_nonneg ε0.le R0.le]
      rw [abs_le]; constructor <;> linarith
    exact B σ hσ _ _ (hP u h).1 hc ht (by rw [abs_le]; constructor <;> linarith) (by simp; positivity) (by simp; positivity)
  set g : ℝ → ℝ := fun u => -(P u).2 with hg
  have mg : MonotoneOn g (Icc (uu K a) (uu K b)) := fun u h v h' uv => neg_le_neg (ch u h v h' uv).1
  have vol := bad_small mg ab θ0
  set S := Bad g (uu K a) (uu K b) θ with hS
  have gab : g (uu K b) - g (uu K a) ≤ ε * R := by
    simp only [hg, Pa, Pb]
    have := B σ hσ a b ha hb (by rw [a1, abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [b1, abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    linarith [(abs_le.1 this).2]
  -- slopes at good places
  have sl : ∀ u ∈ Icc (uu K a) (uu K b), u ∉ S → ∀ v ∈ Icc (uu K a) (uu K b), |(P v).2 - (P u).2| ≤ 2 * θ * |(P v).1 - (P u).1| := fun u h nu v h' => by
    have k : |g v - g u| ≤ θ * |v - u| := not_lt.1 fun k => nu ⟨h, v, h', k⟩
    rw [show g v - g u = -((P v).2 - (P u).2) by simp only [hg]; ring, abs_neg, show v - u = ((P v).1 - (P u).1) - (K + 1) * ((P v).2 - (P u).2) by linarith [hu v h', hu u h]] at k
    have t := abs_sub ((P v).1 - (P u).1) ((K + 1) * ((P v).2 - (P u).2))
    rw [abs_mul, abs_of_pos (show 0 < K + 1 by linarith)] at t
    have t := mul_le_mul_of_nonneg_left t θ0.le
    have q : 6 * (K + 1) * θ * |(P v).2 - (P u).2| ≤ 1 * |(P v).2 - (P u).2| := mul_le_mul_of_nonneg_right θ1 (abs_nonneg _)
    nlinarith [abs_nonneg ((P v).2 - (P u).2)]
  -- the good abscissae
  let Gs : Set ℝ := {t | ∃ u ∈ Icc (uu K a) (uu K b), u ∉ S ∧ (P u).1 = t}
  have ex : ∀ t, ∃ u, t ∈ Gs → u ∈ Icc (uu K a) (uu K b) ∧ u ∉ S ∧ (P u).1 = t := fun t => by
    by_cases h : t ∈ Gs
    · obtain ⟨u, h1, h2⟩ := h; exact ⟨u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun j => absurd j h⟩
  choose U hU using ex
  have lip : LipschitzOnWith (2 * θ).toNNReal (fun t => (P (U t)).2) Gs := LipschitzOnWith.of_dist_le_mul fun t h t' h' => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have := sl _ (hU t' h').1 (hU t' h').2.1 _ (hU t h).1
    rwa [(hU t h).2.2, (hU t' h').2.2] at this
  obtain ⟨f, lf, ef⟩ := lip.extend_real
  have p1 : LipschitzOnWith (K + 1).toNNReal (fun u => (P u).1) S := LipschitzOnWith.of_dist_le_mul fun u h v h' => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    have key : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → |(P u).1 - (P v).1| ≤ (K + 1) * |u - v| := fun u h v h' uv => by
      have := ch u h.1 v h'.1 uv
      have e1 := hu u h.1
      have e2 := hu v h'.1
      rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 uv)]
      have k1 := mul_nonneg K0 (sub_nonneg.2 this.1)
      have k2 := mul_nonneg K0 (sub_nonneg.2 this.2)
      have e3 : v - u = ((P v).1 - K * (P v).2 - ((P u).1 - K * (P u).2)) + ((P u).2 - (P v).2) := by linarith
      rw [e3, abs_le]; constructor <;> nlinarith
    rcases le_total u v with j | j
    · exact key u h v h' j
    · rw [abs_sub_comm, abs_sub_comm u]; exact key v h' u h j
  let N : Set ℝ := {t | |t - c.1| ≤ R / 4 ∧ t ∉ Gs}
  have Nsub : N ⊆ (fun u => (P u).1) '' S := fun t ht => by
    have := abs_le.1 ht.1
    obtain ⟨u, h, e⟩ := intermediate_value_Icc ab (continuous_fst.comp cP).continuousOn (show t ∈ Icc _ _ from ⟨by simp only [Function.comp, Pa]; linarith, by simp only [Function.comp, Pb]; linarith⟩)
    exact ⟨u, by_contra fun k => ht.2 ⟨u, h, k, e⟩, e⟩
  have volN : volume N ≤ ENNReal.ofReal ((K + 1) * (5 * (ε * R / θ))) := by
    refine (measure_mono Nsub).trans ((image_small p1).trans ?_)
    rw [ENNReal.ofReal_mul (by linarith)]
    refine mul_le_mul' le_rfl (vol.trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
  have good : ∀ t, |t - c.1| ≤ R / 4 → t ∉ N → t ∈ Gs := fun t h k => by_contra fun j => k ⟨h, j⟩
  refine ⟨f, N, fun t t' => ?_, volN, fun t ht nt => ?_, ?_⟩
  · have := lf.dist_le_mul t t'
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this
  · have gt := good t (ht.trans (by linarith)) nt
    obtain ⟨h1, h2, h3⟩ := hU t gt
    have e : (t, f t) = P (U t) := Prod.ext h3.symm (ef gt).symm
    rw [abs_le] at ht
    rw [e, show 6 * θ = 3 * (2 * θ) by ring]
    refine calm_sides H hσ (hP _ h1).1 (by positivity) (by linarith) (fun ρ ρ1 ρ2 => ?_) fun ρ ρ1 ρ2 => ?_
    · obtain ⟨v, hv, ev⟩ := intermediate_value_Icc h1.2 (continuous_fst.comp cP).continuousOn (show t + ρ ∈ Icc _ _ from ⟨by simp only [Function.comp, h3]; linarith, by simp only [Function.comp, Pb]; linarith⟩)
      have ev : (P v).1 = t + ρ := ev
      have mv : v ∈ Icc (uu K a) (uu K b) := ⟨h1.1.trans hv.1, hv.2⟩
      have := sl _ h1 h2 v mv
      rw [ev, h3, add_sub_cancel_left, abs_of_pos ρ1] at this
      exact ⟨P v, (hP v mv).1, by rw [(hP v mv).2, (hP _ h1).2]; exact hv.1, by rw [ev, h3], by linarith [(abs_le.1 this).1]⟩
    · obtain ⟨v, hv, ev⟩ := intermediate_value_Icc h1.1 (continuous_fst.comp cP).continuousOn (show t - ρ ∈ Icc _ _ from ⟨by simp only [Function.comp, Pa]; linarith, by simp only [Function.comp, h3]; linarith⟩)
      have ev : (P v).1 = t - ρ := ev
      have mv : v ∈ Icc (uu K a) (uu K b) := ⟨hv.1, hv.2.trans h1.2⟩
      have := sl _ h1 h2 v mv
      rw [ev, h3, sub_sub_cancel_left, abs_neg, abs_of_pos ρ1] at this
      exact ⟨P v, (hP v mv).1, by rw [(hP v mv).2, (hP _ h1).2]; exact hv.2, by rw [ev, h3], by linarith [(abs_le.1 this).2]⟩
  · obtain ⟨t, ht, nt⟩ : ∃ t ∈ Icc (c.1 - R / 8) (c.1 + R / 8), t ∉ N := by
      by_contra j; push Not at j
      refine absurd ((measure_mono (μ := volume) j).trans volN) (not_le.2 ?_)
      rw [Real.volume_Icc]
      refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_
      have : (K + 1) * (5 * (ε * R / θ)) = 5 * (K + 1) * ε * R / θ := by ring
      rw [this, div_lt_iff₀ θ0]
      nlinarith [mul_le_mul_of_nonneg_right ε2 R0.le, mul_pos θ0 R0]
    have ht' : |t - c.1| ≤ R / 8 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have gt := good t (ht'.trans (by linarith)) nt
    exact ⟨t, ht', by rw [← ef gt]; exact hs _ (hU t gt).1⟩

lemma _root_.Gap.ParW563.Calm.wider {η' r' : ℝ} (h : Calm σ z η r) (η0 : 0 < η) (ηη : η ≤ η') (hr : η' / η * r' ≤ r) : Calm σ z η' r' := ⟨h.1, fun ρ a b x hx => by
  have q : 1 ≤ η' / η := by rwa [one_le_div η0]
  have := h.2 (η' / η * ρ) (by positivity) ((mul_le_mul_of_nonneg_left b (by positivity)).trans hr) x (hx.trans (le_mul_of_one_le_left a.le q))
  rwa [show η * (η' / η * ρ) = η' * ρ by field_simp] at this⟩

set_option maxHeartbeats 6000000 in
/-- **A disc on which all members are calm at all scales**, with any small constant `η`, in a box that is flat enough. -/
theorem disc (H : Sys K 𝒮) (η0 : 0 < η) (η1 : 2 * (K + 1) * η ≤ 1) : ∃ ε > 0, ∃ κ > 0, ∀ (c : ℝ × ℝ) (R : ℝ), 0 < R → BoxFlat 𝒮 c R ε →
    ∀ p : ℝ × ℝ, |p.1 - c.1| ≤ κ * R → |p.2 - c.2| ≤ κ * R → ∀ σ ∈ 𝒮, σ p = 0 → Calm σ p η (κ * R) := by
  have K0 := H.K0
  obtain ⟨k, hk⟩ : ∃ k, k = K + 1 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by linarith
  have k0 : 0 < k := by linarith
  have k2 : 1 ≤ k ^ 2 := one_le_pow₀ k1
  have k3 : 1 ≤ k ^ 3 := one_le_pow₀ k1
  have k12 : k ≤ k ^ 2 := by nlinarith
  have k23 : k ^ 2 ≤ k ^ 3 := by nlinarith
  rw [← hk] at η1
  set θ := η / (55296 * k ^ 2) with hθ
  have θ0 : 0 < θ := by positivity
  have hη : η = 55296 * k ^ 2 * θ := by rw [hθ]; field_simp
  have θ3 : 110592 * k ^ 3 * θ ≤ 1 := by rw [hη] at η1; linarith
  have θk : 110592 * k ^ 2 * θ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right k23 θ0.le]
  have θk1 : 110592 * k * θ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right k12 θ0.le]
  have θ1 : 110592 * θ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right k1 θ0.le]
  set ε := θ / (65536 * k ^ 3) with hε
  have ε0 : 0 < ε := by positivity
  have hεθ : 65536 * k ^ 3 * ε = θ := by rw [hε]; field_simp
  have ε3 : k ^ 2 * ε ≤ k ^ 3 * ε := mul_le_mul_of_nonneg_right k23 ε0.le
  have ε2 : k * ε ≤ k ^ 2 * ε := mul_le_mul_of_nonneg_right k12 ε0.le
  have ε1 : ε ≤ k * ε := by nlinarith
  refine ⟨ε, ε0, 1 / (65536 * k ^ 2), by positivity, fun c R R0 B p p1 p2 σ₁ h₁ hp => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = R / 64 := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have hR : R = 64 * h := by rw [hh]; ring
  -- the last scales
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = h / (32 * k) := ⟨_, rfl⟩
  have a00 : 0 < a₀ := by rw [ha₀]; positivity
  have ea : 32 * k * a₀ = h := by rw [ha₀]; field_simp
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = a₀ / (16 * k) := ⟨_, rfl⟩
  have b00 : 0 < b₀ := by rw [hb₀]; positivity
  have eb : 16 * k * b₀ = a₀ := by rw [hb₀]; field_simp
  have ebh : 512 * k ^ 2 * b₀ = h := by rw [← ea, ← eb]; ring
  have eκ : 1 / (65536 * k ^ 2) * R = b₀ / 2 := by rw [hR, ← ebh]; field_simp; ring
  rw [eκ] at p1 p2 ⊢
  have bh : b₀ ≤ h / 512 := by nlinarith [mul_le_mul_of_nonneg_right k2 b00.le]
  have ah : a₀ ≤ h / 32 := by nlinarith [mul_le_mul_of_nonneg_right k1 a00.le]
  -- `ε R` against the scales
  have eR : ε * R = 64 * ε * h := by rw [hR]; ring
  have e1 : ε * R ≤ θ * h / 1024 := by
    have : 65536 * ε ≤ θ := by linarith
    rw [eR]; nlinarith
  have e2 : ε * R ≤ h / 1024 := by nlinarith
  have e3 : 2 * k * (ε * R) ≤ b₀ := by
    have : 65536 * k ^ 3 * ε ≤ 1 := by rw [hεθ]; linarith
    have := mul_le_mul_of_nonneg_right this b00.le
    rw [eR, ← ebh]; nlinarith
  obtain ⟨σ, hσ, hc⟩ := H.cov c
  obtain ⟨f, N, lf, vN, good, t₀, t1, t2⟩ := good_points H B hσ hc R0 ε0 θ0 (by rw [← hk]; linarith) (by rw [← hk]; linarith) (by rw [← hk]; linarith)
  have hN : 5 * volume N < ENNReal.ofReal h := by
    calc 5 * volume N ≤ ENNReal.ofReal 5 * ENNReal.ofReal ((K + 1) * (5 * (ε * R / θ))) := by
          rw [show ENNReal.ofReal 5 = 5 by norm_num]; exact mul_le_mul' le_rfl vN
      _ = ENNReal.ofReal (5 * ((K + 1) * (5 * (ε * R / θ)))) := by rw [← ENNReal.ofReal_mul (by norm_num)]
      _ < ENNReal.ofReal h := by
          refine (ENNReal.ofReal_lt_ofReal_iff h0).2 ?_
          rw [← hk, show 5 * (k * (5 * (ε * R / θ))) = 25 * k * (ε * R) / θ by ring, div_lt_iff₀ θ0, eR]
          have : 65536 * (k * ε) ≤ θ := by linarith
          have := mul_le_mul_of_nonneg_right this h0.le
          nlinarith [mul_pos θ0 h0]
  obtain ⟨t, ht, a, b, nt, na, nb, ea', eb'⟩ := three (θ := 2 * θ) (by positivity) (by linarith) lf (l := c.1 + h) (h := h) hN p.1 p.2
  -- positions
  have F : ∀ x, |f x - c.2| ≤ h / 32 + 1 / 1024 * |x - c.1| := fun x => by
    have i := lf x t₀
    have j : |x - t₀| ≤ |x - c.1| + R / 8 := by
      have := abs_sub (x - c.1) (t₀ - c.1)
      rw [show x - c.1 - (t₀ - c.1) = x - t₀ by ring] at this; linarith
    have m : 2 * θ * |x - t₀| ≤ 1 / 1024 * (|x - c.1| + R / 8) := mul_le_mul (by linarith) j (abs_nonneg _) (by norm_num)
    have := abs_add_le (f x - f t₀) (f t₀ - c.2)
    rw [show f x - f t₀ + (f t₀ - c.2) = f x - c.2 by ring] at this
    rw [hR] at m; linarith
  have Ft := F t
  have Fa := F a
  have Fb := F b
  have t3 : |t - c.1| ≤ 2 * h := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have Ft : |f t - c.2| ≤ h / 16 := by linarith
  have ab3 : |a - c.1| ≤ 3 * h ∧ |b - c.1| ≤ 3 * h := by
    have x1 : |a - c.1| ≤ 2 * |p.2 - c.2| + |t - c.1| + |f t - c.2| + |f b - c.2| := by
      rw [ea', show 2 * p.2 + t - f t - f b - c.1 = 2 * (p.2 - c.2) + (t - c.1) - (f t - c.2) - (f b - c.2) by ring]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) le_rfl)
      rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    have x2 : |b - c.1| ≤ 2 * |p.1 - c.1| + |t - c.1| + |f t - c.2| + |f a - c.2| := by
      rw [eb', show 2 * p.1 - t - f t + f a - c.1 = 2 * (p.1 - c.1) - (t - c.1) - (f t - c.2) + (f a - c.2) by ring]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) le_rfl)
      rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    constructor <;> linarith
  have Fa : |f a - c.2| ≤ h / 16 := by linarith [ab3.1]
  have Fb : |f b - c.2| ≤ h / 16 := by linarith [ab3.2]
  have cz := good t (by rw [hR]; linarith) nt
  have ca := good a (by rw [hR]; linarith [ab3.1]) na
  have cb := good b (by rw [hR]; linarith [ab3.2]) nb
  rw [abs_le] at Ft Fa Fb p1 p2 t3
  -- the corner `q` of the square with diagonal `a b`
  set q : ℝ × ℝ := (p.1 - f t + p.2, p.2 + t - p.1) with hq
  have co : Cor (a, f a) q (b, f b) := ⟨by simp only [hq]; linarith, by simp only [hq]; linarith⟩
  have co' : Cor q p (t, f t) := ⟨by simp only [hq]; ring, by simp only [hq]; ring⟩
  have q1 : |q.1 - c.1| ≤ R / 2 := by rw [hR, abs_le]; constructor <;> simp only [hq] <;> linarith
  have q2 : |q.2 - c.2| ≤ R / 2 := by rw [hR, abs_le]; constructor <;> simp only [hq] <;> linarith [ht.1, ht.2]
  have q3 : h / 2 ≤ q.2 - c.2 := by simp only [hq]; linarith [ht.1]
  obtain ⟨σ', hσ', hq0⟩ := H.cov q
  have start1 := box_side H B hσ' hq0 R0 ε0 q1 q2 (ρ := a₀) (by rw [← hk]; nlinarith) (by rw [hR]; linarith)
  have T1 : 2 * (ε * R) ≤ 32 * (K + 1) * (6 * θ * a₀) := by rw [← hk, show 32 * k * (6 * θ * a₀) = 6 * θ * (32 * k * a₀) by ring, ea]; linarith [mul_pos θ0 h0]
  have calm1 : Calm σ' q (96 * (K + 1) * (6 * θ)) (a₀ / 2) := H.scales (r := h / 4) (ρ₀ := a₀) hσ hσ' hσ (ca.mono (by rw [hR]; linarith)) (cb.mono (by rw [hR]; linarith)) co
    (Or.inl (lt_of_lt_of_le (by linarith) (le_abs_self _))) (by positivity) (by rw [← hk]; linarith) (by rw [← hk]; linarith) hq0
    (by obtain ⟨x, a1, a2, a3, a4⟩ := start1.1; exact ⟨x, a1, a2, a3, a4.trans T1⟩) (by obtain ⟨x, a1, a2, a3, a4⟩ := start1.2; exact ⟨x, a1, a2, a3, a4.trans T1⟩)
  -- the point `p`
  have start2 := box_side H B h₁ hp R0 ε0 (by rw [hR, abs_le]; constructor <;> linarith) (by rw [hR, abs_le]; constructor <;> linarith) (ρ := b₀) (by rw [← hk]; exact e3) (by rw [hR]; linarith)
  have T2 : 2 * (ε * R) ≤ 32 * (K + 1) * (96 * (K + 1) * (6 * θ) * b₀) := by
    rw [← hk, show 32 * k * (96 * k * (6 * θ) * b₀) = 36 * θ * (512 * k ^ 2 * b₀) by ring, ebh]; linarith [mul_pos θ0 h0]
  have calm2 := H.scales (r := a₀ / 2) (ρ₀ := b₀) hσ' h₁ hσ calm1 (cz.wider (η' := 96 * (K + 1) * (6 * θ)) (r' := a₀ / 2) (by positivity) (by rw [← hk]; nlinarith) (by
      rw [← hk, show 96 * k * (6 * θ) / (6 * θ) = 96 * k by field_simp, hR]; linarith)) co'
    (Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _))) (by positivity) (by rw [← hk]; linarith) (by rw [← hk]; linarith) hp
    (by obtain ⟨x, a1, a2, a3, a4⟩ := start2.1; exact ⟨x, a1, a2, a3, a4.trans T2⟩) (by obtain ⟨x, a1, a2, a3, a4⟩ := start2.2; exact ⟨x, a1, a2, a3, a4.trans T2⟩)
  rwa [← hk, show 96 * k * (96 * k * (6 * θ)) = η by rw [hη]; ring] at calm2

#print axioms good_points
#print axioms disc
end Gap.ParW565
