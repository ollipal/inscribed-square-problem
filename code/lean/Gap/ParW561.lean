import Mathlib
import Gap.ParW551
import Gap.ParW560


/-!
# ParW561: closed ordered families in turned coordinates

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Coordinates `(t, s)`: `t` along the direction of slope `Λ`, `s` across.

**`Sys K 𝒮`**: `𝒮` is a set of continuous side functions on the plane (`> 0` above, `< 0` below, `0` on the member) with
* `up`: from a point on or above a member, a step `v` with `v₂ > 0`, `v₁ > K v₂` leads strictly above it (this is the bound for the chord slopes, `K = max(Λ, 0)`);
* `cov`, `sep`, `tot`: covering; two points lie on one member or are separated strictly by one; order;
* `nosq`: no triangular cell of squares of positive size, in the form of `sq_of_cell` (ParW550).
That `FamS Λ F` and `NoSq F` give such a system is proved in ParW602.

**Proved.** `Sys.chain`: along a member `s` does not increase and `t - K s` does not decrease. `Sys.curve`: between two of its points a member is a continuous curve with the parameter `u = t - (K + 1) s`.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473 Gap.ParW520 Gap.ParW550
namespace Gap.ParW561

/-- **The family in turned coordinates** `(t, s)`: `𝒮` consists of side functions; `K ≥ 0` is the slope bound. -/
structure Sys (K : ℝ) (𝒮 : Set (ℝ × ℝ → ℝ)) : Prop where
  K0 : 0 ≤ K
  cont : ∀ σ ∈ 𝒮, Continuous σ
  up : ∀ σ ∈ 𝒮, ∀ p v : ℝ × ℝ, 0 ≤ σ p → 0 < v.2 → K * v.2 < v.1 → 0 < σ (p + v)
  cov : ∀ p, ∃ σ ∈ 𝒮, σ p = 0
  sep : ∀ p q : ℝ × ℝ, (∃ σ ∈ 𝒮, σ p = 0 ∧ σ q = 0) ∨ (∃ σ ∈ 𝒮, σ p < 0 ∧ 0 < σ q) ∨ ∃ σ ∈ 𝒮, 0 < σ p ∧ σ q < 0
  tot : ∀ σ ∈ 𝒮, ∀ τ ∈ 𝒮, (∀ p, (0 < τ p → 0 < σ p) ∧ (σ p < 0 → τ p < 0)) ∨ ∀ p, (0 < σ p → 0 < τ p) ∧ (τ p < 0 → σ p < 0)
  nosq : ∀ σ : Fin 4 → ℝ × ℝ → ℝ, (∀ j, σ j ∈ 𝒮) → ∀ h : (Fin 4 → ℝ) → (Fin 4 → ℝ), Continuous h → ∀ T : Fin 4 → ℝ, (∀ i, T i = 1 ∨ T i = -1) → ∀ π : Equiv.Perm (Fin 4),
    TCell (fun x i => T i * σ (π i) (Sq (h x) (π i))) (fun _ => 0) → (∀ x ∈ Q 4, ¬ (h x 2 = 0 ∧ h x 3 = 0)) → False

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ : ℝ × ℝ → ℝ}

lemma Sys.dn (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {p v : ℝ × ℝ} (h : σ p ≤ 0) (h2 : v.2 < 0) (h1 : v.1 < K * v.2) : σ (p + v) < 0 := not_le.1 fun k => by
  have := H.up σ hσ (p + v) (-v) k (by simpa using h2) (by simpa using h1)
  rw [add_neg_cancel_right] at this; linarith

/-- The same with two points. -/
lemma Sys.up' (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {p q : ℝ × ℝ} (h : 0 ≤ σ p) (h2 : p.2 < q.2) (h1 : K * (q.2 - p.2) < q.1 - p.1) : 0 < σ q := by
  have := H.up σ hσ p (q - p) h (by simpa using h2) (by simpa using h1)
  rwa [add_sub_cancel] at this
lemma Sys.dn' (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {p q : ℝ × ℝ} (h : σ p ≤ 0) (h2 : q.2 < p.2) (h1 : K * (p.2 - q.2) < p.1 - q.1) : σ q < 0 := by
  have := H.dn hσ (p := p) (v := q - p) h (by simpa using h2) (by simp only [Prod.fst_sub, Prod.snd_sub]; linarith)
  rwa [add_sub_cancel] at this

/-- The parameter along a member. -/
def uu (K : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - (K + 1) * p.2

/-- **Order along a member**: `s` does not increase, `t - K s` does not decrease. -/
lemma Sys.chain (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {p q : ℝ × ℝ} (hp : σ p = 0) (hq : σ q = 0) (h : uu K p ≤ uu K q) : q.2 ≤ p.2 ∧ p.1 - K * p.2 ≤ q.1 - K * q.2 := by
  unfold uu at h
  constructor
  · by_contra k; push Not at k
    have := H.up' hσ hp.ge k (by linarith); linarith
  · by_contra k; push Not at k
    have := H.up' hσ (p := q) (q := p) hq.ge (by linarith) (by linarith); linarith

/-- Crossing of a member between a point below and a point above. -/
lemma Sys.zero_seg (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {p q : ℝ × ℝ} (hp : σ p ≤ 0) (hq : 0 ≤ σ q) : ∃ c ∈ Icc (0 : ℝ) 1, σ (p + c • (q - p)) = 0 := by
  have c : Continuous fun c : ℝ => σ (p + c • (q - p)) := (H.cont σ hσ).comp (by fun_prop)
  have := intermediate_value_Icc (zero_le_one' ℝ) c.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hp, by simpa using hq⟩)
  exact this

lemma Sys.zero_vert (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {t l r : ℝ} (lr : l ≤ r) (hp : σ (t, l) ≤ 0) (hq : 0 ≤ σ (t, r)) : ∃ s ∈ Icc l r, σ (t, s) = 0 := by
  obtain ⟨c, hc, e⟩ := H.zero_seg hσ hp hq
  refine ⟨l + c * (r - l), ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩, ?_⟩
  rw [← e]; congr 1; ext <;> simp

/-- **A member between two of its points is a continuous curve**, parametrised by `u = t - (K + 1) s`. -/
theorem Sys.curve (H : Sys K 𝒮) (hσ : σ ∈ 𝒮) {p q : ℝ × ℝ} (hp : σ p = 0) (hq : σ q = 0) (h : uu K p ≤ uu K q) :
    ∃ P : ℝ → ℝ × ℝ, Continuous P ∧ P (uu K p) = p ∧ P (uu K q) = q ∧ ∀ u ∈ Icc (uu K p) (uu K q), σ (P u) = 0 ∧ uu K (P u) = u := by
  have K0 := H.K0
  have ex : ∀ u, ∃ r : ℝ × ℝ, u ∈ Icc (uu K p) (uu K q) → σ r = 0 ∧ uu K r = u := fun u => by
    by_cases hu : u ∈ Icc (uu K p) (uu K q)
    · -- a point on or below, and a point on or above, on the line `u`
      have lim : ∀ (g : ℝ → ℝ × ℝ), Continuous g → (∀ ε > 0, 0 ≤ σ (g ε)) → 0 ≤ σ (g 0) := fun g cg hg =>
        ge_of_tendsto (((H.cont σ hσ).comp cg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun ε => σ (g ε)) (𝓝[>] 0) (𝓝 (σ (g 0)))) (eventually_nhdsWithin_of_forall fun ε e0 => hg ε e0)
      have lim' : ∀ (g : ℝ → ℝ × ℝ), Continuous g → (∀ ε > 0, σ (g ε) ≤ 0) → σ (g 0) ≤ 0 := fun g cg hg =>
        le_of_tendsto (((H.cont σ hσ).comp cg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun ε => σ (g ε)) (𝓝[>] 0) (𝓝 (σ (g 0)))) (eventually_nhdsWithin_of_forall fun ε e0 => hg ε e0)
      have a : 0 ≤ σ (p.1 + (u - uu K p), p.2) := by
        have := lim (fun ε => (p.1 + (u - uu K p) + (K + 1) * ε, p.2 + ε)) (by fun_prop) fun ε e0 => (H.up' hσ hp.ge (by simpa using e0) (by simp only [add_sub_cancel_left]; nlinarith [hu.1])).le
        simpa using this
      have b : σ (q.1 - (uu K q - u), q.2) ≤ 0 := by
        have := lim' (fun ε => (q.1 - (uu K q - u) - (K + 1) * ε, q.2 - ε)) (by fun_prop) fun ε e0 => (H.dn' hσ hq.le (by simpa using e0) (by simp only []; nlinarith [hu.2])).le
        simpa using this
      obtain ⟨c, -, e⟩ := H.zero_seg hσ b a
      refine ⟨_, fun _ => ⟨e, ?_⟩⟩
      simp only [uu, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    · exact ⟨0, fun j => absurd j hu⟩
  choose P hP using ex
  have d1 : ∀ {r r'}, σ r = 0 → σ r' = 0 → uu K r ≤ uu K r' → |r.2 - r'.2| ≤ uu K r' - uu K r ∧ |r.1 - r'.1| ≤ (K + 1) * (uu K r' - uu K r) := fun {r r'} a b c => by
    have := H.chain hσ a b c
    have e : uu K r' - uu K r = ((r'.1 - K * r'.2) - (r.1 - K * r.2)) + (r.2 - r'.2) := by unfold uu; ring
    rw [abs_le, abs_le, e]
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [mul_nonneg K0 (sub_nonneg.2 this.1), mul_nonneg K0 (sub_nonneg.2 this.2)]
  have cP : ContinuousOn P (Icc (uu K p) (uu K q)) := (LipschitzOnWith.of_dist_le_mul (K := (K + 1).toNNReal) fun u hu u' hu' => by
    rw [Real.coe_toNNReal _ (by linarith), Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    have key : ∀ u ∈ Icc (uu K p) (uu K q), ∀ u' ∈ Icc (uu K p) (uu K q), u ≤ u' → max |(P u).1 - (P u').1| |(P u).2 - (P u').2| ≤ (K + 1) * |u - u'| := fun u hu u' hu' j => by
      have := d1 (hP u hu).1 (hP u' hu').1 (by rw [(hP u hu).2, (hP u' hu').2]; exact j)
      rw [(hP u hu).2, (hP u' hu').2] at this
      rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 j)]
      exact max_le this.2 (this.1.trans (by nlinarith))
    rcases le_total u u' with j | j
    · exact key u hu u' hu' j
    · rw [abs_sub_comm u, abs_sub_comm (P u).1, abs_sub_comm (P u).2]; exact key u' hu' u hu j).continuousOn
  have same : ∀ {r r'}, σ r = 0 → σ r' = 0 → uu K r = uu K r' → r = r' := fun {r r'} a b c => by
    have := d1 a b c.le
    rw [c, sub_self, mul_zero] at this
    exact Prod.ext (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this.2 (abs_nonneg _)))) (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this.1 (abs_nonneg _))))
  have hc : ∀ u, max (uu K p) (min (uu K q) u) ∈ Icc (uu K p) (uu K q) := fun u => ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
  have ec : ∀ u ∈ Icc (uu K p) (uu K q), max (uu K p) (min (uu K q) u) = u := fun u hu => by rw [min_eq_right hu.2, max_eq_right hu.1]
  have m1 : uu K p ∈ Icc (uu K p) (uu K q) := ⟨le_rfl, h⟩
  have m2 : uu K q ∈ Icc (uu K p) (uu K q) := ⟨h, le_rfl⟩
  refine ⟨fun u => P (max (uu K p) (min (uu K q) u)), cP.comp_continuous (by fun_prop) hc, ?_, ?_, fun u hu => ?_⟩
  · show P (max _ _) = p; rw [ec _ m1]; exact same (hP _ m1).1 hp (hP _ m1).2
  · show P (max _ _) = q; rw [ec _ m2]; exact same (hP _ m2).1 hq (hP _ m2).2
  · show σ (P (max _ _)) = 0 ∧ uu K (P (max _ _)) = u; rw [ec _ hu]; exact hP u hu

end Gap.ParW561
