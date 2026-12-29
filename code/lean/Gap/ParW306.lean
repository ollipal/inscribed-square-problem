import Mathlib
import Gap.ParW299

/-!
# ParW306: four arcs with any numbers of turns and no square

Paper: "How winding forces an inscribed square", a variant of Theorem D.

The vertices of a square are `cor m d k = m + i^k d`, `k = 0, 1, 2, 3`, the turned vertices are `ucor m d k = i^k z_k`; the cone is `|y| ≤ x/6`.

* `rel`: any three turned vertices satisfy one linear relation with coefficients `1 − i`, `1 + i`, `2`. **`theoremW`**: if vertex `k` lies in its cone or has its modulus in a set `R_k`, and the sets `R_k` are apart by a factor `4`, the square is the point `0`.
* `tw`, `twH`: twists of the plane; `ray`: a pair of rays. `arcs_only_zero`, `arcs_silent`: the twisted pairs of rays carry no square but the point `0`; moved a little, they carry none.
* `th`: a twist with a prescribed number `N n` of turns in the annulus `n`. `ring_area`: the area swept in this annulus is `(7/3)πN_nρ_n²`.
* **`four_heavy_arcs`**: for all integers `N k n` there are four closed embeddings of `ℝ` through `0` with these numbers of turns on which only the point `0` is a square, and embedded arcs as close to them as one likes without any square.

Here the arcs run in four different directions outside their annuli, and vertex `k` is assumed to lie on arc `k`.
-/

namespace Gap.ParW306

open Complex Set Filter Topology
open Gap.ParW299 (sweptI)
open scoped Real

/-! ## Squares with corners in cones or rings -/

/-- The cone `C = {x + iy : |y| ≤ x/6}`. -/
def Cone (u : ℂ) : Prop := |u.im| ≤ u.re / 6

lemma Cone.re_nonneg {u : ℂ} (h : Cone u) : 0 ≤ u.re := by have := (abs_nonneg _).trans h; linarith

lemma Cone.norm_le {u : ℂ} (h : Cone u) : ‖u‖ ≤ 7 / 6 * u.re := by
  have := norm_le_abs_re_add_abs_im u
  rw [abs_of_nonneg h.re_nonneg] at this; unfold Cone at h; linarith

lemma Cone.zero : Cone 0 := by simp [Cone]

/-- What is used of the three coefficients `1 − i`, `1 + i`, `2`. -/
def Co (c : ℂ) : Prop := 7 / 5 < ‖c‖ ∧ ‖c‖ ≤ 2 ∧ ∀ u, Cone u → 5 / 6 * u.re ≤ (c * u).re

lemma norm_one_add : 7 / 5 < ‖(1 + I : ℂ)‖ ∧ ‖(1 + I : ℂ)‖ ≤ 2 := by
  have h : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by rw [← normSq_eq_norm_sq]; norm_num [normSq_apply]
  have h0 := norm_nonneg (1 + I : ℂ)
  constructor <;> nlinarith
lemma norm_one_sub : 7 / 5 < ‖(1 - I : ℂ)‖ ∧ ‖(1 - I : ℂ)‖ ≤ 2 := by
  have h : ‖(1 - I : ℂ)‖ ^ 2 = 2 := by rw [← normSq_eq_norm_sq]; norm_num [normSq_apply]
  have h0 := norm_nonneg (1 - I : ℂ)
  constructor <;> nlinarith

lemma co_add : Co (1 + I) := ⟨norm_one_add.1, norm_one_add.2, fun u h => by
  have := le_abs_self u.im; have := neg_abs_le u.im; unfold Cone at h; simp; linarith⟩
lemma co_sub : Co (1 - I) := ⟨norm_one_sub.1, norm_one_sub.2, fun u h => by
  have := le_abs_self u.im; have := neg_abs_le u.im; unfold Cone at h; simp; linarith⟩
lemma co_two : Co 2 := ⟨by norm_num, by norm_num, fun u h => by have := h.re_nonneg; simp; linarith⟩

/-- Three numbers in a relation with coefficients of this kind. -/
def Rel (a b c : ℂ) : Prop := ∃ p q r, Co p ∧ Co q ∧ Co r ∧ p * a + q * b + r * c = 0

lemma Rel.swap {a b c : ℂ} (h : Rel a b c) : Rel b a c := by
  obtain ⟨p, q, r, h1, h2, h3, e⟩ := h; exact ⟨q, p, r, h2, h1, h3, by rw [← e]; ring⟩
lemma Rel.rot {a b c : ℂ} (h : Rel a b c) : Rel b c a := by
  obtain ⟨p, q, r, h1, h2, h3, e⟩ := h; exact ⟨q, r, p, h2, h3, h1, by rw [← e]; ring⟩

/-- (L1) Three numbers of the cone in a relation are `0`. -/
lemma Rel.zero {a b c : ℂ} (h : Rel a b c) (ha : Cone a) (hb : Cone b) (hc : Cone c) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨p, q, r, h1, h2, h3, e⟩ := h
  have := congrArg re e
  rw [add_re, add_re, zero_re] at this
  have a1 := h1.2.2 a ha; have b1 := h2.2.2 b hb; have c1 := h3.2.2 c hc
  have a0 := ha.re_nonneg; have b0 := hb.re_nonneg; have c0 := hc.re_nonneg
  have a2 := ha.norm_le; have b2 := hb.norm_le; have c2 := hc.norm_le
  refine ⟨norm_le_zero_iff.1 ?_, norm_le_zero_iff.1 ?_, norm_le_zero_iff.1 ?_⟩ <;> linarith

lemma Rel.tri {a b c : ℂ} (h : Rel a b c) : 7 / 5 * ‖a‖ ≤ 2 * ‖b‖ + 2 * ‖c‖ ∧ (a ≠ 0 → 7 / 5 * ‖a‖ < 2 * ‖b‖ + 2 * ‖c‖) := by
  obtain ⟨p, q, r, h1, h2, h3, e⟩ := h
  have e' : p * a = -(q * b + r * c) := by linear_combination e
  have : ‖p‖ * ‖a‖ ≤ ‖q‖ * ‖b‖ + ‖r‖ * ‖c‖ := by
    rw [← norm_mul, ← norm_mul, ← norm_mul, e', norm_neg]; exact norm_add_le _ _
  have b1 := mul_le_mul_of_nonneg_right h2.2.1 (norm_nonneg b)
  have c1 := mul_le_mul_of_nonneg_right h3.2.1 (norm_nonneg c)
  refine ⟨?_, fun ha => ?_⟩
  · have := mul_le_mul_of_nonneg_right h1.1.le (norm_nonneg a); linarith
  · have := mul_lt_mul_of_pos_right h1.1 (norm_pos_iff.2 ha); linarith

/-- Three non-zero numbers whose moduli pairwise differ by a factor `4` satisfy no relation. -/
lemma Rel.three {a b c : ℂ} (h : Rel a b c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : 4 * ‖a‖ ≤ ‖b‖ ∨ 4 * ‖b‖ ≤ ‖a‖)
    (h2 : 4 * ‖b‖ ≤ ‖c‖ ∨ 4 * ‖c‖ ≤ ‖b‖) (h3 : 4 * ‖a‖ ≤ ‖c‖ ∨ 4 * ‖c‖ ≤ ‖a‖) : False := by
  have a0 := norm_pos_iff.2 ha; have b0 := norm_pos_iff.2 hb; have c0 := norm_pos_iff.2 hc
  have t1 := h.tri.2 ha; have t2 := h.swap.tri.2 hb; have t3 := h.rot.rot.tri.2 hc
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith

/-- (L2), (L3): two numbers `c, e` of the cone, related to `b ≠ 0` and to `a`; then `|a| < 4|b|`. -/
lemma Rel.two {a b c e : ℂ} (hb : Rel b c e) (ha : Rel a c e) (hc : Cone c) (he : Cone e) (h0 : b ≠ 0) : ‖a‖ < 4 * ‖b‖ := by
  obtain ⟨p, q, r, h1, h2, h3, eq⟩ := hb
  have hre := congrArg re eq
  rw [add_re, add_re, zero_re] at hre
  have b1 := abs_le.1 (abs_re_le_norm (p * b))
  rw [norm_mul] at b1
  have b2 := mul_le_mul_of_nonneg_right h1.2.1 (norm_nonneg b)
  have c1 := h2.2.2 c hc; have e1 := h3.2.2 e he
  have c2 := hc.norm_le; have e2 := he.norm_le
  have b0 := norm_pos_iff.2 h0
  have := ha.tri.1
  rcases eq_or_ne a 0 with h | h
  · rw [h, norm_zero]; positivity
  · have := ha.tri.2 h; linarith

/-- The turned corners `u_k = i^k z_k`, `z_k = m + i^k d`. -/
noncomputable def cor (m d : ℂ) (k : Fin 4) : ℂ := m + I ^ (k : ℕ) * d
noncomputable def ucor (m d : ℂ) (k : Fin 4) : ℂ := I ^ (k : ℕ) * cor m d k

lemma norm_ucor (m d : ℂ) (k : Fin 4) : ‖ucor m d k‖ = ‖cor m d k‖ := by simp [ucor]

/-- Any three of the four turned corners are related. -/
lemma rel (m d : ℂ) (i j k : Fin 4) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) : Rel (ucor m d i) (ucor m d j) (ucor m d k) := by
  have r1 : Rel (ucor m d 0) (ucor m d 2) (ucor m d 1) := ⟨_, _, _, co_sub, co_add, co_two, by
    simp [ucor, cor]; linear_combination (2 * d) * I_sq⟩
  have r2 : Rel (ucor m d 1) (ucor m d 3) (ucor m d 2) := ⟨_, _, _, co_sub, co_add, co_two, by
    simp [ucor, cor]; ring_nf; simp [I_sq]⟩
  have r3 : Rel (ucor m d 2) (ucor m d 0) (ucor m d 3) := ⟨_, _, _, co_sub, co_add, co_two, by
    simp [ucor, cor]; ring_nf; simp [I_sq]⟩
  have r4 : Rel (ucor m d 3) (ucor m d 1) (ucor m d 0) := ⟨_, _, _, co_sub, co_add, co_two, by
    simp [ucor, cor]; ring_nf; simp [I_sq]⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact r1 | exact r1.swap | exact r1.rot | exact r1.rot.rot | exact r1.rot.swap | exact r1.rot.rot.swap
    | exact r2 | exact r2.swap | exact r2.rot | exact r2.rot.rot | exact r2.rot.swap | exact r2.rot.rot.swap
    | exact r3 | exact r3.swap | exact r3.rot | exact r3.rot.rot | exact r3.rot.swap | exact r3.rot.rot.swap
    | exact r4 | exact r4.swap | exact r4.rot | exact r4.rot.rot | exact r4.rot.swap | exact r4.rot.rot.swap

lemma two_zero {m d : ℂ} {i j : Fin 4} (h : i ≠ j) (h1 : ucor m d i = 0) (h2 : ucor m d j = 0) : m = 0 ∧ d = 0 := by
  have hI : ∀ n : ℕ, (I : ℂ) ^ n ≠ 0 := fun n => pow_ne_zero _ I_ne_zero
  have a1 : m + I ^ (i : ℕ) * d = 0 := (mul_eq_zero.1 h1).resolve_left (hI _)
  have a2 : m + I ^ (j : ℕ) * d = 0 := (mul_eq_zero.1 h2).resolve_left (hI _)
  have hd : (I ^ (i : ℕ) - I ^ (j : ℕ)) * d = 0 := by linear_combination a1 - a2
  have hne : (I : ℂ) ^ (i : ℕ) - I ^ (j : ℕ) ≠ 0 := by
    intro e
    have r := congrArg re e; have s := congrArg im e
    fin_cases i <;> fin_cases j <;> first | exact h rfl | (simp at r s; linarith) | (simp at r s)
  have : d = 0 := (mul_eq_zero.1 hd).resolve_left hne
  exact ⟨by rw [this, mul_zero, add_zero] at a1; exact a1, this⟩

/-- Rings of different corners are apart by a factor `4`. -/
def Sep (R : Fin 4 → Set ℝ) : Prop := ∀ j k, j ≠ k → ∀ r ∈ R j, ∀ r' ∈ R k, 4 * r' ≤ r ∨ 4 * r ≤ r'

/-- **Squares with corners in cones or rings.** If every corner lies in its cone or has its modulus in its own set `R_k`, and the sets of different corners
are apart by a factor `4`, the square is the point `0`. (`R_k ⊆ (0, ∞)` is not needed.) -/
theorem theoremW {R : Fin 4 → Set ℝ} (sep : Sep R) {m d : ℂ} (h : ∀ k, Cone (ucor m d k) ∨ ‖cor m d k‖ ∈ R k) : m = 0 ∧ d = 0 := by
  classical
  have ne : ∀ k, ¬ Cone (ucor m d k) → ucor m d k ≠ 0 := fun k hk e => hk (e ▸ Cone.zero)
  have sp : ∀ j k, j ≠ k → ¬ Cone (ucor m d j) → ¬ Cone (ucor m d k) →
      4 * ‖ucor m d j‖ ≤ ‖ucor m d k‖ ∨ 4 * ‖ucor m d k‖ ≤ ‖ucor m d j‖ := fun j k hjk hj hk => by
    rw [norm_ucor, norm_ucor]; exact (sep j k hjk _ ((h j).resolve_left hj) _ ((h k).resolve_left hk)).symm
  by_cases h3 : ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Cone (ucor m d i) ∧ ¬ Cone (ucor m d j) ∧ ¬ Cone (ucor m d k)
  · obtain ⟨i, j, k, a, b, c, hi, hj, hk⟩ := h3
    exact ((rel m d i j k a b c).three (ne i hi) (ne j hj) (ne k hk) (sp i j a hi hj) (sp j k b hj hk) (sp i k c hi hk)).elim
  by_cases h2 : ∃ i j, i ≠ j ∧ ¬ Cone (ucor m d i) ∧ ¬ Cone (ucor m d j)
  · obtain ⟨i, j, a, hi, hj⟩ := h2
    obtain ⟨k, l, h1, h2', h4, h5, h6⟩ : ∃ k l : Fin 4, k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l :=
      (by decide : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) i j a
    have hk : Cone (ucor m d k) := by by_contra hk; exact h3 ⟨i, j, k, a, h5, h2', hi, hj, hk⟩
    have hl : Cone (ucor m d l) := by by_contra hl; exact h3 ⟨i, j, l, a, h6, h4, hi, hj, hl⟩
    have ri := rel m d i k l h2' h1 h4; have rj := rel m d j k l h5 h1 h6
    have b1 := rj.two ri hk hl (ne j hj); have b2 := ri.two rj hk hl (ne i hi)
    rcases sp i j a hi hj with c | c <;> linarith
  · have : ∃ i : Fin 4, ∀ j, i ≠ j → Cone (ucor m d j) := by
      by_cases h1 : ∃ i, ¬ Cone (ucor m d i)
      · obtain ⟨i, hi⟩ := h1; exact ⟨i, fun j hij => by by_contra hj; exact h2 ⟨i, j, hij, hi, hj⟩⟩
      · push Not at h1; exact ⟨0, fun j _ => h1 j⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨j, k, l, h1, h2', h4, h5, h6, h7⟩ : ∃ j k l : Fin 4, j ≠ k ∧ k ≠ l ∧ j ≠ l ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l :=
      (by decide : ∀ i : Fin 4, ∃ j k l : Fin 4, j ≠ k ∧ k ≠ l ∧ j ≠ l ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l) i
    obtain ⟨z1, z2, -⟩ := (rel m d j k l h1 h2' h4).zero (hi j h5) (hi k h6) (hi l h7)
    exact two_zero h1 z1 z2

/-! ## the arcs: twisting a pair of rays in rings -/

/-- The twist `T(z) = z e^{iθ(|z|)}`. -/
noncomputable def tw (θ : ℝ → ℝ) (z : ℂ) : ℂ := z * exp ((θ ‖z‖ : ℂ) * I)

/-- `θ` is a twist with ring set `R`: continuous on `(0, ∞)`, a multiple of `2π` off `R`. (At `0` nothing is assumed.) -/
structure Twist (R : Set ℝ) (θ : ℝ → ℝ) : Prop where
  cont : ContinuousOn θ (Ioi 0)
  off : ∀ r, 0 < r → r ∉ R → ∃ n : ℤ, θ r = n * (2 * π)

lemma norm_tw (θ : ℝ → ℝ) (z : ℂ) : ‖tw θ z‖ = ‖z‖ := by rw [tw, norm_mul, norm_exp_ofReal_mul_I, mul_one]
lemma tw_zero (θ : ℝ → ℝ) : tw θ 0 = 0 := by simp [tw]

lemma tw_neg (θ : ℝ → ℝ) (z : ℂ) : tw (fun r => -θ r) (tw θ z) = z := by
  rw [tw, norm_tw, tw, mul_assoc, ← Complex.exp_add]; push_cast; simp

lemma tw_continuous {θ : ℝ → ℝ} (h : ContinuousOn θ (Ioi 0)) : Continuous (tw θ) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, tw_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_tw]; simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have h1 : ContinuousAt θ ‖z‖ := h.continuousAt (Ioi_mem_nhds (norm_pos_iff.2 hz))
    have h2 : ContinuousAt (fun z : ℂ => θ ‖z‖) z := ContinuousAt.comp (f := fun z : ℂ => ‖z‖) h1 continuous_norm.continuousAt
    unfold tw
    exact continuousAt_id.mul ((continuous_ofReal.continuousAt.comp h2).mul continuousAt_const).cexp

/-- A twist is a homeomorphism of the plane. -/
noncomputable def twH {θ : ℝ → ℝ} (h : ContinuousOn θ (Ioi 0)) : ℂ ≃ₜ ℂ where
  toFun := tw θ
  invFun := tw fun r => -θ r
  left_inv := tw_neg θ
  right_inv z := by simpa using tw_neg (fun r => -θ r) z
  continuous_toFun := tw_continuous h
  continuous_invFun := tw_continuous h.neg

/-- The pair of rays `V_k = {z : i^k z = |t| + it/7}`. -/
noncomputable def ray (k : Fin 4) (t : ℝ) : ℂ := (-I) ^ (k : ℕ) * ((|t| : ℝ) + (t / 7 : ℝ) * I)

lemma I_neg_pow (n : ℕ) : (I : ℂ) ^ n * (-I) ^ n = 1 := by rw [← mul_pow]; simp

lemma ray_cont (k : Fin 4) : Continuous (ray k) := by unfold ray; fun_prop

lemma ray_embedding (k : Fin 4) : IsClosedEmbedding (ray k) :=
  Function.LeftInverse.isClosedEmbedding (f := fun z : ℂ => 7 * (I ^ (k : ℕ) * z).im)
    (fun t => by simp only [ray]; rw [← mul_assoc, I_neg_pow, one_mul]; simp; ring) (by fun_prop) (ray_cont k)

lemma ray_zero (k : Fin 4) : ray k 0 = 0 := by simp [ray]

/-- A point of a twisted ray pair (moved by `ε ≥ 0` into its cone) is in the cone or on a ring. -/
lemma on_arc {R : Set ℝ} {θ : ℝ → ℝ} (h : Twist R θ) (k : Fin 4) {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ}
    (hz : z ∈ range fun t => tw θ (ray k t + ε * (-I) ^ (k : ℕ))) : Cone (I ^ (k : ℕ) * z) ∨ ‖z‖ ∈ R := by
  obtain ⟨t, rfl⟩ := hz
  simp only
  set w := ray k t + ε * (-I) ^ (k : ℕ) with hw
  by_cases hR : ‖tw θ w‖ ∈ R
  · exact .inr hR
  left
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, tw_zero, mul_zero]; exact Cone.zero
  rw [norm_tw] at hR
  obtain ⟨n, hn⟩ := h.off _ (norm_pos_iff.2 h0) hR
  have e : tw θ w = w := by
    rw [tw, hn]; push_cast; rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have : I ^ (k : ℕ) * w = ((|t| + ε : ℝ) : ℂ) + (t / 7 : ℝ) * I := by
    rw [hw, ray]; push_cast
    linear_combination (((|t| : ℝ) : ℂ) + (t : ℂ) / 7 * I + ε) * I_neg_pow k
  rw [e, this, Cone]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]; linarith [abs_nonneg t]

/-- **Four twisted arcs.** For separated ring sets and any twists on them, the only square with corner `k` on arc `k` is the point `0`. -/
theorem arcs_only_zero {R : Fin 4 → Set ℝ} (sep : Sep R) {θ : Fin 4 → ℝ → ℝ} (h : ∀ k, Twist (R k) (θ k)) {m d : ℂ}
    (hz : ∀ k, cor m d k ∈ range fun t => tw (θ k) (ray k t)) : m = 0 ∧ d = 0 :=
  theoremW sep fun k => on_arc (h k) k le_rfl (by simpa using hz k)

/-- **Silent arcs.** If the rays are moved by `ε_k > 0` into their cones there is no square at all, not even a point. -/
theorem arcs_silent {R : Fin 4 → Set ℝ} (sep : Sep R) {θ : Fin 4 → ℝ → ℝ} (h : ∀ k, Twist (R k) (θ k)) {ε : Fin 4 → ℝ} (hε : ∀ k, 0 < ε k)
    (m d : ℂ) : ¬ ∀ k, cor m d k ∈ range fun t => tw (θ k) (ray k t + ε k * (-I) ^ (k : ℕ)) := by
  intro hz
  obtain ⟨rfl, rfl⟩ := theoremW sep fun k => on_arc (h k) k (hε k).le (hz k)
  obtain ⟨t, ht⟩ := hz 0
  have h0 : ray 0 t + ε 0 * (-I) ^ ((0 : Fin 4) : ℕ) = 0 := by
    rw [← norm_eq_zero, ← norm_tw (θ 0)]; simp only at ht; rw [ht]; simp [cor]
  have := congrArg re h0
  simp [ray] at this
  linarith [abs_nonneg t, hε 0]

/-! ## rings `[ρ_n, 2ρ_n]` with prescribed winding numbers -/

/-- Rings that shrink to `0` and are apart from one another. -/
structure RS (ρ : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < ρ n
  half : ∀ n m, n < m → 2 * ρ m ≤ ρ n
  lim : Tendsto ρ atTop (𝓝 0)

/-- One full turn times `N`, spread evenly over `[ρ, 2ρ]`, normalised to `0` outside. -/
noncomputable def tn (ρ : ℝ) (N : ℤ) (r : ℝ) : ℝ := 2 * π * N * (max 0 (min ((r - ρ) / ρ) 1) - 1)

/-- The twist with winding `N n` on ring `n`, and its first stages. -/
noncomputable def thM (ρ : ℕ → ℝ) (N : ℕ → ℤ) (M : ℕ) (r : ℝ) : ℝ := ∑ n ∈ Finset.range M, tn (ρ n) (N n) r
noncomputable def th (ρ : ℕ → ℝ) (N : ℕ → ℤ) (r : ℝ) : ℝ := ∑' n, tn (ρ n) (N n) r

section Rings
variable {ρ : ℕ → ℝ} {N : ℕ → ℤ}

lemma tn_out {ρ : ℝ} (h : 0 < ρ) (N : ℤ) {r : ℝ} (hr : 2 * ρ ≤ r) : tn ρ N r = 0 := by
  have : 1 ≤ (r - ρ) / ρ := by rw [le_div_iff₀ h]; linarith
  rw [tn, min_eq_right this, max_eq_right zero_le_one]; ring
lemma tn_in {ρ : ℝ} (h : 0 < ρ) (N : ℤ) {r : ℝ} (hr : r ≤ ρ) : tn ρ N r = -(2 * π * N) := by
  have h1 : (r - ρ) / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  rw [tn, min_eq_left (by linarith), max_eq_left h1]; ring
lemma tn_mid {ρ : ℝ} (h : 0 < ρ) (N : ℤ) {r : ℝ} (h1 : ρ ≤ r) (h2 : r ≤ 2 * ρ) : tn ρ N r = 2 * π * N / ρ * r - 4 * π * N := by
  have a1 : 0 ≤ (r - ρ) / ρ := div_nonneg (by linarith) h.le
  have a2 : (r - ρ) / ρ ≤ 1 := by rw [div_le_iff₀ h]; linarith
  rw [tn, min_eq_left a2, max_eq_right a1]; field_simp; ring
lemma tn_cont (ρ : ℝ) (N : ℤ) : Continuous (tn ρ N) := by unfold tn; fun_prop

lemma th_eq (h : RS ρ) (N : ℕ → ℤ) {M : ℕ} {r : ℝ} (hr : 2 * ρ M ≤ r) : th ρ N r = thM ρ N M r :=
  tsum_eq_sum fun n hn => tn_out (h.pos n) _ (by
    have hn' : M ≤ n := by simpa using hn
    rcases eq_or_lt_of_le hn' with e | e
    · rw [← e]; exact hr
    · linarith [h.half M n e, h.pos M])

lemma RS.eventually (h : RS ρ) {r : ℝ} (hr : 0 < r) : ∃ M₀, ∀ M, M₀ ≤ M → 2 * ρ M ≤ r := by
  obtain ⟨M₀, h0⟩ := eventually_atTop.1 (h.lim.eventually (gt_mem_nhds (show 0 < r / 2 by linarith)))
  exact ⟨M₀, fun M hM => by linarith [h0 M hM]⟩

lemma thM_cont (ρ : ℕ → ℝ) (N : ℕ → ℤ) (M : ℕ) : Continuous (thM ρ N M) := continuous_finsetSum _ fun _ _ => tn_cont _ _

lemma thM_off (h : RS ρ) (N : ℕ → ℤ) (M : ℕ) {r : ℝ} (hr : r ∉ ⋃ n, Icc (ρ n) (2 * ρ n)) : ∃ n : ℤ, thM ρ N M r = n * (2 * π) := by
  induction M with
  | zero => exact ⟨0, by simp [thM]⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    have hM : r < ρ M ∨ 2 * ρ M < r := by
      by_contra hc; push Not at hc; exact hr (mem_iUnion.2 ⟨M, hc.1, hc.2⟩)
    rw [thM, Finset.sum_range_succ, ← thM, hn]
    rcases hM with hM | hM
    · exact ⟨n - N M, by rw [tn_in (h.pos M) _ hM.le]; push_cast; ring⟩
    · exact ⟨n, by rw [tn_out (h.pos M) _ hM.le, add_zero]⟩

lemma thM_twist (h : RS ρ) (N : ℕ → ℤ) (M : ℕ) : Twist (⋃ n, Icc (ρ n) (2 * ρ n)) (thM ρ N M) :=
  ⟨(thM_cont ρ N M).continuousOn, fun _ _ hr => thM_off h N M hr⟩

lemma th_twist (h : RS ρ) (N : ℕ → ℤ) : Twist (⋃ n, Icc (ρ n) (2 * ρ n)) (th ρ N) := by
  refine ⟨fun r hr => ContinuousAt.continuousWithinAt ?_, fun r hr hR => ?_⟩
  · have hr' : 0 < r := hr
    obtain ⟨M, hM⟩ := h.eventually (show 0 < r / 2 by linarith)
    refine (thM_cont ρ N M).continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds (show r / 2 < r by linarith)] with s hs
    exact (th_eq h N ((hM M le_rfl).trans (le_of_lt hs))).symm
  · obtain ⟨M, hM⟩ := h.eventually hr
    rw [th_eq h N (hM M le_rfl)]; exact thM_off h N M hR

/-- On ring `n` the angle is linear with slope `2πN_n/ρ_n`. -/
lemma th_ring (h : RS ρ) (N : ℕ → ℤ) (n : ℕ) : ∃ b : ℝ, ∀ r ∈ Icc (ρ n) (2 * ρ n), th ρ N r = 2 * π * N n / ρ n * r + b := by
  refine ⟨(∑ m ∈ Finset.range n, -(2 * π * N m)) - 4 * π * N n, fun r hr => ?_⟩
  rw [th_eq h N (M := n + 1) (by linarith [h.half n (n + 1) (by omega), hr.1]), thM, Finset.sum_range_succ, tn_mid (h.pos n) _ hr.1 hr.2,
    Finset.sum_congr rfl fun m hm => tn_in (h.pos m) (N m) (hr.2.trans (h.half m n (by simpa using hm)))]
  ring

/-- **The coils are heavy.** The strand `r ↦ T(r v)`, `|v| = 1`, sweeps on ring `n` about `0` exactly the area `(7/3)πN_nρ_n²`. -/
theorem ring_area (h : RS ρ) (N : ℕ → ℤ) (n : ℕ) {v : ℂ} (hv : ‖v‖ = 1) {γ : ℝ → ℂ} (hγ : ∀ r, 0 ≤ r → γ r = tw (th ρ N) (r * v)) :
    sweptI γ 0 (ρ n) (2 * ρ n) = 7 / 3 * π * N n * ρ n ^ 2 := by
  obtain ⟨b, hb⟩ := th_ring h N n
  have hp := h.pos n
  set c := 2 * π * N n / ρ n with hc
  have hvv : v.re * v.re + v.im * v.im = 1 := by
    have := normSq_eq_norm_sq v; rw [hv, normSq_apply] at this; linarith
  have key : sweptI γ 0 (ρ n) (2 * ρ n) = ∫ x in ρ n..2 * ρ n, c / 2 * x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton (2 * ρ n))] with x hx hm
    rw [uIoc_of_le (by linarith)] at hm
    have hx2 : x < 2 * ρ n := lt_of_le_of_ne hm.2 hx
    have loc : γ =ᶠ[𝓝 x] fun r : ℝ => (r : ℂ) * v * exp (((c * r + b : ℝ) : ℂ) * I) := by
      filter_upwards [Ioo_mem_nhds hm.1 hx2] with r hr
      have hr0 : 0 < r := hp.trans hr.1
      rw [hγ r hr0.le, tw, norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr0, hb r ⟨hr.1.le, hr.2.le⟩]
    have d1 : HasDerivAt (fun r : ℝ => (r : ℂ) * v * exp (((c * r + b : ℝ) : ℂ) * I))
        ((1 * v) * exp (((c * x + b : ℝ) : ℂ) * I) + (x : ℂ) * v * (exp (((c * x + b : ℝ) : ℂ) * I) * (((c * 1 : ℝ) : ℂ) * I))) x :=
      ((hasDerivAt_id x).ofReal_comp.mul_const v).mul
        ((((((hasDerivAt_id x).const_mul c).add_const b).ofReal_comp).mul_const I).cexp)
    have d := d1.congr_of_eventuallyEq loc
    have dr : deriv (fun t => (γ t).re) x = _ := (reCLM.hasFDerivAt.comp_hasDerivAt x d).deriv
    have di : deriv (fun t => (γ t).im) x = _ := (imCLM.hasFDerivAt.comp_hasDerivAt x d).deriv
    rw [dr, di, loc.eq_of_nhds]
    simp only [reCLM_apply, imCLM_apply, zero_re, zero_im, sub_zero, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im]
    have cs := Real.sin_sq_add_cos_sq (c * x + b)
    generalize Real.sin (c * x + b) = sn at *
    generalize Real.cos (c * x + b) = cn at *
    linear_combination (c / 2 * x ^ 2 * (v.re * v.re + v.im * v.im)) * cs + (c / 2 * x ^ 2) * hvv
  rw [key, intervalIntegral.integral_const_mul, integral_pow, hc]
  field_simp; ring

end Rings

/-! ## four embedded arcs with arbitrarily heavy coils of any sense and no square -/

/-- The radii `8^{−(4n + k)}`. -/
noncomputable def rh (k : Fin 4) (n : ℕ) : ℝ := (1 / 8) ^ (4 * n + (k : ℕ))

lemma rh_pos (k : Fin 4) (n : ℕ) : 0 < rh k n := by unfold rh; positivity

lemma pow_gap {i j : ℕ} (h : i < j) : 8 * (1 / 8 : ℝ) ^ j ≤ (1 / 8) ^ i := by
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (show i + 1 ≤ j from h)
  rw [pow_succ] at this; linarith

lemma rh_RS (k : Fin 4) : RS (rh k) where
  pos := rh_pos k
  half n m h := by
    have := pow_gap (show 4 * n + (k : ℕ) < 4 * m + k by omega)
    have := rh_pos k m; unfold rh at *; linarith
  lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)

lemma rh_sep : Sep fun k => ⋃ n, Icc (rh k n) (2 * rh k n) := by
  intro j k hjk r hr r' hr'
  obtain ⟨n, h1, h2⟩ := mem_iUnion.1 hr; obtain ⟨m, h3, h4⟩ := mem_iUnion.1 hr'
  have hne : (j : ℕ) ≠ k := fun e => hjk (Fin.ext e)
  have := j.isLt; have := k.isLt
  rcases lt_or_gt_of_ne (show 4 * n + (j : ℕ) ≠ 4 * m + k by omega) with h | h
  · left; have := pow_gap h; unfold rh at *; linarith
  · right; have := pow_gap h; unfold rh at *; linarith

/-- The first stages are uniformly close to the limit twist. -/
lemma tw_stage {ρ : ℕ → ℝ} (h : RS ρ) (N : ℕ → ℤ) (M : ℕ) (z : ℂ) : ‖tw (thM ρ N M) z - tw (th ρ N) z‖ ≤ 4 * ρ M := by
  rcases le_or_gt (2 * ρ M) ‖z‖ with hz | hz
  · rw [tw, tw, th_eq h N hz, sub_self, norm_zero]; linarith [h.pos M]
  · refine (norm_sub_le _ _).trans ?_; rw [norm_tw, norm_tw]; linarith

lemma tw_uniform {ρ : ℕ → ℝ} (h : RS ρ) (N : ℕ → ℤ) : UniformContinuous (tw (th ρ N)) := by
  have hc := tw_continuous (th_twist h N).cont
  have hs : HasCompactSupport fun z => tw (th ρ N) z - z := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * ρ 0)) fun z hz => ?_
    have hz' : 2 * ρ 0 ≤ ‖z‖ := by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le
    rw [tw, th_eq h N hz', thM]; simp
  have := (hs.uniformContinuous_of_continuous (hc.sub continuous_id)).add uniformContinuous_id
  simpa using this

/-- **The four arcs.** For arbitrary winding numbers `N k n` (any size, any sign) there are four arcs `γ k`, closed embeddings of `ℝ`
through `0`, such that
(1) both strands of `γ k` (`σ = ±1`) sweep the area `(7/3)πN(k, n)ρ²` in the ring `ρ ≤ |z| ≤ 2ρ`, `ρ = 8^{−(4n + k)}`;
(2) the only square with corner `k` on arc `k` is the point `0`;
(3) there are closed embedded arcs, uniformly as close to them as one likes, without any such square, points included. -/
theorem four_heavy_arcs (N : Fin 4 → ℕ → ℤ) : ∃ γ : Fin 4 → ℝ → ℂ, (∀ k, IsClosedEmbedding (γ k) ∧ γ k 0 = 0) ∧
    (∀ k n, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      sweptI (fun r => γ k (r * (σ * (7 / √50)))) 0 (rh k n) (2 * rh k n) = 7 / 3 * π * N k n * rh k n ^ 2) ∧
    (∀ m d, (∀ k, cor m d k ∈ range (γ k)) → m = 0 ∧ d = 0) ∧
    ∀ η > 0, ∃ γ' : Fin 4 → ℝ → ℂ, (∀ k, IsClosedEmbedding (γ' k) ∧ ∀ t, ‖γ' k t - γ k t‖ < η) ∧ ∀ m d, ¬ ∀ k, cor m d k ∈ range (γ' k) := by
  refine ⟨fun k t => tw (th (rh k) (N k)) (ray k t), fun k => ⟨(twH (th_twist (rh_RS k) (N k)).cont).isClosedEmbedding.comp (ray_embedding k), ?_⟩,
    fun k n σ hσ => ?_, fun m d h => arcs_only_zero rh_sep (fun k => th_twist (rh_RS k) (N k)) h, fun η hη => ?_⟩
  · simp only [ray_zero, tw_zero]
  · have h50 : √50 ^ 2 = 50 := Real.sq_sqrt (by norm_num)
    have h5 : 0 < √50 := Real.sqrt_pos.2 (by norm_num)
    have s2 : (σ * (7 / √50)) ^ 2 = 49 / 50 := by
      rcases hσ with rfl | rfl <;> (field_simp; rw [h50]; norm_num)
    refine ring_area (rh_RS k) (N k) n (v := ray k (σ * (7 / √50))) ?_ fun r hr => ?_
    · have : ‖ray k (σ * (7 / √50))‖ ^ 2 = 1 := by
        rw [ray, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul, ← normSq_eq_norm_sq, normSq_apply]
        simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
        rw [abs_mul_abs_self]; linarith
      nlinarith [norm_nonneg (ray k (σ * (7 / √50)))]
    · have : ray k (r * (σ * (7 / √50))) = r * ray k (σ * (7 / √50)) := by
        simp only [ray]; rw [abs_mul, abs_of_nonneg hr]; push_cast; ring
      show tw _ (ray k (r * (σ * (7 / √50)))) = _; rw [this]
  · have uc : ∀ k, ∃ δ > 0, ∀ a b : ℂ, dist a b < δ → dist (tw (th (rh k) (N k)) a) (tw (th (rh k) (N k)) b) < η / 2 := fun k =>
      Metric.uniformContinuous_iff.1 (tw_uniform (rh_RS k) (N k)) (η / 2) (by linarith)
    choose δ hδ huc using uc
    have st : ∀ k, ∃ M, 4 * rh k M < η / 2 := fun k => by
      obtain ⟨M, hM⟩ := ((rh_RS k).lim.eventually (gt_mem_nhds (show 0 < η / 8 by linarith))).exists
      exact ⟨M, by linarith⟩
    choose M hM using st
    refine ⟨fun k t => tw (thM (rh k) (N k) (M k)) (ray k t + (δ k / 2 : ℝ) * (-I) ^ (k : ℕ)), fun k => ⟨?_, fun t => ?_⟩, fun m d =>
      arcs_silent rh_sep (fun k => thM_twist (rh_RS k) (N k) (M k)) (ε := fun k => δ k / 2) (fun k => half_pos (hδ k)) m d⟩
    · exact ((twH (thM_twist (rh_RS k) (N k) (M k)).cont).isClosedEmbedding.comp
        (Homeomorph.addRight ((δ k / 2 : ℝ) * (-I) ^ (k : ℕ) : ℂ)).isClosedEmbedding).comp (ray_embedding k)
    · have h1 := tw_stage (rh_RS k) (N k) (M k) (ray k t + (δ k / 2 : ℝ) * (-I) ^ (k : ℕ))
      have h2 := huc k (ray k t + (δ k / 2 : ℝ) * (-I) ^ (k : ℕ)) (ray k t) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_neg, norm_I, one_pow, mul_one, norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos (hδ k))]; linarith [hδ k])
      rw [dist_eq_norm] at h2
      have := norm_sub_le_norm_sub_add_norm_sub (tw (thM (rh k) (N k) (M k)) (ray k t + (δ k / 2 : ℝ) * (-I) ^ (k : ℕ)))
        (tw (th (rh k) (N k)) (ray k t + (δ k / 2 : ℝ) * (-I) ^ (k : ℕ))) (tw (th (rh k) (N k)) (ray k t))
      linarith [hM k]

end Gap.ParW306

