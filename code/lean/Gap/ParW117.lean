import Mathlib

/-!
# ParW117: the series `Σ aⁿ saw(3ⁿx)` of a sawtooth with slopes 1 and −2, and a Cantor set of digits

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

* (A) The sawtooth `saw` of period 3 (slope 1 on `[0, 2]`, slope −2 on `[2, 3]`; it is `phi26` of ParW109 on `[2, 6]`, `saw_eq_phi26`): 2-Lipschitz, values in `[0, 2]`.
* (B) The series `F0 a ξ = Σ_{n∈ℤ} aⁿ saw(3ⁿξ)` and `Fω a ω η = Σ_n aⁿ[saw(ω(−n) + 3ⁿη) − saw(ω(−n))]`: summable for `1/3 < a < 1`; `not_summable_F0` for `0 < a ≤ 1/3`, `0 < ξ ≤ 2`.
* (C) `scenery`: `F0(t + 3^{−k}η) − F0(t) = a^k Fω(ι(3^k t))(η)`, `ι(t)_j = 3^{−j}t mod 3`.
* (D) `continuous_Fω` (product topology on `ℤ → ℝ`), `term_le_coarse`, `term_le_fine`, `tail_fine`, `tail_coarse`.
* (E) The set `Kset r = {Σ_{j≥1} r^j ε_j : ε_j ∈ {1, −2}}`, `r = 1/(3a)`: bounds, the ends are attained; `Kset_eq_Icc_iff`: an interval iff `r ≥ 1/2`, i.e. `a ≤ 2/3`.
* (F) Countability of disjoint relatively open sets, the corner maps `bp`, `ap`, `cp` of the triples `b − c = i(a − c)`, their fourth point `y = a + b − c`, `midpoint_identity`, `no_midpoint_triple`, `one_side`.
-/

namespace Gap.ParW117

open Real Set Filter Topology

/-- Ring normalisation with `I² = −1`, `I³ = −I`. -/
macro "cring" : tactic =>
  `(tactic| (ring_nf <;> (try simp only [Complex.I_sq, Complex.I_pow_three]) <;> ring_nf))

noncomputable section

/-! ## Part A: the sawtooth -/

section PartA

/-- The period-3 sawtooth: `saw x = min(y, 6 − 2y)`, `y = x mod 3`. -/
def saw (x : ℝ) : ℝ := min (x - 3 * ⌊x / 3⌋) (6 - 2 * (x - 3 * ⌊x / 3⌋))

/-- The hinge `max(u, −2u)`; `saw` is the infimum of its integer translates. -/
def hinge (u : ℝ) : ℝ := max u (-2 * u)

theorem hinge_lip (u v : ℝ) : hinge u - hinge v ≤ 2 * |u - v| := by
  unfold hinge
  have h1 := le_max_left v (-2 * v); have h2 := le_max_right v (-2 * v)
  have h3 := le_abs_self (u - v); have h4 := neg_abs_le (u - v)
  have : max u (-2 * u) ≤ max v (-2 * v) + 2 * |u - v| := max_le (by linarith) (by linarith)
  linarith

theorem floor_bounds (x : ℝ) : 3 * (⌊x / 3⌋ : ℝ) ≤ x ∧ x < 3 * (⌊x / 3⌋ : ℝ) + 3 := by
  have h1 := Int.floor_le (x / 3); have h2 := Int.lt_floor_add_one (x / 3)
  constructor <;> linarith

theorem saw_le_hinge (x : ℝ) (j : ℤ) : saw x ≤ hinge (x - 3 * j) := by
  obtain ⟨h1, h2⟩ := floor_bounds x
  unfold saw hinge
  rcases le_or_gt j ⌊x / 3⌋ with hj | hj
  · have : (j : ℝ) ≤ ⌊x / 3⌋ := by exact_mod_cast hj
    exact (min_le_left _ _).trans (le_trans (by linarith) (le_max_left _ _))
  · have : (⌊x / 3⌋ : ℝ) + 1 ≤ j := by exact_mod_cast hj
    exact (min_le_right _ _).trans (le_trans (by linarith) (le_max_right _ _))

theorem saw_eq_hinge (x : ℝ) : ∃ j : ℤ, saw x = hinge (x - 3 * j) := by
  obtain ⟨h1, h2⟩ := floor_bounds x
  unfold saw hinge
  rcases le_or_gt (x - 3 * ⌊x / 3⌋) 2 with hy | hy
  · refine ⟨⌊x / 3⌋, ?_⟩
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · refine ⟨⌊x / 3⌋ + 1, ?_⟩
    push_cast
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- `saw` is 2-Lipschitz. -/
theorem saw_lip (x y : ℝ) : |saw x - saw y| ≤ 2 * |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨j, hj⟩ := saw_eq_hinge y
    have := saw_le_hinge x j; have := hinge_lip (x - 3 * j) (y - 3 * j)
    rw [show x - 3 * j - (y - 3 * j) = x - y by ring] at this
    linarith
  · obtain ⟨j, hj⟩ := saw_eq_hinge x
    have := saw_le_hinge y j; have := hinge_lip (y - 3 * j) (x - 3 * j)
    rw [show y - 3 * j - (x - 3 * j) = y - x by ring, abs_sub_comm] at this
    linarith

theorem saw_continuous : Continuous saw := by
  have : LipschitzWith 2 saw := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact_mod_cast saw_lip x y
  exact this.continuous

theorem saw_nonneg (x : ℝ) : 0 ≤ saw x := by
  obtain ⟨h1, h2⟩ := floor_bounds x
  unfold saw; exact le_min (by linarith) (by linarith)

theorem saw_le_two (x : ℝ) : saw x ≤ 2 := by
  obtain ⟨h1, h2⟩ := floor_bounds x
  unfold saw
  rcases le_or_gt (x - 3 * ⌊x / 3⌋) 2 with hy | hy
  · exact (min_le_left _ _).trans hy
  · exact (min_le_right _ _).trans (by linarith)

theorem saw_zero : saw 0 = 0 := by simp [saw]

theorem saw_periodic (x : ℝ) (m : ℤ) : saw (x + 3 * m) = saw x := by
  unfold saw
  have : ⌊(x + 3 * m) / 3⌋ = ⌊x / 3⌋ + m := by
    rw [show (x + 3 * m) / 3 = x / 3 + m by ring, Int.floor_add_intCast]
  rw [this]; push_cast; ring_nf

theorem saw_of_mem (x : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2) : saw x = x := by
  unfold saw
  have : ⌊x / 3⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [this]; push_cast; rw [min_eq_left (by linarith)]; ring

/-- The sawtooth limit `phi26` of ParW109 (`max(6 − 2ξ, min(ξ − 3, 12 − 2ξ))`) agrees with `saw` on `[2, 6]`. -/
theorem saw_eq_phi26 (ξ : ℝ) (h2 : 2 ≤ ξ) (h6 : ξ ≤ 6) :
    saw ξ = max (6 - 2 * ξ) (min (ξ - 3) (12 - 2 * ξ)) := by
  unfold saw
  rcases lt_or_ge ξ 3 with h3 | h3
  · have : ⌊ξ / 3⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this]; push_cast
    rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  rcases lt_or_ge ξ 6 with h6' | h6'
  · have : ⌊ξ / 3⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this]; push_cast
    rcases le_or_gt ξ 5 with h5 | h5
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · have : ξ = 6 := le_antisymm h6 h6'
    subst this
    have : ⌊(6 : ℝ) / 3⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
    rw [this]; norm_num

end PartA

/-! ## Parts B–D: the series, the scenery identity, continuity and tails -/

section PartB

/-- The `n`-th term of `F_ω(η)`. -/
def term (a : ℝ) (ω : ℤ → ℝ) (η : ℝ) (n : ℤ) : ℝ := a ^ n * (saw (ω (-n) + 3 ^ n * η) - saw (ω (-n)))

/-- `F_ω(η) = Σ_n aⁿ[saw(z_{−n} + 3ⁿη) − saw(z_{−n})]`. -/
def Fω (a : ℝ) (ω : ℤ → ℝ) (η : ℝ) : ℝ := ∑' n : ℤ, term a ω η n

/-- `F₀(ξ) = Σ_n aⁿ saw(3ⁿξ)`. -/
def F0 (a ξ : ℝ) : ℝ := ∑' n : ℤ, a ^ n * saw (3 ^ n * ξ)

/-- The address `ι(t)_j = 3^{−j}t mod 3`. -/
def iota (t : ℝ) (j : ℤ) : ℝ := (3 : ℝ) ^ (-j) * t - 3 * ⌊(3 : ℝ) ^ (-j) * t / 3⌋

theorem saw_diff_le (u d : ℝ) : |saw (u + d) - saw u| ≤ min 2 (2 * |d|) := by
  refine le_min ?_ ?_
  · rw [abs_le]; have := saw_nonneg u; have := saw_le_two u; have := saw_nonneg (u + d)
    have := saw_le_two (u + d); constructor <;> linarith
  · have := saw_lip (u + d) u; rwa [add_sub_cancel_left] at this

/-- Per-level cost, coarse form: `|term n| ≤ 2|η|(3a)ⁿ`. -/
theorem term_le_coarse {a : ℝ} (ha : 0 < a) (ω : ℤ → ℝ) (η : ℝ) (n : ℤ) :
    |term a ω η n| ≤ 2 * |η| * (3 * a) ^ n := by
  unfold term
  rw [abs_mul, abs_of_pos (zpow_pos ha n), mul_zpow]
  have h := (saw_diff_le (ω (-n)) (3 ^ n * η)).trans (min_le_right _ _)
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) n)] at h
  have := mul_le_mul_of_nonneg_left h (zpow_pos ha n).le
  linarith

/-- Per-level cost, fine form: `|term n| ≤ 2aⁿ`. -/
theorem term_le_fine {a : ℝ} (ha : 0 < a) (ω : ℤ → ℝ) (η : ℝ) (n : ℤ) : |term a ω η n| ≤ 2 * a ^ n := by
  unfold term
  rw [abs_mul, abs_of_pos (zpow_pos ha n)]
  have h := (saw_diff_le (ω (-n)) (3 ^ n * η)).trans (min_le_left _ _)
  have := mul_le_mul_of_nonneg_left h (zpow_pos ha n).le
  linarith

/-- The summable majorant over `ℤ`. -/
theorem summable_major {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (η : ℝ) :
    Summable fun n : ℤ => min (2 * a ^ n) (2 * |η| * (3 * a) ^ n) := by
  have ha0 : 0 < a := by linarith
  have hnn : ∀ n : ℤ, 0 ≤ min (2 * a ^ n) (2 * |η| * (3 * a) ^ n) := fun n =>
    le_min (by have := zpow_pos ha0 n; linarith) (by have := zpow_pos (by linarith : (0 : ℝ) < 3 * a) n; positivity)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun n => hnn n) (fun n => min_le_left _ _) ?_
    simp only [zpow_natCast]
    exact (summable_geometric_of_lt_one ha0.le ha1).mul_left 2
  · refine Summable.of_nonneg_of_le (fun n => hnn _) (fun n => min_le_right _ _) ?_
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    rw [inv_lt_one_iff₀]; right; linarith

theorem term_le_major {a : ℝ} (ha : 0 < a) (ω : ℤ → ℝ) (η : ℝ) (n : ℤ) :
    ‖term a ω η n‖ ≤ min (2 * a ^ n) (2 * |η| * (3 * a) ^ n) :=
  le_min (term_le_fine ha ω η n) (term_le_coarse ha ω η n)

theorem summable_term {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (ω : ℤ → ℝ) (η : ℝ) :
    Summable (term a ω η) :=
  Summable.of_norm_bounded (summable_major ha ha1 η) (term_le_major (by linarith) ω η)

theorem F0_eq (a ξ : ℝ) : F0 a ξ = Fω a 0 ξ := by
  unfold F0 Fω term; congr 1; ext n; simp [saw_zero]

theorem summable_F0 {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (ξ : ℝ) :
    Summable fun n : ℤ => a ^ n * saw (3 ^ n * ξ) := by
  have := summable_term ha ha1 0 ξ
  convert this using 2 with n; simp [term, saw_zero]

/-- Negative case: for `0 < a ≤ 1/3` and `0 < ξ ≤ 2` the series `F₀(ξ)` diverges (its `n < 0` terms are `≥ ξ`). -/
theorem not_summable_F0 {a ξ : ℝ} (ha : 0 < a) (ha3 : a ≤ 1 / 3) (hξ : 0 < ξ) (hξ2 : ξ ≤ 2) :
    ¬ Summable fun n : ℤ => a ^ n * saw (3 ^ n * ξ) := by
  intro hs
  have hneg := (summable_int_iff_summable_nat_and_neg.mp hs).2
  have ht := hneg.tendsto_atTop_zero
  have hge : ∀ n : ℕ, ξ ≤ a ^ (-(n : ℤ)) * saw (3 ^ (-(n : ℤ)) * ξ) := by
    intro n
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have hle : (3 : ℝ) ^ (-(n : ℤ)) * ξ ≤ 2 := by
      rw [zpow_neg, zpow_natCast]
      calc (3 ^ n)⁻¹ * ξ ≤ 1 * ξ := by
            gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        _ ≤ 2 := by linarith
    rw [saw_of_mem _ (by positivity) hle, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hpow : (3 * a) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    rw [mul_pow] at hpow
    have ha' : (0 : ℝ) < a ^ n := by positivity
    rw [show (a ^ n)⁻¹ * ((3 ^ n)⁻¹ * ξ) = ξ / (3 ^ n * a ^ n) by field_simp]
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have := ht.eventually (gt_mem_nhds hξ)
  obtain ⟨n, hn⟩ := this.exists
  exact absurd (hge n) (not_le.mpr hn)

end PartB

section PartC

theorem iota_compat (t : ℝ) (j : ℤ) : ∃ m : ℤ, 3 * iota t (j + 1) - iota t j = 3 * m := by
  refine ⟨⌊(3 : ℝ) ^ (-j) * t / 3⌋ - 3 * ⌊(3 : ℝ) ^ (-(j + 1)) * t / 3⌋, ?_⟩
  have : (3 : ℝ) ^ (-(j + 1)) = 3 ^ (-j) / 3 := by
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]; ring
  unfold iota; rw [this]; push_cast; ring

theorem saw_sub_period (x y : ℝ) (N : ℤ) : saw (x - 3 * N + y) = saw (x + y) := by
  rw [show x - 3 * N + y = (x + y) + 3 * ((-N : ℤ) : ℝ) by push_cast; ring, saw_periodic]

theorem saw_sub_period' (x : ℝ) (N : ℤ) : saw (x - 3 * N) = saw x := by
  have := saw_sub_period x 0 N; simpa using this

/-- **Scenery identity**: `F₀(t + 3^{−k}η) − F₀(t) = a^k·F_{ι(3^k t)}(η)` for `1/3 < a < 1`. -/
theorem scenery {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (t η : ℝ) (k : ℤ) :
    F0 a (t + 3 ^ (-k) * η) - F0 a t = a ^ k * Fω a (iota (3 ^ k * t)) η := by
  have ha0 : a ≠ 0 := by linarith
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  set g : ℤ → ℝ := fun n => a ^ n * (saw (3 ^ n * t + 3 ^ (n - k) * η) - saw (3 ^ n * t)) with hg
  have hL : F0 a (t + 3 ^ (-k) * η) - F0 a t = ∑' n, g n := by
    unfold F0
    rw [← (summable_F0 ha ha1 _).tsum_sub (summable_F0 ha ha1 _)]
    congr 1; ext n; simp only [hg]
    rw [mul_add, ← mul_assoc, ← zpow_add₀ h3, ← sub_eq_add_neg]; ring
  have hR : a ^ k * Fω a (iota (3 ^ k * t)) η = ∑' m, g (m + k) := by
    unfold Fω; rw [← tsum_mul_left]
    congr 1; ext m; simp only [hg, term, iota, neg_neg]
    rw [saw_sub_period, saw_sub_period', add_sub_cancel_right, zpow_add₀ ha0, zpow_add₀ h3]; ring_nf
  rw [hL, hR]
  exact ((Equiv.addRight k).tsum_eq g).symm

end PartC

section PartD

/-- `ω ↦ F_ω(η)` is continuous for the product topology on `ℤ → ℝ`. -/
theorem continuous_Fω {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (η : ℝ) :
    Continuous fun ω : ℤ → ℝ => Fω a ω η := by
  refine continuous_tsum (fun n => ?_) (summable_major ha ha1 η) (fun n ω => term_le_major (by linarith) ω η n)
  unfold term
  exact continuous_const.mul ((saw_continuous.comp ((continuous_apply _).add continuous_const)).sub
    (saw_continuous.comp (continuous_apply _)))

/-- Fine tail: `|Σ_{n ≥ N} term n| ≤ 2a^N/(1 − a)`. -/
theorem tail_fine {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (ω : ℤ → ℝ) (η : ℝ) (N : ℕ) :
    |∑' j : ℕ, term a ω η ((j + N : ℕ) : ℤ)| ≤ 2 * a ^ N / (1 - a) := by
  have ha0 : 0 < a := by linarith
  have hb : ∀ j : ℕ, ‖term a ω η ((j + N : ℕ) : ℤ)‖ ≤ 2 * a ^ N * a ^ j := by
    intro j; have := term_le_fine ha0 ω η ((j + N : ℕ) : ℤ)
    rw [zpow_natCast, pow_add] at this; rw [Real.norm_eq_abs]; linarith
  have hs : Summable fun j : ℕ => 2 * a ^ N * a ^ j := (summable_geometric_of_lt_one ha0.le ha1).mul_left _
  calc |∑' j : ℕ, term a ω η ((j + N : ℕ) : ℤ)| ≤ ∑' j : ℕ, 2 * a ^ N * a ^ j := by
        rw [← Real.norm_eq_abs]; exact tsum_of_norm_bounded hs.hasSum hb
    _ = 2 * a ^ N / (1 - a) := by rw [tsum_mul_left, tsum_geometric_of_lt_one ha0.le ha1]; ring

/-- Coarse tail: `|Σ_{n ≤ −N} term n| ≤ 2|η|(3a)^{−N}/(1 − (3a)^{−1})`. -/
theorem tail_coarse {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) (ω : ℤ → ℝ) (η : ℝ) (N : ℕ) :
    |∑' j : ℕ, term a ω η (-((j + N : ℕ) : ℤ))| ≤ 2 * |η| * ((3 * a)⁻¹) ^ N / (1 - (3 * a)⁻¹) := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 ≤ (3 * a)⁻¹ := by positivity
  have hr1 : (3 * a)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
  have hb : ∀ j : ℕ, ‖term a ω η (-((j + N : ℕ) : ℤ))‖ ≤ 2 * |η| * ((3 * a)⁻¹) ^ N * ((3 * a)⁻¹) ^ j := by
    intro j; have := term_le_coarse ha0 ω η (-((j + N : ℕ) : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_add] at this; rw [Real.norm_eq_abs]; linarith
  have hs : Summable fun j : ℕ => 2 * |η| * ((3 * a)⁻¹) ^ N * ((3 * a)⁻¹) ^ j :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc |∑' j : ℕ, term a ω η (-((j + N : ℕ) : ℤ))| ≤ ∑' j : ℕ, 2 * |η| * ((3 * a)⁻¹) ^ N * ((3 * a)⁻¹) ^ j := by
        rw [← Real.norm_eq_abs]; exact tsum_of_norm_bounded hs.hasSum hb
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

end PartD

/-! ## Part E: the κ-set `K_a` (ratio `r = 1/(3a)`, digits `{1, −2}`) -/

section PartE

def dig (b : Bool) : ℝ := if b then 1 else -2

def kval (r : ℝ) (ε : ℕ → Bool) : ℝ := ∑' j : ℕ, r ^ (j + 1) * dig (ε j)

def Kset (r : ℝ) : Set ℝ := Set.range (kval r)

def klo (r : ℝ) : ℝ := -2 * r / (1 - r)
def khi (r : ℝ) : ℝ := r / (1 - r)

theorem dig_bounds (b : Bool) : -2 ≤ dig b ∧ dig b ≤ 1 := by cases b <;> norm_num [dig]

theorem summable_kval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ε : ℕ → Bool) :
    Summable fun j : ℕ => r ^ (j + 1) * dig (ε j) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r)) (fun j => ?_)
  obtain ⟨h1, h2⟩ := dig_bounds (ε j)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), pow_succ]
  have : |dig (ε j)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ r ^ j * r); linarith

theorem tsum_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : ∑' j : ℕ, r ^ (j + 1) = r / (1 - r) := by
  simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

/-- `K_a ⊂ [−2r/(1−r), r/(1−r)]`. -/
theorem kval_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ε : ℕ → Bool) : kval r ε ∈ Icc (klo r) (khi r) := by
  have hs := summable_kval hr0 hr1 ε
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hg' : Summable fun j : ℕ => r ^ (j + 1) := by simpa [pow_succ'] using hg
  constructor
  · have : ∑' j : ℕ, (-2) * r ^ (j + 1) ≤ kval r ε :=
      (hg'.mul_left (-2)).tsum_le_tsum (fun j => by
        have := (dig_bounds (ε j)).1; have : 0 ≤ r ^ (j + 1) := (by positivity); nlinarith) hs
    rw [tsum_mul_left, tsum_pow_succ hr0 hr1] at this
    unfold klo; rw [mul_div_assoc]; linarith
  · have : kval r ε ≤ ∑' j : ℕ, r ^ (j + 1) := hs.tsum_le_tsum (fun j => by
        have := (dig_bounds (ε j)).2; have : 0 ≤ r ^ (j + 1) := (by positivity); nlinarith) hg'
    rw [tsum_pow_succ hr0 hr1] at this; exact this

theorem kval_true {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : kval r (fun _ => true) = khi r := by
  simp [kval, dig, tsum_pow_succ hr0 hr1, khi]

theorem kval_false {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : kval r (fun _ => false) = klo r := by
  simp only [kval, dig]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [tsum_mul_right, tsum_pow_succ hr0 hr1, klo]; ring

/-- Self-similarity `kval ε = r·(ε₀ + kval(shift ε))`. -/
theorem kval_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ε : ℕ → Bool) :
    kval r ε = r * (dig (ε 0) + kval r (fun j => ε (j + 1))) := by
  unfold kval
  rw [(summable_kval hr0 hr1 ε).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · ring
  · congr 1; ext j; ring

/-- The bounds in terms of `a`: `r = 1/(3a)` gives `[−2/(3a−1), 1/(3a−1)]`. -/
theorem bounds_a {a : ℝ} (ha : 1 / 3 < a) :
    klo (1 / (3 * a)) = -2 / (3 * a - 1) ∧ khi (1 / (3 * a)) = 1 / (3 * a - 1) := by
  have h1 : 3 * a - 1 ≠ 0 := by linarith
  have h2 : a ≠ 0 := by linarith
  have h3 : 1 - 1 / (3 * a) = (3 * a - 1) / (3 * a) := by field_simp
  unfold klo khi; rw [h3]; constructor <;> field_simp

/-- The greedy step. -/
def gstep (r x : ℝ) : ℝ := if r * (1 + klo r) ≤ x then x / r - 1 else x / r + 2

def gdig (r x : ℝ) : Bool := decide (r * (1 + klo r) ≤ x)

theorem gstep_spec {r : ℝ} (hr0 : 0 < r) (x : ℝ) : x = r * (dig (gdig r x) + gstep r x) := by
  unfold gstep gdig dig
  by_cases h : r * (1 + klo r) ≤ x
  · simp only [h, decide_true, ↓reduceIte]; field_simp; ring
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; field_simp; ring

theorem gstep_mem {r : ℝ} (hh : 1 / 2 ≤ r) (hr1 : r < 1) {x : ℝ} (hx : x ∈ Icc (klo r) (khi r)) :
    gstep r x ∈ Icc (klo r) (khi r) := by
  have hr0 : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨hx1, hx2⟩ := hx
  unfold klo khi at *
  have e1 : -2 * r / (1 - r) = -2 * r * (1 - r)⁻¹ := div_eq_mul_inv _ _
  have e2 : r / (1 - r) = r * (1 - r)⁻¹ := div_eq_mul_inv _ _
  have hi : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ h1r.ne'
  have hpos : 0 < (1 - r)⁻¹ := inv_pos.mpr h1r
  unfold gstep; unfold klo
  rw [e1] at hx1 ⊢; rw [e2] at hx2 ⊢
  have hxr : x / r = x * r⁻¹ := div_eq_mul_inv _ _
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hrpos : 0 < r⁻¹ := inv_pos.mpr hr0
  split_ifs with h <;> rw [hxr] <;> constructor
  · -- x ≥ r(1 + lo) ⇒ x/r − 1 ≥ lo
    have := mul_le_mul_of_nonneg_right h hrpos.le
    nlinarith
  · have := mul_le_mul_of_nonneg_right hx2 hrpos.le
    nlinarith
  · have := mul_le_mul_of_nonneg_right hx1 hrpos.le
    nlinarith
  · push Not at h
    have := mul_lt_mul_of_pos_right h hrpos
    nlinarith

theorem greedy_sum {r : ℝ} (hr0 : 0 < r) (x : ℝ) (n : ℕ) :
    x = ∑ j ∈ Finset.range n, r ^ (j + 1) * dig (gdig r ((gstep r)^[j] x)) + r ^ n * (gstep r)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    have := gstep_spec hr0 ((gstep r)^[n] x)
    have key := congrArg (fun z => r ^ n * z) this
    linear_combination ih + key

/-- For `r ≥ 1/2` every point of `[lo, hi]` is in `K` (greedy digits). -/
theorem Icc_subset_Kset {r : ℝ} (hh : 1 / 2 ≤ r) (hr1 : r < 1) : Icc (klo r) (khi r) ⊆ Kset r := by
  intro x hx
  have hr0 : 0 < r := by linarith
  set ε : ℕ → Bool := fun j => gdig r ((gstep r)^[j] x)
  have hmem : ∀ n, (gstep r)^[n] x ∈ Icc (klo r) (khi r) := by
    intro n; induction n with
    | zero => simpa
    | succ n ih => rw [Function.iterate_succ_apply']; exact gstep_mem hh hr1 ih
  refine ⟨ε, ?_⟩
  have hs := (summable_kval hr0.le hr1 ε).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ j ∈ Finset.range n, r ^ (j + 1) * dig (ε j)) atTop (𝓝 x) := by
    have hC : ∀ n, |r ^ n * (gstep r)^[n] x| ≤ r ^ n * (khi r - klo r) := by
      intro n
      have hlo : klo r ≤ 0 := by unfold klo; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
      have hhi : 0 ≤ khi r := by unfold khi; apply div_nonneg <;> linarith
      obtain ⟨h1, h2⟩ := hmem n
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    have h0 : Tendsto (fun n => r ^ n * (gstep r)^[n] x) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => r ^ n * (khi r - klo r)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (khi r - klo r)
      exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (hC n)) ht
    have := (tendsto_const_nhds (x := x)).sub h0
    rw [sub_zero] at this
    refine this.congr (fun n => ?_)
    have := greedy_sum hr0 x n; simp only [ε]; linarith
  exact tendsto_nhds_unique hs hlim

/-- For `0 < r < 1/2` the point in the middle of the gap `(r(−2 + hi), r(1 + lo))` lies in `[lo, hi]` but not in `K`. -/
theorem gap_not_mem {r : ℝ} (hr0 : 0 < r) (hh : r < 1 / 2) :
    let g := (r * (-2 + khi r) + r * (1 + klo r)) / 2
    g ∈ Icc (klo r) (khi r) ∧ g ∉ Kset r := by
  intro g
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hlohi : khi r - klo r = 3 * r / (1 - r) := by unfold khi klo; field_simp; ring
  have hlt : khi r - klo r < 3 := by rw [hlohi, div_lt_iff₀ h1r]; linarith
  have hfix : r * (-2 + klo r) = klo r := by unfold klo; field_simp; ring
  have hfix' : r * (1 + khi r) = khi r := by unfold khi; field_simp; ring
  have hle : klo r ≤ khi r := by linarith [show 0 ≤ 3 * r / (1 - r) by positivity]
  constructor
  · constructor
    · have : r * (-2 + klo r) ≤ r * (-2 + khi r) := by nlinarith
      have : r * (-2 + khi r) < r * (1 + klo r) := by nlinarith
      simp only [g]; linarith
    · have : r * (1 + klo r) ≤ r * (1 + khi r) := by nlinarith
      have : r * (-2 + khi r) < r * (1 + klo r) := by nlinarith
      simp only [g]; linarith
  · rintro ⟨ε, hε⟩
    have hk := kval_shift hr0.le hr1 ε
    obtain ⟨m1, m2⟩ := kval_mem hr0.le hr1 (fun j => ε (j + 1))
    have hgap : r * (-2 + khi r) < r * (1 + klo r) := by nlinarith
    cases h : ε 0 <;> rw [h] at hk <;> simp only [dig, Bool.false_eq_true, ↓reduceIte] at hk
    · have : kval r ε ≤ r * (-2 + khi r) := by rw [hk]; nlinarith
      simp only [g] at hε; linarith
    · have : r * (1 + klo r) ≤ kval r ε := by rw [hk]; nlinarith
      simp only [g] at hε; linarith

/-- **Interval threshold.** For `0 < r < 1`: `K = [lo, hi]` iff `r ≥ 1/2`. -/
theorem Kset_eq_Icc_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Kset r = Icc (klo r) (khi r) ↔ 1 / 2 ≤ r := by
  constructor
  · intro h; by_contra hc; push Not at hc
    obtain ⟨hm, hn⟩ := gap_not_mem hr0 hc
    exact hn (h ▸ hm)
  · intro hh
    exact Set.Subset.antisymm (by rintro _ ⟨ε, rfl⟩; exact kval_mem hr0.le hr1 ε) (Icc_subset_Kset hh hr1)

/-- In terms of `a ∈ (1/3, 1)`: `K_a` is an interval iff **`a ≤ 2/3`** (not `3a ≤ 4`). -/
theorem Ka_interval_iff {a : ℝ} (ha : 1 / 3 < a) (ha1 : a < 1) :
    Kset (1 / (3 * a)) = Icc (klo (1 / (3 * a))) (khi (1 / (3 * a))) ↔ a ≤ 2 / 3 := by
  have hr0 : 0 < 1 / (3 * a) := by positivity
  have hr1 : 1 / (3 * a) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [Kset_eq_Icc_iff hr0 hr1, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Known answer `a = 1/2`: `K = [−4, 2]`. -/
theorem Ka_half : Kset (1 / (3 * (1 / 2))) = Icc (-4) 2 := by
  have := (Ka_interval_iff (a := 1 / 2) (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [this, (bounds_a (a := 1 / 2) (by norm_num)).1, (bounds_a (a := 1 / 2) (by norm_num)).2]; norm_num

/-- `a = 4/5`: bounds `[−10/7, 5/7]`, not an interval. -/
theorem Ka_four_fifths : klo (1 / (3 * (4 / 5))) = -10 / 7 ∧ khi (1 / (3 * (4 / 5))) = 5 / 7 ∧
    Kset (1 / (3 * (4 / 5))) ≠ Icc (klo (1 / (3 * (4 / 5)))) (khi (1 / (3 * (4 / 5)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(bounds_a (a := 4 / 5) (by norm_num)).1]; norm_num
  · rw [(bounds_a (a := 4 / 5) (by norm_num)).2]; norm_num
  · rw [Ne, Ka_interval_iff (by norm_num) (by norm_num)]; norm_num

/-- Negative case for the claim "interval iff `3a ≤ 4`": `a = 7/10` has `3a ≤ 4` but `K_a` is not an interval. -/
theorem Ka_seven_tenths : 3 * (7 / 10 : ℝ) ≤ 4 ∧
    Kset (1 / (3 * (7 / 10))) ≠ Icc (klo (1 / (3 * (7 / 10)))) (khi (1 / (3 * (7 / 10)))) := by
  refine ⟨by norm_num, ?_⟩
  rw [Ne, Ka_interval_iff (by norm_num) (by norm_num)]; norm_num

end PartE

/-! ## Part F: countability, corner algebra, one-sign lemma (reduced form) -/

section PartF

/-- Disjoint nonempty relatively open subsets of a subspace `T` of a second-countable space are countably many. -/
theorem countable_of_disjoint_relOpen {X ι : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (T : Set X) (O : ι → Set X) (hO : ∀ i, ∃ V, IsOpen V ∧ O i = V ∩ T) (hsub : ∀ i, O i ⊆ T)
    (hne : ∀ i, (O i).Nonempty) (hd : Pairwise (Function.onFun Disjoint O)) : Countable ι := by
  let s : ι → Set T := fun i => Subtype.val ⁻¹' O i
  refine Pairwise.countable_of_isOpen_disjoint (s := s) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_)
  · exact (hd hij).preimage _
  · obtain ⟨V, hV, hOV⟩ := hO i
    have : s i = Subtype.val ⁻¹' V := by ext ⟨x, hx⟩; simp [s, hOV]
    rw [this]; exact hV.preimage continuous_subtype_val
  · obtain ⟨x, hx⟩ := hne i; exact ⟨⟨x, hsub i hx⟩, hx⟩

/-- **Cor 2.3, abstract.** If every `y ∈ G` is the common ghost of a nonempty open set of triples (in a second-countable
space of triples), then `G` is countable. -/
theorem countable_ghosts {T Y : Type*} [TopologicalSpace T] [SecondCountableTopology T] (ghost : T → Y) (G : Set Y)
    (hG : ∀ y ∈ G, ∃ U : Set T, IsOpen U ∧ U.Nonempty ∧ ∀ τ ∈ U, ghost τ = y) : G.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun y => interior (ghost ⁻¹' {y})) ?_
    (fun _ _ => isOpen_interior) ?_
  · intro y _ y' _ hyy'
    refine Set.disjoint_left.mpr fun τ h1 h2 => hyy' ?_
    have := interior_subset h1; have := interior_subset h2
    simp only [mem_preimage, mem_singleton_iff] at *; rw [← ‹ghost τ = y›, ← ‹ghost τ = y'›]
  · intro y hy
    obtain ⟨U, hU, ⟨τ, hτ⟩, hg⟩ := hG y hy
    exact ⟨τ, interior_maximal (fun σ hσ => hg σ hσ) hU hτ⟩

open Complex

/-- Third corner from `a, c`: `b′(a, c) = ia + (1 − i)c`. -/
def bp (a c : ℂ) : ℂ := I * a + (1 - I) * c
/-- `a′(b, c) = (1 + i)c − ib`. -/
def ap (b c : ℂ) : ℂ := (1 + I) * c - I * b
/-- `c′(a, b) = ((1 − i)a + (1 + i)b)/2`. -/
def cp (a b : ℂ) : ℂ := ((1 - I) * a + (1 + I) * b) / 2
/-- Ghost `y = a + b − c = (1 + i)a − ic`. -/
def ghostC (a c : ℂ) : ℂ := (1 + I) * a - I * c
theorem triple_iff_bp (a b c : ℂ) : b - c = I * (a - c) ↔ b = bp a c := by
  unfold bp; constructor <;> intro h <;> linear_combination h

theorem triple_iff_ap (a b c : ℂ) : b - c = I * (a - c) ↔ a = ap b c := by
  unfold ap; constructor <;> intro h
  · linear_combination (norm := cring) I * h
  · linear_combination (norm := cring) (-I) * h

theorem triple_iff_cp (a b c : ℂ) : b - c = I * (a - c) ↔ c = cp a b := by
  unfold cp; constructor <;> intro h
  · linear_combination (norm := cring) (-(1 + I) / 2) * h
  · linear_combination (norm := cring) (I - 1) * h

theorem ghost_eq (a b c : ℂ) (h : b - c = I * (a - c)) : a + b - c = ghostC a c := by
  unfold ghostC; linear_combination h

/-- **Midpoint identity**: `(y + w₁, y − iw₂, y + (1 − i)w₃)` is a triple iff `w₃ = (w₁ + w₂)/2`. -/
theorem midpoint_identity (y w₁ w₂ w₃ : ℂ) :
    (y - I * w₂) - (y + (1 - I) * w₃) = I * ((y + w₁) - (y + (1 - I) * w₃)) ↔ w₃ = (w₁ + w₂) / 2 := by
  constructor <;> intro h
  · have h2 : I * (2 * w₃ - (w₁ + w₂)) = 0 := by linear_combination (norm := cring) h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 I_ne_zero
    · linear_combination h3 / 2
  · rw [h]; linear_combination (norm := cring) (0 : ℂ) * h

/-- `b′(y + w₁, y + (1 − i)w₃) = y − i(2w₃ − w₁)`. -/
theorem bp_shift (y w₁ w₃ : ℂ) : bp (y + w₁) (y + (1 - I) * w₃) = y - I * (2 * w₃ - w₁) := by
  unfold bp; linear_combination (w₃) * I_mul_I

/-- **Lemma 2.2, set part.** If `F₀` contains no midpoint of a proper chord, a triple with all corners on the three
copies of `F₀` has `w₁ = w₂ = w₃`. -/
theorem no_midpoint_triple (F₀ : Set ℂ) (hF : ∀ w₁ ∈ F₀, ∀ w₂ ∈ F₀, (w₁ + w₂) / 2 ∈ F₀ → w₁ = w₂)
    {y w₁ w₂ w₃ : ℂ} (h1 : w₁ ∈ F₀) (h2 : w₂ ∈ F₀) (h3 : w₃ ∈ F₀)
    (ht : (y - I * w₂) - (y + (1 - I) * w₃) = I * ((y + w₁) - (y + (1 - I) * w₃))) : w₁ = w₂ ∧ w₂ = w₃ := by
  have hm := (midpoint_identity y w₁ w₂ w₃).mp ht
  have e : w₁ = w₂ := hF w₁ h1 w₂ h2 (hm ▸ h3)
  refine ⟨e, ?_⟩; rw [hm, e]; ring

/-- The graph of a strictly convex function contains no midpoint of a proper chord. -/
theorem strictConvex_no_midpoint {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g) :
    ∀ w₁ ∈ {z : ℂ | z.im = g z.re}, ∀ w₂ ∈ {z : ℂ | z.im = g z.re},
      (w₁ + w₂) / 2 ∈ {z : ℂ | z.im = g z.re} → w₁ = w₂ := by
  intro w₁ h1 w₂ h2 hm
  simp only [mem_ofPred_eq] at h1 h2 hm
  have hre : w₁.re = w₂.re := by
    by_contra hne
    have := hg.2 (mem_univ w₁.re) (mem_univ w₂.re) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e1 : ((w₁ + w₂) / 2).re = 1 / 2 * w₁.re + 1 / 2 * w₂.re := by simp; ring
    have e2 : ((w₁ + w₂) / 2).im = (w₁.im + w₂.im) / 2 := by simp
    rw [e1] at hm; rw [e2, h1, h2] at hm; linarith
  exact Complex.ext hre (by rw [h1, h2, hre])

/-- One side, explicitly: for strictly convex `g` and `t₁ ≠ t₃`, `g(2t₃ − t₁) + g(t₁) > 2g(t₃)`. -/
theorem strictConvex_side {g : ℝ → ℝ} (hg : StrictConvexOn ℝ univ g) {t₁ t₃ : ℝ} (h : t₁ ≠ t₃) :
    2 * g t₃ < g (2 * t₃ - t₁) + g t₁ := by
  have hne : 2 * t₃ - t₁ ≠ t₁ := fun e => h (by linarith)
  have := hg.2 (mem_univ (2 * t₃ - t₁)) (mem_univ t₁) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * (2 * t₃ - t₁) + 1 / 2 * t₁ = t₃ by ring] at this; linarith

/-- **Lemma 2.1, steps (3)–(4), reduced.** If `W ∖ Q` is preconnected (step (3); true by Newman's theorem on
plane separation, not in Mathlib, so here a hypothesis), `b′` is continuous on `W` and `b′(x) ∈ J` only on `Q`, then
`b′(W ∖ Q)` lies in one complementary component of `J`. -/
theorem one_side {X : Type*} [TopologicalSpace X] (b : X → ℂ) (J : Set ℂ) (W Q : Set X)
    (hb : ContinuousOn b W) (hconn : IsPreconnected (W \ Q)) (hZ : ∀ x ∈ W, b x ∈ J → x ∈ Q) :
    ∀ p ∈ W \ Q, b '' (W \ Q) ⊆ connectedComponentIn Jᶜ (b p) := by
  intro p hp
  refine (hconn.image b (hb.mono sdiff_subset)).subset_connectedComponentIn (mem_image_of_mem b hp) ?_
  rintro _ ⟨x, hx, rfl⟩ hJ
  exact hx.2 (hZ x hx.1 hJ)

/-- Points-only case in a planar chart (`W = ℂ ≅ ℝ²`, `Q` countable): step (3) holds by Mathlib, so the conclusion is
unconditional. -/
theorem one_side_countable (b : ℂ → ℂ) (J : Set ℂ) (Q : Set ℂ) (hQ : Q.Countable) (hb : Continuous b)
    (hZ : ∀ x, b x ∈ J → x ∈ Q) : ∀ p ∉ Q, b '' Qᶜ ⊆ connectedComponentIn Jᶜ (b p) := by
  intro p hp
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hc := (hQ.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have := one_side b J univ Q hb.continuousOn (by simpa [compl_eq_univ_sdiff] using hc) (fun x _ => hZ x) p ⟨mem_univ p, hp⟩
  simpa [compl_eq_univ_sdiff] using this

end PartF

end

end Gap.ParW117
