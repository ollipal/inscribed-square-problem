import Mathlib
import Gap.ParW342
import Gap.TurnsBasic

/-!
# ParW343: jumps of approximate squares, and the area that a turn costs

Paper: "The turning of a curve along a moving square", Lemma 12, Theorem 15, and the main part of the proof of Theorem C.

* `Simple.lines_close` (Lemma 12, for simple closed curves): at two places of the curve the tangent lines make an angle with
  `|sin| ≤ 2η + distance/ρ`. Otherwise the two pieces of the curve would meet, by the contraction principle.
* `Simple.lemma_R2_area` (Step 1 in the proof of Theorem 15): let `β` be an arc of a simple closed `C¹` curve, of any length, with ends at
  distance `≤ δ`; let the tangent change by at most `η` within `ρ` of every place of `β`, `2η + 5δ/ρ ≤ 1/4`; let `∫|w| < πδ²` for the winding number `w`
  of the loop "`β`, then the segment back". Then the tangent turns along `β` by at most `(π/2)(2η + |ends|/ρ)`.
* `theorem_13` (Theorem 15), with `C = 16` and `256 √(δ/R) ≤ σ² ≤ 1/4`, so `c = 2⁻²⁰`.
* `arc_price`: along an arc `β` with a continuous angle that is consistent, up to `1` and modulo `2π`, at points at distance `≤ 5δ`, the angle changes by at most
  `3 + 38ℓ/δ + 2304 ∫|w|/δ²`, where `ℓ` is the distance of the ends. `ParW345` derives Theorem C from it.

`w` is the winding number by lifting (`Loops`; it is `0` on the loop), and `∫|w|` (`windArea`) is the Lebesgue integral with values in `[0, ∞]`.

**Proof.** The paper uses the homology of a neighbourhood of the curve and Stokes' formula. Here both are replaced by sums over a fine square lattice:
`lattice_stokes` (the sum along a closed walk is the sum over the cells of multiplicity times curl), `chain` (closed chains that do not wind about far points),
`chain_rest` and `turn_area` (the same with a segment of lattice edges, and the area as a sum over cells).
-/

namespace Gap.ParW343

open Set

open Complex

/-! ## Stokes on a square lattice, and winding numbers of closed chains of points -/

/-- A horizontal step from column `a` to column `a'` in row `b`, `H p q` = value of the edge from `(p, q)` to `(p + 1, q)`. -/
def hs (H : ℕ → ℕ → ℝ) (a a' b : ℕ) : ℝ := if a' = a + 1 then H a b else if a = a' + 1 then -H a' b else 0

/-- A vertical step, `V p q` = value of the edge from `(p, q)` to `(p, q + 1)`. -/
def vs (V : ℕ → ℕ → ℝ) (a b b' : ℕ) : ℝ := if b' = b + 1 then V a b else if b = b' + 1 then -V a b' else 0

/-- The sum of the four edges round the cell `(p, q)`, counterclockwise. -/
def curl (H V : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := H p q + V (p + 1) q - H p (q + 1) - V p q

/-- How often a step crosses the column `p` to the right. -/
def col (a a' p : ℕ) : ℝ := if a = p ∧ a' = p + 1 then 1 else if a = p + 1 ∧ a' = p then -1 else 0

/-- The multiplicity of the cell `(p, q)` for a lattice walk: signed number of horizontal steps above it. -/
def mult (a b : ℕ → ℕ) (N p q : ℕ) : ℝ := ∑ i ∈ Finset.range N, if q < b i then col (a i) (a (i + 1)) p else 0

/-- The potential along the path from `(0, 0)` first to the right, then up. -/
def pot (H V : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := ∑ i ∈ Finset.range a, H i 0 + ∑ j ∈ Finset.range b, V a j

lemma curl_sum (H V : ℕ → ℕ → ℝ) (a b : ℕ) : ∑ q ∈ Finset.range b, curl H V a q = H a 0 - H a b + ∑ j ∈ Finset.range b, V (a + 1) j - ∑ j ∈ Finset.range b, V a j := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, curl]; ring

lemma pot_succ (H V : ℕ → ℕ → ℝ) (a b : ℕ) : pot H V (a + 1) b - pot H V a b = H a b + ∑ q ∈ Finset.range b, curl H V a q := by
  rw [curl_sum, pot, pot, Finset.sum_range_succ]; ring

lemma vs_pot (H V : ℕ → ℕ → ℝ) {a b b' : ℕ} (h1 : b' ≤ b + 1) (h2 : b ≤ b' + 1) : vs V a b b' = pot H V a b' - pot H V a b := by
  unfold vs pot
  split_ifs with h h'
  · subst h; rw [Finset.sum_range_succ]; ring
  · subst h'; rw [Finset.sum_range_succ]; ring
  · rw [show b' = b by omega]; ring

lemma sum_lt_ite {M b : ℕ} (hb : b ≤ M) (f : ℕ → ℝ) : ∑ q ∈ Finset.range M, (if q < b then f q else 0) = ∑ q ∈ Finset.range b, f q := by
  rw [← Finset.sum_filter]
  congr 1
  ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma hs_pot (H V : ℕ → ℕ → ℝ) {a a' b M : ℕ} (h1 : a' ≤ a + 1) (h2 : a ≤ a' + 1) (ha : a ≤ M) (ha' : a' ≤ M) (hb : b ≤ M) :
    hs H a a' b = pot H V a' b - pot H V a b - ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, (if q < b then col a a' p else 0) * curl H V p q := by
  have e : ∀ p, ∑ q ∈ Finset.range M, (if q < b then col a a' p else 0) * curl H V p q = col a a' p * ∑ q ∈ Finset.range b, curl H V p q := fun p => by
    rw [← sum_lt_ite hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
  simp only [e]
  unfold hs
  split_ifs with h h'
  · subst h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.2 ha') (fun p _ hp => by rw [col, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]), pot_succ, col, ite_eq_left ⟨rfl, rfl⟩]; ring
  · subst h'
    rw [Finset.sum_eq_single_of_mem a' (Finset.mem_range.2 ha) (fun p _ hp => by rw [col, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]), col, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
    linarith [pot_succ H V a' b]
  · obtain rfl : a' = a := by omega
    rw [Finset.sum_eq_zero fun p _ => by rw [col, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]]; ring

/-- **Stokes on the lattice.** For a closed walk (each step first horizontal, then vertical, by at most one place each) and any values on the edges, the sum along the walk is minus the sum over the cells of multiplicity times curl. -/
theorem lattice_stokes (H V : ℕ → ℕ → ℝ) {a b : ℕ → ℕ} {N M : ℕ} (ha : ∀ i ≤ N, a i ≤ M) (hb : ∀ i ≤ N, b i ≤ M) (sa : ∀ i < N, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1)
    (sb : ∀ i < N, b (i + 1) ≤ b i + 1 ∧ b i ≤ b (i + 1) + 1) (ca : a N = a 0) (cb : b N = b 0) :
    ∑ i ∈ Finset.range N, (hs H (a i) (a (i + 1)) (b i) + vs V (a (i + 1)) (b i) (b (i + 1))) = -∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, mult a b N p q * curl H V p q := by
  have h1 : ∀ i ∈ Finset.range N, hs H (a i) (a (i + 1)) (b i) + vs V (a (i + 1)) (b i) (b (i + 1)) = (pot H V (a (i + 1)) (b (i + 1)) - pot H V (a i) (b i)) -
      ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, (if q < b i then col (a i) (a (i + 1)) p else 0) * curl H V p q := fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [hs_pot H V (sa i hi).1 (sa i hi).2 (ha i hi.le) (ha (i + 1) hi) (hb i hi.le), vs_pot H V (sb i hi).1 (sb i hi).2]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => pot H V (a i) (b i)), ca, cb, sub_self, zero_sub, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => by rw [mult, Finset.sum_mul]

/-- The angle from `x` to `y`, in `(-π, π]`. -/
noncomputable def ang (x y : ℂ) : ℝ := arg (y / x)

lemma ang_coe {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : (ang x y : Real.Angle) = arg y - arg x := by
  rw [ang, arg_div_coe_angle hy hx]

lemma zero_of_angle {r : ℝ} (h : (r : Real.Angle) = 0) (h' : |r| < 2 * Real.pi) : r = 0 := by
  rw [← Real.Angle.coe_zero, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  rw [sub_zero] at hk
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h'
  have : |(k : ℝ)| < 1 := by
    by_contra c
    nlinarith [Real.two_pi_pos, not_lt.1 c]
  have : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 h1
  rw [hk, this]; simp

lemma ang_symm {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : |ang x y| < Real.pi) (h' : |ang y x| < Real.pi) : -ang x y = ang y x := by
  have : ang x y + ang y x = 0 := by
    refine zero_of_angle ?_ ((abs_add_le _ _).trans_lt (by linarith))
    rw [Real.Angle.coe_add, ang_coe hx hy, ang_coe hy hx]; abel
  linarith

/-- A number near `1` has a small argument. -/
lemma arg_near_one {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 4) : |arg z| ≤ 1 := by
  have h1 := (abs_re_le_norm (z - 1)).trans h
  have h2 := (abs_im_le_norm (z - 1)).trans h
  rw [sub_re, one_re] at h1
  rw [sub_im, one_im, sub_zero] at h2
  have re : 3 / 4 ≤ z.re := by linarith [(abs_le.1 h1).1]
  have nz : 3 / 4 ≤ ‖z‖ := re.trans (re_le_norm z)
  have s : 3 / 4 < Real.sin 1 := by have := Real.sin_gt_sub_cube one_pos; linarith
  have q : |z.im / ‖z‖| ≤ 1 / 3 := by
    rw [abs_div, abs_norm, div_le_iff₀ (by linarith)]; linarith
  have q := abs_le.1 q
  rw [arg_of_re_nonneg (by linarith), abs_le]
  have p1 : (1 : ℝ) ∈ Ico (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  constructor
  · rw [Real.le_arcsin_iff_sin_le' ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩, Real.sin_neg]; linarith
  · rw [Real.arcsin_le_iff_le_sin' p1]; linarith

/-- Two points that are close, seen from a point far away. -/
lemma ang_small {x y : ℂ} (hx : x ≠ 0) (h : 4 * ‖y - x‖ ≤ ‖x‖) : |ang x y| ≤ 1 := by
  refine arg_near_one ?_
  rw [show y / x - 1 = (y - x) / x by field_simp, norm_div, div_le_iff₀ (norm_pos_iff.2 hx)]; linarith

/-- The step values of the edge function `ang (F ·) (F ·)`. -/
lemma hs_ang {F : ℕ → ℕ → ℂ} {a a' b : ℕ} (h1 : a' ≤ a + 1) (h2 : a ≤ a' + 1) (n : F a b ≠ 0) (n' : F a' b ≠ 0) (s : |ang (F a b) (F a' b)| ≤ 1) (s' : |ang (F a' b) (F a b)| ≤ 1) :
    hs (fun p q => ang (F p q) (F (p + 1) q)) a a' b = ang (F a b) (F a' b) := by
  unfold hs
  split_ifs with h h'
  · subst h; rfl
  · subst h'; exact ang_symm n' n (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  · obtain rfl : a' = a := by omega
    simp [ang, div_self n]

lemma vs_ang {F : ℕ → ℕ → ℂ} {a b b' : ℕ} (h1 : b' ≤ b + 1) (h2 : b ≤ b' + 1) (n : F a b ≠ 0) (n' : F a b' ≠ 0) (s : |ang (F a b) (F a b')| ≤ 1) (s' : |ang (F a b') (F a b)| ≤ 1) :
    vs (fun p q => ang (F p q) (F p (q + 1))) a b b' = ang (F a b) (F a b') := by
  unfold vs
  split_ifs with h h'
  · subst h; rfl
  · subst h'; exact ang_symm n' n (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  · obtain rfl : b' = b := by omega
    simp [ang, div_self n]

/-- One step: from `x` to `x'` directly, or by way of `y → m → y'`. -/
lemma detour {x x' y m y' : ℂ} (hx : x ≠ 0) (hx' : x' ≠ 0) (hy : y ≠ 0) (hm : m ≠ 0) (hy' : y' ≠ 0) (h1 : |ang x x'| ≤ 1) (h2 : |ang x y| ≤ 1) (h3 : |ang y m| ≤ 1) (h4 : |ang m y'| ≤ 1)
    (h5 : |ang x' y'| ≤ 1) : ang y m + ang m y' = ang x x' + ang x' y' - ang x y := by
  have : ang y m + ang m y' - ang x x' - ang x' y' + ang x y = 0 := by
    refine zero_of_angle ?_ ?_
    · simp only [Real.Angle.coe_add, Real.Angle.coe_sub]
      rw [ang_coe hx hx', ang_coe hx hy, ang_coe hy hm, ang_coe hm hy', ang_coe hx' hy']; abel
    · have a := abs_le.1 h1; have b := abs_le.1 h2; have c := abs_le.1 h3; have d := abs_le.1 h4; have e := abs_le.1 h5
      rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]
  linarith

/-- The lattice point `(p, q)`. -/
def pt (p q : ℕ) : ℂ := ⟨p, q⟩

/-- The centre of the cell `(p, q)`. -/
noncomputable def ctr (p q : ℕ) : ℂ := ⟨p + 1 / 2, q + 1 / 2⟩

lemma pt_ne_ctr (p q p₀ q₀ : ℕ) : pt p q - ctr p₀ q₀ ≠ 0 := by
  intro h
  have := congrArg re h
  simp only [pt, ctr, sub_re, zero_re] at this
  have h2 : (2 * p : ℝ) = 2 * p₀ + 1 := by linarith
  have : (2 * p : ℕ) = 2 * p₀ + 1 := by exact_mod_cast h2
  omega

lemma re_div_nonneg {z w : ℂ} (h : 0 ≤ z.re * w.re + z.im * w.im) : 0 ≤ (z / w).re := by
  rw [div_re, ← add_div]; exact div_nonneg h (normSq_nonneg w)

lemma re_div_pos {z w : ℂ} (hw : w ≠ 0) (h : 0 < z.re * w.re + z.im * w.im) : 0 < (z / w).re := by
  rw [div_re, ← add_div]; exact div_pos h (normSq_pos.2 hw)

/-- **The four edges of a cell, seen from the centre of a cell:** `2π` from its own centre, `0` from any other. -/
lemma curl_ctr (p₀ q₀ p q : ℕ) : curl (fun p q => ang (pt p q - ctr p₀ q₀) (pt (p + 1) q - ctr p₀ q₀)) (fun p q => ang (pt p q - ctr p₀ q₀) (pt p (q + 1) - ctr p₀ q₀)) p q =
    if p = p₀ ∧ q = q₀ then 2 * Real.pi else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have n : ∀ x y : ℂ, x ≠ 0 → y = I * x → ang x y = Real.pi / 2 := fun x y hx h => by rw [ang, h, mul_div_cancel_right₀ _ hx, arg_I]
    have n' : ∀ x y : ℂ, x ≠ 0 → y = -I * x → ang x y = -(Real.pi / 2) := fun x y hx h => by rw [ang, h, mul_div_cancel_right₀ _ hx, arg_neg_I]
    unfold curl
    simp only
    rw [n _ _ (pt_ne_ctr _ _ _ _), n _ _ (pt_ne_ctr _ _ _ _), n' _ _ (pt_ne_ctr _ _ _ _), n' _ _ (pt_ne_ctr _ _ _ _)]
    · ring
    all_goals
      apply Complex.ext <;> (simp [pt, ctr]; try ring)
  · obtain ⟨P, hP⟩ : ∃ P : ℤ, P = (p : ℤ) - p₀ := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = (q : ℤ) - q₀ := ⟨_, rfl⟩
    have hP' : (p : ℝ) = P + p₀ := by have : (P : ℝ) = (p : ℝ) - p₀ := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hP
                                      linarith
    have hQ' : (q : ℝ) = Q + q₀ := by have : (Q : ℝ) = (q : ℝ) - q₀ := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hQ
                                      linarith
    have hne : 0 < P ^ 2 + Q ^ 2 := by
      by_contra c
      have h1 : P = 0 := by nlinarith [sq_nonneg P, sq_nonneg Q]
      have h2 : Q = 0 := by nlinarith [sq_nonneg P, sq_nonneg Q]
      exact h ⟨by omega, by omega⟩
    have i1 : ∀ k : ℤ, 0 ≤ k ^ 2 - k := fun k => by
      rcases le_or_gt k 0 with h | h <;> nlinarith
    have i2 : ∀ k : ℤ, 0 ≤ k ^ 2 + k := fun k => by have := i1 (-k); nlinarith
    have b1 : (0 : ℝ) ≤ P ^ 2 + (Q ^ 2 - Q) := by exact_mod_cast add_nonneg (sq_nonneg P) (i1 Q)
    have b2 : (0 : ℝ) ≤ (P ^ 2 + P) + Q ^ 2 := by exact_mod_cast add_nonneg (i2 P) (sq_nonneg Q)
    have b3 : (0 : ℝ) ≤ P ^ 2 + (Q ^ 2 + Q) := by exact_mod_cast add_nonneg (sq_nonneg P) (i2 Q)
    have b4 : (0 : ℝ) ≤ (P ^ 2 - P) + Q ^ 2 := by exact_mod_cast add_nonneg (i1 P) (sq_nonneg Q)
    have b5 : (0 : ℝ) < P ^ 2 + Q ^ 2 := by exact_mod_cast hne
    set A := pt p q - ctr p₀ q₀ with hA
    set B := pt (p + 1) q - ctr p₀ q₀ with hB
    set C := pt (p + 1) (q + 1) - ctr p₀ q₀ with hC
    set E := pt p (q + 1) - ctr p₀ q₀ with hE
    have nA : A ≠ 0 := pt_ne_ctr _ _ _ _
    have nB : B ≠ 0 := pt_ne_ctr _ _ _ _
    have nC : C ≠ 0 := pt_ne_ctr _ _ _ _
    have nE : E ≠ 0 := pt_ne_ctr _ _ _ _
    have e1 : B.re * A.re + B.im * A.im = P ^ 2 + (Q ^ 2 - Q) := by
      simp only [hA, hB, pt, ctr, sub_re, sub_im]; push_cast; rw [hP', hQ']; ring
    have e2 : C.re * B.re + C.im * B.im = (P ^ 2 + P) + Q ^ 2 := by
      simp only [hC, hB, pt, ctr, sub_re, sub_im]; push_cast; rw [hP', hQ']; ring
    have e3 : C.re * E.re + C.im * E.im = P ^ 2 + (Q ^ 2 + Q) := by
      simp only [hC, hE, pt, ctr, sub_re, sub_im]; push_cast; rw [hP', hQ']; ring
    have e4 : E.re * A.re + E.im * A.im = (P ^ 2 - P) + Q ^ 2 := by
      simp only [hA, hE, pt, ctr, sub_re, sub_im]; push_cast; rw [hP', hQ']; ring
    have c1 := abs_arg_le_pi_div_two_iff.2 (re_div_nonneg (e1 ▸ b1))
    have c2 := abs_arg_le_pi_div_two_iff.2 (re_div_nonneg (e2 ▸ b2))
    have c3 := abs_arg_le_pi_div_two_iff.2 (re_div_nonneg (e3 ▸ b3))
    have c4 := abs_arg_le_pi_div_two_iff.2 (re_div_nonneg (e4 ▸ b4))
    show ang A B + ang B C - ang E C - ang A E = 0
    refine zero_of_angle ?_ ?_
    · simp only [Real.Angle.coe_add, Real.Angle.coe_sub]
      rw [ang_coe nA nB, ang_coe nB nC, ang_coe nE nC, ang_coe nA nE]; abel
    · have lt : |ang A B| < Real.pi / 2 ∨ |ang B C| < Real.pi / 2 ∨ |ang E C| < Real.pi / 2 ∨ |ang A E| < Real.pi / 2 := by
        by_contra! hh
        have k1 : (P : ℝ) ^ 2 + (Q ^ 2 - Q) ≤ 0 := by
          by_contra k
          exact absurd (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos nA (by rw [e1]; exact not_le.1 k)))) (not_lt.2 hh.1)
        have k2 : (P ^ 2 + P : ℝ) + Q ^ 2 ≤ 0 := by
          by_contra k
          exact absurd (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos nB (by rw [e2]; exact not_le.1 k)))) (not_lt.2 hh.2.1)
        have k3 : (P : ℝ) ^ 2 + (Q ^ 2 + Q) ≤ 0 := by
          by_contra k
          exact absurd (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos nE (by rw [e3]; exact not_le.1 k)))) (not_lt.2 hh.2.2.1)
        linarith
      have c1' : |ang A B| ≤ Real.pi / 2 := c1
      have c2' : |ang B C| ≤ Real.pi / 2 := c2
      have c3' : |ang E C| ≤ Real.pi / 2 := c3
      have c4' : |ang A E| ≤ Real.pi / 2 := c4
      have t : |ang A B + ang B C - ang E C - ang A E| ≤ |ang A B| + |ang B C| + |ang E C| + |ang A E| := by
        linarith [abs_sub (ang A B + ang B C - ang E C) (ang A E), abs_sub (ang A B + ang B C) (ang E C), abs_add_le (ang A B) (ang B C)]
      rcases lt with l | l | l | l <;> linarith

/-- The sum of a field of nonzero numbers along a walk near a chain `ξ` is the sum along the chain. -/
lemma walk_sum {G : ℕ → ℕ → ℂ} {ξ : ℕ → ℂ} {a b : ℕ → ℕ} {N : ℕ} (nG : ∀ p q, G p q ≠ 0) (nξ : ∀ i, ξ i ≠ 0) (sa : ∀ i < N, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1)
    (sb : ∀ i < N, b (i + 1) ≤ b i + 1 ∧ b i ≤ b (i + 1) + 1) (ca : a N = a 0) (cb : b N = b 0) (cξ : ξ N = ξ 0) (k1 : ∀ i < N, |ang (ξ i) (ξ (i + 1))| ≤ 1) (k2 : ∀ i ≤ N, |ang (ξ i) (G (a i) (b i))| ≤ 1)
    (k3 : ∀ i < N, |ang (G (a i) (b i)) (G (a (i + 1)) (b i))| ≤ 1 ∧ |ang (G (a (i + 1)) (b i)) (G (a i) (b i))| ≤ 1)
    (k4 : ∀ i < N, |ang (G (a (i + 1)) (b i)) (G (a (i + 1)) (b (i + 1)))| ≤ 1 ∧ |ang (G (a (i + 1)) (b (i + 1))) (G (a (i + 1)) (b i))| ≤ 1) :
    ∑ i ∈ Finset.range N, (hs (fun p q => ang (G p q) (G (p + 1) q)) (a i) (a (i + 1)) (b i) + vs (fun p q => ang (G p q) (G p (q + 1))) (a (i + 1)) (b i) (b (i + 1))) =
      ∑ i ∈ Finset.range N, ang (ξ i) (ξ (i + 1)) := by
  have h : ∀ i ∈ Finset.range N, hs (fun p q => ang (G p q) (G (p + 1) q)) (a i) (a (i + 1)) (b i) + vs (fun p q => ang (G p q) (G p (q + 1))) (a (i + 1)) (b i) (b (i + 1)) =
      ang (ξ i) (ξ (i + 1)) + (ang (ξ (i + 1)) (G (a (i + 1)) (b (i + 1))) - ang (ξ i) (G (a i) (b i))) := fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [hs_ang (sa i hi).1 (sa i hi).2 (nG _ _) (nG _ _) (k3 i hi).1 (k3 i hi).2, vs_ang (sb i hi).1 (sb i hi).2 (nG _ _) (nG _ _) (k4 i hi).1 (k4 i hi).2,
      detour (nξ i) (nξ (i + 1)) (nG _ _) (nG _ _) (nG _ _) (k1 i hi) (k2 i hi.le) (k3 i hi).1 (k4 i hi).1 (k2 (i + 1) hi)]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_range_sub (fun i => ang (ξ i) (G (a i) (b i))), ca, cb, cξ, sub_self, add_zero]

lemma floor_step {x y : ℝ} (h : |y - x| ≤ 1 / 2) : ⌊y⌋₊ ≤ ⌊x⌋₊ + 1 := by
  have h1 := Nat.lt_floor_add_one x
  have h2 := (abs_le.1 h).2
  rcases le_or_gt y 0 with c | c
  · rw [Nat.floor_of_nonpos c]; omega
  · refine Nat.lt_succ_iff.1 ((Nat.floor_lt c.le).2 ?_)
    push_cast; linarith

/-- **The theorem on closed chains, mesh `1`.** -/
lemma chain_unit {X x : ℕ → ℂ} {N M : ℕ} (h0 : ∀ i, 0 ≤ (X i).re ∧ 0 ≤ (X i).im) (hM : ∀ i ≤ N, (X i).re ≤ M ∧ (X i).im ≤ M) (cX : X N = X 0) (nx : ∀ i, x i ≠ 0) (cx : x N = x 0)
    (step : ∀ i < N, ‖X (i + 1) - X i‖ ≤ 1 / 2) (hF : ∀ i ≤ N, ∀ j ≤ N, ‖X i - X j‖ ≤ 25 → |ang (x i) (x j)| ≤ 1)
    (hw : ∀ z, (∀ i ≤ N, 11 ≤ ‖X i - z‖) → ∑ i ∈ Finset.range N, ang (X i - z) (X (i + 1) - z) = 0) : ∑ i ∈ Finset.range N, ang (x i) (x (i + 1)) = 0 := by
  classical
  let a : ℕ → ℕ := fun i => ⌊(X i).re⌋₊
  let b : ℕ → ℕ := fun i => ⌊(X i).im⌋₊
  have ca : a N = a 0 := by simp only [a, cX]
  have cb : b N = b 0 := by simp only [b, cX]
  have sre : ∀ i < N, |(X (i + 1)).re - (X i).re| ≤ 1 / 2 := fun i hi => by rw [← sub_re]; exact (abs_re_le_norm _).trans (step i hi)
  have sim : ∀ i < N, |(X (i + 1)).im - (X i).im| ≤ 1 / 2 := fun i hi => by rw [← sub_im]; exact (abs_im_le_norm _).trans (step i hi)
  have sa : ∀ i < N, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1 := fun i hi => ⟨floor_step (sre i hi), floor_step (by rw [abs_sub_comm]; exact sre i hi)⟩
  have sb : ∀ i < N, b (i + 1) ≤ b i + 1 ∧ b i ≤ b (i + 1) + 1 := fun i hi => ⟨floor_step (sim i hi), floor_step (by rw [abs_sub_comm]; exact sim i hi)⟩
  have ha : ∀ i ≤ N, a i ≤ M := fun i hi => Nat.floor_le_of_le (hM i hi).1
  have hb : ∀ i ≤ N, b i ≤ M := fun i hi => Nat.floor_le_of_le (hM i hi).2
  -- distances of the lattice points used
  have ar : ∀ i, |(a i : ℝ) - (X i).re| ≤ 1 := fun i => abs_le.2 ⟨by linarith [Nat.lt_floor_add_one (X i).re], by linarith [Nat.floor_le (h0 i).1]⟩
  have br : ∀ i, |(b i : ℝ) - (X i).im| ≤ 1 := fun i => abs_le.2 ⟨by linarith [Nat.lt_floor_add_one (X i).im], by linarith [Nat.floor_le (h0 i).2]⟩
  have dV : ∀ i, ‖X i - pt (a i) (b i)‖ ≤ 2 := fun i => by
    rw [norm_sub_rev]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im]; exact (add_le_add (ar i) (br i)).trans (by norm_num)
  have dm : ∀ i < N, ‖X i - pt (a (i + 1)) (b i)‖ ≤ 3 := fun i hi => by
    rw [norm_sub_rev]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im]
    have := abs_sub_le (a (i + 1) : ℝ) (X (i + 1)).re (X i).re
    show |(a (i + 1) : ℝ) - (X i).re| + |(b i : ℝ) - (X i).im| ≤ 3
    linarith [ar (i + 1), br i, sre i hi]
  have eh : ∀ p p' q : ℕ, p' ≤ p + 1 → p ≤ p' + 1 → ‖pt p q - pt p' q‖ ≤ 1 := fun p p' q h h' => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (p' : ℝ) ≤ p + 1 := by exact_mod_cast h
    have e2 : (p : ℝ) ≤ p' + 1 := by exact_mod_cast h'
    rw [sub_re, sub_im]; simp only [pt, sub_self, abs_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ev : ∀ p q q' : ℕ, q' ≤ q + 1 → q ≤ q' + 1 → ‖pt p q - pt p q'‖ ≤ 1 := fun p q q' h h' => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (q' : ℝ) ≤ q + 1 := by exact_mod_cast h
    have e2 : (q : ℝ) ≤ q' + 1 := by exact_mod_cast h'
    rw [sub_re, sub_im]; simp only [pt, sub_self, abs_zero, zero_add]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the field on the lattice points near the chain
  let nr : ℕ → ℕ → Prop := fun p q => ∃ i ≤ N, ‖X i - pt p q‖ ≤ 12
  let F : ℕ → ℕ → ℂ := fun p q => if h : nr p q then x h.choose else 1
  have hFn : ∀ p q, nr p q → ∃ i ≤ N, ‖X i - pt p q‖ ≤ 12 ∧ F p q = x i := fun p q h => ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dite_eq_left h⟩
  have nF : ∀ p q, F p q ≠ 0 := fun p q => by
    by_cases h : nr p q
    · obtain ⟨i, -, -, e⟩ := hFn p q h
      rw [e]; exact nx i
    · simp only [F, dite_eq_right h]; exact one_ne_zero
  have FF : ∀ p q p' q', nr p q → nr p' q' → ‖pt p q - pt p' q'‖ ≤ 1 → |ang (F p q) (F p' q')| ≤ 1 := fun p q p' q' h h' d => by
    obtain ⟨i, hi, di, ei⟩ := hFn p q h
    obtain ⟨j, hj, dj, ej⟩ := hFn p' q' h'
    rw [ei, ej]
    refine hF i hi j hj ?_
    rw [show X i - X j = (X i - pt p q) + (pt p q - pt p' q') - (X j - pt p' q') by ring]
    linarith [norm_sub_le ((X i - pt p q) + (pt p q - pt p' q')) (X j - pt p' q'), norm_add_le (X i - pt p q) (pt p q - pt p' q')]
  have xF : ∀ i ≤ N, ∀ p q, nr p q → ‖X i - pt p q‖ ≤ 2 → |ang (x i) (F p q)| ≤ 1 := fun i hi p q h d => by
    obtain ⟨j, hj, dj, ej⟩ := hFn p q h
    rw [ej]
    refine hF i hi j hj ?_
    rw [show X i - X j = (X i - pt p q) - (X j - pt p q) by ring]
    linarith [norm_sub_le (X i - pt p q) (X j - pt p q)]
  have nV : ∀ i ≤ N, nr (a i) (b i) := fun i hi => ⟨i, hi, (dV i).trans (by norm_num)⟩
  have nm : ∀ i < N, nr (a (i + 1)) (b i) := fun i hi => ⟨i, hi.le, (dm i hi).trans (by norm_num)⟩
  have W := walk_sum (G := F) (ξ := x) nF nx sa sb ca cb cx (fun i hi => hF i hi.le (i + 1) hi (by rw [norm_sub_rev]; exact (step i hi).trans (by norm_num))) (fun i hi => xF i hi _ _ (nV i hi) (dV i))
    (fun i hi => ⟨FF _ _ _ _ (nV i hi.le) (nm i hi) (eh _ _ _ (sa i hi).1 (sa i hi).2), FF _ _ _ _ (nm i hi) (nV i hi.le) (eh _ _ _ (sa i hi).2 (sa i hi).1)⟩)
    (fun i hi => ⟨FF _ _ _ _ (nm i hi) (nV (i + 1) hi) (ev _ _ _ (sb i hi).1 (sb i hi).2), FF _ _ _ _ (nV (i + 1) hi) (nm i hi) (ev _ _ _ (sb i hi).2 (sb i hi).1)⟩)
  rw [← W, lattice_stokes _ _ ha hb sa sb ca cb, neg_eq_zero]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  by_cases hc : ∀ i ≤ N, 11 ≤ ‖X i - ctr p q‖
  · -- the chain does not wind about the centre of the cell: multiplicity 0
    have g1 : ∀ i ≤ N, ∀ s t, ‖X i - pt s t‖ ≤ 3 → 8 ≤ ‖pt s t - ctr p q‖ := fun i hi s t h => by
      have := norm_sub_norm_le (X i - ctr p q) (X i - pt s t)
      rw [show X i - ctr p q - (X i - pt s t) = pt s t - ctr p q by ring] at this
      linarith [hc i hi]
    -- only the values at the times `≤ N` matter
    let ξ : ℕ → ℂ := fun i => if i ≤ N then X i - ctr p q else 1
    have eξ : ∀ i ≤ N, ξ i = X i - ctr p q := fun i hi => ite_eq_left hi
    have nξ : ∀ i, ξ i ≠ 0 := fun i => by
      by_cases hi : i ≤ N
      · rw [eξ i hi]; intro h; have := hc i hi; rw [h, norm_zero] at this; linarith
      · simp only [ξ, ite_eq_right hi]; exact one_ne_zero
    have nG : ∀ s t, pt s t - ctr p q ≠ 0 := fun s t => pt_ne_ctr s t p q
    have GG : ∀ s t s' t', 8 ≤ ‖pt s t - ctr p q‖ → ‖pt s' t' - pt s t‖ ≤ 1 → |ang (pt s t - ctr p q) (pt s' t' - ctr p q)| ≤ 1 := fun s t s' t' h h' =>
      ang_small (nG _ _) (by rw [show pt s' t' - ctr p q - (pt s t - ctr p q) = pt s' t' - pt s t by ring]; linarith)
    have dm' : ∀ i < N, 8 ≤ ‖pt (a (i + 1)) (b i) - ctr p q‖ := fun i hi => g1 i hi.le _ _ (dm i hi)
    have dV' : ∀ i ≤ N, 8 ≤ ‖pt (a i) (b i) - ctr p q‖ := fun i hi => g1 i hi _ _ ((dV i).trans (by norm_num))
    have W' := walk_sum (G := fun s t => pt s t - ctr p q) (ξ := ξ) nG nξ sa sb ca cb (by rw [eξ N le_rfl, eξ 0 (Nat.zero_le _), cX])
      (fun i hi => by
        rw [eξ i hi.le, eξ (i + 1) hi]
        refine ang_small (by rw [← eξ i hi.le]; exact nξ i) ?_
        rw [show X (i + 1) - ctr p q - (X i - ctr p q) = X (i + 1) - X i by ring]; linarith [step i hi, hc i hi.le])
      (fun i hi => by
        rw [eξ i hi]
        refine ang_small (by rw [← eξ i hi]; exact nξ i) ?_
        rw [show pt (a i) (b i) - ctr p q - (X i - ctr p q) = -(X i - pt (a i) (b i)) by ring, norm_neg]; linarith [dV i, hc i hi])
      (fun i hi => ⟨GG _ _ _ _ (dV' i hi.le) (eh _ _ _ (sa i hi).2 (sa i hi).1), GG _ _ _ _ (dm' i hi) (eh _ _ _ (sa i hi).1 (sa i hi).2)⟩)
      (fun i hi => ⟨GG _ _ _ _ (dm' i hi) (ev _ _ _ (sb i hi).2 (sb i hi).1), GG _ _ _ _ (dV' (i + 1) hi) (ev _ _ _ (sb i hi).1 (sb i hi).2)⟩)
    have Z : ∑ i ∈ Finset.range N, ang (ξ i) (ξ (i + 1)) = 0 := by
      rw [← hw _ hc]
      exact Finset.sum_congr rfl fun i hi => by have hi := Finset.mem_range.1 hi; rw [eξ i hi.le, eξ (i + 1) hi]
    rw [Z, lattice_stokes _ _ ha hb sa sb ca cb, neg_eq_zero] at W'
    rw [Finset.sum_eq_single_of_mem p hp (fun p' _ h => Finset.sum_eq_zero fun q' _ => by rw [curl_ctr, ite_eq_right (fun e => h e.1), mul_zero]),
      Finset.sum_eq_single_of_mem q hq (fun q' _ h => by rw [curl_ctr, ite_eq_right (fun e => h e.2), mul_zero]), curl_ctr, ite_eq_left ⟨rfl, rfl⟩] at W'
    rw [(mul_eq_zero.1 W').resolve_right Real.two_pi_pos.ne', zero_mul]
  · -- the cell is near the chain: curl 0
    push Not at hc
    obtain ⟨i, hi, hd⟩ := hc
    have cn : ∀ s t : ℕ, p ≤ s → s ≤ p + 1 → q ≤ t → t ≤ q + 1 → nr s t := fun s t h1 h2 h3 h4 => by
      refine ⟨i, hi, ?_⟩
      have e : ‖ctr p q - pt s t‖ ≤ 1 := by
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        have e1 : (p : ℝ) ≤ s := by exact_mod_cast h1
        have e2 : (s : ℝ) ≤ p + 1 := by exact_mod_cast h2
        have e3 : (q : ℝ) ≤ t := by exact_mod_cast h3
        have e4 : (t : ℝ) ≤ q + 1 := by exact_mod_cast h4
        rw [sub_re, sub_im]; simp only [pt, ctr]
        have a1 : |(p + 1 / 2 : ℝ) - s| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        have a2 : |(q + 1 / 2 : ℝ) - t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      rw [show X i - pt s t = (X i - ctr p q) + (ctr p q - pt s t) by ring]
      linarith [norm_add_le (X i - ctr p q) (ctr p q - pt s t)]
    have n1 := cn p q le_rfl (by omega) le_rfl (by omega)
    have n2 := cn (p + 1) q (by omega) le_rfl le_rfl (by omega)
    have n3 := cn (p + 1) (q + 1) (by omega) le_rfl (by omega) le_rfl
    have n4 := cn p (q + 1) le_rfl (by omega) (by omega) le_rfl
    have c1 := abs_le.1 (FF _ _ _ _ n1 n2 (eh _ _ _ (by omega) (by omega)))
    have c2 := abs_le.1 (FF _ _ _ _ n2 n3 (ev _ _ _ (by omega) (by omega)))
    have c3 := abs_le.1 (FF _ _ _ _ n4 n3 (eh _ _ _ (by omega) (by omega)))
    have c4 := abs_le.1 (FF _ _ _ _ n1 n4 (ev _ _ _ (by omega) (by omega)))
    have : curl (fun p q => ang (F p q) (F (p + 1) q)) (fun p q => ang (F p q) (F p (q + 1))) p q = 0 := by
      refine zero_of_angle ?_ ?_
      · simp only [curl, Real.Angle.coe_add, Real.Angle.coe_sub]
        rw [ang_coe (nF _ _) (nF _ _), ang_coe (nF _ _) (nF _ _), ang_coe (nF _ _) (nF _ _), ang_coe (nF _ _) (nF _ _)]; abel
      · rw [curl, abs_lt]; constructor <;> linarith [Real.pi_gt_three, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
    rw [this, mul_zero]

/-- **CLOSED CHAINS WITHOUT WINDING (discrete form).** Let `P_0, …, P_N = P_0` be points with small steps and `x_0, …, x_N = x_0` nonzero numbers attached to them,
such that points at distance `≤ (5/2)δ` have numbers at an angle `≤ 1`. If the chain does not wind about any point at distance `≥ δ` from all `P_i`, then the numbers `x_i` do not wind about `0`. -/
theorem chain {P x : ℕ → ℂ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (cP : P N = P 0) (nx : ∀ i, x i ≠ 0) (cx : x N = x 0) (step : ∀ i < N, ‖P (i + 1) - P i‖ ≤ δ / 22)
    (hF : ∀ i ≤ N, ∀ j ≤ N, ‖P i - P j‖ ≤ 5 / 2 * δ → |ang (x i) (x j)| ≤ 1) (hw : ∀ z, (∀ i ≤ N, δ ≤ ‖P i - z‖) → ∑ i ∈ Finset.range N, ang (P i - z) (P (i + 1) - z) = 0) :
    ∑ i ∈ Finset.range N, ang (x i) (x (i + 1)) = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i ≤ N, ‖P i‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((Finset.range (N + 1)).image fun i => ‖P i‖).bddAbove
    exact ⟨B, fun i hi => hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  set h : ℝ := δ / 11 with hh
  have h0 : 0 < h := by positivity
  let o : ℂ := ⟨-B, -B⟩
  -- the scaled chain, constant after time `N`
  let X : ℕ → ℂ := fun i => (P (min i N) - o) / (h : ℂ)
  have eX : ∀ i ≤ N, X i = (P i - o) / (h : ℂ) := fun i hi => by simp only [X, min_eq_left hi]
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have dX : ∀ i ≤ N, ∀ j ≤ N, ‖X i - X j‖ = ‖P i - P j‖ / h := fun i hi j hj => by
    rw [eX i hi, eX j hj, ← sub_div, norm_div, norm_real, Real.norm_of_nonneg h0.le]; congr 2; ring
  have cre : ∀ i, (X i).re = ((P (min i N)).re + B) / h ∧ (X i).im = ((P (min i N)).im + B) / h := fun i => by
    simp only [X, o]
    rw [div_ofReal_re, div_ofReal_im]; simp
  have bd : ∀ i, |(P (min i N)).re| ≤ B ∧ |(P (min i N)).im| ≤ B := fun i => ⟨(abs_re_le_norm _).trans (hB _ (min_le_right _ _)), (abs_im_le_norm _).trans (hB _ (min_le_right _ _))⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * B / h)
  refine chain_unit (X := X) (x := x) (N := N) (M := M) (fun i => ?_) (fun i _ => ?_) (by rw [eX N le_rfl, eX 0 (Nat.zero_le _), cP]) nx cx (fun i hi => ?_) (fun i hi j hj hij => ?_) (fun z hz => ?_)
  · rw [(cre i).1, (cre i).2]
    exact ⟨div_nonneg (by linarith [(abs_le.1 (bd i).1).1]) h0.le, div_nonneg (by linarith [(abs_le.1 (bd i).2).1]) h0.le⟩
  · rw [(cre i).1, (cre i).2]
    exact ⟨(div_le_div_of_nonneg_right (by linarith [(abs_le.1 (bd i).1).2]) h0.le).trans hM, (div_le_div_of_nonneg_right (by linarith [(abs_le.1 (bd i).2).2]) h0.le).trans hM⟩
  · rw [dX _ hi _ hi.le, div_le_iff₀ h0]; linarith [step i hi]
  · rw [dX i hi j hj, div_le_iff₀ h0] at hij
    exact hF i hi j hj (by linarith)
  · have e : ∀ i ≤ N, X i - z = (P i - (o + h * z)) / (h : ℂ) := fun i hi => by rw [eX i hi]; field_simp; ring
    rw [← hw (o + h * z) fun i hi => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [e i hi.le, e (i + 1) hi, ang, ang, div_div_div_cancel_right₀ hc]
    · have := hz i hi
      rw [e i hi, norm_div, norm_real, Real.norm_of_nonneg h0.le, le_div_iff₀ h0] at this
      linarith

/-! ## The winding number of a loop, the area bound, and the turning along an arc with close ends -/

open Gap.Loops (IsLiftI exists_liftI lift_diff delta delta_eq delta_eq_wind wind wind_eq_of affI affI_val affI_zero affI_one cat cat_zero cat_one)
open MeasureTheory

local notation "𝕀" => unitInterval

/-- Along a short piece the lift changes by the angle seen from `z`. -/
lemma lift_step {γ : C(𝕀, ℂ)} {z : ℂ} {L : 𝕀 → ℂ} (hL : IsLiftI γ z L) (s t : 𝕀) (h : ∀ u, ‖γ (affI s t u) - γ s‖ < ‖γ s - z‖) : (L t - L s).im = ang (γ s - z) (γ t - z) := by
  have n : γ s - z ≠ 0 := sub_ne_zero.2 (hL.ne s)
  have sl : ∀ u, (γ (affI s t u) - z) / (γ s - z) ∈ slitPlane := fun u => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have e : (γ (affI s t u) - z) / (γ s - z) = 1 + (γ (affI s t u) - γ s) / (γ s - z) := by field_simp; ring
    have : ‖(γ (affI s t u) - γ s) / (γ s - z)‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 n)]; exact h u
    rw [e, add_re, one_re]
    linarith [(abs_lt.1 ((abs_re_le_norm _).trans_lt this)).1]
  have h1 : IsLiftI (γ.comp (affI s t)) z (L ∘ affI s t) := hL.comp _
  have h2 : IsLiftI (γ.comp (affI s t)) z (fun u => log ((γ (affI s t u) - z) / (γ s - z)) + L s) := by
    refine ⟨(Continuous.clog (by fun_prop) sl).add continuous_const, fun u => ?_⟩
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (sl u)), hL.2, div_mul_cancel₀ _ n]; rfl
  have := lift_diff h1 h2 0 1
  simp only [Function.comp_apply, affI_zero, affI_one, div_self n, log_one] at this
  rw [this]; simp [ang, log_im]

/-- **The sum of the angles along a fine chain on a loop is `2π` times the winding number.** -/
lemma wind_sum {γ : C(𝕀, ℂ)} (hl : γ 0 = γ 1) {z : ℂ} (hz : ∀ t, γ t ≠ z) {N : ℕ} {τ : ℕ → 𝕀} (h0 : τ 0 = 0) (h1 : τ N = 1) (h : ∀ i < N, ∀ u, ‖γ (affI (τ i) (τ (i + 1)) u) - γ (τ i)‖ < ‖γ (τ i) - z‖) :
    ∑ i ∈ Finset.range N, ang (γ (τ i) - z) (γ (τ (i + 1)) - z) = 2 * Real.pi * wind γ z := by
  obtain ⟨L, hL⟩ := exists_liftI hz
  rw [Finset.sum_congr rfl fun i hi => (lift_step hL (τ i) (τ (i + 1)) (h i (Finset.mem_range.1 hi))).symm]
  simp only [sub_im]
  rw [Finset.sum_range_sub (fun i => (L (τ i)).im), h0, h1, ← sub_im, ← delta_eq hL, delta_eq_wind hl]
  simp; ring

/-- The winding number is constant on a disc that the loop does not meet. -/
lemma wind_const {γ : C(𝕀, ℂ)} (hl : γ 0 = γ 1) {z z' : ℂ} {δ : ℝ} (hz : ∀ t, δ ≤ ‖γ t - z‖) (h : ‖z' - z‖ < δ) : wind γ z' = wind γ z := by
  have n : ∀ t, γ t - z ≠ 0 := fun t => norm_pos_iff.1 (((norm_nonneg _).trans_lt h).trans_le (hz t))
  obtain ⟨L, hL⟩ := exists_liftI fun t => sub_ne_zero.1 (n t)
  have sl : ∀ t, (γ t - z') / (γ t - z) ∈ slitPlane := fun t => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have e : (γ t - z') / (γ t - z) = 1 - (z' - z) / (γ t - z) := by have := n t; field_simp; ring
    have : ‖(z' - z) / (γ t - z)‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 (n t))]; exact h.trans_le (hz t)
    rw [e, sub_re, one_re]
    linarith [(abs_lt.1 ((abs_re_le_norm _).trans_lt this)).2]
  have h2 : IsLiftI γ z' (fun t => L t + log ((γ t - z') / (γ t - z))) := by
    refine ⟨hL.1.add (Continuous.clog (Continuous.div (by fun_prop) (by fun_prop) n) sl), fun t => ?_⟩
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (sl t)), hL.2, mul_div_cancel₀ _ (n t)]
  refine wind_eq_of ?_
  rw [delta_eq h2, ← delta_eq_wind hl, delta_eq hL, hl]; ring

/-- `∫_ℂ |w| dA` for the winding number `w` of a loop. -/
noncomputable def windArea (γ : C(𝕀, ℂ)) : ENNReal := ∫⁻ z, ‖(wind γ z : ℝ)‖ₑ

/-- **From the area bound to the hypothesis on the winding number:** if `∫|w| < πδ²`, the loop does not wind about any point at distance `≥ δ` from it. -/
theorem wind_zero_of_area {γ : C(𝕀, ℂ)} (hl : γ 0 = γ 1) {δ : ℝ} (hδ : 0 < δ) (hA : windArea γ < ENNReal.ofReal (Real.pi * δ ^ 2)) {z : ℂ} (hz : ∀ t, δ ≤ ‖γ t - z‖) : wind γ z = 0 := by
  by_contra h
  refine absurd hA (not_lt.2 ?_)
  calc ENNReal.ofReal (Real.pi * δ ^ 2) = volume (Metric.ball z δ) := by
        rw [Complex.volume_ball, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hδ.le]
        congr 1
        exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi))
    _ = ∫⁻ _ in Metric.ball z δ, 1 := by simp
    _ ≤ ∫⁻ z' in Metric.ball z δ, ‖(wind γ z' : ℝ)‖ₑ := by
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z' hz' => ?_
        rw [wind_const hl hz (by rwa [← dist_eq_norm]), ← ofReal_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs h
    _ ≤ windArea γ := setLIntegral_le_lintegral _ _

/-- The segment from `A` to `B`. -/
noncomputable def seg (A B : ℂ) : C(𝕀, ℂ) := ⟨fun t => (1 - ((t : ℝ) : ℂ)) * A + ((t : ℝ) : ℂ) * B, by fun_prop⟩

/-- The loop "along `β`, then back to its start on the segment". -/
noncomputable def back (β : C(𝕀, ℂ)) : C(𝕀, ℂ) := cat β (seg (β 1) (β 0)) (by simp [seg])

lemma back_loop (β : C(𝕀, ℂ)) : back β 0 = back β 1 := by rw [back, cat_zero, cat_one]; simp [seg]

lemma back_first (β : C(𝕀, ℂ)) {t u : 𝕀} (h : (u : ℝ) = 2 * t) : back β t = β u := by
  rcases Gap.Loops.cat_cases β (seg (β 1) (β 0)) (by simp [seg]) t with ⟨v, hv, -, e⟩ | ⟨v, hv, h', -⟩
  · rw [back, e, show v = u from Subtype.ext (hv.trans h.symm)]
  · linarith [u.2.2]

lemma back_second (β : C(𝕀, ℂ)) {t : 𝕀} (h : 1 / 2 ≤ (t : ℝ)) : ‖back β t - β 1‖ ≤ ‖β 1 - β 0‖ := by
  rcases Gap.Loops.cat_cases β (seg (β 1) (β 0)) (by simp [seg]) t with ⟨v, hv, h', e⟩ | ⟨v, hv, -, e⟩
  · rw [back, e, show v = 1 from Subtype.ext (by rw [hv, show (t : ℝ) = 1 / 2 by linarith]; norm_num)]; simp
  · rw [back, e, show seg (β 1) (β 0) v - β 1 = ((v : ℝ) : ℂ) * (β 0 - β 1) by simp only [seg, ContinuousMap.coe_mk]; ring, norm_mul, norm_real, Real.norm_of_nonneg v.2.1, norm_sub_rev (β 0)]
    exact mul_le_of_le_one_left (norm_nonneg _) v.2.2

lemma ang_exp (x y : ℝ) (h : |y - x| < Real.pi) : ang (exp (x * I)) (exp (y * I)) = y - x := by
  rw [ang, ← Complex.exp_sub, show (y : ℂ) * I - x * I = ((y - x : ℝ) : ℂ) * I by push_cast; ring, arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]

/-- A closed chain on a loop `γ`: times `τ`, numbers `x`, fine steps, and close numbers at close points. -/
structure FineChain (γ : C(𝕀, ℂ)) (τ : ℕ → 𝕀) (x : ℕ → ℂ) (N : ℕ) (δ : ℝ) : Prop where
  first : τ 0 = 0
  last : τ N = 1
  ne : ∀ i, x i ≠ 0
  closed : x N = x 0
  fine : ∀ i < N, ∀ u, ‖γ (affI (τ i) (τ (i + 1)) u) - γ (τ i)‖ < δ / 22
  dense : ∀ t, ∃ i ≤ N, ‖γ t - γ (τ i)‖ < δ / 22
  close : ∀ i ≤ N, ∀ j ≤ N, ‖γ (τ i) - γ (τ j)‖ ≤ 3 * δ → |ang (x i) (x j)| ≤ 1

/-- **A chain on the loop "`β`, then the segment back",** for an arc `β` with ends at distance `≤ δ` and a continuous angle `ψ` along `β` that at points of `β` at distance `≤ 5δ` differs by at most `1`, modulo `2π`. On the segment the angle
at the end of `β` is used. -/
theorem close_chain {β : C(𝕀, ℂ)} {ψ : 𝕀 → ℝ} (hψ : Continuous ψ) {δ : ℝ} (hδ : 0 < δ) (hend : ‖β 1 - β 0‖ ≤ δ) (hF : ∀ s t, ‖β s - β t‖ ≤ 5 * δ → |ang (exp (ψ s * I)) (exp (ψ t * I))| ≤ 1) :
    ∃ τ x N, FineChain (back β) τ x N δ ∧ ∑ i ∈ Finset.range N, ang (x i) (x (i + 1)) = ψ 1 - ψ 0 + ang (exp (ψ 1 * I)) (exp (ψ 0 * I)) := by
  -- a fine subdivision
  have u1 := CompactSpace.uniformContinuous_of_continuous (back β).continuous
  have u2 := CompactSpace.uniformContinuous_of_continuous hψ
  obtain ⟨d1, d1p, h1⟩ := Metric.uniformContinuous_iff.1 u1 (δ / 22) (by positivity)
  obtain ⟨d2, d2p, h2⟩ := Metric.uniformContinuous_iff.1 u2 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / min d1 d2)
  have dp : 0 < min d1 d2 := lt_min d1p d2p
  have n0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / min d1 d2).trans hn
  have n1 : 0 < n := by exact_mod_cast n0
  have hn' : 1 / (n : ℝ) < min d1 d2 := by rw [div_lt_iff₀ dp] at hn; rw [div_lt_iff₀ n0]; linarith
  -- times on the loop and places on `β`
  let τ : ℕ → 𝕀 := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (2 * n))
  let σ : ℕ → 𝕀 := fun i => if i ≤ n then projIcc 0 1 zero_le_one ((i : ℝ) / n) else if i < 2 * n then 1 else 0
  have eτ : ∀ i ≤ 2 * n, (τ i : ℝ) = i / (2 * n) := fun i hi => by
    have : (i : ℝ) ≤ 2 * n := by exact_mod_cast hi
    simp only [τ]; rw [projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one (by positivity)).2 this⟩]
  have eσ : ∀ i ≤ n, (σ i : ℝ) = i / n := fun i hi => by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    simp only [σ, ite_eq_left hi]; rw [projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one n0).2 this⟩]
  have τ0 : τ 0 = 0 := Subtype.ext (by rw [eτ 0 (by omega)]; simp)
  have τ1 : τ (2 * n) = 1 := Subtype.ext (by rw [eτ _ le_rfl]; push_cast; rw [div_self (by positivity)])
  have σ0 : σ 0 = 0 := Subtype.ext (by rw [eσ 0 (by omega)]; simp)
  have σ1 : σ n = 1 := Subtype.ext (by rw [eσ n le_rfl, div_self n0.ne']; rfl)
  have σ2 : σ (2 * n) = 0 := by simp only [σ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have σm : ∀ i, n ≤ i → i < 2 * n → σ i = 1 := fun i h h' => by
    rcases h.eq_or_lt with rfl | h
    · exact σ1
    · simp only [σ]; rw [ite_eq_right (by omega), ite_eq_left h']
  -- the point of the loop is within `δ` of the place on `β`
  have near : ∀ i ≤ 2 * n, ‖back β (τ i) - β (σ i)‖ ≤ δ := fun i hi => by
    rcases le_or_gt i n with h | h
    · rw [back_first β (u := σ i) (by rw [eσ i h, eτ i hi]; field_simp)]; simpa using hδ.le
    · rcases hi.eq_or_lt with rfl | h'
      · rw [τ1, σ2, ← back_loop, back, cat_zero]; simpa using hδ.le
      · rw [σm i h.le h']
        refine (back_second β ?_).trans hend
        have : (n : ℝ) ≤ i := by exact_mod_cast h.le
        rw [eτ i hi, le_div_iff₀ (by positivity)]; linarith
  have small : ∀ i < 2 * n, ∀ u, dist (affI (τ i) (τ (i + 1)) u) (τ i) < d1 := fun i hi u => by
    rw [Subtype.dist_eq, affI_val, eτ i hi.le, eτ (i + 1) hi, Real.dist_eq]
    have : (1 - (u : ℝ)) * (i / (2 * n)) + u * ((i + 1 : ℕ) / (2 * n)) - i / (2 * n) = u * (1 / (2 * n)) := by push_cast; ring
    rw [this, abs_of_nonneg (mul_nonneg u.2.1 (by positivity))]
    have a : (u : ℝ) * (1 / (2 * n)) ≤ 1 / (2 * n) := mul_le_of_le_one_left (by positivity) u.2.2
    have b : 1 / (2 * (n : ℝ)) ≤ 1 / n := one_div_le_one_div_of_le n0 (by linarith)
    exact (a.trans b).trans_lt (hn'.trans_le (min_le_left _ _))
  have small' : ∀ i < 2 * n, ∀ u, ‖back β (affI (τ i) (τ (i + 1)) u) - back β (τ i)‖ < δ / 22 := fun i hi u => by rw [← dist_eq_norm]; exact h1 (small i hi u)
  refine ⟨τ, fun i => exp (ψ (σ i) * I), 2 * n, ⟨τ0, τ1, fun i => Complex.exp_ne_zero _, by simp only [σ0, σ2], small', fun t => ?_, fun i hi j hj hij => hF _ _ ?_⟩, ?_⟩
  · have hle : ⌊(t : ℝ) * (2 * n)⌋₊ ≤ 2 * n := Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_left (by positivity) t.2.2)
    refine ⟨⌊(t : ℝ) * (2 * n)⌋₊, hle, ?_⟩
    rw [← dist_eq_norm]
    refine h1 ?_
    rw [Subtype.dist_eq, eτ _ hle, Real.dist_eq]
    have a := Nat.floor_le (mul_nonneg t.2.1 (by positivity : (0 : ℝ) ≤ 2 * n))
    have b := Nat.lt_floor_add_one ((t : ℝ) * (2 * n))
    have e : (t : ℝ) - ⌊(t : ℝ) * (2 * n)⌋₊ / (2 * n) = ((t : ℝ) * (2 * n) - ⌊(t : ℝ) * (2 * n)⌋₊) * (1 / (2 * n)) := by field_simp
    rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    have c : ((t : ℝ) * (2 * n) - ⌊(t : ℝ) * (2 * n)⌋₊) * (1 / (2 * n)) ≤ 1 * (1 / (2 * n)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have d : 1 / (2 * (n : ℝ)) ≤ 1 / n := one_div_le_one_div_of_le n0 (by linarith)
    linarith [hn'.trans_le (min_le_left d1 d2)]
  · have a := near i hi
    have b := near j hj
    rw [show β (σ i) - β (σ j) = (back β (τ i) - back β (τ j)) - (back β (τ i) - β (σ i)) + (back β (τ j) - β (σ j)) by ring]
    linarith [norm_add_le ((back β (τ i) - back β (τ j)) - (back β (τ i) - β (σ i))) (back β (τ j) - β (σ j)), norm_sub_le (back β (τ i) - back β (τ j)) (back β (τ i) - β (σ i))]
  rw [show 2 * n = n + n by ring, Finset.sum_range_add]
  have A : ∑ i ∈ Finset.range n, ang (exp (ψ (σ i) * I)) (exp (ψ (σ (i + 1)) * I)) = ψ 1 - ψ 0 := by
    rw [← σ1, ← σ0, ← Finset.sum_range_sub (fun i => ψ (σ i))]
    refine Finset.sum_congr rfl fun i hi => ang_exp _ _ ?_
    have hi := Finset.mem_range.1 hi
    have : dist (σ (i + 1)) (σ i) < d2 := by
      rw [Subtype.dist_eq, eσ i hi.le, eσ (i + 1) hi, Real.dist_eq, show ((i + 1 : ℕ) : ℝ) / n - i / n = 1 / n by push_cast; ring, abs_of_nonneg (by positivity)]
      exact hn'.trans_le (min_le_right _ _)
    have := h2 this
    rw [Real.dist_eq] at this
    linarith [Real.pi_gt_three]
  have B : ∑ i ∈ Finset.range n, ang (exp (ψ (σ (n + i)) * I)) (exp (ψ (σ (n + (i + 1))) * I)) = ang (exp (ψ 1 * I)) (exp (ψ 0 * I)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, σm (m + 1 + m) (by omega) (by omega), show m + 1 + (m + 1) = 2 * (m + 1) by ring, σ2]
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [σm _ (by omega) (by omega), σm _ (by omega) (by omega), ang, div_self (Complex.exp_ne_zero _), arg_one]
  simp only [add_assoc]
  rw [A, B]

/-- **NO HALF-TURNS ALONG AN ARC WITH CLOSE ENDS THAT ENCLOSES NOTHING AT THE SCALE `δ`** (for continuous arcs). `β` is an arc with ends at distance `≤ δ`. `ψ` is a continuous angle along `β`
such that at points of `β` at distance `≤ 5δ` the angles differ by at most `1`, modulo `2π`. The loop "`β`, then the segment back" does not wind about any point at distance `≥ δ` from it. Then `ψ` changes along `β` exactly by the small
angle between its values at the two ends. -/
theorem no_turn {β : C(𝕀, ℂ)} {ψ : 𝕀 → ℝ} (hψ : Continuous ψ) {δ : ℝ} (hδ : 0 < δ) (hend : ‖β 1 - β 0‖ ≤ δ) (hF : ∀ s t, ‖β s - β t‖ ≤ 5 * δ → |ang (exp (ψ s * I)) (exp (ψ t * I))| ≤ 1)
    (hw : ∀ z, (∀ t, δ ≤ ‖back β t - z‖) → wind (back β) z = 0) : ψ 1 - ψ 0 = -ang (exp (ψ 1 * I)) (exp (ψ 0 * I)) := by
  obtain ⟨τ, x, N, c, sum⟩ := close_chain hψ hδ hend hF
  have C := chain (P := fun i => back β (τ i)) (x := x) (N := N) (δ := 6 / 5 * δ) (by positivity) (by simp only [c.first, c.last]; exact (back_loop β).symm) c.ne c.closed (fun i hi => by
      have := c.fine i hi 1
      rw [affI_one] at this
      linarith) (fun i hi j hj hij => c.close i hi j hj (by linarith)) (fun z hz => by
      have far : ∀ t, δ ≤ ‖back β t - z‖ := fun t => by
        obtain ⟨i, hi, a⟩ := c.dense t
        have b := norm_sub_norm_le (back β (τ i) - z) (-(back β t - back β (τ i)))
        rw [norm_neg, sub_neg_eq_add, show back β (τ i) - z + (back β t - back β (τ i)) = back β t - z by ring] at b
        linarith [hz i hi]
      rw [wind_sum (γ := back β) (back_loop β) (z := z) (fun t h => by have := far t; rw [h, sub_self, norm_zero] at this; linarith) c.first c.last (fun i hi u => (c.fine i hi u).trans_le (by linarith [far (τ i)])), hw z far]
      simp)
  linarith

/-! ## Two nearly straight pieces of a simple curve near one point have almost the same direction -/

/-- **A simple closed curve** `γ` with period `L`, of class `C¹`, unit speed, with a continuous angle `Θ` of the tangent. (`L = 0` is allowed: then `γ` is an injective line.) -/
structure Simple (γ γ' : ℝ → ℂ) (Θ : ℝ → ℝ) (L : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt γ (γ' x) x
  angle : ∀ x, γ' x = exp (Θ x * I)
  angle_cont : Continuous Θ
  per : ∀ x, γ (x + L) = γ x
  simple : ∀ x y, γ x = γ y → ∃ n : ℤ, y = x + n * L

/-- **`(ρ, η)`-straight at the place `p`:** within `ρ` of `p`, along the curve, the tangent changes by at most `η`. -/
def StraightAt (ρ η : ℝ) (γ' : ℝ → ℂ) (p : ℝ) : Prop := ∀ x, |x - p| ≤ ρ → ‖γ' x - γ' p‖ ≤ η

variable {γ γ' : ℝ → ℂ} {Θ : ℝ → ℝ} {L ρ η δ : ℝ}

lemma Simple.deriv_int (S : Simple γ γ' Θ L) (x : ℝ) (n : ℤ) : γ' (x + n * L) = γ' x := by
  have h : ∀ y, γ (y + n * L) = γ y := fun y => by
    have := (show Function.Periodic γ L from S.per).int_mul n y
    simpa using this
  have h1 := (S.deriv (x + n * L)).comp_add_const x (n * L)
  simp only [h] at h1
  exact h1.unique (S.deriv x)

lemma abs_sin_le (s t : ℝ) : |Real.sin (s - t)| ≤ ‖exp (s * I) - exp (t * I)‖ := by
  have e : Real.sin (s - t) = ((exp (s * I) - exp (t * I)) * exp ((-t : ℝ) * I)).im := by
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add, show (s : ℂ) * I + (-t : ℝ) * I = ((s - t : ℝ) : ℂ) * I by push_cast; ring, show (t : ℂ) * I + (-t : ℝ) * I = 0 by push_cast; ring]
    rw [sub_im, exp_ofReal_mul_I_im, Complex.exp_zero, one_im, sub_zero]
  rw [e]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- Two straight pieces of curve whose directions differ by more than `2η + |distance|/ρ` meet (contraction principle). -/
lemma strands_meet (hρ : 0 < ρ) (hη : 0 ≤ η) (hd : ∀ x, HasDerivAt γ (γ' x) x) (ha : ∀ x, γ' x = exp (Θ x * I)) {p q : ℝ} (hp : StraightAt ρ η γ' p) (hq : StraightAt ρ η γ' q)
    (h : 2 * η + ‖γ p - γ q‖ / ρ < |Real.sin (Θ p - Θ q)|) : ∃ s t : ℝ, |s| ≤ ρ ∧ |t| ≤ ρ ∧ γ (p + s) = γ (q + t) := by
  set u := exp (Θ p * I) with hu
  set v := exp (Θ q * I) with hv
  set m := |Real.sin (Θ p - Θ q)| with hm
  have m0 : 0 < m := by have : 0 ≤ ‖γ p - γ q‖ / ρ := by positivity
                        linarith
  have chord : ∀ r, StraightAt ρ η γ' r → ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → ‖(γ (r + x) - γ (r + y)) - (x - y : ℝ) * exp (Θ r * I)‖ ≤ η * |x - y| := fun r hr =>
    Gap.ParW342.straight_of_deriv (γ := fun _ => γ) (γ' := fun _ => γ') (p := fun _ => r) (θ := fun _ => Θ r) (fun _ => hd) (fun _ x hx => by rw [← ha]; exact hr x hx) 0
  let A₀ : ℝ × ℝ →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℝ ℝ).smulRight u - (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have A₀e : ∀ x, A₀ x = (x.1 : ℂ) * u - (x.2 : ℂ) * v := fun x => by simp [A₀]
  -- the lower bound of the linear part
  have im1 : ∀ x : ℝ × ℝ, |x.1| * m ≤ ‖A₀ x‖ := fun x => by
    have e : x.1 * Real.sin (Θ p - Θ q) = (A₀ x * exp ((-Θ q : ℝ) * I)).im := by
      rw [A₀e, sub_mul, mul_assoc, mul_assoc, hu, hv, ← Complex.exp_add, ← Complex.exp_add, show (Θ p : ℂ) * I + (-Θ q : ℝ) * I = ((Θ p - Θ q : ℝ) : ℂ) * I by push_cast; ring,
        show (Θ q : ℂ) * I + (-Θ q : ℝ) * I = 0 by push_cast; ring, sub_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im]
      simp
    rw [hm, ← abs_mul, e]
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have im2 : ∀ x : ℝ × ℝ, |x.2| * m ≤ ‖A₀ x‖ := fun x => by
    have e : x.2 * Real.sin (Θ p - Θ q) = (A₀ x * exp ((-Θ p : ℝ) * I)).im := by
      rw [A₀e, sub_mul, mul_assoc, mul_assoc, hu, hv, ← Complex.exp_add, ← Complex.exp_add, show (Θ q : ℂ) * I + (-Θ p : ℝ) * I = ((-(Θ p - Θ q) : ℝ) : ℂ) * I by push_cast; ring,
        show (Θ p : ℂ) * I + (-Θ p : ℝ) * I = 0 by push_cast; ring, sub_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
      simp
    rw [hm, ← abs_mul, e]
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have low : ∀ x : ℝ × ℝ, m * ‖x‖ ≤ ‖A₀ x‖ := fun x => by
    rw [Prod.norm_def, mul_comm]
    rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [h, Real.norm_eq_abs]
    exacts [im1 x, im2 x]
  have inj : Function.Injective A₀ := (injective_iff_map_eq_zero _).2 fun x hx => by
    have := low x
    rw [hx, norm_zero] at this
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this m0) (norm_nonneg _))
  have sur : Function.Surjective A₀ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 inj
  choose g hg using sur
  let A : ℝ × ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap A₀
  let B : A.NonlinearRightInverse := ⟨g, ⟨m⁻¹, by positivity⟩, fun y => by
    have := low (g y)
    rw [hg] at this
    show ‖g y‖ ≤ m⁻¹ * ‖y‖
    rw [← div_eq_inv_mul, le_div_iff₀ m0]; linarith, hg⟩
  let F : ℝ × ℝ → ℂ := fun x => γ (p + x.1) - γ (q + x.2)
  have app : ApproximatesLinearOn F A (Metric.closedBall 0 ρ) ⟨2 * η, by positivity⟩ := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    have a := chord p hp x.1 y.1 ((norm_fst_le x).trans hx) ((norm_fst_le y).trans hy)
    have b := chord q hq x.2 y.2 ((norm_snd_le x).trans hx) ((norm_snd_le y).trans hy)
    have a' : |x.1 - y.1| ≤ ‖x - y‖ := norm_fst_le (x - y)
    have b' : |x.2 - y.2| ≤ ‖x - y‖ := norm_snd_le (x - y)
    have e : F x - F y - A (x - y) = ((γ (p + x.1) - γ (p + y.1)) - (x.1 - y.1 : ℝ) * u) - ((γ (q + x.2) - γ (q + y.2)) - (x.2 - y.2 : ℝ) * v) := by
      show γ (p + x.1) - γ (q + x.2) - (γ (p + y.1) - γ (q + y.2)) - A₀ (x - y) = _
      rw [A₀e, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]
    show _ ≤ 2 * η * ‖x - y‖
    linarith [norm_sub_le ((γ (p + x.1) - γ (p + y.1)) - (x.1 - y.1 : ℝ) * u) ((γ (q + x.2) - γ (q + y.2)) - (x.2 - y.2 : ℝ) * v), mul_le_mul_of_nonneg_left a' hη, mul_le_mul_of_nonneg_left b' hη]
  have sur := app.surjOn_closedBall_of_nonlinearRightInverse B hρ.le subset_rfl
  have z : (0 : ℂ) ∈ Metric.closedBall (F 0) ((((⟨m⁻¹, by positivity⟩ : NNReal) : ℝ)⁻¹ - (⟨2 * η, by positivity⟩ : NNReal)) * ρ) := by
    show dist (0 : ℂ) (F 0) ≤ (m⁻¹⁻¹ - 2 * η) * ρ
    rw [inv_inv, dist_zero_left, show F 0 = γ p - γ q by simp [F]]
    exact (div_le_iff₀ hρ).1 (by linarith)
  obtain ⟨x, hx, e⟩ := sur z
  rw [mem_closedBall_zero_iff] at hx
  exact ⟨x.1, x.2, (norm_fst_le x).trans hx, (norm_snd_le x).trans hx, sub_eq_zero.1 e⟩

/-- **LEMMA 12, for simple closed curves.** On a simple closed curve that is `(ρ, η)`-straight at the places `p` and `q`, the tangent lines there make an angle with `|sin| ≤ 2η + |γ(p) - γ(q)|/ρ`. (Lines, not directions: the pieces of curve may run in
opposite senses.) -/
theorem Simple.lines_close (S : Simple γ γ' Θ L) (hρ : 0 < ρ) (hη : 0 ≤ η) {p q : ℝ} (hp : StraightAt ρ η γ' p) (hq : StraightAt ρ η γ' q) : |Real.sin (Θ p - Θ q)| ≤ 2 * η + ‖γ p - γ q‖ / ρ := by
  by_contra! h
  obtain ⟨s, t, hs, ht, e⟩ := strands_meet hρ hη S.deriv S.angle hp hq h
  obtain ⟨n, hn⟩ := S.simple _ _ e
  have a := hp (p + s) (by rwa [add_sub_cancel_left])
  have b := hq (q + t) (by rwa [add_sub_cancel_left])
  rw [hn, S.deriv_int] at b
  have c := abs_sin_le (Θ p) (Θ q)
  rw [← S.angle, ← S.angle, show γ' p - γ' q = (γ' (p + s) - γ' q) - (γ' (p + s) - γ' p) by ring] at c
  have : 0 ≤ ‖γ p - γ q‖ / ρ := by positivity
  linarith [norm_sub_le (γ' (p + s) - γ' q) (γ' (p + s) - γ' p)]

/-- The doubled angles, as directions, differ by at most `π·|sin|`. -/
lemma ang_double (s t : ℝ) : |ang (exp ((2 * s : ℝ) * I)) (exp ((2 * t : ℝ) * I))| ≤ Real.pi * |Real.sin (s - t)| := by
  set α := ang (exp ((2 * s : ℝ) * I)) (exp ((2 * t : ℝ) * I)) with hα
  have h1 : |α| ≤ Real.pi := abs_arg_le_pi _
  have h2 : exp (α * I) = exp ((2 * (t - s) : ℝ) * I) := by
    have := norm_mul_exp_arg_mul_I (exp ((2 * t : ℝ) * I) / exp ((2 * s : ℝ) * I))
    rw [norm_div, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, div_one, ofReal_one, one_mul] at this
    rw [hα, ang, this, ← Complex.exp_sub]; congr 1; push_cast; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : α = 2 * (t - s) + n * (2 * Real.pi) := by
    have h := congrArg im hn
    simpa using h
  have h4 : |Real.sin (α / 2)| = |Real.sin (s - t)| := by
    rw [show α / 2 = -(s - t) + n * Real.pi by rw [h3]; ring, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Real.sin_neg, abs_neg]
  have h5 := Real.mul_abs_le_abs_sin (x := α / 2) (by rw [abs_div, abs_two]; linarith)
  rw [h4, abs_div, abs_two] at h5
  have : 2 / Real.pi * (|α| / 2) * Real.pi = |α| := by field_simp
  nlinarith [Real.pi_pos]

/-- The arc `γ|[a, b]`, run through from `a` to `b` (also if `b < a`). -/
def arc (γ : ℝ → ℂ) (hγ : Continuous γ) (a b : ℝ) : C(𝕀, ℂ) := ⟨fun t => γ ((1 - (t : ℝ)) * a + t * b), by fun_prop⟩

/-- `w` = winding number of the loop "`γ|[a, b]`, then the segment back". **The hypothesis on the winding number:** the loop winds about no point whose distance from it is `≥ δ`. -/
def NoWinding (γ : ℝ → ℂ) (hγ : Continuous γ) (a b δ : ℝ) : Prop := ∀ z, (∀ t, δ ≤ ‖back (arc γ hγ a b) t - z‖) → wind (back (arc γ hγ a b)) z = 0

/-- The area bound gives `NoWinding`. -/
lemma noWinding_of_area {hγ : Continuous γ} {a b : ℝ} (hδ : 0 < δ) (hA : windArea (back (arc γ hγ a b)) < ENNReal.ofReal (Real.pi * δ ^ 2)) : NoWinding γ hγ a b δ :=
  fun _ => wind_zero_of_area (back_loop _) hδ hA

/-- **JUMPS.** `γ` is a simple closed curve of class `C¹`, `β = γ|[a, b]` any of its arcs, of any length, with ends at distance `≤ δ`, and `γ` is `(ρ, η)`-straight at all places of `β`, `2η + 5δ/ρ ≤ 1/4`.
The loop "`β`, then the segment back" winds about no point at distance `≥ δ`. Then the tangent turns along `β` by at most `(π/2)(2η + |γ(b) - γ(a)|/ρ)`: no half-turns. -/
theorem Simple.lemma_R2 (S : Simple γ γ' Θ L) (hγ : Continuous γ) (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ) (small : 2 * η + 5 * δ / ρ ≤ 1 / 4) {a b : ℝ} (st : ∀ p ∈ uIcc a b, StraightAt ρ η γ' p) (hend : ‖γ b - γ a‖ ≤ δ)
    (hw : NoWinding γ hγ a b δ) : |Θ b - Θ a| ≤ Real.pi / 2 * (2 * η + ‖γ b - γ a‖ / ρ) := by
  let ℓ : 𝕀 → ℝ := fun t => (1 - (t : ℝ)) * a + t * b
  have hℓ : ∀ t, ℓ t ∈ uIcc a b := fun t => by
    rw [← segment_eq_uIcc]; exact ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, rfl⟩
  have e0 : ℓ 0 = a := by simp [ℓ]
  have e1 : ℓ 1 = b := by simp [ℓ]
  have b0 : arc γ hγ a b 0 = γ a := congrArg γ e0
  have b1 : arc γ hγ a b 1 = γ b := congrArg γ e1
  have key := no_turn (β := arc γ hγ a b) (ψ := fun t => 2 * Θ (ℓ t)) (by have := S.angle_cont; fun_prop) hδ (by rwa [b0, b1]) (fun s t hst => by
    refine (ang_double _ _).trans ?_
    have h1 := S.lines_close hρ hη (st _ (hℓ s)) (st _ (hℓ t))
    have h2 : ‖γ (ℓ s) - γ (ℓ t)‖ / ρ ≤ 5 * δ / ρ := div_le_div_of_nonneg_right hst hρ.le
    nlinarith [Real.pi_lt_four, Real.pi_pos]) hw
  simp only [e0, e1] at key
  have h1 := ang_double (Θ b) (Θ a)
  have h2 := S.lines_close hρ hη (st b (by simp)) (st a (by simp))
  have h3 : 2 * |Θ b - Θ a| = |2 * Θ b - 2 * Θ a| := by rw [← mul_sub, abs_mul, abs_two]
  rw [key, abs_neg] at h3
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

/-- **JUMPS, with the area** (Step 1 in the proof of Theorem 15): `∫|w| dA < πδ²`. -/
theorem Simple.lemma_R2_area (S : Simple γ γ' Θ L) (hγ : Continuous γ) (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ) (small : 2 * η + 5 * δ / ρ ≤ 1 / 4) {a b : ℝ} (st : ∀ p ∈ uIcc a b, StraightAt ρ η γ' p) (hend : ‖γ b - γ a‖ ≤ δ)
    (hA : windArea (back (arc γ hγ a b)) < ENNReal.ofReal (Real.pi * δ ^ 2)) : |Θ b - Θ a| ≤ Real.pi / 2 * (2 * η + ‖γ b - γ a‖ / ρ) :=
  S.lemma_R2 hγ hρ hη hδ small st hend (noWinding_of_area hδ hA)

/-! ## Equal turns for quadruples that jump (Theorem 15) -/

open Gap.ParW340 (IsSquare4 psi Tri)
open Gap.ParW342 (NearSquares)

/-- **EQUAL TURNS WITH JUMPS.** A sequence of approximate squares (`NearSquares`, ParW342) on simple closed curves of class `C¹` (one curve four times is allowed). In each step each corner
* moves by at most `ρ` along its curve, or
* jumps along an arc `β` of any length, whose ends are at distance `≤ δ`, on which the curve is `(ρ, η)`-straight, and for which `∫|w| dA < πδ²` (`w` = winding number of "`β`, then the segment back").

If `128(η + δ/ρ) ≤ σ² ≤ 1/4` and at no time three of the rotated tangents agree up to `σ`, the tangents at the four corners, followed along the curves, turn by the same angle up to less than `180°`. No hypothesis on the size of a step
of the angle remains. -/
theorem equal_turns_jumps {N : ℕ} {ρ η δ f σ : ℝ} {γ γ' : Fin 4 → ℝ → ℂ} {Θ : Fin 4 → ℝ → ℝ} {t : Fin 4 → ℕ → ℝ} {L : Fin 4 → ℝ} (S : NearSquares N ρ η δ f γ γ' Θ t) (C : ∀ k, Simple (γ k) (γ' k) (Θ k) (L k))
    (hγ : ∀ k, Continuous (γ k)) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hH : 128 * (η + δ / ρ) ≤ σ ^ 2)
    (step : ∀ i < N, ∀ k, |t k (i + 1) - t k i| ≤ ρ ∨ (‖γ k (t k (i + 1)) - γ k (t k i)‖ ≤ δ ∧ (∀ p ∈ uIcc (t k i) (t k (i + 1)), StraightAt ρ η (γ' k) p) ∧
      windArea (back (arc (γ k) (hγ k) (t k i) (t k (i + 1)))) < ENNReal.ofReal (Real.pi * δ ^ 2))) {a b : ℕ} (hb : b ≤ N)
    (h3 : ∀ i, a ≤ i → i ≤ b → ∀ l, ¬ Tri σ (psi fun k => Θ k (t k i)) l) (j k : Fin 4) {s s' : ℕ} (hs : a ≤ s ∧ s ≤ b) (hs' : a ≤ s' ∧ s' ≤ b) :
    |(Θ j (t j s) - Θ k (t k s)) - (Θ j (t j s') - Θ k (t k s'))| < Real.pi := by
  have d0 : 0 < δ / ρ := div_pos S.del S.rho
  have σ2 : σ ^ 2 ≤ 1 / 4 := by nlinarith
  refine S.equal_turns hσ hσ1 hH (fun i hi k => (step i hi k).imp_right fun ⟨h1, h2, h4⟩ => ?_) hb h3 j k hs hs'
  have e : 5 * δ / ρ = 5 * (δ / ρ) := by ring
  have h := (C k).lemma_R2_area (hγ k) S.rho S.eta S.del (by rw [e]; linarith [S.eta]) h2 h1 h4
  have h5 : ‖γ k (t k (i + 1)) - γ k (t k i)‖ / ρ ≤ δ / ρ := div_le_div_of_nonneg_right h1 S.rho.le
  refine h.trans_lt ?_
  nlinarith [Real.pi_lt_four, Real.pi_pos, S.eta]

/-- **THEOREM 15, with constants.** `γ` is a simple closed curve with unit speed and radius of curvature `≥ R` (`γ'` is `1/R`-Lipschitz), `zⁱ` a finite sequence of quadruples on `γ`, `z_kⁱ = γ(t_k(i))`; from `z_kⁱ` to
`z_kⁱ⁺¹` the arc `γ|[t_k(i), t_k(i+1)]` is taken. (i) Each `zⁱ` is within `δ` of a square with half-diagonal `≥ f > 2√(δR)`, and no square of positive size has its corners on `γ` within arc length `√(δR)` of `zⁱ`. (ii) Each step is at most `δ`, and
`∫|w| dA < πδ²` for its arc. (iii) At no time three rotated tangents agree up to `σ`, `256√(δ/R) ≤ σ² ≤ 1/4`, that is `σ ≥ 16(δ/R)^{1/4}`. Then the four turnings are equal up to less than `180°`. (`δ ≤ cR` is contained in the condition on `σ`:
`δ ≤ 2⁻²⁰R`.) -/
theorem theorem_13 {N : ℕ} {R δ f σ L : ℝ} {γ γ' : ℝ → ℂ} {Θ : ℝ → ℝ} {t : Fin 4 → ℕ → ℝ} (C : Simple γ γ' Θ L) (hγ : Continuous γ) (hR : 0 < R) (hδ : 0 < δ) (hf : 2 * √(δ * R) < f) (curv : ∀ x y, ‖γ' x - γ' y‖ ≤ |x - y| / R)
    (near : ∀ i ≤ N, ∃ q, IsSquare4 q ∧ 2 * f ≤ ‖q 2 - q 0‖ ∧ ∀ k, ‖γ (t k i) - q k‖ ≤ δ)
    (nosq : ∀ i ≤ N, ∀ u : Fin 4 → ℝ, (∀ k, |u k - t k i| ≤ √(δ * R)) → (IsSquare4 fun k => γ (u k)) → γ (u 0) = γ (u 2))
    (jump : ∀ i < N, ∀ k, ‖γ (t k (i + 1)) - γ (t k i)‖ ≤ δ ∧ windArea (back (arc γ hγ (t k i) (t k (i + 1)))) < ENNReal.ofReal (Real.pi * δ ^ 2))
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hσδ : 256 * √(δ / R) ≤ σ ^ 2) (h3 : ∀ i ≤ N, ∀ l, ¬ Tri σ (psi fun k => Θ (t k i)) l) (j k : Fin 4) {s s' : ℕ} (hs : s ≤ N) (hs' : s' ≤ N) :
    |(Θ (t j s) - Θ (t j s')) - (Θ (t k s) - Θ (t k s'))| < Real.pi := by
  set r := √(δ / R) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : δ = R * r ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  have r1 : r ≤ 1 := by nlinarith
  have hρ : √(δ * R) = R * r := by rw [r2, show R * r ^ 2 * R = (R * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have dr : δ / (R * r) = r := by rw [r2]; field_simp
  have st : ∀ p, StraightAt (R * r) r γ' p := fun p x hx => (curv x p).trans (by rw [div_le_iff₀ hR]; linarith)
  rw [hρ] at hf nosq
  have S : NearSquares N (R * r) r δ f (fun _ => γ) (fun _ => γ') (fun _ => Θ) t :=
    { rho := by positivity
      eta := r0.le
      del := hδ
      size := by have : δ ≤ R * r := by rw [r2]; nlinarith [mul_pos hR r0]
                 linarith
      deriv := fun _ => C.deriv
      angle := fun _ => C.angle
      angle_cont := fun _ => C.angle_cont
      straight := fun i _ k x hx => st (t k i) x hx
      near := near
      nosq := nosq }
  have := equal_turns_jumps S (L := fun _ => L) (fun _ => C) (fun _ => hγ) hσ hσ1 (by rw [dr]; linarith) (fun i hi k => Or.inr ⟨(jump i hi k).1, fun p _ => st p, (jump i hi k).2⟩) (a := 0) le_rfl (fun i _ hi => h3 i hi) j k
    ⟨Nat.zero_le s, hs⟩ ⟨Nat.zero_le s', hs'⟩
  convert this using 2; ring

/-! ## The price of a turn: the turning is at most `C(1 + ends/R + ∫|w|/R²)` -/

/-- `walk_sum` for a walk that need not be closed. -/
lemma walk_part {G : ℕ → ℕ → ℂ} {ξ : ℕ → ℂ} {a b : ℕ → ℕ} {n : ℕ} (nG : ∀ p q, G p q ≠ 0) (nξ : ∀ i ≤ n, ξ i ≠ 0) (sa : ∀ i < n, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1)
    (sb : ∀ i < n, b (i + 1) ≤ b i + 1 ∧ b i ≤ b (i + 1) + 1) (k1 : ∀ i < n, |ang (ξ i) (ξ (i + 1))| ≤ 1) (k2 : ∀ i ≤ n, |ang (ξ i) (G (a i) (b i))| ≤ 1)
    (k3 : ∀ i < n, |ang (G (a i) (b i)) (G (a (i + 1)) (b i))| ≤ 1 ∧ |ang (G (a (i + 1)) (b i)) (G (a i) (b i))| ≤ 1)
    (k4 : ∀ i < n, |ang (G (a (i + 1)) (b i)) (G (a (i + 1)) (b (i + 1)))| ≤ 1 ∧ |ang (G (a (i + 1)) (b (i + 1))) (G (a (i + 1)) (b i))| ≤ 1) :
    ∑ i ∈ Finset.range n, (hs (fun p q => ang (G p q) (G (p + 1) q)) (a i) (a (i + 1)) (b i) + vs (fun p q => ang (G p q) (G p (q + 1))) (a (i + 1)) (b i) (b (i + 1))) =
      ∑ i ∈ Finset.range n, ang (ξ i) (ξ (i + 1)) + (ang (ξ n) (G (a n) (b n)) - ang (ξ 0) (G (a 0) (b 0))) := by
  rw [← Finset.sum_range_sub (fun i => ang (ξ i) (G (a i) (b i))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [hs_ang (sa i hi).1 (sa i hi).2 (nG _ _) (nG _ _) (k3 i hi).1 (k3 i hi).2, vs_ang (sb i hi).1 (sb i hi).2 (nG _ _) (nG _ _) (k4 i hi).1 (k4 i hi).2,
    detour (nξ i hi.le) (nξ (i + 1) hi) (nG _ _) (nG _ _) (nG _ _) (k1 i hi) (k2 i hi.le) (k3 i hi).1 (k4 i hi).1 (k2 (i + 1) hi)]
  ring

open Classical in
/-- **A closed chain with a rest on a lattice line, mesh `1`.** The numbers `x_i` are given for `i ≤ n` only; from `n` to `n + K` the chain runs along lattice points. `w` = winding number about the centres of the cells far from the first part.
Then the numbers turn by at most `2 + πK + 4π Σ|w|`, the sum over these cells. -/
lemma chain_rest {X x : ℕ → ℂ} {n K M u v : ℕ} (h0 : ∀ i ≤ n + K, 0 ≤ (X i).re ∧ 0 ≤ (X i).im) (hM : ∀ i ≤ n + K, (X i).re ≤ M ∧ (X i).im ≤ M) (cX : X (n + K) = X 0) (rest : ∀ i ≤ K, X (n + i) = pt (u + i) v)
    (nx : ∀ i, x i ≠ 0) (step : ∀ i < n, ‖X (i + 1) - X i‖ ≤ 1 / 2) (hF : ∀ i ≤ n, ∀ j ≤ n, ‖X i - X j‖ ≤ 25 → |ang (x i) (x j)| ≤ 1) {w : ℕ → ℕ → ℤ}
    (hw : ∀ p q, (∀ i ≤ n, 11 ≤ ‖X i - ctr p q‖) → ∑ i ∈ Finset.range (n + K), ang (X i - ctr p q) (X (i + 1) - ctr p q) = 2 * Real.pi * w p q) :
    |∑ i ∈ Finset.range n, ang (x i) (x (i + 1))| ≤ 2 + Real.pi * K +
      4 * Real.pi * ∑ c ∈ (Finset.range M ×ˢ Finset.range M).filter (fun c => ∀ i ≤ n, 11 ≤ ‖X i - ctr c.1 c.2‖), |(w c.1 c.2 : ℝ)| := by
  let a : ℕ → ℕ := fun i => ⌊(X i).re⌋₊
  let b : ℕ → ℕ := fun i => ⌊(X i).im⌋₊
  have ca : a (n + K) = a 0 := by simp only [a, cX]
  have cb : b (n + K) = b 0 := by simp only [b, cX]
  have ra : ∀ i ≤ K, a (n + i) = u + i := fun i hi => by
    simp only [a, rest i hi, pt]; exact_mod_cast Nat.floor_natCast (u + i)
  have rb : ∀ i ≤ K, b (n + i) = v := fun i hi => by simp only [b, rest i hi, pt]; exact Nat.floor_natCast v
  have rX : ∀ i ≤ K, pt (a (n + i)) (b (n + i)) = X (n + i) := fun i hi => by rw [ra i hi, rb i hi, rest i hi]
  have sre : ∀ i < n, |(X (i + 1)).re - (X i).re| ≤ 1 / 2 := fun i hi => by rw [← sub_re]; exact (abs_re_le_norm _).trans (step i hi)
  have sim : ∀ i < n, |(X (i + 1)).im - (X i).im| ≤ 1 / 2 := fun i hi => by rw [← sub_im]; exact (abs_im_le_norm _).trans (step i hi)
  have sa : ∀ i < n, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1 := fun i hi => ⟨floor_step (sre i hi), floor_step (by rw [abs_sub_comm]; exact sre i hi)⟩
  have sb : ∀ i < n, b (i + 1) ≤ b i + 1 ∧ b i ≤ b (i + 1) + 1 := fun i hi => ⟨floor_step (sim i hi), floor_step (by rw [abs_sub_comm]; exact sim i hi)⟩
  have sa' : ∀ i < n + K, a (i + 1) ≤ a i + 1 ∧ a i ≤ a (i + 1) + 1 := fun i hi => by
    rcases lt_or_ge i n with h | h
    · exact sa i h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_assoc, ra _ (by omega), ra _ (by omega)]; omega
  have sb' : ∀ i < n + K, b (i + 1) ≤ b i + 1 ∧ b i ≤ b (i + 1) + 1 := fun i hi => by
    rcases lt_or_ge i n with h | h
    · exact sb i h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_assoc, rb _ (by omega), rb _ (by omega)]; omega
  have ha : ∀ i ≤ n + K, a i ≤ M := fun i hi => Nat.floor_le_of_le (hM i hi).1
  have hb : ∀ i ≤ n + K, b i ≤ M := fun i hi => Nat.floor_le_of_le (hM i hi).2
  have ar : ∀ i ≤ n, |(a i : ℝ) - (X i).re| ≤ 1 := fun i hi => abs_le.2 ⟨by linarith [Nat.lt_floor_add_one (X i).re], by linarith [Nat.floor_le (h0 i (by omega)).1]⟩
  have br : ∀ i ≤ n, |(b i : ℝ) - (X i).im| ≤ 1 := fun i hi => abs_le.2 ⟨by linarith [Nat.lt_floor_add_one (X i).im], by linarith [Nat.floor_le (h0 i (by omega)).2]⟩
  have dV : ∀ i ≤ n, ‖X i - pt (a i) (b i)‖ ≤ 2 := fun i hi => by
    rw [norm_sub_rev]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im]; exact (add_le_add (ar i hi) (br i hi)).trans (by norm_num)
  have dm : ∀ i < n, ‖X i - pt (a (i + 1)) (b i)‖ ≤ 3 := fun i hi => by
    rw [norm_sub_rev]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im]
    have := abs_sub_le (a (i + 1) : ℝ) (X (i + 1)).re (X i).re
    show |(a (i + 1) : ℝ) - (X i).re| + |(b i : ℝ) - (X i).im| ≤ 3
    linarith [ar (i + 1) hi, br i hi.le, sre i hi]
  have eh : ∀ p p' q : ℕ, p' ≤ p + 1 → p ≤ p' + 1 → ‖pt p q - pt p' q‖ ≤ 1 := fun p p' q h h' => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (p' : ℝ) ≤ p + 1 := by exact_mod_cast h
    have e2 : (p : ℝ) ≤ p' + 1 := by exact_mod_cast h'
    rw [sub_re, sub_im]; simp only [pt, sub_self, abs_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ev : ∀ p q q' : ℕ, q' ≤ q + 1 → q ≤ q' + 1 → ‖pt p q - pt p q'‖ ≤ 1 := fun p q q' h h' => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (q' : ℝ) ≤ q + 1 := by exact_mod_cast h
    have e2 : (q : ℝ) ≤ q' + 1 := by exact_mod_cast h'
    rw [sub_re, sub_im]; simp only [pt, sub_self, abs_zero, zero_add]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let nr : ℕ → ℕ → Prop := fun p q => ∃ i ≤ n, ‖X i - pt p q‖ ≤ 12
  let F : ℕ → ℕ → ℂ := fun p q => if h : nr p q then x h.choose else 1
  have hFn : ∀ p q, nr p q → ∃ i ≤ n, ‖X i - pt p q‖ ≤ 12 ∧ F p q = x i := fun p q h => ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dite_eq_left h⟩
  have nF : ∀ p q, F p q ≠ 0 := fun p q => by
    by_cases h : nr p q
    · obtain ⟨i, -, -, e⟩ := hFn p q h
      rw [e]; exact nx i
    · simp only [F, dite_eq_right h]; exact one_ne_zero
  have FF : ∀ p q p' q', nr p q → nr p' q' → ‖pt p q - pt p' q'‖ ≤ 1 → |ang (F p q) (F p' q')| ≤ 1 := fun p q p' q' h h' d => by
    obtain ⟨i, hi, di, ei⟩ := hFn p q h
    obtain ⟨j, hj, dj, ej⟩ := hFn p' q' h'
    rw [ei, ej]
    refine hF i hi j hj ?_
    rw [show X i - X j = (X i - pt p q) + (pt p q - pt p' q') - (X j - pt p' q') by ring]
    linarith [norm_sub_le ((X i - pt p q) + (pt p q - pt p' q')) (X j - pt p' q'), norm_add_le (X i - pt p q) (pt p q - pt p' q')]
  have xF : ∀ i ≤ n, ∀ p q, nr p q → ‖X i - pt p q‖ ≤ 2 → |ang (x i) (F p q)| ≤ 1 := fun i hi p q h d => by
    obtain ⟨j, hj, dj, ej⟩ := hFn p q h
    rw [ej]
    refine hF i hi j hj ?_
    rw [show X i - X j = (X i - pt p q) - (X j - pt p q) by ring]
    linarith [norm_sub_le (X i - pt p q) (X j - pt p q)]
  have nV : ∀ i ≤ n, nr (a i) (b i) := fun i hi => ⟨i, hi, (dV i hi).trans (by norm_num)⟩
  have nm : ∀ i < n, nr (a (i + 1)) (b i) := fun i hi => ⟨i, hi.le, (dm i hi).trans (by norm_num)⟩
  have W := walk_part (G := F) (ξ := x) nF (fun i _ => nx i) sa sb (fun i hi => hF i hi.le (i + 1) hi (by rw [norm_sub_rev]; exact (step i hi).trans (by norm_num))) (fun i hi => xF i hi _ _ (nV i hi) (dV i hi))
    (fun i hi => ⟨FF _ _ _ _ (nV i hi.le) (nm i hi) (eh _ _ _ (sa i hi).1 (sa i hi).2), FF _ _ _ _ (nm i hi) (nV i hi.le) (eh _ _ _ (sa i hi).2 (sa i hi).1)⟩)
    (fun i hi => ⟨FF _ _ _ _ (nm i hi) (nV (i + 1) hi) (ev _ _ _ (sb i hi).1 (sb i hi).2), FF _ _ _ _ (nV (i + 1) hi) (nm i hi) (ev _ _ _ (sb i hi).2 (sb i hi).1)⟩)
  -- the steps of the rest, for any edge function
  have rs : ∀ (H V : ℕ → ℕ → ℝ), ∀ i < K, hs H (a (n + i)) (a (n + i + 1)) (b (n + i)) + vs V (a (n + i + 1)) (b (n + i)) (b (n + i + 1)) = H (u + i) v := fun H V i hi => by
    rw [add_assoc n i 1, ra i hi.le, ra (i + 1) hi, rb i hi.le, rb (i + 1) hi, hs, ite_eq_left (by omega), vs, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  -- the multiplicity of a far cell is minus the winding number
  have far : ∀ p < M, ∀ q < M, (∀ i ≤ n, 11 ≤ ‖X i - ctr p q‖) → mult a b (n + K) p q = -w p q := fun p hp q hq hc => by
    have g1 : ∀ i ≤ n, ∀ s t, ‖X i - pt s t‖ ≤ 3 → 8 ≤ ‖pt s t - ctr p q‖ := fun i hi s t h => by
      have := norm_sub_norm_le (X i - ctr p q) (X i - pt s t)
      rw [show X i - ctr p q - (X i - pt s t) = pt s t - ctr p q by ring] at this
      linarith [hc i hi]
    have nξ : ∀ i ≤ n, X i - ctr p q ≠ 0 := fun i hi h => by have := hc i hi; rw [h, norm_zero] at this; linarith
    have nG : ∀ s t, pt s t - ctr p q ≠ 0 := fun s t => pt_ne_ctr s t p q
    have GG : ∀ s t s' t', 8 ≤ ‖pt s t - ctr p q‖ → ‖pt s' t' - pt s t‖ ≤ 1 → |ang (pt s t - ctr p q) (pt s' t' - ctr p q)| ≤ 1 := fun s t s' t' h h' =>
      ang_small (nG _ _) (by rw [show pt s' t' - ctr p q - (pt s t - ctr p q) = pt s' t' - pt s t by ring]; linarith)
    have dm' : ∀ i < n, 8 ≤ ‖pt (a (i + 1)) (b i) - ctr p q‖ := fun i hi => g1 i hi.le _ _ (dm i hi)
    have dV' : ∀ i ≤ n, 8 ≤ ‖pt (a i) (b i) - ctr p q‖ := fun i hi => g1 i hi _ _ ((dV i hi).trans (by norm_num))
    have W' := walk_part (G := fun s t => pt s t - ctr p q) (ξ := fun i => X i - ctr p q) nG nξ sa sb
      (fun i hi => ang_small (nξ i hi.le) (by rw [show X (i + 1) - ctr p q - (X i - ctr p q) = X (i + 1) - X i by ring]; linarith [step i hi, hc i hi.le]))
      (fun i hi => ang_small (nξ i hi) (by rw [show pt (a i) (b i) - ctr p q - (X i - ctr p q) = -(X i - pt (a i) (b i)) by ring, norm_neg]; linarith [dV i hi, hc i hi]))
      (fun i hi => ⟨GG _ _ _ _ (dV' i hi.le) (eh _ _ _ (sa i hi).2 (sa i hi).1), GG _ _ _ _ (dm' i hi) (eh _ _ _ (sa i hi).1 (sa i hi).2)⟩)
      (fun i hi => ⟨GG _ _ _ _ (dm' i hi) (ev _ _ _ (sb i hi).2 (sb i hi).1), GG _ _ _ _ (dV' (i + 1) hi) (ev _ _ _ (sb i hi).1 (sb i hi).2)⟩)
    have En : pt (a n) (b n) = X n := by simpa using rX 0 (Nat.zero_le _)
    have E0 : pt (a 0) (b 0) = X 0 := by rw [← ca, ← cb, rX K le_rfl, cX]
    have e1 : ∀ y : ℂ, y ≠ 0 → ang y y = 0 := fun y hy => by rw [ang, div_self hy, arg_one]
    simp only [En, E0] at W'
    rw [e1 _ (nξ n le_rfl), e1 _ (nξ 0 (Nat.zero_le _)), sub_zero, add_zero] at W'
    have L := lattice_stokes (fun s t => ang (pt s t - ctr p q) (pt (s + 1) t - ctr p q)) (fun s t => ang (pt s t - ctr p q) (pt s (t + 1) - ctr p q)) ha hb sa' sb' ca cb
    rw [Finset.sum_range_add, W', Finset.sum_congr rfl fun i hi => rs _ _ i (Finset.mem_range.1 hi)] at L
    have H := hw p q hc
    rw [Finset.sum_range_add] at H
    have R : ∑ i ∈ Finset.range K, ang (X (n + i) - ctr p q) (X (n + i + 1) - ctr p q) = ∑ i ∈ Finset.range K, ang (pt (u + i) v - ctr p q) (pt (u + i + 1) v - ctr p q) :=
      Finset.sum_congr rfl fun i hi => by have hi := Finset.mem_range.1 hi; rw [add_assoc n i 1, rest i hi.le, rest (i + 1) hi, ← add_assoc]
    rw [R, L, Finset.sum_eq_single_of_mem p (Finset.mem_range.2 hp) (fun p' _ h => Finset.sum_eq_zero fun q' _ => by rw [curl_ctr, ite_eq_right (fun e => h e.1), mul_zero]),
      Finset.sum_eq_single_of_mem q (Finset.mem_range.2 hq) (fun q' _ h => by rw [curl_ctr, ite_eq_right (fun e => h e.2), mul_zero]), curl_ctr, ite_eq_left ⟨rfl, rfl⟩] at H
    have : (mult a b (n + K) p q + w p q) * (2 * Real.pi) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne']
  -- the sum
  have L := lattice_stokes (fun p q => ang (F p q) (F (p + 1) q)) (fun p q => ang (F p q) (F p (q + 1))) ha hb sa' sb' ca cb
  rw [Finset.sum_range_add, W, Finset.sum_congr rfl fun i hi => rs _ _ i (Finset.mem_range.1 hi), ← Finset.sum_product'] at L
  have r1 : |∑ i ∈ Finset.range K, ang (F (u + i) v) (F (u + i + 1) v)| ≤ Real.pi * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ Real.pi fun i _ => abs_arg_le_pi _).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  have r2 : |∑ c ∈ Finset.range M ×ˢ Finset.range M, mult a b (n + K) c.1 c.2 * curl (fun p q => ang (F p q) (F (p + 1) q)) (fun p q => ang (F p q) (F p (q + 1))) c.1 c.2| ≤
      4 * Real.pi * ∑ c ∈ (Finset.range M ×ˢ Finset.range M).filter (fun c => ∀ i ≤ n, 11 ≤ ‖X i - ctr c.1 c.2‖), |(w c.1 c.2 : ℝ)| := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hc
    have hp := Finset.mem_range.1 hp
    have hq := Finset.mem_range.1 hq
    obtain ⟨p, q⟩ := c
    split_ifs with f
    · rw [far p hp q hq f, abs_mul, abs_neg, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have b1 := abs_le.1 (abs_arg_le_pi (F (p + 1) q / F p q))
      have b2 := abs_le.1 (abs_arg_le_pi (F (p + 1) (q + 1) / F (p + 1) q))
      have b3 := abs_le.1 (abs_arg_le_pi (F (p + 1) (q + 1) / F p (q + 1)))
      have b4 := abs_le.1 (abs_arg_le_pi (F p (q + 1) / F p q))
      simp only [curl, ang]
      exact abs_le.2 ⟨by linarith [b1.1, b2.1, b3.2, b4.2], by linarith [b1.2, b2.2, b3.1, b4.1]⟩
    · push Not at f
      obtain ⟨i, hi, hd⟩ := f
      have cn : ∀ s t : ℕ, p ≤ s → s ≤ p + 1 → q ≤ t → t ≤ q + 1 → nr s t := fun s t h1 h2 h3 h4 => by
        refine ⟨i, hi, ?_⟩
        have e : ‖ctr p q - pt s t‖ ≤ 1 := by
          refine (norm_le_abs_re_add_abs_im _).trans ?_
          have e1 : (p : ℝ) ≤ s := by exact_mod_cast h1
          have e2 : (s : ℝ) ≤ p + 1 := by exact_mod_cast h2
          have e3 : (q : ℝ) ≤ t := by exact_mod_cast h3
          have e4 : (t : ℝ) ≤ q + 1 := by exact_mod_cast h4
          rw [sub_re, sub_im]; simp only [pt, ctr]
          have a1 : |(p + 1 / 2 : ℝ) - s| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
          have a2 : |(q + 1 / 2 : ℝ) - t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        rw [show X i - pt s t = (X i - ctr p q) + (ctr p q - pt s t) by ring]
        simp only at hd
        linarith [norm_add_le (X i - ctr p q) (ctr p q - pt s t)]
      have n1 := cn p q le_rfl (by omega) le_rfl (by omega)
      have n2 := cn (p + 1) q (by omega) le_rfl le_rfl (by omega)
      have n3 := cn (p + 1) (q + 1) (by omega) le_rfl (by omega) le_rfl
      have n4 := cn p (q + 1) le_rfl (by omega) (by omega) le_rfl
      have c1 := abs_le.1 (FF _ _ _ _ n1 n2 (eh _ _ _ (by omega) (by omega)))
      have c2 := abs_le.1 (FF _ _ _ _ n2 n3 (ev _ _ _ (by omega) (by omega)))
      have c3 := abs_le.1 (FF _ _ _ _ n4 n3 (eh _ _ _ (by omega) (by omega)))
      have c4 := abs_le.1 (FF _ _ _ _ n1 n4 (ev _ _ _ (by omega) (by omega)))
      have : curl (fun p q => ang (F p q) (F (p + 1) q)) (fun p q => ang (F p q) (F p (q + 1))) p q = 0 := by
        refine zero_of_angle ?_ ?_
        · simp only [curl, Real.Angle.coe_add, Real.Angle.coe_sub]
          rw [ang_coe (nF _ _) (nF _ _), ang_coe (nF _ _) (nF _ _), ang_coe (nF _ _) (nF _ _), ang_coe (nF _ _) (nF _ _)]; abel
        · rw [curl, abs_lt]; constructor <;> linarith [Real.pi_gt_three, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
      simp only [this, mul_zero, abs_zero, le_refl]
  have e1 := abs_le.1 (xF n le_rfl _ _ (nV n le_rfl) (dV n le_rfl))
  have e0 := abs_le.1 (xF 0 (Nat.zero_le _) _ _ (nV 0 (Nat.zero_le _)) (dV 0 (Nat.zero_le _)))
  have r1 := abs_le.1 r1
  have r2 := abs_le.1 r2
  exact abs_le.2 ⟨by linarith [e1.1, e1.2, e0.1, e0.2, r1.1, r1.2, r2.1, r2.2], by linarith [e1.1, e1.2, e0.1, e0.2, r1.1, r1.2, r2.1, r2.2]⟩

/-- `lift_step`, if the piece is seen from `z` without crossing the ray opposite to its start. -/
lemma lift_step' {γ : C(𝕀, ℂ)} {z : ℂ} {L : 𝕀 → ℂ} (hL : IsLiftI γ z L) (s t : 𝕀) (sl : ∀ u, (γ (affI s t u) - z) / (γ s - z) ∈ slitPlane) : (L t - L s).im = ang (γ s - z) (γ t - z) := by
  have n : γ s - z ≠ 0 := sub_ne_zero.2 (hL.ne s)
  have h1 : IsLiftI (γ.comp (affI s t)) z (L ∘ affI s t) := hL.comp _
  have h2 : IsLiftI (γ.comp (affI s t)) z (fun u => log ((γ (affI s t u) - z) / (γ s - z)) + L s) := by
    refine ⟨(Continuous.clog (by fun_prop) sl).add continuous_const, fun u => ?_⟩
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (sl u)), hL.2, div_mul_cancel₀ _ n]; rfl
  have := lift_diff h1 h2 0 1
  simp only [Function.comp_apply, affI_zero, affI_one, div_self n, log_one] at this
  rw [this]; simp [ang, log_im]

lemma wind_sum' {γ : C(𝕀, ℂ)} (hl : γ 0 = γ 1) {z : ℂ} (hz : ∀ t, γ t ≠ z) {N : ℕ} {τ : ℕ → 𝕀} (h0 : τ 0 = 0) (h1 : τ N = 1) (h : ∀ i < N, ∀ u, (γ (affI (τ i) (τ (i + 1)) u) - z) / (γ (τ i) - z) ∈ slitPlane) :
    ∑ i ∈ Finset.range N, ang (γ (τ i) - z) (γ (τ (i + 1)) - z) = 2 * Real.pi * wind γ z := by
  obtain ⟨L, hL⟩ := exists_liftI hz
  rw [Finset.sum_congr rfl fun i hi => (lift_step' hL (τ i) (τ (i + 1)) (h i (Finset.mem_range.1 hi))).symm]
  simp only [sub_im]
  rw [Finset.sum_range_sub (fun i => (L (τ i)).im), h0, h1, ← sub_im, ← delta_eq hL, delta_eq_wind hl]
  simp; ring

lemma slit_near {a b : ℂ} (h : ‖b - a‖ < ‖a‖) : b / a ∈ slitPlane := by
  have n : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have e : b / a = 1 + (b - a) / a := by field_simp; ring
  have : ‖(b - a) / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 n)]; exact h
  rw [e, add_re, one_re]
  linarith [(abs_lt.1 ((abs_re_le_norm _).trans_lt this)).1]

/-- Two points on a line, seen from a point off it. -/
lemma slit_line {h a b : ℂ} (h0 : h ≠ 0) (hab : a.im = b.im) (ha : a.im ≠ 0) : (h * b) / (h * a) ∈ slitPlane := by
  rw [mul_div_mul_left _ _ h0]
  have na : a ≠ 0 := fun e => ha (by rw [e, zero_im])
  have q := normSq_pos.2 na
  rw [mem_slitPlane_iff, div_re, div_im, ← hab]
  by_cases c : b.re = a.re
  · left
    rw [c, ← add_div]
    refine div_pos ?_ q
    have := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg a.re]
  · right
    rw [← sub_div]
    refine div_ne_zero ?_ q.ne'
    rw [show a.im * a.re - b.re * a.im = a.im * (a.re - b.re) by ring]
    exact mul_ne_zero ha (sub_ne_zero.2 (Ne.symm c))

/-- **The turning along a chain is bounded by the area.** `γ` is a loop, `τ_0 = 0, …, τ_{n+K} = 1` times on it. Up to `τ_n` the steps are at most `|h|/2`, and numbers `x_i` are given that are at an angle `≤ 1` at points at distance `≤ 25|h|`.
From `τ_n` on the loop runs along a straight segment, with steps `h`. Then the numbers turn by at most `2 + πK + 16·∫|w|/|h|²`. -/
theorem turn_area {γ : C(𝕀, ℂ)} (hl : γ 0 = γ 1) {τ : ℕ → 𝕀} {x : ℕ → ℂ} {n K : ℕ} {h : ℂ} (h0 : h ≠ 0) (τ0 : τ 0 = 0) (τ1 : τ (n + K) = 1) (nx : ∀ i, x i ≠ 0)
    (fine : ∀ i < n, ∀ t, ‖γ (affI (τ i) (τ (i + 1)) t) - γ (τ i)‖ ≤ ‖h‖ / 2) (close : ∀ i ≤ n, ∀ j ≤ n, ‖γ (τ i) - γ (τ j)‖ ≤ 25 * ‖h‖ → |ang (x i) (x j)| ≤ 1) (rest : ∀ i ≤ K, γ (τ (n + i)) = γ (τ n) + (i : ℝ) * h)
    (line : ∀ i < K, ∀ t, ∃ r : ℝ, γ (affI (τ (n + i)) (τ (n + i + 1)) t) = γ (τ n) + r * h) (dense : ∀ t, (∃ i ≤ n, ‖γ t - γ (τ i)‖ ≤ ‖h‖ / 2) ∨ ∃ r : ℝ, γ t = γ (τ n) + r * h)
    {W : ℝ} (W0 : 0 ≤ W) (hW : windArea γ ≤ ENNReal.ofReal W) : |∑ i ∈ Finset.range n, ang (x i) (x (i + 1))| ≤ 2 + Real.pi * K + 16 * W / ‖h‖ ^ 2 := by
  classical
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  set B := γ (τ n) with hB
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i ≤ n + K, ‖(γ (τ i) - B) / h‖ ≤ m := by
    obtain ⟨S, hS⟩ := ((Finset.range (n + K + 1)).image fun i => ‖(γ (τ i) - B) / h‖).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_ge S
    exact ⟨m, fun i hi => (hS (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))).trans hm⟩
  let o : ℂ := ⟨m, m⟩
  let X : ℕ → ℂ := fun i => (γ (τ i) - B) / h + o
  let Z : ℕ → ℕ → ℂ := fun p q => B + h * (ctr p q - o)
  have eX : ∀ i p q, γ (τ i) - Z p q = h * (X i - ctr p q) := fun i p q => by simp only [X, Z]; field_simp; ring
  have eL : ∀ (r : ℝ) p q, B + r * h - Z p q = h * ((r : ℂ) + o - ctr p q) := fun r p q => by simp only [Z]; ring
  have imL : ∀ (r : ℝ) p q, ((r : ℂ) + o - ctr p q).im = m - (q + 1 / 2) := fun r p q => by simp [o, ctr]
  have half : ∀ q : ℕ, 1 / 2 ≤ |(m : ℝ) - (q + 1 / 2)| := fun q => by
    rcases lt_or_ge q m with c | c
    · have : (q : ℝ) + 1 ≤ m := by exact_mod_cast c
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (m : ℝ) ≤ q := by exact_mod_cast c
      rw [abs_of_nonpos (by linarith)]; linarith
  have dX : ∀ i j, ‖X i - X j‖ = ‖γ (τ i) - γ (τ j)‖ / ‖h‖ := fun i j => by
    rw [← norm_div]; congr 1; simp only [X]; ring
  -- the loop stays away from the centres of the far cells
  have away : ∀ p q, (∀ i ≤ n, 11 ≤ ‖X i - ctr p q‖) → ∀ t, ‖h‖ / 2 ≤ ‖γ t - Z p q‖ := fun p q hc t => by
    rcases dense t with ⟨i, hi, hd⟩ | ⟨r, hr⟩
    · have b := norm_sub_norm_le (γ (τ i) - Z p q) (-(γ t - γ (τ i)))
      rw [norm_neg, sub_neg_eq_add, show γ (τ i) - Z p q + (γ t - γ (τ i)) = γ t - Z p q by ring, eX, norm_mul] at b
      nlinarith [hc i hi]
    · rw [hr, eL, norm_mul]
      have := (half q).trans ((imL r p q) ▸ abs_im_le_norm ((r : ℂ) + o - ctr p q))
      nlinarith
  have key := chain_rest (X := X) (x := x) (n := n) (K := K) (M := 2 * m) (u := m) (v := m) (w := fun p q => wind γ (Z p q)) (fun i hi => by
      have a := (abs_le.1 ((abs_re_le_norm _).trans (hm i hi))).1
      have b := (abs_le.1 ((abs_im_le_norm _).trans (hm i hi))).1
      simp only [X, o, add_re, add_im]; exact ⟨by linarith, by linarith⟩) (fun i hi => by
      have a := (abs_le.1 ((abs_re_le_norm _).trans (hm i hi))).2
      have b := (abs_le.1 ((abs_im_le_norm _).trans (hm i hi))).2
      simp only [X, o, add_re, add_im]; push_cast; exact ⟨by linarith, by linarith⟩) (by simp only [X, τ0, τ1, hl]) (fun i hi => by
      simp only [X, rest i hi]
      rw [show B + ((i : ℝ) : ℂ) * h - B = ((i : ℝ) : ℂ) * h by ring, mul_div_cancel_right₀ _ h0]
      apply Complex.ext <;> simp [o, pt]; ring) nx (fun i hi => by
      rw [dX, div_le_iff₀ hn]
      have := fine i hi 1
      rw [affI_one] at this
      linarith) (fun i hi j hj hij => close i hi j hj (by rwa [dX, div_le_iff₀ hn] at hij)) (fun p q hc => by
      rw [← wind_sum' hl (z := Z p q) (fun t e => by have := away p q hc t; rw [e, sub_self, norm_zero] at this; linarith) τ0 τ1 (fun i hi t => by
        rcases lt_or_ge i n with c | c
        · refine slit_near ?_
          rw [show γ (affI (τ i) (τ (i + 1)) t) - Z p q - (γ (τ i) - Z p q) = γ (affI (τ i) (τ (i + 1)) t) - γ (τ i) by ring, eX, norm_mul]
          nlinarith [fine i c t, hc i c.le]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le c
          obtain ⟨r, hr⟩ := line k (by omega) t
          rw [hr, rest k (by omega), eL, eL]
          refine slit_line h0 (by rw [imL, imL]) ?_
          rw [imL]; intro e
          have := half q
          rw [e, abs_zero] at this
          linarith)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eX, eX, ang, ang, mul_div_mul_left _ _ h0])
  refine key.trans ?_
  -- the area: disjoint discs of radius `|h|/2` about the centres
  set S := (Finset.range (2 * m) ×ˢ Finset.range (2 * m)).filter (fun c => ∀ i ≤ n, 11 ≤ ‖X i - ctr c.1 c.2‖) with hS
  have disj : (S : Set (ℕ × ℕ)).PairwiseDisjoint fun c => Metric.ball (Z c.1 c.2) (‖h‖ / 2) := by
    rintro ⟨p, q⟩ - ⟨p', q'⟩ - hne
    refine Metric.ball_disjoint_ball ?_
    rw [add_halves, dist_eq_norm, show Z p q - Z p' q' = h * (ctr p q - ctr p' q') by simp only [Z]; ring, norm_mul]
    refine le_mul_of_one_le_right hn.le ?_
    have int : ∀ a b : ℕ, a ≠ b → 1 ≤ |(a : ℝ) - b| := fun a b hab => by
      have : 1 ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hab))
      exact_mod_cast this
    by_cases c : p = p'
    · refine (int q q' fun e => hne (by rw [c, e])).trans ?_
      refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
      simp [ctr]
    · refine (int p p' c).trans ?_
      refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
      simp [ctr]
  have area : (∑ c ∈ S, |(wind γ (Z c.1 c.2) : ℝ)|) * (Real.pi * (‖h‖ / 2) ^ 2) ≤ W := by
    rw [← ENNReal.ofReal_le_ofReal_iff W0]
    refine le_trans ?_ hW
    calc ENNReal.ofReal ((∑ c ∈ S, |(wind γ (Z c.1 c.2) : ℝ)|) * (Real.pi * (‖h‖ / 2) ^ 2)) = ∑ c ∈ S, ∫⁻ _ in Metric.ball (Z c.1 c.2) (‖h‖ / 2), ‖(wind γ (Z c.1 c.2) : ℝ)‖ₑ := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [setLIntegral_const, Complex.volume_ball, ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
          congr 2
          exact ENNReal.ofReal_coe_nnreal (p := NNReal.pi)
      _ = ∑ c ∈ S, ∫⁻ z in Metric.ball (Z c.1 c.2) (‖h‖ / 2), ‖(wind γ z : ℝ)‖ₑ := by
          refine Finset.sum_congr rfl fun c hc => setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
          rw [wind_const hl (z := Z c.1 c.2) (z' := z) (away _ _ (Finset.mem_filter.1 hc).2) (by rwa [← dist_eq_norm])]
      _ = ∫⁻ z in ⋃ c ∈ S, Metric.ball (Z c.1 c.2) (‖h‖ / 2), ‖(wind γ z : ℝ)‖ₑ := (lintegral_biUnion_finset disj (fun _ _ => Metric.isOpen_ball.measurableSet) _).symm
      _ ≤ windArea γ := setLIntegral_le_lintegral _ _
  have : 4 * Real.pi * ∑ c ∈ S, |(wind γ (Z c.1 c.2) : ℝ)| ≤ 16 * W / ‖h‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

lemma back_line (β : C(𝕀, ℂ)) {t : 𝕀} (h : 1 / 2 ≤ (t : ℝ)) : back β t = β 1 + ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * (β 0 - β 1) := by
  rcases Gap.Loops.cat_cases β (seg (β 1) (β 0)) (by simp [seg]) t with ⟨v, hv, h', e⟩ | ⟨v, hv, -, e⟩
  · have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [back, e, show v = 1 from Subtype.ext (by rw [hv, ht]; norm_num), ht]; norm_num
  · rw [back, e, ← hv]; simp only [seg, ContinuousMap.coe_mk]; ring

/-- **THE PRICE OF A TURN, for continuous arcs.** `β` is an arc, `ψ` a continuous angle along `β` that at points of `β` at distance `≤ 5δ` differs by at most `1`, modulo `2π`. `ℓ` = distance of the ends, `∫|w| ≤ W` for the loop "`β`, then
the segment back". Then `|ψ(1) - ψ(0)| ≤ 3 + 38ℓ/δ + 2304W/δ²`. -/
theorem arc_price {β : C(𝕀, ℂ)} {ψ : 𝕀 → ℝ} (hψ : Continuous ψ) {δ : ℝ} (hδ : 0 < δ) (hF : ∀ s t, ‖β s - β t‖ ≤ 5 * δ → |ang (exp (ψ s * I)) (exp (ψ t * I))| ≤ 1) {W : ℝ} (W0 : 0 ≤ W)
    (hW : windArea (back β) ≤ ENNReal.ofReal W) : |ψ 1 - ψ 0| ≤ 3 + 38 * ‖β 1 - β 0‖ / δ + 2304 * W / δ ^ 2 := by
  set ℓ := ‖β 1 - β 0‖ with hℓ
  have ℓ0 : 0 ≤ ℓ := norm_nonneg _
  have Wd : 0 ≤ W / δ ^ 2 := by positivity
  have pl := Real.pi_lt_d2
  rcases le_or_gt ℓ δ with hs | hs
  · -- close ends: the segment belongs to the controlled part
    obtain ⟨τ, x, N, c, sum⟩ := close_chain hψ hδ hs hF
    have nh : ‖((δ / 11 : ℝ) : ℂ)‖ = δ / 11 := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have T := turn_area (γ := back β) (back_loop β) (τ := τ) (x := x) (n := N) (K := 0) (h := ((δ / 11 : ℝ) : ℂ)) (by exact_mod_cast (by positivity : δ / 11 ≠ 0)) c.first c.last c.ne
      (fun i hi t => by rw [nh]; linarith [c.fine i hi t]) (fun i hi j hj hij => c.close i hi j hj (by rw [nh] at hij; linarith)) (fun i hi => by
        obtain rfl : i = 0 := Nat.le_zero.1 hi
        simp)
      (fun i hi => absurd hi (by omega)) (fun t => Or.inl (by obtain ⟨i, hi, d⟩ := c.dense t; exact ⟨i, hi, by rw [nh]; linarith⟩)) W0 hW
    rw [nh, sum, show 16 * W / (δ / 11) ^ 2 = 1936 * (W / δ ^ 2) by field_simp; ring] at T
    have e := abs_le.1 (hF 1 0 (by linarith))
    have T := abs_le.1 T
    have q : 0 ≤ 38 * ℓ / δ := by positivity
    rw [show 2304 * W / δ ^ 2 = 2304 * (W / δ ^ 2) by ring]
    simp only [Nat.cast_zero, mul_zero] at T
    exact abs_le.2 ⟨by linarith [T.1, T.2, e.1, e.2], by linarith [T.1, T.2, e.1, e.2]⟩
  · -- the segment is a row of `K` lattice edges
    have ℓp : 0 < ℓ := hδ.trans hs
    set K := ⌈11 * ℓ / δ⌉₊ with hK
    have K1 : 11 * ℓ / δ ≤ K := Nat.le_ceil _
    have big : 1 ≤ ℓ / δ := (one_le_div hδ).2 hs.le
    have K2 : (K : ℝ) ≤ 12 * (ℓ / δ) := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 11 * ℓ / δ)).le
      rw [← hK, show 11 * ℓ / δ = 11 * (ℓ / δ) by ring] at this
      linarith
    have K0 : (0 : ℝ) < K := (by positivity : 0 < 11 * ℓ / δ).trans_le K1
    set h : ℂ := (β 0 - β 1) / ((K : ℝ) : ℂ) with hh
    have Kc : ((K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
    have nh : ‖h‖ = ℓ / K := by rw [hh, norm_div, norm_real, Real.norm_of_nonneg K0.le, norm_sub_rev]
    have h1 : ‖h‖ ≤ δ / 11 := by
      rw [nh, div_le_div_iff₀ K0 (by norm_num)]
      rw [div_le_iff₀ hδ] at K1; linarith
    have h2 : δ / 12 ≤ ‖h‖ := by
      rw [nh, le_div_iff₀ K0]
      have := mul_le_mul_of_nonneg_left K2 hδ.le
      rw [show δ * (12 * (ℓ / δ)) = 12 * ℓ by field_simp] at this
      linarith
    have hp : 0 < ‖h‖ := by linarith
    have hne : h ≠ 0 := norm_pos_iff.1 hp
    -- the fine subdivision of `β`
    obtain ⟨d1, d1p, u1⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (back β).continuous) (‖h‖ / 2) (by positivity)
    obtain ⟨d2, d2p, u2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hψ) 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / min d1 d2)
    have dp : 0 < min d1 d2 := lt_min d1p d2p
    have n0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / min d1 d2).trans hn
    have hn' : 1 / (n : ℝ) < min d1 d2 := by rw [div_lt_iff₀ dp] at hn; rw [div_lt_iff₀ n0]; linarith
    have hd : 1 / (2 * (n : ℝ)) ≤ 1 / n := one_div_le_one_div_of_le n0 (by linarith)
    let τ : ℕ → 𝕀 := fun i => if i ≤ n then projIcc 0 1 zero_le_one ((i : ℝ) / (2 * n)) else projIcc 0 1 zero_le_one (1 / 2 + ((i : ℝ) - n) / (2 * K))
    let σ : ℕ → 𝕀 := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / n)
    have eτ : ∀ i ≤ n, (τ i : ℝ) = i / (2 * n) := fun i hi => by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      simp only [τ, ite_eq_left hi]; rw [projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩]
    have eσ : ∀ i ≤ n, (σ i : ℝ) = i / n := fun i hi => by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      simp only [σ]; rw [projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one n0).2 this⟩]
    have eρ : ∀ i ≤ K, (τ (n + i) : ℝ) = 1 / 2 + i / (2 * K) := fun i hi => by
      have hi' : (i : ℝ) ≤ K := by exact_mod_cast hi
      rcases Nat.eq_zero_or_pos i with rfl | c
      · rw [add_zero, eτ n le_rfl]; field_simp; simp
      · have q : (i : ℝ) / (2 * K) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        have q' : 0 ≤ (i : ℝ) / (2 * K) := by positivity
        simp only [τ]
        rw [ite_eq_right (by omega), show (((n + i : ℕ) : ℝ) - n) = i by push_cast; ring, projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    have half : ∀ i ≤ K, 1 / 2 ≤ (τ (n + i) : ℝ) := fun i hi => by
      rw [eρ i hi]
      have : 0 ≤ (i : ℝ) / (2 * K) := by positivity
      linarith
    have τn : back β (τ n) = β 1 := by
      rw [back_line β (by simpa using half 0 (Nat.zero_le _)), eτ n le_rfl, show 2 * ((n : ℝ) / (2 * n)) - 1 = 0 by field_simp; ring]; simp
    have on : ∀ t : 𝕀, 1 / 2 ≤ (t : ℝ) → ∃ r : ℝ, back β t = back β (τ n) + r * h := fun t ht => ⟨(2 * (t : ℝ) - 1) * K, by
      rw [back_line β ht, τn, hh, ofReal_mul]; field_simp⟩
    have T := turn_area (γ := back β) (back_loop β) (τ := τ) (x := fun i => exp (ψ (σ i) * I)) (n := n) (K := K) (h := h) hne (Subtype.ext (by rw [eτ 0 (Nat.zero_le _)]; simp))
      (Subtype.ext (by rw [eρ K le_rfl, show (K : ℝ) / (2 * K) = 1 / 2 by field_simp]; norm_num)) (fun i => Complex.exp_ne_zero _) (fun i hi t => by
        rw [← dist_eq_norm]
        refine (u1 ?_).le
        rw [Subtype.dist_eq, affI_val, eτ i hi.le, eτ (i + 1) hi, Real.dist_eq, show (1 - (t : ℝ)) * (i / (2 * n)) + t * ((i + 1 : ℕ) / (2 * n)) - i / (2 * n) = t * (1 / (2 * n)) by push_cast; ring,
          abs_of_nonneg (mul_nonneg t.2.1 (by positivity))]
        have a : (t : ℝ) * (1 / (2 * n)) ≤ 1 / (2 * n) := mul_le_of_le_one_left (by positivity) t.2.2
        exact (a.trans hd).trans_lt (hn'.trans_le (min_le_left _ _)))
      (fun i hi j hj hij => hF _ _ (by
        rw [back_first β (u := σ i) (by rw [eσ i hi, eτ i hi]; field_simp), back_first β (u := σ j) (by rw [eσ j hj, eτ j hj]; field_simp)] at hij
        linarith))
      (fun i hi => by
        rw [back_line β (half i hi), eρ i hi, τn, hh, show 2 * (1 / 2 + (i : ℝ) / (2 * K)) - 1 = i / K by field_simp; ring, ofReal_div]; ring)
      (fun i hi t => on _ (by
        rw [affI_val, add_assoc]
        have a := half i hi.le
        have b := half (i + 1) hi
        nlinarith [t.2.1, t.2.2]))
      (fun t => by
        rcases le_or_gt (1 / 2) (t : ℝ) with c | c
        · exact Or.inr (on t c)
        · have hle : ⌊(t : ℝ) * (2 * n)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
          refine Or.inl ⟨⌊(t : ℝ) * (2 * n)⌋₊, hle, ?_⟩
          rw [← dist_eq_norm]
          refine (u1 ?_).le
          rw [Subtype.dist_eq, eτ _ hle, Real.dist_eq]
          have a := Nat.floor_le (mul_nonneg t.2.1 (by positivity : (0 : ℝ) ≤ 2 * n))
          have b := Nat.lt_floor_add_one ((t : ℝ) * (2 * n))
          have e : (t : ℝ) - ⌊(t : ℝ) * (2 * n)⌋₊ / (2 * n) = ((t : ℝ) * (2 * n) - ⌊(t : ℝ) * (2 * n)⌋₊) * (1 / (2 * n)) := by field_simp
          rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
          have c : ((t : ℝ) * (2 * n) - ⌊(t : ℝ) * (2 * n)⌋₊) * (1 / (2 * n)) ≤ 1 * (1 / (2 * n)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [hn'.trans_le (min_le_left d1 d2)]) W0 hW
    have A : ∑ i ∈ Finset.range n, ang (exp (ψ (σ i) * I)) (exp (ψ (σ (i + 1)) * I)) = ψ 1 - ψ 0 := by
      have s1 : σ n = 1 := Subtype.ext (by rw [eσ n le_rfl, div_self n0.ne']; rfl)
      have s0 : σ 0 = 0 := Subtype.ext (by rw [eσ 0 (Nat.zero_le _)]; simp)
      rw [← s1, ← s0, ← Finset.sum_range_sub (fun i => ψ (σ i))]
      refine Finset.sum_congr rfl fun i hi => ang_exp _ _ ?_
      have hi := Finset.mem_range.1 hi
      have : dist (σ (i + 1)) (σ i) < d2 := by
        rw [Subtype.dist_eq, eσ i hi.le, eσ (i + 1) hi, Real.dist_eq, show ((i + 1 : ℕ) : ℝ) / n - i / n = 1 / n by push_cast; ring, abs_of_nonneg (by positivity)]
        exact hn'.trans_le (min_le_right _ _)
      have := u2 this
      rw [Real.dist_eq] at this
      linarith [Real.pi_gt_three]
    rw [A] at T
    have r1 : Real.pi * K ≤ 38 * ℓ / δ := by
      rw [show 38 * ℓ / δ = 38 * (ℓ / δ) by ring]
      nlinarith [Real.pi_pos]
    have r2 : 16 * W / ‖h‖ ^ 2 ≤ 2304 * W / δ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [mul_le_mul_of_nonneg_left this W0]
    linarith

end Gap.ParW343

