import Mathlib
import Gap.ParW470
import Gap.ParW471
import Gap.ParW473
import Gap.ParW474
import Gap.ParW475
import Gap.ParW476
import Gap.ParW478
import Gap.ParW500
import Gap.ParW501

/-!
# ParW502: no small window is the roughest of its surroundings

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem A; compare Lemma 4.4 and Proposition 4.6 there.

**`key`**: let `g` be Hölder with an exponent `a ≤ 1/2` on `[A, B]`, its dilates without essential square (`EssP`). Then no small window `(x, t)` with `|Δ²_t g(x)| ≥ N(1 + |slope|)t²` has nearly the largest second difference of its surroundings.
*Proof.* Limits of rescaled functions as in `ParW476`; the condition with `N` makes the error of second order small. If `max(1, |slope|)·t/e` stays bounded, the limit is not affine and has an essential square by `ParW478` or an essential level quadruple by `ParW471`;
if not, its second differences do not depend on the place.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW502
open Gap.ParW470 Gap.ParW471 Gap.ParW473 Gap.ParW474 Gap.ParW475 Gap.ParW476 Gap.ParW478 Gap.ParW500 Gap.ParW501

variable {g : ℝ → ℝ} {C : Set ℝ} {a A B H : ℝ}

/-! ## The limit has an essential point -/

lemma essG_psi {P : ℝ → ℝ} (E : Ess P univ) : EssG (Lab 0 P) {z | W z ≠ 0} := by
  obtain ⟨h, M, v, ch, ih, dM, hh, T⟩ := E
  exact ⟨h, M, v, ch, ih, dM, fun x hx => W_ne.2 (hh x hx).2.2.2.2, by simp only [Lab_zero]; exact T⟩

lemma essG_lab {P : ℝ → ℝ} (E : EssT P univ univ) : EssG (Lab 1 P) {z | W z ≠ 0} := by
  obtain ⟨h, M, v, ch, ih, dM, hh, T⟩ := E
  exact ⟨h, M, v, ch, ih, dM, fun x hx => W_ne.2 (hh x hx).2.2.2.2.1, T⟩

lemma lab_cont {s : ℝ} {P : ℝ → ℝ} (cP : Continuous P) : Continuous (Lab s P) :=
  continuousOn_univ.1 (Lab_cont (h := fun z => z) cP.continuousOn continuousOn_id fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩)

/-- **Limits that are not affine**: a function that is not affine and locally Hölder has an essential point for the labels with every parameter `s ≥ 0`: Theorem 3.1 for `s = 0`, Theorem B for `s > 0`. -/
theorem limit_ess {P : ℝ → ℝ} (cP : Continuous P) (hP : LocHol P univ) (na : ¬ ∃ m k, ∀ x, P x = m * x + k) {s : ℝ} (s0 : 0 ≤ s) : EssG (Lab s P) {z | W z ≠ 0} := by
  rcases s0.eq_or_lt with e | s0
  · rw [← e]
    exact essG_psi (not_not.1 fun h => na ((theoremW4 cP).1 h))
  · let P' : ℝ → ℝ := fun x => P x / s
    have cP' : Continuous P' := cP.div_const s
    have hP' : LocHol P' univ := fun x hx => by
      obtain ⟨a, a0, H, δ, δ0, h⟩ := hP x hx
      refine ⟨a, a0, H / s, δ, δ0, fun y hy z hz => ?_⟩
      have := h y hy z hz
      rw [show P' y - P' z = (P y - P z) / s by simp only [P']; ring, abs_div, abs_of_pos s0, div_le_iff₀ s0]
      calc _ ≤ _ := this
        _ = _ := by field_simp
    have E : EssT P' univ univ := not_not.1 fun h => na (by
      obtain ⟨m, k, hm⟩ := (theoremT isOpen_univ ordConnected_univ hP' isOpen_univ univ_nonempty).1 h
      refine ⟨s * m, s * k, fun x => ?_⟩
      have := hm x (mem_univ x)
      simp only [P'] at this; field_simp at this; linarith)
    obtain ⟨T, T1, ε, ε0, Λ, Λ0, key⟩ := limit_cell (lab_cont (s := 1) cP') (essG_lab E)
    have ex : ∀ z j, Lab s P (wc 0 0 s 1 z) j = s * Lab 1 P' z j := fun z j => by
      have q : ∀ w, s * P' w = P w := fun w => by simp only [P']; field_simp
      fin_cases j
      · show (0 + s * z 0) - P (0 + 1 * z 1) = s * (z 0 - P' (z 1)); simp only [zero_add, one_mul]; rw [← q]; ring
      · show (0 + s * z 0) + s * ((0 + 1 * z 3) - (0 + 1 * z 2)) - P (0 + 1 * z 2) = s * (z 0 + 1 * (z 3 - z 2) - P' (z 2)); simp only [zero_add, one_mul]; rw [← q]; ring
      · show (0 + s * z 0) + s * (((0 + 1 * z 3) - (0 + 1 * z 2)) - ((0 + 1 * z 2) - (0 + 1 * z 1))) - P (0 + 1 * z 3) = s * (z 0 + 1 * ((z 3 - z 2) - (z 2 - z 1)) - P' (z 3)); simp only [zero_add, one_mul]; rw [← q]; ring
      · show (0 + s * z 0) - s * ((0 + 1 * z 2) - (0 + 1 * z 1)) - P ((0 + 1 * z 1) - (0 + 1 * z 2) + (0 + 1 * z 3)) = s * (z 0 - 1 * (z 2 - z 1) - P' (z 1 - z 2 + z 3)); simp only [zero_add, one_mul]; rw [← q]; ring
    refine key (Lab s P) {z | W z ≠ 0} 0 0 s 1 0 s0 one_pos ?_ (fun z hz j => ?_) fun z hz hW _ => (W_wc one_ne_zero).2 hW
    · refine ((lab_cont cP).comp (continuous_pi fun i => ?_)).continuousOn
      fin_cases i
      · show Continuous fun z : Fin 4 → ℝ => 0 + s * z 0; fun_prop
      · show Continuous fun z : Fin 4 → ℝ => 0 + 1 * z 1; fun_prop
      · show Continuous fun z : Fin 4 → ℝ => 0 + 1 * z 2; fun_prop
      · show Continuous fun z : Fin 4 → ℝ => 0 + 1 * z 3; fun_prop
    · rw [ex, sub_zero, sub_self, abs_zero]; positivity

/-! ## No window is the roughest of its surroundings -/

/-- **Key lemma for dilates.** `g` Hölder on `[A, B]`, its dilates without essential square. No small window whose surroundings are not rougher than `4ω(T)` times the window itself has `|Δ²| ≥ N(1 + |slope|)t²`. -/
theorem key (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ r : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (r0 : 0 < r) (nE : ¬ EssP g (Icc A B) C r) :
    ∃ S N τ : ℝ, 1 ≤ S ∧ 0 < N ∧ 0 < τ ∧ ∀ x t, 0 < t → t ≤ τ → A ≤ x - S * t → x + S * t ≤ B → d2 g x t ≠ 0 → N * ((1 + |sl g x t|) * t ^ 2) ≤ |d2 g x t| →
      ¬ ∀ x' h, 0 < h → x - S * t ≤ x' - h → x' + h ≤ x + S * t → |d2 g x' h| ≤ 4 * om a (h / t) * |d2 g x t| := by
  by_contra hcon
  push Not at hcon
  have data : ∀ n : ℕ, ∃ x t : ℝ, 0 < t ∧ t ≤ 1 / ((n : ℝ) + 1) ∧ A ≤ x - ((n : ℝ) + 1) * t ∧ x + ((n : ℝ) + 1) * t ≤ B ∧ d2 g x t ≠ 0 ∧
      (∀ x' h, 0 < h → x - ((n : ℝ) + 1) * t ≤ x' - h → x' + h ≤ x + ((n : ℝ) + 1) * t → |d2 g x' h| ≤ 4 * om a (h / t) * |d2 g x t|) ∧
      ((n : ℝ) + 1) * ((1 + |sl g x t|) * t ^ 2) ≤ |d2 g x t| := fun n => by
    obtain ⟨x, t, h1, h2, h3, h4, h5, h6, h7⟩ := hcon ((n : ℝ) + 1) ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity) (by positivity)
    exact ⟨x, t, h1, h2, h3, h4, h5, h7, h6⟩
  choose x t t0 tn lA rB dne grow alt using data
  let e : ℕ → ℝ := fun n => |d2 g (x n) (t n)|
  have e0 : ∀ n, 0 < e n := fun n => abs_pos.2 (dne n)
  let κ : ℕ → ℝ := fun n => sl g (x n) (t n)
  let p : ℕ → ℝ → ℝ := fun n ξ => (g (x n + t n * ξ) - g (x n) - κ n * t n * ξ) / e n
  have geq : ∀ n ξ, g (x n + t n * ξ) = g (x n) + κ n * t n * ξ + e n * p n ξ := fun n ξ => by
    simp only [p]; rw [mul_div_cancel₀ _ (e0 n).ne']; ring
  let U := hyperfilter ℕ
  have big : ∀ T : ℝ, ∀ᶠ n : ℕ in (U : Filter ℕ), T < (n : ℝ) + 1 := fun T => by
    have : ∀ᶠ n : ℕ in atTop, T < (n : ℝ) + 1 := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).eventually_gt_atTop T
    exact Nat.hyperfilter_le_atTop this
  have inn : ∀ (T : ℝ) (n : ℕ), T < (n : ℝ) + 1 → ∀ ξ ∈ Icc (-T) T, x n + t n * ξ ∈ Icc A B := fun T n hn ξ hξ => by
    have a1 := mul_le_mul_of_nonneg_left (hn.le.trans' hξ.2) (t0 n).le
    have a2 := mul_le_mul_of_nonneg_left (show -((n : ℝ) + 1) ≤ ξ by linarith [hξ.1]) (t0 n).le
    exact ⟨by linarith [lA n], by linarith [rB n]⟩
  have in1 : ∀ n : ℕ, A ≤ x n - t n ∧ x n + t n ≤ B := fun n => by
    have : 0 ≤ (n : ℝ) * t n := mul_nonneg (Nat.cast_nonneg n) (t0 n).le
    exact ⟨by linarith [lA n], by linarith [rB n]⟩
  have dp : ∀ n ξ h, d2 (p n) ξ h = d2 g (x n + t n * ξ) (t n * h) / e n := fun n ξ h => by
    simp only [d2, p]; rw [show x n + t n * (ξ + h) = x n + t n * ξ + t n * h by ring, show x n + t n * (ξ - h) = x n + t n * ξ - t n * h by ring]; field_simp; ring
  have dpb : ∀ (n : ℕ) ξ h, 0 < h → -((n : ℝ) + 1) ≤ ξ - h → ξ + h ≤ (n : ℝ) + 1 → |d2 (p n) ξ h| ≤ 4 * om a h := fun n ξ h h0 l r => by
    have := grow n (x n + t n * ξ) (t n * h) (mul_pos (t0 n) h0) (by nlinarith [mul_le_mul_of_nonneg_left l (t0 n).le]) (by nlinarith [mul_le_mul_of_nonneg_left r (t0 n).le])
    rw [mul_div_cancel_left₀ _ (t0 n).ne'] at this
    rw [dp, abs_div, abs_of_pos (e0 n), div_le_iff₀ (e0 n)]; exact this
  have p0 : ∀ n, p n 0 = 0 := fun n => by simp [p]
  have p1 : ∀ n, p n 1 = p n (-1) := fun n => by
    have : κ n * (2 * t n) = g (x n + t n) - g (x n - t n) := by simp only [κ, sl]; have := t0 n; field_simp
    simp only [p]; congr 1
    rw [mul_one, show x n + t n * -1 = x n - t n by ring]; linarith
  have cp : ∀ (T : ℝ) (n : ℕ), T < (n : ℝ) + 1 → ContinuousOn (p n) (Icc (-T) T) := fun T n hn =>
    (((hg.cont ha).comp (f := fun ξ => x n + t n * ξ) (Continuous.continuousOn (by fun_prop)) (inn T n hn)).sub continuousOn_const |>.sub (Continuous.continuousOn (by fun_prop))).div_const _
  have hol : ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ, T < (n : ℝ) + 1 → ∀ ξ ∈ Icc (-T) T, ∀ η ∈ Icc (-T) T, |p n ξ - p n η| ≤ CH a T * 4 * |ξ - η| ^ a := fun T hT n hn =>
    holder_of_d2 ha ha' hT (by norm_num) (cp T n hn) (p1 n) fun ξ h h0 l r => dpb n ξ h h0 (by linarith) (by linarith)
  have CH0 : ∀ T : ℝ, 1 ≤ T → 0 ≤ CH a T * 4 := fun T hT => by linarith [CH_ge ha hT]
  have bdd : ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ, T < (n : ℝ) + 1 → ∀ ξ ∈ Icc (-T) T, |p n ξ| ≤ CH a T * 4 * T ^ a := fun T hT n hn ξ hξ => by
    have := hol T hT n hn ξ hξ 0 ⟨by linarith, by linarith⟩
    rw [p0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (abs_le.2 hξ) ha.le) (CH0 T hT))
  have self : ∀ ξ : ℝ, ξ ∈ Icc (-(|ξ| + 1)) (|ξ| + 1) := fun ξ => abs_le.1 (by linarith)
  have lim : ∀ ξ, ∃ l, Tendsto (fun n => p n ξ) U (𝓝 l) := fun ξ =>
    ulim U ((big (|ξ| + 1)).mono fun n hn => bdd (|ξ| + 1) (by linarith [abs_nonneg ξ]) n hn ξ (self ξ))
  choose q hq using lim
  have qH : ∀ T : ℝ, 1 ≤ T → ∀ ξ ∈ Icc (-T) T, ∀ η ∈ Icc (-T) T, |q ξ - q η| ≤ CH a T * 4 * |ξ - η| ^ a := fun T hT ξ hξ η hη =>
    le_of_tendsto ((hq ξ).sub (hq η)).abs ((big T).mono fun n hn => hol T hT n hn ξ hξ η hη)
  have cq : Continuous q := continuous_iff_continuousAt.2 fun ξ => by
    have : Hol q (CH a (|ξ| + 1) * 4) a (-(|ξ| + 1)) (|ξ| + 1) := qH _ (by linarith [abs_nonneg ξ])
    exact (this.cont ha).continuousAt (Icc_mem_nhds (by linarith [neg_abs_le ξ]) (by linarith [le_abs_self ξ]))
  have unif : ∀ T : ℝ, 1 ≤ T → ∀ ε > 0, ∀ᶠ n in (U : Filter ℕ), ∀ ξ ∈ Icc (-T) T, |p n ξ - q ξ| ≤ ε := fun T hT ε ε0 =>
    uconv ha (CH0 T hT) ((big T).mono fun n hn => hol T hT n hn) (qH T hT) hq ε0
  have dq : ∀ ξ h, Tendsto (fun n => d2 (p n) ξ h) U (𝓝 (d2 q ξ h)) := fun ξ h => ((hq _).add (hq _)).sub ((hq ξ).const_mul 2)
  have dqb : ∀ ξ h, 0 < h → |d2 q ξ h| ≤ 4 * om a h := fun ξ h h0 =>
    le_of_tendsto (dq ξ h).abs ((big (|ξ| + h)).mono fun n hn => dpb n ξ h h0 (by linarith [neg_abs_le ξ]) (by linarith [le_abs_self ξ]))
  have d1 : |d2 q 0 1| = 1 := by
    refine tendsto_nhds_unique (dq 0 1).abs (tendsto_const_nhds.congr fun n => ?_)
    rw [dp, mul_zero, add_zero, mul_one, abs_div, abs_of_pos (e0 n)]; exact (div_self (e0 n).ne').symm
  have H0 : 0 ≤ H := by
    have := (abs_nonneg _).trans (hg.sl_le (t0 0) (in1 0).1 (in1 0).2 |>.trans' (le_of_eq (abs_of_nonneg (mul_nonneg (abs_nonneg _) (t0 0).le))))
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (t0 0) a)
  have tz : Tendsto t U (𝓝 0) := (squeeze_zero (fun n => (t0 n).le) tn tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop
  have taz : ∀ K : ℝ, Tendsto (fun n => K * t n ^ a) U (𝓝 0) := fun K => by
    have := (tz.rpow_const (Or.inr ha.le) : Tendsto (fun n => t n ^ a) U (𝓝 (0 ^ a))).const_mul K
    rwa [Real.zero_rpow ha.ne', mul_zero] at this
  have ez : ∀ K : ℝ, 0 ≤ K → Tendsto (fun n => e n * K) U (𝓝 0) := fun K K0 =>
    squeeze_zero (fun n => mul_nonneg (e0 n).le K0) (fun n => (mul_le_mul_of_nonneg_right (hg.d2_le (t0 n) (in1 n).1 (in1 n).2) K0).trans (le_of_eq (by ring))) (taz (2 * H * K))
  have rz : ∀ R : ℝ, 0 < R → ∀ᶠ n in (U : Filter ℕ), t n < R := fun R R0 => tz.eventually_lt_const R0
  -- the error of second order is small against `e`
  have errE : ∀ T : ℝ, 1 ≤ T → ∀ ε > 0, ∀ᶠ n in (U : Filter ℕ), ∀ z ∈ Bx (x n) (t n) T, ‖W z‖ ≤ 4 * T * t n ∧ (∀ j, X z j ∈ Icc A B) ∧ ∀ j, |LabP g z j - Lab 1 g z j| ≤ e n * ε := fun T T1 ε ε0 => by
    have T4 : 1 ≤ 4 * T := by linarith
    have oz : Tendsto (fun n => CH a (4 * T) * 4 * (64 * T ^ 2 * t n) ^ a) U (𝓝 0) := by
      have := ((tz.const_mul (64 * T ^ 2)).rpow_const (Or.inr ha.le) : Tendsto (fun n => (64 * T ^ 2 * t n) ^ a) U (𝓝 ((64 * T ^ 2 * 0) ^ a))).const_mul (CH a (4 * T) * 4)
      rwa [mul_zero, Real.zero_rpow ha.ne', mul_zero] at this
    filter_upwards [big (4 * T), big (128 * T ^ 2 / ε), rz (1 / (64 * T ^ 2)) (by positivity), oz.eventually_lt_const (show 0 < ε / 2 by positivity)] with n h1 h2 h3 h4 z hz
    obtain ⟨ξ₁, ξ₂, ξ₃, b1, b2, b3, k1, k2, k3⟩ := hz
    have sm : 64 * T ^ 2 * t n ≤ 1 := by have := (lt_div_iff₀ (by positivity)).1 h3; linarith
    obtain ⟨m1, m2, m3⟩ := err (g := g) (p := p n) (x := x n) (t := t n) (κ := κ n) (e := e n) (T := T) (ω := ε / 2) T1 (t0 n) sm (e0 n).le (fun ξ _ => geq n ξ)
      (fun ξ hξ ξ' hξ' d => (hol _ T4 n h1 ξ hξ ξ' hξ').trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) d ha.le) (CH0 _ T4)).trans h4.le)) k1 k2 k3 b1 b2 b3
    refine ⟨m1, fun j => ?_, fun j => (m3 j).trans ?_⟩
    · obtain ⟨ξ, mξ, k⟩ := m2 j; rw [k]; exact inn _ n h1 ξ mξ
    · have q : 64 * T ^ 2 * (1 + |κ n|) * t n ^ 2 ≤ e n * (ε / 2) := by
        have a1 := alt n
        have a2 : 128 * T ^ 2 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ ε0).1 h2
        have a3 : 0 ≤ (1 + |κ n|) * t n ^ 2 := by positivity
        calc 64 * T ^ 2 * (1 + |κ n|) * t n ^ 2 = 128 * T ^ 2 * ((1 + |κ n|) * t n ^ 2) / 2 := by ring
          _ ≤ ((n : ℝ) + 1) * ε * ((1 + |κ n|) * t n ^ 2) / 2 := by gcongr
          _ = ((n : ℝ) + 1) * ((1 + |κ n|) * t n ^ 2) * (ε / 2) := by ring
          _ ≤ _ := by gcongr
      linarith
  have contE : ∀ (T : ℝ) (n : ℕ), 4 * T * t n < 1 / 2 → (∀ z ∈ Bx (x n) (t n) T, ‖W z‖ ≤ 4 * T * t n ∧ (∀ j, X z j ∈ Icc A B)) → ContinuousOn (LabP g) (Bx (x n) (t n) T) := fun T n h h' =>
    LabP_cont (h := fun z => z) (hg.cont ha) continuousOn_id fun z hz => ⟨(h' z hz).1.trans_lt h, (h' z hz).2⟩
  let b : ℕ → ℝ := fun n => κ n * t n / e n
  have be : ∀ n, e n * b n = κ n * t n := fun n => mul_div_cancel₀ _ (e0 n).ne'
  let s : ℕ → ℝ := fun n => t n / e n
  have se : ∀ n, e n * s n = t n := fun n => mul_div_cancel₀ _ (e0 n).ne'
  have s0 : ∀ n, 0 < s n := fun n => div_pos (t0 n) (e0 n)
  let β : ℕ → ℝ := fun n => max 1 |κ n| * t n / e n
  have sβ : ∀ n, |s n| ≤ β n := fun n => by
    rw [abs_of_pos (s0 n)]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (t0 n).le (le_max_left _ _)) (e0 n).le
  have bβ : ∀ n, |b n| ≤ β n := fun n => by
    simp only [b, β]; rw [abs_div, abs_of_pos (e0 n), abs_mul, abs_of_pos (t0 n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (t0 n).le) (e0 n).le
  by_cases cs : ∃ B₀, ∀ᶠ n in (U : Filter ℕ), β n ≤ B₀
  · -- Cases (A) and (C)
    obtain ⟨B₀, hB⟩ := cs
    obtain ⟨b', hb'⟩ := ulim U (hB.mono fun n hn => (bβ n).trans hn)
    obtain ⟨s', hs'⟩ := ulim U (hB.mono fun n hn => (sβ n).trans hn)
    have s0' : 0 ≤ s' := ge_of_tendsto' hs' fun n => (s0 n).le
    let P : ℝ → ℝ := fun ξ => b' * ξ + q ξ
    have cP : Continuous P := by fun_prop
    have lP : LocHol P univ := fun ξ _ => by
      have T1 : 1 ≤ |ξ| + 1 := by linarith [abs_nonneg ξ]
      refine ⟨a, ha, CH a (|ξ| + 1) * 4 + |b'|, 1 / 2, by norm_num, fun y hy z hz => ?_⟩
      have b1 := neg_abs_le ξ; have b2 := le_abs_self ξ
      have k := qH _ T1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩ z ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have k2 : |y - z| ≤ |y - z| ^ a := by
        rcases eq_or_ne y z with e | e
        · rw [e, sub_self, abs_zero]; exact Real.rpow_nonneg le_rfl a
        · calc |y - z| = |y - z| ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (abs_pos.2 (sub_ne_zero.2 e)) (abs_le.2 ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩) (by linarith)
      rw [show P y - P z = (q y - q z) + b' * (y - z) by simp only [P]; ring, add_mul]
      refine (abs_add_le _ _).trans (add_le_add k ?_)
      rw [abs_mul]; gcongr
    have na : ¬ ∃ m k, ∀ x, P x = m * x + k := fun ⟨m, k, hm⟩ => by
      have h0 := hm 0; have h1 := hm 1; have h2 := hm (-1)
      simp only [P] at h0 h1 h2
      have : d2 q 0 1 = 0 := by simp only [d2]; rw [zero_add, zero_sub]; linarith
      rw [this, abs_zero] at d1; exact zero_ne_one d1
    obtain ⟨T, T1, ε, ε0, Λ, Λ0, hA⟩ := limit_cell (lab_cont cP) (limit_ess cP lP na s0')
    have T0 : 0 < T := by linarith
    have T3 : 1 ≤ 3 * T := by linarith
    have nb : ∀ᶠ n in (U : Filter ℕ), |b n - b'| < ε / (12 * T) := by
      have := Metric.tendsto_nhds.1 hb' (ε / (12 * T)) (by positivity)
      simpa [Real.dist_eq] using this
    have ns : ∀ᶠ n in (U : Filter ℕ), |s n - s'| < ε / (16 * T) := by
      have := Metric.tendsto_nhds.1 hs' (ε / (16 * T)) (by positivity)
      simpa [Real.dist_eq] using this
    obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (nb.and (ns.and ((unif (3 * T) T3 (ε / 4) (by positivity)).and ((errE T T1 (ε / 4) (by positivity)).and ((ez Λ Λ0.le).eventually_lt_const hc |>.and
      ((rz (1 / (8 * T)) (by positivity)).and ((rz (r / (4 * T)) (by positivity)).and (big (3 * T))))))))).exists
    have bx : ∀ z, (∀ i, |z i| ≤ T) → wc (c + g (x n)) (x n) (e n) (t n) z ∈ Bx (x n) (t n) T := fun z hz => ⟨z 1, z 2, z 3, hz 1, hz 2, hz 3, rfl, rfl, rfl⟩
    have h6' : 4 * T * t n < 1 / 2 := by have := (lt_div_iff₀ (by positivity)).1 h6; linarith
    have h7' : 4 * T * t n < r := by have := (lt_div_iff₀ (by positivity)).1 h7; linarith
    have hP : ∀ ξ, |ξ| ≤ 3 * T → |(b n * ξ + p n ξ) - P ξ| ≤ ε / 2 := fun ξ hξ => by
      rw [show (b n * ξ + p n ξ) - P ξ = (b n - b') * ξ + (p n ξ - q ξ) by simp only [P]; ring]
      calc _ ≤ |b n - b'| * |ξ| + |p n ξ - q ξ| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ε / (12 * T) * (3 * T) + ε / 4 := by gcongr; exact h3 ξ (abs_le.1 hξ)
        _ = ε / 2 := by field_simp; ring
    have gw : ∀ ξ, g (x n + t n * ξ) = g (x n) + e n * (b n * ξ + p n ξ) := fun ξ => by rw [geq]; linear_combination -ξ * be n
    refine nE (hA (LabP g) (Dom g (Icc A B) C r) (c + g (x n)) (x n) (e n) (t n) c (e0 n) (t0 n) ?_ (fun z hz j => ?_) fun z hz hW hL => ?_)
    · refine (contE T n h6' fun z hz => ⟨(h4 z hz).1, (h4 z hz).2.1⟩).comp (Continuous.continuousOn (continuous_pi fun i => ?_)) fun z hz => bx z hz
      fin_cases i
      · show Continuous fun z : Fin 4 → ℝ => c + g (x n) + e n * z 0; fun_prop
      · show Continuous fun z : Fin 4 → ℝ => x n + t n * z 1; fun_prop
      · show Continuous fun z : Fin 4 → ℝ => x n + t n * z 2; fun_prop
      · show Continuous fun z : Fin 4 → ℝ => x n + t n * z 3; fun_prop
    · have E1 := (h4 _ (bx z hz)).2.2 j
      have z1 := abs_le.1 (hz 1); have z2 := abs_le.1 (hz 2); have z3 := abs_le.1 (hz 3)
      have gen : ∀ R ξ : ℝ, |R| ≤ 4 * T → |ξ| ≤ 3 * T → |e n * ((s n - s') * R - ((b n * ξ + p n ξ) - P ξ))| ≤ e n * (3 * ε / 4) := fun R ξ hR hξ => by
        rw [abs_mul, abs_of_pos (e0 n)]
        refine mul_le_mul_of_nonneg_left ?_ (e0 n).le
        calc _ ≤ |s n - s'| * |R| + |(b n * ξ + p n ξ) - P ξ| := by rw [← abs_mul]; exact abs_sub _ _
          _ ≤ ε / (16 * T) * (4 * T) + ε / 2 := by gcongr; exact hP ξ hξ
          _ = _ := by field_simp; ring
      have E2 : |Lab 1 g (wc (c + g (x n)) (x n) (e n) (t n) z) j - c - e n * Lab s' P z j| ≤ e n * (3 * ε / 4) := by
        have se := se n
        fin_cases j
        · refine le_of_eq_of_le (congrArg abs ?_) (gen 0 (z 1) (by rw [abs_zero]; positivity) (by linarith [hz 1]))
          show c + g (x n) + e n * z 0 - g (x n + t n * z 1) - c - e n * (z 0 - P (z 1)) = _
          rw [gw]; ring
        · refine le_of_eq_of_le (congrArg abs ?_) (gen (z 3 - z 2) (z 2) (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [hz 2]))
          show c + g (x n) + e n * z 0 + 1 * ((x n + t n * z 3) - (x n + t n * z 2)) - g (x n + t n * z 2) - c - e n * (z 0 + s' * (z 3 - z 2) - P (z 2)) = _
          rw [gw]; linear_combination -(z 3 - z 2) * se
        · refine le_of_eq_of_le (congrArg abs ?_) (gen ((z 3 - z 2) - (z 2 - z 1)) (z 3) (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith [hz 3]))
          show c + g (x n) + e n * z 0 + 1 * (((x n + t n * z 3) - (x n + t n * z 2)) - ((x n + t n * z 2) - (x n + t n * z 1))) - g (x n + t n * z 3) - c - e n * (z 0 + s' * ((z 3 - z 2) - (z 2 - z 1)) - P (z 3)) = _
          rw [gw]; linear_combination -((z 3 - z 2) - (z 2 - z 1)) * se
        · refine le_of_eq_of_le (congrArg abs ?_) (gen (-(z 2 - z 1)) (z 1 - z 2 + z 3) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
          show c + g (x n) + e n * z 0 - 1 * ((x n + t n * z 2) - (x n + t n * z 1)) - g ((x n + t n * z 1) - (x n + t n * z 2) + (x n + t n * z 3)) - c - e n * (z 0 - s' * (z 2 - z 1) - P (z 1 - z 2 + z 3)) = _
          rw [show (x n + t n * z 1) - (x n + t n * z 2) + (x n + t n * z 3) = x n + t n * (z 1 - z 2 + z 3) by ring, gw]; linear_combination (z 2 - z 1) * se
      have := abs_add_le (LabP g (wc (c + g (x n)) (x n) (e n) (t n) z) j - Lab 1 g (wc (c + g (x n)) (x n) (e n) (t n) z) j) (Lab 1 g (wc (c + g (x n)) (x n) (e n) (t n) z) j - c - e n * Lab s' P z j)
      rw [show ∀ a b c' d : ℝ, a - b + (b - c' - d) = a - c' - d from fun _ _ _ _ => by ring] at this
      calc _ ≤ _ := this
        _ ≤ e n * (ε / 4) + e n * (3 * ε / 4) := add_le_add E1 E2
        _ = _ := by ring
    · obtain ⟨m1, m2, -⟩ := h4 _ (bx z hz)
      exact ⟨(W_wc (t0 n).ne').2 hW, m1.trans_lt h7', fun j => ⟨m2 j, hC _ ((hL j).trans_lt h5)⟩⟩
  · -- Case (B)
    have bz : ∀ B₀, ∀ᶠ n in (U : Filter ℕ), B₀ < β n := fun B₀ => by
      have : ¬ ∀ᶠ n in (U : Filter ℕ), β n ≤ B₀ := fun h => cs ⟨B₀, h⟩
      exact (Ultrafilter.eventually_not.2 this).mono fun n hn => not_le.1 hn
    have const : ∀ η, 0 < η → ∀ a₀ a₁, ¬ D q a₀ η η < D q a₁ η η := fun η η0 a₀ a₁ lt => by
      have ne : a₀ ≠ a₁ := fun h => by rw [h] at lt; exact lt_irrefl _ lt
      set mid := (D q a₀ η η + D q a₁ η η) / 2
      set γ := D q a₁ η η - D q a₀ η η
      have γ0 : 0 < γ := sub_pos.2 lt
      have cD : ∀ α, Continuous fun z : ℝ × ℝ => D q α z.1 z.2 := fun α => by unfold D; fun_prop
      have loc : ∀ α, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → |D q α ρ σ - D q α η η| < γ / 8 := fun α => by
        obtain ⟨r, r0, hr⟩ := Metric.continuous_iff.1 (cD α) (η, η) (γ / 8) (by positivity)
        filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 2 by positivity)] with δ hδ ρ σ h1 h2
        have := hr (ρ, σ) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨by linarith [hδ.2], by linarith [hδ.2]⟩)
        rwa [Real.dist_eq] at this
      obtain ⟨δ, ⟨l0, l1⟩, δ0, δη⟩ := (((loc a₀).and (loc a₁)).and (Ioo_mem_nhdsGT (show 0 < η / 4 by positivity))).exists
      set T := |a₀| + |a₁| + 4 * η + 1
      have T1 : 1 ≤ T := by have := abs_nonneg a₀; have := abs_nonneg a₁; simp only [T]; linarith
      set K := CH a T * 4 * T ^ a
      have K0 : 0 ≤ K := mul_nonneg (CH0 T T1) (Real.rpow_nonneg (by linarith) a)
      have sm : Tendsto (fun n => (t n + H * t n ^ a) * (5 * η) + e n * (6 * K + γ / 16)) U (𝓝 0) := by
        have := ((tz.add (taz H)).mul_const (5 * η)).add (ez (6 * K + γ / 16) (by positivity))
        simpa using this
      obtain ⟨n, h1, h2, h3, h4, h5, h6, h7⟩ := ((big T).and ((unif T T1 (γ / 32) (by positivity)).and ((bz ((2 * K + γ / 8) / δ)).and ((sm.eventually_lt_const hc).and ((errE T T1 (γ / 16) (by positivity)).and ((rz (1 / (8 * T)) (by positivity)).and (rz (r / (4 * T)) (by positivity)))))))).exists
      have h6' : 4 * T * t n < 1 / 2 := by have := (lt_div_iff₀ (by positivity)).1 h6; linarith
      have h7' : 4 * T * t n < r := by have := (lt_div_iff₀ (by positivity)).1 h7; linarith
      have dom : ∀ α, |α| + 4 * η ≤ T → ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → |D (p n) α ρ σ - D q α ρ σ| ≤ γ / 8 := fun α hα ρ σ hρ hσ => by
        have b1 := abs_le.1 hρ; have b2 := abs_le.1 hσ; have b3 := abs_le.1 (le_sub_iff_add_le.2 hα)
        have q1 := h2 α ⟨by linarith, by linarith⟩; have q2 := h2 (α + σ) ⟨by linarith, by linarith⟩
        have q3 := h2 (α + ρ + σ) ⟨by linarith, by linarith⟩; have q4 := h2 (α + ρ) ⟨by linarith, by linarith⟩
        rw [abs_le] at q1 q2 q3 q4 ⊢
        unfold D; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
      have T_a0 : |a₀| + 4 * η ≤ T := by have := abs_nonneg a₁; simp only [T]; linarith
      have T_a1 : |a₁| + 4 * η ≤ T := by have := abs_nonneg a₀; simp only [T]; linarith
      refine nE (caseB_pert (L := LabP g) (Dm := Dom g (Icc A B) C r) (p := p n) (x := x n) (t := t n) (e := e n) (κ := κ n) (T := T) (K := K) (δ := δ) (η := η) (a₀ := a₀) (a₁ := a₁) (mid := mid) (θ := e n * (γ / 16)) (γ := γ / 4) (c := c) (c₀ := c₀) (t0 n) (e0 n)
        (contE T n h6' fun z hz => ⟨(h5 z hz).1, (h5 z hz).2.1⟩) (fun z hz => (h5 z hz).2.2) (fun z hz hW hL => ⟨hW, (h5 z hz).1.trans_lt h7', fun j => ⟨(h5 z hz).2.1 j, hC _ (hL j)⟩⟩)
        (fun ξ _ => geq n ξ) (bdd T T1 n h1) δ0 (by linarith) T_a0 T_a1 ne ?_ ?_ (by linarith) (fun ρ σ h h' => ?_) (fun ρ σ h h' => ?_))
      · have k := (div_lt_iff₀ δ0).1 h3
        have k2 : e n * β n = max 1 |κ n| * t n := mul_div_cancel₀ _ (e0 n).ne'
        rw [← k2]; have := mul_lt_mul_of_pos_left k (e0 n); linarith
      · refine lt_of_le_of_lt ?_ h4
        rw [show ∀ u v w : ℝ, u + e n * v + e n * w = u + e n * (v + w) from fun _ _ _ => by ring]
        have : max 1 |κ n| * t n ≤ t n + H * t n ^ a := by
          have s1 := hg.sl_le (t0 n) (in1 n).1 (in1 n).2
          have s2 : max 1 |κ n| ≤ 1 + |κ n| := max_le (by linarith [abs_nonneg (κ n)]) (by linarith)
          calc max 1 |κ n| * t n ≤ (1 + |κ n|) * t n := mul_le_mul_of_nonneg_right s2 (t0 n).le
            _ = t n + |κ n| * t n := by ring
            _ ≤ _ := by linarith
        gcongr
      · have k1 := abs_lt.1 (l0 ρ σ h h'); have k2 := abs_le.1 (dom a₀ T_a0 ρ σ h h')
        simp only [mid, γ] at *; linarith
      · have k1 := abs_lt.1 (l1 ρ σ h h'); have k2 := abs_le.1 (dom a₁ T_a1 ρ σ h h')
        simp only [mid, γ] at *; linarith
    have dc : ∀ η, 0 < η → ∀ ξ, d2 q ξ η = d2 q 0 η := fun η η0 ξ => by
      have e1 : ∀ ξ, D q (ξ - η) η η = d2 q ξ η := fun ξ => by
        unfold D d2; rw [show ξ - η + η = ξ by ring]; ring
      rw [← e1, ← e1]
      exact le_antisymm (not_lt.1 (const η η0 _ _)) (not_lt.1 (const η η0 _ _))
    have dbl : ∀ η, 0 < η → d2 q 0 (2 * η) = 4 * d2 q 0 η := fun η η0 => by
      have h1 := dc η η0 η; have h2 := dc η η0 (-η)
      have : d2 q 0 (2 * η) = d2 q η η + 2 * d2 q 0 η + d2 q (-η) η := by
        unfold d2; rw [show η + η = 0 + 2 * η by ring, show -η - η = 0 - 2 * η by ring, show η - η = 0 by ring, show -η + η = 0 by ring, zero_add η, zero_sub η]; ring
      rw [this, h1, h2]; ring
    have d64 : d2 q 0 64 = 4096 * d2 q 0 1 := by
      have := dbl 1 one_pos; have := dbl 2 two_pos; have := dbl 4 four_pos; have := dbl 8 (by norm_num); have := dbl 16 (by norm_num); have := dbl 32 (by norm_num)
      norm_num at *; linarith
    have := dqb 0 64 (by norm_num)
    rw [d64, abs_mul, d1, om_of_ge ha' (by norm_num)] at this
    obtain ⟨s, s1, s2, s3⟩ := sq_om (show (1 : ℝ) ≤ 64 by norm_num)
    rw [s3] at this
    have : s ≤ 8 := by nlinarith
    norm_num at *; linarith

end Gap.ParW502
