import Mathlib
import Gap.ParW470
import Gap.ParW471
import Gap.ParW473
import Gap.ParW474
import Gap.ParW475

/-!
# ParW476: limits of rough windows

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem B; compare Lemma 4.4 and Proposition 4.6 there.

**`key`**: let `g` be Hölder with an exponent `a ≤ 1/2` on `[A, B]`, without essential square. Then a small window whose second difference is nearly the largest of its surroundings has a bounded ratio of roughness to size, and its slope is bounded by a multiple of this ratio.
*Proof.* Otherwise the rescaled functions converge along an ultrafilter (`ulim`, `uconv`). If the windows get steep, the limit is not affine, has an essential level quadruple by `ParW471`, and `g` has an essential square by `ParW475.caseA`.
If the slopes are larger than the roughness, `ParW475.caseB_cell` shows that the second differences of the limit do not depend on the place, and this contradicts their bound.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW476
open Gap.ParW470 Gap.ParW471 Gap.ParW473 Gap.ParW474 Gap.ParW475

variable {g : ℝ → ℝ} {C : Set ℝ} {a A B H : ℝ}

/-! ## Limits -/

lemma ulim (U : Ultrafilter ℕ) {f : ℕ → ℝ} {K : ℝ} (h : ∀ᶠ n in (U : Filter ℕ), |f n| ≤ K) : ∃ l, Tendsto f U (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc : IsCompact (Icc (-K) K)).ultrafilter_le_nhds (U.map f) (by
    rw [Filter.le_principal_iff]; exact h.mono fun n hn => abs_le.1 hn)
  exact ⟨l, hl⟩

/-- A pointwise limit with a common Hölder bound is uniform on compact intervals. -/
lemma uconv {F : Filter ℕ} (ha : 0 < a) {f : ℕ → ℝ → ℝ} {p : ℝ → ℝ} {T K : ℝ} (hK : 0 ≤ K) (h : ∀ᶠ n in F, ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, |f n x - f n y| ≤ K * |x - y| ^ a)
    (hp : ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, |p x - p y| ≤ K * |x - y| ^ a) (l : ∀ x, Tendsto (fun n => f n x) F (𝓝 (p x))) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in F, ∀ x ∈ Icc (-T) T, |f n x - p x| ≤ ε := by
  refine (isCompact_Icc : IsCompact (Icc (-T) T)).induction_on (p := fun s => ∀ᶠ n in F, ∀ x ∈ s, |f n x - p x| ≤ ε) (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s t st h => h.mono fun n hn x hx => hn x (st hx)) (fun s t h1 h2 => (h1.and h2).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun x hx => ?_
  have t : Tendsto (fun y : ℝ => K * |x - y| ^ a) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : ℝ => K * |x - y| ^ a := continuous_const.mul ((continuous_const.sub continuous_id).abs.rpow_const fun _ => Or.inr ha.le)
    simpa [Real.zero_rpow ha.ne'] using this.tendsto x
  refine ⟨{y | K * |x - y| ^ a < ε / 3} ∩ Icc (-T) T, inter_mem (mem_nhdsWithin_of_mem_nhds (t.eventually_lt_const (by positivity))) self_mem_nhdsWithin, ?_⟩
  have l' : ∀ᶠ n in F, |f n x - p x| < ε / 3 := by
    have := Metric.tendsto_nhds.1 (l x) (ε / 3) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [h, l'] with n h1 h2 y hy
  have q1 := (h1 y hy.2 x hx); have q2 := hp x hx y hy.2; have q3 : K * |x - y| ^ a < ε / 3 := hy.1
  rw [abs_sub_comm y x] at q1
  calc |f n y - p y| = |(f n y - f n x) + (f n x - p x) + (p x - p y)| := by ring_nf
    _ ≤ |f n y - f n x| + |f n x - p x| + |p x - p y| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ ε := by linarith

/-! ## The key lemma -/

/-- `g` is Hölder on `[A, B]`. -/
def Hol (g : ℝ → ℝ) (H a A B : ℝ) : Prop := ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, |g x - g y| ≤ H * |x - y| ^ a

lemma Hol.cont (h : Hol g H a A B) (ha : 0 < a) : ContinuousOn g (Icc A B) := fun x hx => by
  have t : Tendsto (fun y : ℝ => H * |y - x| ^ a) (𝓝[Icc A B] x) (𝓝 0) := by
    have : Continuous fun y : ℝ => H * |y - x| ^ a := continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const fun _ => Or.inr ha.le)
    have := this.tendsto x
    simp only [sub_self, abs_zero, Real.zero_rpow ha.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y hy x hx

lemma Hol.d2_le (h : Hol g H a A B) {x t : ℝ} (t0 : 0 < t) (l : A ≤ x - t) (r : x + t ≤ B) : |d2 g x t| ≤ 2 * H * t ^ a := by
  have h1 := h (x + t) ⟨by linarith, r⟩ x ⟨by linarith, by linarith⟩
  have h2 := h (x - t) ⟨l, by linarith⟩ x ⟨by linarith, by linarith⟩
  rw [show x + t - x = t by ring, abs_of_pos t0] at h1
  rw [show x - t - x = -t by ring, abs_neg, abs_of_pos t0] at h2
  rw [show d2 g x t = (g (x + t) - g x) + (g (x - t) - g x) by unfold d2; ring]
  exact (abs_add_le _ _).trans (by linarith)

lemma Hol.sl_le (h : Hol g H a A B) {x t : ℝ} (t0 : 0 < t) (l : A ≤ x - t) (r : x + t ≤ B) : |sl g x t| * t ≤ H * t ^ a := by
  have h1 := h (x + t) ⟨by linarith, r⟩ x ⟨by linarith, by linarith⟩
  have h2 := h (x - t) ⟨l, by linarith⟩ x ⟨by linarith, by linarith⟩
  rw [show x + t - x = t by ring, abs_of_pos t0] at h1
  rw [show x - t - x = -t by ring, abs_neg, abs_of_pos t0] at h2
  have e : sl g x t * t = ((g (x + t) - g x) - (g (x - t) - g x)) / 2 := by unfold sl; field_simp; ring
  rw [← abs_of_pos t0, ← abs_mul, abs_of_pos t0, e, abs_div, abs_two]
  have := abs_sub (g (x + t) - g x) (g (x - t) - g x)
  linarith

/-- **Key lemma.** `g` Hölder on `[A, B]` without essential square. In every small window whose surroundings are not rougher than `4ω(T)` times the window itself, the roughness `|Δ²|/t` is bounded, and the slope is bounded by the roughness. -/
theorem key (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (nE : ¬ EssT g (Icc A B) C) :
    ∃ S R τ : ℝ, 1 ≤ S ∧ 0 < R ∧ 0 < τ ∧ ∀ x t, 0 < t → t ≤ τ → A ≤ x - S * t → x + S * t ≤ B → d2 g x t ≠ 0 →
      (∀ x' h, 0 < h → x - S * t ≤ x' - h → x' + h ≤ x + S * t → |d2 g x' h| ≤ 4 * om a (h / t) * |d2 g x t|) →
      |d2 g x t| ≤ R * t ∧ |sl g x t| * t ≤ R * |d2 g x t| := by
  by_contra hcon
  push Not at hcon
  have data : ∀ n : ℕ, ∃ x t : ℝ, 0 < t ∧ t ≤ 1 / ((n : ℝ) + 1) ∧ A ≤ x - ((n : ℝ) + 1) * t ∧ x + ((n : ℝ) + 1) * t ≤ B ∧ d2 g x t ≠ 0 ∧
      (∀ x' h, 0 < h → x - ((n : ℝ) + 1) * t ≤ x' - h → x' + h ≤ x + ((n : ℝ) + 1) * t → |d2 g x' h| ≤ 4 * om a (h / t) * |d2 g x t|) ∧
      (((n : ℝ) + 1) * t < |d2 g x t| ∨ ((n : ℝ) + 1) * |d2 g x t| < |sl g x t| * t) := fun n => by
    obtain ⟨x, t, h1, h2, h3, h4, h5, h6, h7⟩ := hcon ((n : ℝ) + 1) ((n : ℝ) + 1) (1 / ((n : ℝ) + 1)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity) (by positivity)
    refine ⟨x, t, h1, h2, h3, h4, h5, h6, ?_⟩
    rcases le_or_gt (|d2 g x t|) (((n : ℝ) + 1) * t) with k | k
    · exact Or.inr (h7 k)
    · exact Or.inl k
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
  let b : ℕ → ℝ := fun n => κ n * t n / e n
  have be : ∀ n, e n * b n = κ n * t n := fun n => mul_div_cancel₀ _ (e0 n).ne'
  have bk : ∀ n, |b n| * e n = |κ n| * t n := fun n => by
    have := congrArg abs (be n)
    rw [abs_mul, abs_mul, abs_of_pos (e0 n), abs_of_pos (t0 n)] at this; linarith
  by_cases cs : ∃ B₀, ∀ᶠ n in (U : Filter ℕ), |b n| ≤ B₀
  · -- Case (A)
    obtain ⟨B₀, hB⟩ := cs
    obtain ⟨b', hb'⟩ := ulim U hB
    let P : ℝ → ℝ := fun ξ => b' * ξ + q ξ
    have cP : Continuous P := by fun_prop
    have E : Ess P univ := by
      by_contra nE'
      obtain ⟨m, k, hm⟩ := (theoremW4 cP).1 nE'
      have h0 := hm 0; have h1 := hm 1; have h2 := hm (-1)
      simp only [P] at h0 h1 h2
      have : d2 q 0 1 = 0 := by simp only [d2]; rw [zero_add, zero_sub]; linarith
      rw [this, abs_zero] at d1; exact zero_ne_one d1
    obtain ⟨T, T1, ε, ε0, L, L0, hA⟩ := caseA cP E
    have near : ∀ᶠ n in (U : Filter ℕ), |b n - b'| < ε / (2 * T) := by
      have := Metric.tendsto_nhds.1 hb' (ε / (2 * T)) (by positivity)
      simpa [Real.dist_eq] using this
    obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ := (hB.and ((big B₀).and ((big T).and ((big (1 / ε)).and (near.and ((unif T T1 (ε / 2) (by positivity)).and ((ez L L0.le).eventually_lt_const hc))))))).exists
    refine nE (hA g (Icc A B) C (fun ξ => b n * ξ + p n ξ) (x n) (t n) (e n) (t n / e n) c c₀ (t0 n) (e0 n) (mul_div_cancel₀ _ (e0 n).ne') hC ((Continuous.continuousOn (by fun_prop)).add (cp T n h3))
      (fun ξ hξ => ⟨inn T n h3 ξ hξ, ?_⟩) ?_ (fun ξ hξ => ?_) h6.2)
    · rw [geq]; linear_combination -ξ * be n
    · have : ((n : ℝ) + 1) * t n < e n := (alt n).resolve_right fun k => by
        have : |b n| * e n = |sl g (x n) (t n)| * t n := bk n
        have k : ((n : ℝ) + 1) * e n < |sl g (x n) (t n)| * t n := k
        rw [← this] at k
        have := lt_of_mul_lt_mul_right k (e0 n).le
        linarith
      rw [div_le_iff₀ (e0 n)]
      have k := mul_lt_mul_of_pos_left this ε0
      have := (div_lt_iff₀ ε0).1 h4
      nlinarith [mul_pos (sub_pos.2 this) (t0 n)]
    · have e1 : b n * ξ + p n ξ - P ξ = (b n - b') * ξ + (p n ξ - q ξ) := by simp only [P]; ring
      rw [e1]
      calc |(b n - b') * ξ + (p n ξ - q ξ)| ≤ |b n - b'| * |ξ| + |p n ξ - q ξ| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ε / (2 * T) * T + ε / 2 := by gcongr <;> [exact abs_le.2 hξ; exact h6.1 ξ hξ]
        _ = ε := by field_simp; ring
  · -- Case (B)
    have bz : ∀ B₀, ∀ᶠ n in (U : Filter ℕ), B₀ < |b n| := fun B₀ => by
      have : ¬ ∀ᶠ n in (U : Filter ℕ), |b n| ≤ B₀ := fun h => cs ⟨B₀, h⟩
      exact (Ultrafilter.eventually_not.2 this).mono fun n hn => not_le.1 hn
    have const : ∀ η, 0 < η → ∀ a₀ a₁, ¬ D q a₀ η η < D q a₁ η η := fun η η0 a₀ a₁ lt => by
      have ne : a₀ ≠ a₁ := fun h => by rw [h] at lt; exact lt_irrefl _ lt
      set mid := (D q a₀ η η + D q a₁ η η) / 2
      set γ := D q a₁ η η - D q a₀ η η
      have γ0 : 0 < γ := sub_pos.2 lt
      have cD : ∀ α, Continuous fun z : ℝ × ℝ => D q α z.1 z.2 := fun α => by unfold D; fun_prop
      have loc : ∀ α, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → |D q α ρ σ - D q α η η| < γ / 4 := fun α => by
        obtain ⟨r, r0, hr⟩ := Metric.continuous_iff.1 (cD α) (η, η) (γ / 4) (by positivity)
        filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 2 by positivity)] with δ hδ ρ σ h1 h2
        have := hr (ρ, σ) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨by linarith [hδ.2], by linarith [hδ.2]⟩)
        rwa [Real.dist_eq] at this
      obtain ⟨δ, ⟨l0, l1⟩, δ0, δη⟩ := (((loc a₀).and (loc a₁)).and (Ioo_mem_nhdsGT (show 0 < η / 4 by positivity))).exists
      set T := |a₀| + |a₁| + 4 * η + 1
      have T1 : 1 ≤ T := by have := abs_nonneg a₀; have := abs_nonneg a₁; simp only [T]; linarith
      set K := CH a T * 4 * T ^ a
      have K0 : 0 ≤ K := mul_nonneg (CH0 T T1) (Real.rpow_nonneg (by linarith) a)
      have sm : Tendsto (fun n => (t n + H * t n ^ a) * (5 * η) + e n * (6 * K)) U (𝓝 0) := by
        have := ((tz.add (taz H)).mul_const (5 * η)).add (ez (6 * K) (by positivity))
        simpa using this
      obtain ⟨n, h1, h2, h3, h4⟩ := ((big T).and ((unif T T1 (γ / 16) (by positivity)).and ((bz (2 * K / δ)).and (sm.eventually_lt_const hc)))).exists
      have dom : ∀ α, |α| + 4 * η ≤ T → ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → |D (p n) α ρ σ - D q α ρ σ| ≤ γ / 4 := fun α hα ρ σ hρ hσ => by
        have b1 := abs_le.1 hρ; have b2 := abs_le.1 hσ; have b3 := abs_le.1 (le_sub_iff_add_le.2 hα)
        have q1 := h2 α ⟨by linarith, by linarith⟩; have q2 := h2 (α + σ) ⟨by linarith, by linarith⟩
        have q3 := h2 (α + ρ + σ) ⟨by linarith, by linarith⟩; have q4 := h2 (α + ρ) ⟨by linarith, by linarith⟩
        rw [abs_le] at q1 q2 q3 q4 ⊢
        unfold D; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
      have T_a0 : |a₀| + 4 * η ≤ T := by have := abs_nonneg a₁; simp only [T]; linarith
      have T_a1 : |a₁| + 4 * η ≤ T := by have := abs_nonneg a₀; simp only [T]; linarith
      refine nE (caseB_cell (p := p n) (x := x n) (t := t n) (e := e n) (κ := κ n) (T := T) (K := K) (δ := δ) (η := η) (a₀ := a₀) (a₁ := a₁) (mid := mid) (t0 n) (e0 n) (hg.cont ha) hC
        (fun ξ hξ => ⟨inn T n h1 ξ hξ, geq n ξ⟩) (bdd T T1 n h1) δ0 (by linarith) T_a0 T_a1 ne ?_ ?_ (fun ρ σ h h' => ?_) (fun ρ σ h h' => ?_))
      · have k := (div_lt_iff₀ δ0).1 h3
        have k2 := bk n
        have k3 : |κ n| * t n ≤ max 1 |κ n| * t n := mul_le_mul_of_nonneg_right (le_max_right _ _) (t0 n).le
        calc e n * (2 * K) < e n * (|b n| * δ) := mul_lt_mul_of_pos_left k (e0 n)
          _ = δ * (|κ n| * t n) := by rw [← k2]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left k3 δ0.le
      · refine lt_of_le_of_lt ?_ h4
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

end Gap.ParW476
