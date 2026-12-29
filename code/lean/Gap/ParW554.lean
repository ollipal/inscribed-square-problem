import Mathlib
import Gap.ParW553

/-!
# ParW554: flat discs from a one-sided slope bound

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Compare Lemma 3.3.

**`flat_discs`.** `F`: a set of members (limit graphs, `Mem`), totally ordered (`tot`), covering the box `Cb p r₀` (`cov`). `Λ` real, the limit for small boxes about `p` of the largest chord slope: `up`: for `η > 0` all chords in some box have slope `≤ Λ + η`; `dn`: in every box some chord has slope `≥ Λ - η`. `ns`: no robust square on members of `F` with its squares in the box. Then for all `ε, r > 0` there is a box `Cb q ρ ⊆ Cb p r` with: every member through a point `(x₀, y₀)` of it stays, over the whole width of the box, within `ε ρ` of the line of slope `Λ` through that point.

**`flat_boxes`.** The form for a family on the whole plane (`FamS Λ F`, `NoSq F`): chords of slope `> Λ - δ` exist for every `δ > 0`, anywhere. Then for every `ε > 0` there is a box of some radius `R > 0` in which `y - Λ x` varies by at most `ε R` along each member. Both follow from `flat_core`.

**Hypotheses.**
* No closedness of `F`, no (M) and no Hölder modulus is assumed.
* Members are defined over all of ℝ; a leaf of a local foliation that leaves the box is continued by `±∞`. This is not formalised; for global continuous functions `graph_slope` (ParW553) gives `up` from the bound for true chords.
* "No robust square" is formally stronger than "no stable square".
* The case `Λ = ±∞` (vertical lines) is not here.

**Proof.** `choice`: a chord of slope `≥ Λ - 1/N²` that is `N` times longer than the new scale, in a box where slopes are `≤ Λ + 1/N²`. `pinch`, `limit_line`: its member tends to the line. `Lim_famS`, `robSq_ulim` (ParW552, 553): the limit family satisfies the hypotheses of `flat` (ParW551). If the discs were not flat, a limit member through a point would not be a line.
**Assumed:** nothing beyond the hypotheses above. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW520 Gap.ParW521 Gap.ParW522 Gap.ParW550 Gap.ParW551 Gap.ParW552 Gap.ParW553
namespace Gap.ParW554

variable {F : Set Mem} {p : ℝ × ℝ} {Λ r₀ : ℝ}

lemma Cb_sub {p q : ℝ × ℝ} {r s t : ℝ} (h : q ∈ Cb p s) (st : s + t ≤ r) : Cb q t ⊆ Cb p r := fun u hu => by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := hu
  rw [abs_le] at h1 h2 h3 h4
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma mv_mem {q : ℝ × ℝ} {c M x y : ℝ} (c0 : 0 < c) (hx : |x| ≤ M) (hy : |y| ≤ M) : (q.1 + c * x, q.2 + c * y) ∈ Cb q (c * M) := by
  refine ⟨?_, ?_⟩
  · show |q.1 + c * x - q.1| ≤ c * M
    rw [add_sub_cancel_left, abs_mul, abs_of_pos c0]; exact mul_le_mul_of_nonneg_left hx c0.le
  · show |q.2 + c * y - q.2| ≤ c * M
    rw [add_sub_cancel_left, abs_mul, abs_of_pos c0]; exact mul_le_mul_of_nonneg_left hy c0.le

lemma slope_zoom {q : ℝ × ℝ} {c M L : ℝ} (c0 : 0 < c) {Y : Mem} (h : SlopeAt L q (c * M) Y) : SlopeB L M (zoom q c c0 Y) := fun x x' y y' xx a b d e lo hi => by
  have := h _ _ _ _ (by nlinarith : q.1 + c * x < q.1 + c * x') (mv_mem c0 a d) (mv_mem c0 b e) (zoom_lo_le.1 lo) (le_zoom_hi.1 hi)
  have : c * (y' - y) ≤ c * (L * (x' - x)) := by linarith
  exact le_of_mul_le_mul_left this c0

/-- **Choice of the disc**: a chord of almost extremal slope, very short against the box in which the slopes are bounded, seen in a scale in which it is long. -/
lemma choice (up : ∀ η > 0, ∃ r > 0, ∀ Y ∈ F, SlopeAt (Λ + η) p r Y)
    (dn : ∀ η > 0, ∀ r > 0, ∃ Y ∈ F, ∃ x x' y y' : ℝ, x < x' ∧ (x, y) ∈ Cb p r ∧ (x', y') ∈ Cb p r ∧ Y.On x y ∧ Y.On x' y' ∧ (Λ - η) * (x' - x) ≤ y' - y)
    {r : ℝ} (r0 : 0 < r) {N : ℝ} (N2 : 2 ≤ N) :
    ∃ (q : ℝ × ℝ) (c : ℝ), 0 < c ∧ Cb q (c * (N * (|Λ| + 2))) ⊆ Cb p r ∧ (∀ Y ∈ F, SlopeAt (Λ + 1 / N ^ 2) q (c * (N * (|Λ| + 2))) Y) ∧
      ∃ Y ∈ F, ∃ k : ℝ, Λ - 1 / N ^ 2 ≤ k ∧ |k| ≤ |Λ| + 1 ∧ Y.On (q.1 + c * (-N)) (q.2 + c * (-(k * N))) ∧ Y.On (q.1 + c * N) (q.2 + c * (k * N)) := by
  have N0 : 0 < N := by linarith
  have L0 := abs_nonneg Λ
  have η0 : 0 < 1 / N ^ 2 := by positivity
  have η1 : 1 / N ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨r₁, r10, H⟩ := up _ η0
  set r' := min r₁ r with hr'
  have r'0 : 0 < r' := lt_min r10 r0
  set s := r' / (|Λ| + 3) with hs
  have s0 : 0 < s := by positivity
  have es : s * (|Λ| + 3) = r' := div_mul_cancel₀ _ (by positivity)
  obtain ⟨Y, hY, x, x', y, y', xx, m1, m2, o1, o2, sl⟩ := dn _ η0 s s0
  have a0 : 0 < x' - x := by linarith
  have h1 := abs_le.1 m1.1; have h2 := abs_le.1 m1.2; have h3 := abs_le.1 m2.1; have h4 := abs_le.1 m2.2
  simp only at h1 h2 h3 h4
  have cN : (x' - x) / (2 * N) * N = (x' - x) / 2 := by field_simp
  have mq : ((x + x') / 2, (y + y') / 2) ∈ Cb p s := ⟨abs_le.2 ⟨by show -s ≤ (x + x') / 2 - p.1; linarith, by show (x + x') / 2 - p.1 ≤ s; linarith⟩, abs_le.2 ⟨by show -s ≤ (y + y') / 2 - p.2; linarith, by show (y + y') / 2 - p.2 ≤ s; linarith⟩⟩
  have sub : Cb ((x + x') / 2, (y + y') / 2) ((x' - x) / (2 * N) * (N * (|Λ| + 2))) ⊆ Cb p r' := Cb_sub mq (by
    rw [← mul_assoc, cN, ← es]; nlinarith)
  have ek : (y' - y) / (x' - x) * (x' - x) = y' - y := div_mul_cancel₀ _ a0.ne'
  have small : Cb p s ⊆ Cb p r₁ := fun u hu => by
    have : s ≤ r₁ := by have := min_le_left r₁ r; nlinarith
    exact ⟨hu.1.trans this, hu.2.trans this⟩
  have ku := H Y hY x x' y y' xx (small m1) (small m2) o1.1 o2.2
  have k1 : Λ - 1 / N ^ 2 ≤ (y' - y) / (x' - x) := by rw [le_div_iff₀ a0]; exact sl
  have k2 : (y' - y) / (x' - x) ≤ Λ + 1 / N ^ 2 := by rw [div_le_iff₀ a0]; exact ku
  refine ⟨((x + x') / 2, (y + y') / 2), (x' - x) / (2 * N), by positivity, fun u hu => ?_, fun Z hZ => ?_, Y, hY, (y' - y) / (x' - x), k1, ?_, ?_, ?_⟩
  · have := sub hu; exact ⟨this.1.trans (min_le_right _ _), this.2.trans (min_le_right _ _)⟩
  · intro t t' z z' tt a b lo hi
    have a := sub a; have b := sub b
    exact H Z hZ t t' z z' tt ⟨a.1.trans (min_le_left _ _), a.2.trans (min_le_left _ _)⟩ ⟨b.1.trans (min_le_left _ _), b.2.trans (min_le_left _ _)⟩ lo hi
  · rw [abs_le]; have := neg_abs_le Λ; have := le_abs_self Λ; constructor <;> linarith
  · convert o1 using 1
    · show (x + x') / 2 + (x' - x) / (2 * N) * -N = x; linarith
    · show (y + y') / 2 + (x' - x) / (2 * N) * -((y' - y) / (x' - x) * N) = y
      have : (x' - x) / (2 * N) * ((y' - y) / (x' - x) * N) = (y' - y) / 2 := by field_simp
      linarith
  · convert o2 using 1
    · show (x + x') / 2 + (x' - x) / (2 * N) * N = x'; linarith
    · show (y + y') / 2 + (x' - x) / (2 * N) * ((y' - y) / (x' - x) * N) = y'
      have : (x' - x) / (2 * N) * ((y' - y) / (x' - x) * N) = (y' - y) / 2 := by field_simp
      linarith

/-- A member with a long chord of almost extremal slope is near the line. -/
lemma pinch {Z : Mem} {N k : ℝ} (N2 : 2 ≤ N) (sl : SlopeB (Λ + 1 / N ^ 2) (N * (|Λ| + 2)) Z) (k1 : Λ - 1 / N ^ 2 ≤ k) (k2 : |k| ≤ |Λ| + 1) (o1 : Z.On (-N) (-(k * N))) (o2 : Z.On N (k * N)) {t : ℝ} (ht : |t| < N) :
    (∀ y : ℝ, (y : EReal) ≤ Z.hi t → y ≤ Λ * t + 3 / N) ∧ ∀ y : ℝ, Z.lo t ≤ y → Λ * t - 3 / N ≤ y := by
  have N0 : 0 < N := by linarith
  have L0 := abs_nonneg Λ
  have eN : 1 / N ^ 2 * N = 1 / N := by field_simp
  have e3 : 3 / N = 3 * (1 / N) := by ring
  have n1 : 1 / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) N2
  have n0 : 0 < 1 / N := by positivity
  have η0 : 0 < 1 / N ^ 2 := by positivity
  have t' := abs_lt.1 ht
  have NM : N ≤ N * (|Λ| + 2) := by nlinarith
  have bN : |-N| ≤ N * (|Λ| + 2) := by rw [abs_neg, abs_of_pos N0]; exact NM
  have bN' : |N| ≤ N * (|Λ| + 2) := by rw [abs_of_pos N0]; exact NM
  have bk : |k * N| ≤ N * (|Λ| + 2) := by rw [abs_mul, abs_of_pos N0]; nlinarith
  have bk' : |-(k * N)| ≤ N * (|Λ| + 2) := by rwa [abs_neg]
  have lt := abs_le.1 (show |Λ * t| ≤ |Λ| * N by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht.le L0)
  have kN : (Λ - 1 / N ^ 2) * N ≤ k * N := mul_le_mul_of_nonneg_right k1 N0.le
  have ηt : 1 / N ^ 2 * t ≤ 1 / N := by rw [← eN]; exact mul_le_mul_of_nonneg_left t'.2.le η0.le
  have ηt' : -(1 / N) ≤ 1 / N ^ 2 * t := by rw [← eN, ← mul_neg]; exact mul_le_mul_of_nonneg_left t'.1.le η0.le
  constructor
  · intro y hy
    by_contra c
    push Not at c
    have m1 := min_le_left y (Λ * t + 3 / N + 1); have m2 := min_le_right y (Λ * t + 3 / N + 1)
    have m3 : Λ * t + 3 / N < min y (Λ * t + 3 / N + 1) := lt_min c (by linarith)
    have := sl (-N) t (-(k * N)) (min y (Λ * t + 3 / N + 1)) t'.1 bN (ht.le.trans NM) bk' (abs_le.2 ⟨by nlinarith, by nlinarith⟩) o1.1 ((EReal.coe_le_coe_iff.2 m1).trans hy)
    nlinarith
  · intro y hy
    by_contra c
    push Not at c
    have m1 := le_max_left y (Λ * t - 3 / N - 1); have m2 := le_max_right y (Λ * t - 3 / N - 1)
    have m3 : max y (Λ * t - 3 / N - 1) < Λ * t - 3 / N := max_lt c (by linarith)
    have := sl t N (max y (Λ * t - 3 / N - 1)) (k * N) t'.2 (ht.le.trans NM) bN' (abs_le.2 ⟨by nlinarith, by nlinarith⟩) bk (hy.trans (EReal.coe_le_coe_iff.2 m1)) o2.2
    nlinarith

/-- Members near a line in larger and larger parts have the line as limit. -/
lemma limit_line {𝒰 : Ultrafilter ℕ} {Z : ℕ → Mem} {N : ℕ → ℝ} (hN : Tendsto N (𝒰 : Filter ℕ) atTop)
    (h : ∀ n, ∀ t : ℝ, |t| < N n → (∀ y : ℝ, (y : EReal) ≤ (Z n).hi t → y ≤ Λ * t + 3 / N n) ∧ ∀ y : ℝ, (Z n).lo t ≤ y → Λ * t - 3 / N n ≤ y) : IsLine (ulim 𝒰 Z) Λ 0 := by
  have L0 := abs_nonneg Λ
  have small : ∀ g > 0, ∀ᶠ n in (𝒰 : Filter ℕ), 3 / N n < g := fun g g0 => by
    filter_upwards [hN.eventually_gt_atTop (3 / g), hN.eventually_gt_atTop 0] with n a b
    rw [div_lt_iff₀ b]; rw [div_lt_iff₀ g0] at a; linarith
  have rad : ∀ g > 0, ∃ ρ > 0, ρ ≤ 1 ∧ ρ * (1 + |Λ|) ≤ g / 8 := fun g g0 => by
    refine ⟨min 1 (g / (8 * (1 + |Λ|))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (g / (8 * (1 + |Λ|)))); linarith
  have var : ∀ x t ρ : ℝ, x - ρ < t → t < x + ρ → |Λ * (t - x)| ≤ |Λ| * ρ := fun x t ρ a b => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) L0
  intro x
  have hi : (ulim 𝒰 Z).hi x ≤ ((Λ * x + 0 : ℝ) : EReal) := not_lt.1 fun k => by
    obtain ⟨y, k1, k2⟩ := EReal.lt_iff_exists_real_btwn.1 k
    have k1 := EReal.coe_lt_coe_iff.1 k1
    obtain ⟨ρ, ρ0, ρ1, ρ2⟩ := rad (y - Λ * x) (by linarith)
    obtain ⟨n, ⟨q, ⟨⟨q1, q2⟩, q3, q4⟩, lq⟩, s, b⟩ := ((near_hi k2.le (show Λ * x + (y - Λ * x) / 2 < y by linarith) ρ0).and ((small ((y - Λ * x) / 8) (by linarith)).and (hN.eventually_gt_atTop (|x| + 1)))).exists
    have ax := abs_le.1 (le_refl |x|)
    have := (h n q.1 (abs_lt.2 ⟨by linarith, by linarith⟩)).1 _ lq
    have := abs_le.1 (var x q.1 ρ q1 q2)
    linarith
  have lo : ((Λ * x + 0 : ℝ) : EReal) ≤ (ulim 𝒰 Z).lo x := not_lt.1 fun k => by
    obtain ⟨y, k1, k2⟩ := EReal.lt_iff_exists_real_btwn.1 k
    have k2 := EReal.coe_lt_coe_iff.1 k2
    obtain ⟨ρ, ρ0, ρ1, ρ2⟩ := rad (Λ * x - y) (by linarith)
    obtain ⟨n, ⟨q, ⟨⟨q1, q2⟩, q3, q4⟩, lq⟩, s, b⟩ := ((near_lo k1.le (show y < Λ * x - (Λ * x - y) / 2 by linarith) ρ0).and ((small ((Λ * x - y) / 8) (by linarith)).and (hN.eventually_gt_atTop (|x| + 1)))).exists
    have ax := abs_le.1 (le_refl |x|)
    have := (h n q.1 (abs_lt.2 ⟨by linarith, by linarith⟩)).2 _ lq
    have := abs_le.1 (var x q.1 ρ q1 q2)
    linarith
  exact ⟨le_antisymm (((ulim 𝒰 Z).le x).trans hi) lo, le_antisymm hi (lo.trans ((ulim 𝒰 Z).le x))⟩

/-- The conclusion: in the box `Cb q ρ` all members are within `ε ρ` of lines of slope `Λ`. -/
def FlatBox (F : Set Mem) (Λ ε : ℝ) (q : ℝ × ℝ) (ρ : ℝ) : Prop := ∀ Y ∈ F, ∀ x₀ y₀ : ℝ, (x₀, y₀) ∈ Cb q ρ → Y.On x₀ y₀ → ∀ x : ℝ, |x - q.1| ≤ ρ →
  ((y₀ + Λ * (x - x₀) - ε * ρ : ℝ) : EReal) ≤ Y.lo x ∧ Y.hi x ≤ ((y₀ + Λ * (x - x₀) + ε * ρ : ℝ) : EReal)

/-- **The common core**: for every `N ≥ 2` a chord of slope `≥ Λ - 1/N²` which is long in some scale `c`, in a box in `B` with slopes `≤ Λ + 1/N²`. -/
theorem flat_core {B : Set (ℝ × ℝ)} (tot : ∀ Y ∈ F, ∀ Y' ∈ F, Y ≤ Y' ∨ Y' ≤ Y) (cov : ∀ q ∈ B, ∃ Y ∈ F, Y.On q.1 q.2)
    (data : ∀ N : ℝ, 2 ≤ N → ∃ (q : ℝ × ℝ) (c : ℝ), 0 < c ∧ Cb q (c * (N * (|Λ| + 2))) ⊆ B ∧ (∀ Y ∈ F, SlopeAt (Λ + 1 / N ^ 2) q (c * (N * (|Λ| + 2))) Y) ∧
      ∃ Y ∈ F, ∃ k : ℝ, Λ - 1 / N ^ 2 ≤ k ∧ |k| ≤ |Λ| + 1 ∧ Y.On (q.1 + c * (-N)) (q.2 + c * (-(k * N))) ∧ Y.On (q.1 + c * N) (q.2 + c * (k * N)))
    (ns : ∀ Y : Fin 4 → Mem, (∀ j, Y j ∈ F) → ¬ RobSqOn B Y) :
    ∀ ε > 0, ∃ (q : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ Cb q ρ ⊆ B ∧ FlatBox F Λ ε q ρ := by
  intro ε ε0
  by_contra con
  unfold FlatBox at con
  push Not at con
  have L0 := abs_nonneg Λ
  let N : ℕ → ℝ := fun n => (n : ℝ) + 2
  have N2 : ∀ n, 2 ≤ N n := fun n => by have := Nat.cast_nonneg (α := ℝ) n; show 2 ≤ (n : ℝ) + 2; linarith
  choose q c c0 sub sl Yl hYl k k1 k2 ol1 ol2 using fun n => data (N n) (N2 n)
  let M : ℕ → ℝ := fun n => N n * (|Λ| + 2)
  have NM : ∀ n, N n ≤ M n := fun n => by show N n ≤ N n * (|Λ| + 2); nlinarith [N2 n]
  let 𝓕 : ℕ → Set Mem := fun n => zoom (q n) (c n) (c0 n) '' F
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have tN : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have tN' : Tendsto N (𝒰 : Filter ℕ) atTop := tN.mono_left h𝒰
  have tM : Tendsto M (𝒰 : Filter ℕ) atTop := tendsto_atTop_mono NM tN'
  have tη : Tendsto (fun n => Λ + 1 / N n ^ 2) (𝒰 : Filter ℕ) (𝓝 Λ) := by
    have : Tendsto (fun n => 1 / N n ^ 2) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine (((tendsto_pow_atTop two_ne_zero).comp tN').inv_tendsto_atTop).congr fun n => ?_
      show (N n ^ 2)⁻¹ = 1 / N n ^ 2; rw [one_div]
    simpa using this.const_add Λ
  have ztot : ∀ n, ∀ Y ∈ 𝓕 n, ∀ Y' ∈ 𝓕 n, Y ≤ Y' ∨ Y' ≤ Y := by
    rintro n _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩
    exact (tot Y hY Y' hY').imp zoom_mono zoom_mono
  have zcov : ∀ x y : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), ∃ Y ∈ 𝓕 n, Y.On x y := fun x y => by
    filter_upwards [tM.eventually_ge_atTop |x|, tM.eventually_ge_atTop |y|] with n a b
    have m := sub n (mv_mem (c0 n) a b)
    obtain ⟨Y, hY, o⟩ := cov _ m
    exact ⟨_, mem_image_of_mem _ hY, zoom_on.2 o⟩
  have zsl : ∀ n, ∀ Y ∈ 𝓕 n, SlopeB (Λ + 1 / N n ^ 2) (M n) Y := by
    rintro n _ ⟨Y, hY, rfl⟩; exact slope_zoom (c0 n) (sl n Y hY)
  have fam : FamS Λ (Lim 𝒰 𝓕) := Lim_famS h𝒰 ztot (fun n => ⟨_, mem_image_of_mem _ (hYl n)⟩) zcov tη tM zsl
  -- no robust square in the limit
  have nsq : NoSq (Lim 𝒰 𝓕) := fun Y hY R => by
    choose Z hZ eZ using hY
    obtain rfl : (fun j => ulim 𝒰 (Z j)) = Y := funext eZ
    obtain ⟨R', H⟩ := robSq_ulim R
    obtain ⟨n, h1, h2⟩ := (H.and (tM.eventually_ge_atTop R')).exists
    choose Y' hY' eY' using fun j => hZ j n
    rw [show (fun j => Z j n) = fun j => zoom (q n) (c n) (c0 n) (Y' j) from funext fun j => (eY' j).symm] at h1
    refine ns Y' hY' ((robSqOn_zoom h1).mono ?_)
    rintro _ ⟨u, hu, rfl⟩
    have a : |u.1| ≤ M n := by have := hu.1; rw [sub_zero] at this; exact this.trans h2
    have b : |u.2| ≤ M n := by have := hu.2; rw [sub_zero] at this; exact this.trans h2
    have m := sub n (mv_mem (c0 n) a b)
    exact m
  -- the line
  have line : IsLine (ulim 𝒰 fun n => zoom (q n) (c n) (c0 n) (Yl n)) Λ 0 := limit_line tN' fun n t ht =>
    pinch (N2 n) (zsl n _ (mem_image_of_mem _ (hYl n))) (k1 n) (k2 n) (zoom_on.2 (ol1 n)) (zoom_on.2 (ol2 n)) ht
  have all := flat fam nsq ⟨_, fun n => mem_image_of_mem _ (hYl n), rfl⟩ line
  -- the members that are not near a line
  have bad : ∀ n, ∃ Y ∈ F, ∃ u₁ ∈ Icc (-1 : ℝ) 1, ∃ u₂ ∈ Icc (-1 : ℝ) 1, ∃ v ∈ Icc (-1 : ℝ) 1, (zoom (q n) (c n) (c0 n) Y).On u₁ u₂ ∧
      ((zoom (q n) (c n) (c0 n) Y).lo v < ((u₂ + Λ * (v - u₁) - ε : ℝ) : EReal) ∨ ((u₂ + Λ * (v - u₁) + ε : ℝ) : EReal) < (zoom (q n) (c n) (c0 n) Y).hi v) := fun n => by
    have cn := c0 n
    have M1 : 1 ≤ N n * (|Λ| + 2) := by nlinarith [N2 n]
    obtain ⟨Y, hY, x₀, y₀, m, o, x, hx, H⟩ := con (q n) (c n) cn fun u hu => by
      have cM : c n ≤ c n * (N n * (|Λ| + 2)) := by nlinarith
      exact sub n ⟨hu.1.trans cM, hu.2.trans cM⟩
    have back : ∀ a t : ℝ, a + c n * ((t - a) / c n) = t := fun a t => by field_simp; ring
    have unit : ∀ a t : ℝ, |t - a| ≤ c n → (t - a) / c n ∈ Icc (-1 : ℝ) 1 := fun a t h => by
      rw [abs_le] at h
      exact ⟨by rw [le_div_iff₀ cn]; linarith, by rw [div_le_iff₀ cn]; linarith⟩
    refine ⟨Y, hY, (x₀ - (q n).1) / c n, unit _ _ m.1, (y₀ - (q n).2) / c n, unit _ _ m.2, (x - (q n).1) / c n, unit _ _ hx, zoom_on.2 (by rwa [back, back]), ?_⟩
    have e : ∀ s : ℝ, (q n).2 + c n * ((y₀ - (q n).2) / c n + Λ * ((x - (q n).1) / c n - (x₀ - (q n).1) / c n) + s) = y₀ + Λ * (x - x₀) + s * c n := fun s => by field_simp; ring
    by_cases l : ((y₀ + Λ * (x - x₀) - ε * c n : ℝ) : EReal) ≤ Y.lo x
    · right
      refine (zoom_lt cn).2 ?_
      rw [e, back]; exact H l
    · left
      refine (lt_zoom cn).2 ?_
      rw [sub_eq_add_neg _ ε, e, back, neg_mul, ← sub_eq_add_neg]; exact not_le.1 l
  choose Y hY u₁ hu₁ u₂ hu₂ v hv oY H using bad
  have lim : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Icc (-1 : ℝ) 1) → ∃ a, Tendsto u (𝒰 : Filter ℕ) (𝓝 a) := fun u hu => by
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).ultrafilter_le_nhds' (𝒰.map u) (Ultrafilter.mem_map.2 (Filter.univ_mem' hu))
    exact ⟨a, ha⟩
  obtain ⟨a₁, t1⟩ := lim u₁ hu₁
  obtain ⟨a₂, t2⟩ := lim u₂ hu₂
  obtain ⟨a₃, t3⟩ := lim v hv
  set Z : ℕ → Mem := fun n => zoom (q n) (c n) (c0 n) (Y n) with hZ
  have along : ∀ {f g : ℕ → ℝ} {a b : ℝ}, Tendsto f (𝒰 : Filter ℕ) (𝓝 a) → Tendsto g (𝒰 : Filter ℕ) (𝓝 b) → Tendsto (fun n => (n, (f n, g n))) (𝒰 : Filter ℕ) ((𝒰 : Filter ℕ) ×ˢ 𝓝 (a, b)) :=
    fun hf hg => tendsto_id.prodMk (hf.prodMk_nhds hg)
  have oW : (ulim 𝒰 Z).On a₁ a₂ := by
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · obtain ⟨n, hn⟩ := ((along t1 t2).eventually (bel_iff.1 k)).exists; exact absurd (oY n).1 (not_le.2 hn)
    · obtain ⟨n, hn⟩ := ((along t1 t2).eventually (abv_iff.1 k)).exists; exact absurd (oY n).2 (not_le.2 hn)
  have t4 : Tendsto (fun n => u₂ n + Λ * (v n - u₁ n)) (𝒰 : Filter ℕ) (𝓝 (a₂ + Λ * (a₃ - a₁))) := t2.add ((t3.sub t1).const_mul Λ)
  rcases all _ ⟨Z, fun n => mem_image_of_mem _ (hY n), rfl⟩ with ⟨β', L⟩ | L | L
  · have e := L.on.1 oW
    have b1 : Bel 𝒰 Z (a₃, a₂ + Λ * (a₃ - a₁) - ε) := bel_iff.1 (by rw [(L a₃).1, EReal.coe_lt_coe_iff]; linarith)
    have b2 : Abv 𝒰 Z (a₃, a₂ + Λ * (a₃ - a₁) + ε) := abv_iff.1 (by rw [(L a₃).2, EReal.coe_lt_coe_iff]; linarith)
    obtain ⟨n, h1, h2⟩ := (((along t3 (t4.sub_const ε)).eventually b1).and ((along t3 (t4.add_const ε)).eventually b2)).exists
    rcases H n with h | h
    · exact absurd (h1.trans h) (lt_irrefl _)
    · exact absurd (h2.trans h) (lt_irrefl _)
  · have := oW.1; rw [(L a₁).1] at this; exact absurd this (not_le.2 (EReal.coe_lt_top _))
  · have := oW.2; rw [(L a₁).2] at this; exact absurd this (not_le.2 (EReal.bot_lt_coe _))

/-- **Flat discs**, one-sided slope bound. `F` is an ordered family of members that covers a box about `p`; `Λ` is the limit, for small boxes about `p`, of the largest chord slope; no robust square on members of `F` in the box. Then every neighbourhood of `p` contains a box `Cb q ρ` in which all members are within `ε ρ` of lines of slope `Λ`. -/
theorem flat_discs (tot : ∀ Y ∈ F, ∀ Y' ∈ F, Y ≤ Y' ∨ Y' ≤ Y) (r₀0 : 0 < r₀) (cov : ∀ q ∈ Cb p r₀, ∃ Y ∈ F, Y.On q.1 q.2)
    (up : ∀ η > 0, ∃ r > 0, ∀ Y ∈ F, SlopeAt (Λ + η) p r Y)
    (dn : ∀ η > 0, ∀ r > 0, ∃ Y ∈ F, ∃ x x' y y' : ℝ, x < x' ∧ (x, y) ∈ Cb p r ∧ (x', y') ∈ Cb p r ∧ Y.On x y ∧ Y.On x' y' ∧ (Λ - η) * (x' - x) ≤ y' - y)
    (ns : ∀ Y : Fin 4 → Mem, (∀ j, Y j ∈ F) → ¬ RobSqOn (Cb p r₀) Y) :
    ∀ ε > 0, ∀ r > 0, ∃ (q : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ Cb q ρ ⊆ Cb p r ∧ ∀ Y ∈ F, ∀ x₀ y₀ : ℝ, (x₀, y₀) ∈ Cb q ρ → Y.On x₀ y₀ → ∀ x : ℝ, |x - q.1| ≤ ρ →
      ((y₀ + Λ * (x - x₀) - ε * ρ : ℝ) : EReal) ≤ Y.lo x ∧ Y.hi x ≤ ((y₀ + Λ * (x - x₀) + ε * ρ : ℝ) : EReal) := by
  intro ε ε0 r r0
  have s1 : Cb p (min r r₀) ⊆ Cb p r := fun u hu => ⟨hu.1.trans (min_le_left _ _), hu.2.trans (min_le_left _ _)⟩
  have s2 : Cb p (min r r₀) ⊆ Cb p r₀ := fun u hu => ⟨hu.1.trans (min_le_right _ _), hu.2.trans (min_le_right _ _)⟩
  obtain ⟨q, ρ, ρ0, sub, H⟩ := flat_core tot (fun q hq => cov q (s2 hq)) (fun N N2 => choice up dn (lt_min r0 r₀0) N2) (fun Y hY R => ns Y hY (R.mono s2)) ε ε0
  exact ⟨q, ρ, ρ0, sub.trans s1, H⟩

/-- **Flat boxes in a family on the whole plane**: chord slopes `≤ Λ`, and chords of slope as near to `Λ` as we like, anywhere. The box may lie anywhere and be large. -/
theorem flat_boxes (h : FamS Λ F) (ns : NoSq F) (dn : ∀ δ > 0, ∃ Y ∈ F, ∃ x x' y y' : ℝ, x < x' ∧ Y.On x y ∧ Y.On x' y' ∧ (Λ - δ) * (x' - x) < y' - y) :
    ∀ ε > 0, ∃ x₀ y₀ R : ℝ, 0 < R ∧ ∀ Y ∈ F, ∀ x y x' y' : ℝ, Y.On x y → Y.On x' y' → |x - x₀| ≤ R → |y - y₀| ≤ R → |x' - x₀| ≤ R → |y' - y₀| ≤ R → |(y - Λ * x) - (y' - Λ * x')| ≤ ε * R := by
  intro ε ε0
  obtain ⟨q, ρ, ρ0, -, H⟩ := flat_core (B := univ) h.tot (fun q _ => h.cov q.1 q.2) (fun N N2 => by
    have N0 : 0 < N := by linarith
    have η0 : 0 < 1 / N ^ 2 := by positivity
    have η1 : 1 / N ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    obtain ⟨Y, hY, x, x', y, y', xx, o1, o2, sl⟩ := dn _ η0
    have a0 : 0 < x' - x := by linarith
    have ku := h.slope Y hY x x' xx y y' o1.1 o2.2
    have cN : (x' - x) / (2 * N) * N = (x' - x) / 2 := by field_simp
    have ck : (x' - x) / (2 * N) * ((y' - y) / (x' - x) * N) = (y' - y) / 2 := by field_simp
    have k1 : Λ - 1 / N ^ 2 ≤ (y' - y) / (x' - x) := by rw [le_div_iff₀ a0]; exact sl.le
    have k2 : (y' - y) / (x' - x) ≤ Λ := by rw [div_le_iff₀ a0]; exact ku
    refine ⟨((x + x') / 2, (y + y') / 2), (x' - x) / (2 * N), by positivity, subset_univ _, fun Z hZ t t' z z' tt _ _ lo hi => ?_, Y, hY, (y' - y) / (x' - x), k1, ?_, ?_, ?_⟩
    · have := h.slope Z hZ t t' tt z z' lo hi
      nlinarith [mul_pos η0 (sub_pos.2 tt)]
    · rw [abs_le]; have := neg_abs_le Λ; have := le_abs_self Λ; constructor <;> linarith
    · convert o1 using 1
      · show (x + x') / 2 + (x' - x) / (2 * N) * -N = x; linarith
      · show (y + y') / 2 + (x' - x) / (2 * N) * -((y' - y) / (x' - x) * N) = y; linarith
    · convert o2 using 1
      · show (x + x') / 2 + (x' - x) / (2 * N) * N = x'; linarith
      · show (y + y') / 2 + (x' - x) / (2 * N) * ((y' - y) / (x' - x) * N) = y'; linarith) (fun Y hY R => ns Y hY R.robSq) ε ε0
  refine ⟨q.1, q.2, ρ, ρ0, fun Y hY x y x' y' o o' h1 h2 h3 h4 => ?_⟩
  obtain ⟨a, b⟩ := H Y hY x y ⟨h1, h2⟩ o x' h3
  have a := EReal.coe_le_coe_iff.1 (a.trans o'.1)
  have b := EReal.coe_le_coe_iff.1 (o'.2.trans b)
  rw [abs_le]; constructor <;> linarith

#print axioms choice
#print axioms flat_core
#print axioms flat_discs
#print axioms flat_boxes
end Gap.ParW554
