import Gap.FoldsBasic
import Gap.ParW366

/-!
# ParW368: four graphs with ends

Paper: "Folded arcs in thin strips contain small squares", Proposition 22 and Remark 13.

* `propD` (Proposition 22): `f₂`, `f₃`, `f₄` are continuous on `[x₀ - H, x₁ + H]` with values in an interval of length `H`, `f₁` is continuous on `[x₀, x₁]`. If no square has
  its corners `A, B, C, D` on the four graphs with `A` over `[x₀, x₁]`, the integral of `f₁ - f₂ + f₃ - f₄` is monotone up to `2H²`.
* `constant_ge_one` (Remark 13): an example without such a square, for every constant below `1`. So the best constant is between `1` and `2`.

**Proof.** `P4` is the function `𝒫₄(x, a, b)` whose critical points are the squares. `deform`: finitely many small steps along a descending field, with sets that the field keeps.
`near_level`: at a square with three corners on the graphs, `𝒫₄` differs from the alternating area by at most `(3/2)H²`. `box_deform` and the theorem of Poincaré and Miranda
in the plane then exclude a pit and a peak of the alternating area that are deeper or higher than `2H²`.
-/

namespace Gap.ParW368

open Set Filter Topology MeasureTheory
open Complex (I)
open ParW366 (pt)

/-! ## The deformation, with invariant walls -/

section Deform

/-- **Descent with walls.** `Q` is compact, `F` is `C¹` (`G z v` is its derivative at `z` in the direction `v`), `V` a continuous field whose small steps stay in `Q`, and `V` descends where `½c ≤ F ≤ M`. Then a continuous map `Θ : Q → Q`, composed of finitely many small steps, moves `{F ≤ M}` into `{F < c}` and no point with `F ≤ 0`; it keeps every set that the field keeps. (The proof is that of `Basic.mountain_pass`.) -/
theorem deform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {G : E → E → ℝ} {V : E → E} {Q : Set E} {c M : ℝ} (cF : Continuous F) (cG : Continuous fun p : E × E => G p.1 p.2) (cV : ContinuousOn V Q)
    (dF : ∀ z v : E, ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (z + s • v)) (G (z + s • v) v) s) (hQ : IsCompact Q) (stay : ∃ τ₁ > 0, ∀ z ∈ Q, ∀ τ ∈ Icc (0 : ℝ) τ₁, z + τ • V z ∈ Q) (c0 : 0 < c) (cM : c ≤ M)
    (H : ∀ z ∈ Q, c / 2 ≤ F z → F z ≤ M → G z (V z) < 0) :
    ∃ Θ : E → E, ContinuousOn Θ Q ∧ (∀ z ∈ Q, Θ z ∈ Q) ∧ (∀ z ∈ Q, F z ≤ 0 → Θ z = z) ∧ (∀ z ∈ Q, F z ≤ M → F (Θ z) < c) ∧ ∀ W : Set E, (∀ z ∈ Q, z ∈ W → ∀ t : ℝ, z + t • V z ∈ W) → ∀ z ∈ Q, z ∈ W → Θ z ∈ W := by
  set K := Q ∩ {z | c / 2 ≤ F z ∧ F z ≤ M} with hKdef
  have hK : IsCompact K := hQ.inter_right ((isClosed_le continuous_const cF).inter (isClosed_le cF continuous_const))
  obtain ⟨τ₀, τ0, m, m0, st⟩ := Basic.small_step cG (cV.mono inter_subset_left) dF hK (fun z hz => H z hz.1 hz.2.1 hz.2.2)
  obtain ⟨τ₁, τ1, sy⟩ := stay
  obtain ⟨τ₂, τ2, sc⟩ := Basic.small_change cF cV hQ (half_pos c0)
  set τ := min τ₀ (min τ₁ τ₂) with hτ
  have τp : 0 < τ := lt_min τ0 (lt_min τ1 τ2)
  have t0 : τ ≤ τ₀ := min_le_left _ _
  have t1 : τ ≤ τ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have t2 : τ ≤ τ₂ := (min_le_right _ _).trans (min_le_right _ _)
  set ψ : ℝ → ℝ := fun u => max 0 (min 1 (2 * u / c)) with hψ
  have ψ0 : ∀ u, 0 ≤ ψ u := fun u => le_max_left _ _
  have ψ1 : ∀ u, ψ u ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
  have ψz : ∀ u ≤ 0, ψ u = 0 := fun u hu => max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) c0.le))
  have ψo : ∀ u, c / 2 ≤ u → ψ u = 1 := fun u hu => by
    have : 1 ≤ 2 * u / c := by rw [le_div_iff₀ c0]; linarith
    simp only [hψ, min_eq_left this, max_eq_right zero_le_one]
  have cψ : Continuous ψ := by fun_prop
  set η : E → E := fun z => z + (τ * ψ (F z)) • V z with hη
  have cη : ContinuousOn η Q := continuousOn_id.add (ContinuousOn.smul (by fun_prop) cV)
  have rng : ∀ z, τ * ψ (F z) ∈ Icc 0 τ := fun z => ⟨mul_nonneg τp.le (ψ0 _), by nlinarith [ψ1 (F z)]⟩
  have ηQ : ∀ z ∈ Q, η z ∈ Q := fun z hz => sy z hz _ ⟨(rng z).1, (rng z).2.trans t1⟩
  have ηfix : ∀ z, F z ≤ 0 → η z = z := fun z hz => by simp [hη, ψz _ hz]
  have low : ∀ z ∈ Q, F z < c / 2 → F (η z) < c := fun z hz h => by
    have := (abs_lt.1 (sc z hz _ ⟨(rng z).1, (rng z).2.trans t2⟩)).2
    simp only [hη]; linarith
  have down : ∀ z ∈ Q, c / 2 ≤ F z → F z ≤ M → F (η z) ≤ F z - m * τ := fun z hz h h' => by
    simp only [hη, ψo _ h, mul_one]
    exact st z ⟨hz, h, h'⟩ τ ⟨τp.le, t0⟩
  have mt : 0 < m * τ := mul_pos m0 τp
  have it : ∀ n : ℕ, ∃ Θ : E → E, ContinuousOn Θ Q ∧ (∀ z ∈ Q, Θ z ∈ Q) ∧ (∀ z ∈ Q, F z ≤ 0 → Θ z = z) ∧ (∀ z ∈ Q, F z ≤ M → F (Θ z) < c ∨ F (Θ z) ≤ M - n * (m * τ)) ∧ ∀ W : Set E, (∀ z ∈ Q, z ∈ W → ∀ t : ℝ, z + t • V z ∈ W) → ∀ z ∈ Q, z ∈ W → Θ z ∈ W := by
    intro n
    induction n with
    | zero => exact ⟨id, continuousOn_id, fun z hz => hz, fun z _ _ => rfl, fun z _ h => Or.inr (by simpa using h), fun W _ z _ h => h⟩
    | succ n ih =>
      obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := ih
      refine ⟨fun z => η (Θ z), cη.comp h1 h2, fun z hz => ηQ _ (h2 z hz), fun z hz h => by simp only [h3 z hz h, ηfix z h], fun z hz h => ?_, fun W hW z hz h => hW _ (h2 z hz) (h5 W hW z hz h) _⟩
      rcases lt_or_ge (F (Θ z)) (c / 2) with k | k
      · exact Or.inl (low _ (h2 z hz) k)
      · rcases h4 z hz h with k2 | k2
        · left; have := down _ (h2 z hz) k (k2.le.trans cM); linarith
        · have k3 : F (Θ z) ≤ M := k2.trans (by have : 0 ≤ (n : ℝ) * (m * τ) := by positivity
                                                linarith)
          right; have := down _ (h2 z hz) k k3; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - c) / (m * τ))
  rw [div_lt_iff₀ mt] at hn
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := it n
  exact ⟨Θ, h1, h2, h3, fun z hz h => (h4 z hz h).elim id fun k => by linarith, h5⟩

end Deform

/-! ## The extended area of four graphs -/

section Four

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {x a b h H x₀ x₁ xm : ℝ}

/-- The primitive from `0`. -/
noncomputable def Pr (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

/-- `𝒫₄(x, a, b) = Φ₁(x) - Φ₂(x + a) + Φ₃(x + a - b) - Φ₄(x - b) - ½a² + ½b²`. -/
noncomputable def P4 (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  Pr f₁ z.1 - Pr f₂ (z.1 + z.2.1) + Pr f₃ (z.1 + z.2.1 - z.2.2) - Pr f₄ (z.1 - z.2.2) - z.2.1 ^ 2 / 2 + z.2.2 ^ 2 / 2
/-- The alternating area, `𝒜(x) = ∫₀ˣ (f₁ - f₂ + f₃ - f₄)`. -/
noncomputable def Al (f₁ f₂ f₃ f₄ : ℝ → ℝ) (x : ℝ) : ℝ := Pr f₁ x - Pr f₂ x + Pr f₃ x - Pr f₄ x

/-- The three partial derivatives. -/
def Dx (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ := f₁ z.1 - f₂ (z.1 + z.2.1) + f₃ (z.1 + z.2.1 - z.2.2) - f₄ (z.1 - z.2.2)
def Da (f₂ f₃ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ := f₃ (z.1 + z.2.1 - z.2.2) - f₂ (z.1 + z.2.1) - z.2.1
def Db (f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ := f₄ (z.1 - z.2.2) - f₃ (z.1 + z.2.1 - z.2.2) + z.2.2

lemma P4_line (c₁ : Continuous f₁) (c₂ : Continuous f₂) (c₃ : Continuous f₃) (c₄ : Continuous f₄) (z v : ℝ × ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => P4 f₁ f₂ f₃ f₄ (z + s • v)) (Dx f₁ f₂ f₃ f₄ (z + s • v) * v.1 + Da f₂ f₃ (z + s • v) * v.2.1 + Db f₃ f₄ (z + s • v) * v.2.2) s := by
  obtain ⟨x, a, b⟩ := z
  obtain ⟨u, v, w⟩ := v
  have dp : ∀ {f : ℝ → ℝ}, Continuous f → ∀ u, HasDerivAt (Pr f) (f u) u := fun cf u => (cf.integral_hasStrictDerivAt 0 u).hasDerivAt
  have l : ∀ p q : ℝ, HasDerivAt (fun s : ℝ => p + s * q) q s := fun p q => by simpa using ((hasDerivAt_id s).mul_const q).const_add p
  have h1 := (dp c₁ (x + s * u)).comp s (l x u)
  have h2 := (dp c₂ (x + s * u + (a + s * v))).comp s ((l x u).add (l a v))
  have h3 := (dp c₃ (x + s * u + (a + s * v) - (b + s * w))).comp s (((l x u).add (l a v)).sub (l b w))
  have h4 := (dp c₄ (x + s * u - (b + s * w))).comp s ((l x u).sub (l b w))
  have h5 := ((l a v).pow 2).div_const 2
  have h6 := ((l b w).pow 2).div_const 2
  have := ((((h1.sub h2).add h3).sub h4).sub h5).add h6
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [P4, Function.comp]
  · simp [Dx, Da, Db]; ring

lemma Pr_cont (c : Continuous f₁) : Continuous (Pr f₁) := intervalIntegral.continuous_primitive (fun _ _ => c.intervalIntegrable _ _) 0
lemma P4_cont (c₁ : Continuous f₁) (c₂ : Continuous f₂) (c₃ : Continuous f₃) (c₄ : Continuous f₄) : Continuous (P4 f₁ f₂ f₃ f₄) := by
  have := Pr_cont c₁; have := Pr_cont c₂; have := Pr_cont c₃; have := Pr_cont c₄
  unfold P4; fun_prop

/-- Integrals of a function with values in `[h, h + H]`. -/
lemma Pr_near (c : Continuous f₂) (r : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H) (u v : ℝ) : |Pr f₂ v - Pr f₂ u - (h + H / 2) * (v - u)| ≤ H / 2 * |v - u| := by
  have e : Pr f₂ v - Pr f₂ u - (h + H / 2) * (v - u) = ∫ t in u..v, (f₂ t - (h + H / 2)) := by
    rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (by simp), Pr, Pr, intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]; simp; ring
  rw [e, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := H / 2) (f := fun t => f₂ t - (h + H / 2)) fun t _ => ?_
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(r t).1, (r t).2]

variable (c₁ : Continuous f₁) (c₂ : Continuous f₂) (c₃ : Continuous f₃) (c₄ : Continuous f₄) (r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H) (r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H) (r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H)
include c₂ c₃ c₄ r₂ r₃ r₄

/-- (3.1), before the size of the square is used. -/
lemma P4_near (x a b : ℝ) : |P4 f₁ f₂ f₃ f₄ (x, a, b) - Al f₁ f₂ f₃ f₄ x + a ^ 2 / 2 - b ^ 2 / 2| ≤ H / 2 * (|a| + |a - b| + |b|) := by
  have h2 := abs_le.1 (Pr_near c₂ r₂ x (x + a))
  have h3 := abs_le.1 (Pr_near c₃ r₃ x (x + a - b))
  have h4 := abs_le.1 (Pr_near c₄ r₄ x (x - b))
  rw [show x + a - x = a by ring] at h2
  rw [show x + a - b - x = a - b by ring] at h3
  rw [show x - b - x = -b by ring, abs_neg] at h4
  simp only [P4, Al]
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **(1.1): the level of a near-square.** If `∂_a = ∂_b = 0`, then `|𝒫₄ - 𝒜(x)| ≤ (3/2)H²`. -/
lemma near_level (ha : Da f₂ f₃ (x, a, b) = 0) (hb : Db f₃ f₄ (x, a, b) = 0) : |P4 f₁ f₂ f₃ f₄ (x, a, b) - Al f₁ f₂ f₃ f₄ x| ≤ 3 / 2 * H ^ 2 := by
  simp only [Da, Db] at ha hb
  have q2 := r₂ (x + a); have q3 := r₃ (x + a - b); have q4 := r₄ (x - b)
  have H0 : 0 ≤ H := by linarith
  have a1 : |a| ≤ H := by rw [abs_le]; constructor <;> linarith
  have b1 : |b| ≤ H := by rw [abs_le]; constructor <;> linarith
  have d1 : |a - b| ≤ H := by rw [abs_le]; constructor <;> linarith
  have s : |a| + |a - b| + |b| ≤ 2 * H := by
    have := abs_le.1 a1; have := abs_le.1 b1; have := abs_le.1 d1
    rcases abs_cases a with h | h <;> rcases abs_cases b with h' | h' <;> rcases abs_cases (a - b) with h'' | h'' <;> linarith
  have n := abs_le.1 (P4_near (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ x a b)
  have a2 : a ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
  have b2 : b ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have m : H / 2 * (|a| + |a - b| + |b|) ≤ H / 2 * (2 * H) := mul_le_mul_of_nonneg_left s (by linarith)
  rw [abs_le]; constructor <;> nlinarith [n.1, n.2, sq_nonneg a, sq_nonneg b]

/-- **(1.2), above:** on the path `b = 0`. -/
lemma path_level (x a : ℝ) : P4 f₁ f₂ f₃ f₄ (x, a, 0) ≤ Al f₁ f₂ f₃ f₄ x + H * |a| - a ^ 2 / 2 ∧ P4 f₁ f₂ f₃ f₄ (x, a, 0) ≤ Al f₁ f₂ f₃ f₄ x + H ^ 2 / 2 := by
  have n := abs_le.1 (P4_near (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ x a 0)
  simp only [sub_zero, abs_zero] at n
  have : H * |a| - a ^ 2 / 2 ≤ H ^ 2 / 2 := by rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - H)]
  constructor <;> linarith [n.2]

/-- **(1.2), below:** on the barrier `a = 0`. -/
lemma bar_level (x b : ℝ) : Al f₁ f₂ f₃ f₄ x - H ^ 2 / 2 ≤ P4 f₁ f₂ f₃ f₄ (x, 0, b) := by
  have n := abs_le.1 (P4_near (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ x 0 b)
  simp only [zero_sub, abs_zero, abs_neg] at n
  have : -(H ^ 2 / 2) ≤ b ^ 2 / 2 - H * |b| := by rw [← sq_abs b]; nlinarith [sq_nonneg (|b| - H)]
  linarith [n.1]

include c₁ in
/-- **The deformation for four graphs.** `K`, `c`, `M` are levels. Over the two faces no near-square has its level in `[K + ½c, K + M]`, and there is no joint square. Then for every large `R` there is a continuous map of the box `[x₀, x₁] × [-R, R]²` into itself that keeps both faces, moves no point of level `≤ K` and moves all points of level `≤ K + M` below `K + c`. -/
theorem box_deform (H0 : 0 < H) (h01 : x₀ ≤ x₁) (N : ∀ x ∈ Icc x₀ x₁, ∀ a b, Da f₂ f₃ (x, a, b) = 0 → Db f₃ f₄ (x, a, b) = 0 → Dx f₁ f₂ f₃ f₄ (x, a, b) ≠ 0) {K c M : ℝ} (c0 : 0 < c) (cM : c ≤ M)
    (faces : ∀ x, x = x₀ ∨ x = x₁ → ∀ a b, Da f₂ f₃ (x, a, b) = 0 → Db f₃ f₄ (x, a, b) = 0 → P4 f₁ f₂ f₃ f₄ (x, a, b) < K + c / 2 ∨ K + M < P4 f₁ f₂ f₃ f₄ (x, a, b)) {R : ℝ} (hR : 4 * H ≤ R)
    (far : ∀ x ∈ Icc x₀ x₁, ∀ a b, |a| = R → |b| ≤ H → P4 f₁ f₂ f₃ f₄ (x, a, b) ≤ K) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContinuousOn Θ (Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R) ∧ (∀ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R, Θ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R)
      ∧ (∀ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R, P4 f₁ f₂ f₃ f₄ z ≤ K → Θ z = z) ∧ (∀ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R, P4 f₁ f₂ f₃ f₄ z ≤ K + M → P4 f₁ f₂ f₃ f₄ (Θ z) < K + c)
      ∧ (∀ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R, z.1 = x₀ → (Θ z).1 = x₀) ∧ ∀ z ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R, z.1 = x₁ → (Θ z).1 = x₁ := by
  set Q := Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R with hQd
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have kx : Continuous (Dx f₁ f₂ f₃ f₄) := by unfold Dx; fun_prop
  have ka : Continuous (Da f₂ f₃) := by unfold Da; fun_prop
  have kb : Continuous (Db f₃ f₄) := by unfold Db; fun_prop
  have cP := P4_cont c₁ c₂ c₃ c₄
  -- the field: the descending gradient, slowed down at the walls
  let V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (-((z.1 - x₀) * (x₁ - z.1) * Dx f₁ f₂ f₃ f₄ z), -((R - z.2.1) * (R + z.2.1) * Da f₂ f₃ z), -Db f₃ f₄ z)
  have cV : Continuous V := by fun_prop
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ := fun z v => Dx f₁ f₂ f₃ f₄ z * v.1 + Da f₂ f₃ z * v.2.1 + Db f₃ f₄ z * v.2.2
  have cG : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => G p.1 p.2 := by fun_prop
  have desc : ∀ z ∈ Q, c / 2 ≤ P4 f₁ f₂ f₃ f₄ z - K → P4 f₁ f₂ f₃ f₄ z - K ≤ M → G z (V z) < 0 := by
    rintro ⟨x, a, b⟩ ⟨hx, ha, hb⟩ l1 l2
    simp only at hx ha hb
    have sx : 0 ≤ (x - x₀) * (x₁ - x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    have sa : 0 ≤ (R - a) * (R + a) := mul_nonneg (by linarith [ha.2]) (by linarith [ha.1])
    have e : G (x, a, b) (V (x, a, b)) = -((x - x₀) * (x₁ - x) * Dx f₁ f₂ f₃ f₄ (x, a, b) ^ 2 + (R - a) * (R + a) * Da f₂ f₃ (x, a, b) ^ 2 + Db f₃ f₄ (x, a, b) ^ 2) := by simp only [G, V]; ring
    rw [e, neg_lt_zero]
    have p1 := mul_nonneg sx (sq_nonneg (Dx f₁ f₂ f₃ f₄ (x, a, b)))
    have p2 := mul_nonneg sa (sq_nonneg (Da f₂ f₃ (x, a, b)))
    have p3 := sq_nonneg (Db f₃ f₄ (x, a, b))
    by_contra! q
    have z3 : Db f₃ f₄ (x, a, b) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) p3)
    have z2 : (R - a) * (R + a) * Da f₂ f₃ (x, a, b) ^ 2 = 0 := le_antisymm (by linarith) p2
    have z1 : (x - x₀) * (x₁ - x) * Dx f₁ f₂ f₃ f₄ (x, a, b) ^ 2 = 0 := le_antisymm (by linarith) p1
    have b1 : |b| ≤ H := by
      simp only [Db] at z3
      rw [abs_le]; constructor <;> linarith [(r₃ (x + a - b)).1, (r₃ (x + a - b)).2, (r₄ (x - b)).1, (r₄ (x - b)).2]
    have na : |a| ≠ R := fun e => by linarith [far x hx a b e b1]
    have za : Da f₂ f₃ (x, a, b) = 0 := by
      rcases mul_eq_zero.1 z2 with k | k
      · exfalso
        rcases mul_eq_zero.1 k with k | k
        · exact na (by rw [show a = R by linarith, abs_of_nonneg (by linarith)])
        · exact na (by rw [show a = -R by linarith, abs_neg, abs_of_nonneg (by linarith)])
      · exact pow_eq_zero_iff two_ne_zero |>.1 k
    rcases mul_eq_zero.1 z1 with k | k
    · have fx : x = x₀ ∨ x = x₁ := (mul_eq_zero.1 k).imp (fun k => by linarith) fun k => by linarith
      rcases faces x fx a b za z3 with k | k <;> linarith
    · exact N x hx a b za z3 (pow_eq_zero_iff two_ne_zero |>.1 k)
  -- small steps stay in the box
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn kx.continuousOn
  have R0 : 0 < R := by linarith
  have B0 : 0 ≤ |B| := abs_nonneg _
  have L0 : 0 ≤ x₁ - x₀ := by linarith
  have stay : ∃ τ₁ > 0, ∀ z ∈ Q, ∀ τ ∈ Icc (0 : ℝ) τ₁, z + τ • V z ∈ Q := by
    have d0 : 0 < (x₁ - x₀) * |B| + 2 * R * (H + R) + (H + R) / H + 1 := by positivity
    refine ⟨1 / ((x₁ - x₀) * |B| + 2 * R * (H + R) + (H + R) / H + 1), by positivity, ?_⟩
    rintro ⟨x, a, b⟩ ⟨hx, ha, hb⟩ τ ⟨τ0, τ1⟩
    have bx : |Dx f₁ f₂ f₃ f₄ (x, a, b)| ≤ |B| := (hB (x, a, b) ⟨hx, ha, hb⟩).trans (le_abs_self B)
    simp only at hx ha hb
    rw [le_div_iff₀ d0] at τ1
    have hHR : 0 ≤ (H + R) / H := by positivity
    have t1 : τ * ((x₁ - x₀) * |B|) ≤ 1 := by nlinarith [mul_nonneg τ0 hHR, mul_nonneg τ0 (by positivity : 0 ≤ 2 * R * (H + R))]
    have t2 : τ * (2 * R * (H + R)) ≤ 1 := by nlinarith [mul_nonneg τ0 hHR, mul_nonneg τ0 (mul_nonneg L0 B0)]
    have t3 : τ * (H + R) ≤ H := by
      have : τ * ((H + R) / H) ≤ 1 := by nlinarith [mul_nonneg τ0 (by positivity : 0 ≤ 2 * R * (H + R)), mul_nonneg τ0 (mul_nonneg L0 B0)]
      rwa [← mul_div_assoc, div_le_one H0] at this
    -- a coordinate slowed down at both ends of its interval
    have slow : ∀ {u l r d C : ℝ}, u ∈ Icc l r → |d| ≤ C → τ * ((r - l) * C) ≤ 1 → u + τ * -((u - l) * (r - u) * d) ∈ Icc l r := fun {u l r d C} hu hd ht => by
      have d1 := abs_le.1 hd
      have C0 : 0 ≤ C := (abs_nonneg _).trans hd
      have u1 : 0 ≤ u - l := by linarith [hu.1]
      have u2 : 0 ≤ r - u := by linarith [hu.2]
      have w1 : τ * ((r - u) * d) ≤ 1 := by
        have : (r - u) * d ≤ (r - l) * C := (mul_le_mul_of_nonneg_left d1.2 u2).trans (mul_le_mul_of_nonneg_right (by linarith) C0)
        nlinarith
      have w2 : -1 ≤ τ * ((u - l) * d) := by
        have : -((r - l) * C) ≤ (u - l) * d := by linarith [mul_le_mul_of_nonneg_left d1.1 u1, mul_le_mul_of_nonneg_right (by linarith : u - l ≤ r - l) C0]
        nlinarith
      constructor
      · nlinarith [mul_nonneg u1 (by linarith : 0 ≤ 1 - τ * ((r - u) * d))]
      · nlinarith [mul_nonneg u2 (by linarith : 0 ≤ 1 + τ * ((u - l) * d))]
    have q2 := r₂ (x + a); have q3 := r₃ (x + a - b); have q4 := r₄ (x - b)
    refine ⟨?_, ?_, ?_⟩
    · have := slow hx bx t1
      simpa [V] using this
    · have da : |Da f₂ f₃ (x, a, b)| ≤ H + R := by simp only [Da]; rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
      have := slow ha da (by linarith [show τ * ((R - -R) * (H + R)) = τ * (2 * R * (H + R)) by ring])
      have e : (((x, a, b) : ℝ × ℝ × ℝ) + τ • V (x, a, b)).2.1 = a + τ * -((a - -R) * (R - a) * Da f₂ f₃ (x, a, b)) := by show a + τ * (-((R - a) * (R + a) * Da f₂ f₃ (x, a, b))) = _; ring
      rw [e]; exact this
    · have db : |Db f₃ f₄ (x, a, b)| ≤ H + R := by simp only [Db]; rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
      have e : (((x, a, b) : ℝ × ℝ × ℝ) + τ • V (x, a, b)).2.2 = b - τ * Db f₃ f₄ (x, a, b) := by simp [V]; ring
      rw [e]
      have db' := abs_le.1 db
      have w1 : τ * Db f₃ f₄ (x, a, b) ≤ H := (mul_le_mul_of_nonneg_left db'.2 τ0).trans t3
      have w2 : -H ≤ τ * Db f₃ f₄ (x, a, b) := by linarith [mul_le_mul_of_nonneg_left db'.1 τ0]
      rcases le_or_gt H b with k | k
      · have : 0 ≤ Db f₃ f₄ (x, a, b) := by simp only [Db]; linarith
        constructor <;> linarith [mul_nonneg τ0 this, hb.2]
      · rcases le_or_gt b (-H) with k' | k'
        · have : Db f₃ f₄ (x, a, b) ≤ 0 := by simp only [Db]; linarith
          constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos τ0 this, hb.1]
        · constructor <;> linarith
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := deform (F := fun z => P4 f₁ f₂ f₃ f₄ z - K) (G := G) (V := V) (Q := Q) (c := c) (M := M) (cP.sub continuous_const) cG cV.continuousOn (fun z v s => (P4_line c₁ c₂ c₃ c₄ z v s).sub_const K) hQ stay c0 cM desc
  refine ⟨Θ, h1, h2, fun z hz k => h3 z hz (by linarith), fun z hz k => by have := h4 z hz (by linarith); linarith, fun z hz k => ?_, fun z hz k => ?_⟩
  · exact h5 {z | z.1 = x₀} (fun z _ hz t => by simp only [mem_ofPred_eq] at hz ⊢; simp [V, hz]) z hz k
  · exact h5 {z | z.1 = x₁} (fun z _ hz t => by simp only [mem_ofPred_eq] at hz ⊢; simp [V, hz]) z hz k

end Four

/-! ## Proposition 22 -/

section PropD

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {h H x₀ x₁ xm : ℝ}

/-- `A, B, C, D` are the corners of a square, counterclockwise; the degenerate square `A = B = C = D` is included. -/
def Joint (A B C D : ℂ) : Prop := D - A = I * (B - A) ∧ C - B = I * (B - A)

/-- A critical point of `𝒫₄` is a joint square. -/
lemma crit_joint {x a b : ℝ} (hx : Dx f₁ f₂ f₃ f₄ (x, a, b) = 0) (ha : Da f₂ f₃ (x, a, b) = 0) (hb : Db f₃ f₄ (x, a, b) = 0) : Joint (pt f₁ x) (pt f₂ (x + a)) (pt f₃ (x + a - b)) (pt f₄ (x - b)) := by
  simp only [Dx, Da, Db] at hx ha hb
  constructor <;> apply Complex.ext <;> simp [ParW366.pt] <;> linarith

/-- Proposition 22 for functions on `ℝ`. -/
theorem propD_line (c₁ : Continuous f₁) (c₂ : Continuous f₂) (c₃ : Continuous f₃) (c₄ : Continuous f₄) (r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H) (r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H) (r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H) (H0 : 0 < H)
    (N : ∀ x ∈ Icc x₀ x₁, ∀ a b, Da f₂ f₃ (x, a, b) = 0 → Db f₃ f₄ (x, a, b) = 0 → Dx f₁ f₂ f₃ f₄ (x, a, b) ≠ 0) (hm : xm ∈ Icc x₀ x₁) :
    min (Al f₁ f₂ f₃ f₄ x₀) (Al f₁ f₂ f₃ f₄ x₁) - 2 * H ^ 2 ≤ Al f₁ f₂ f₃ f₄ xm ∧ Al f₁ f₂ f₃ f₄ xm ≤ max (Al f₁ f₂ f₃ f₄ x₀) (Al f₁ f₂ f₃ f₄ x₁) + 2 * H ^ 2 := by
  have h01 : x₀ ≤ x₁ := hm.1.trans hm.2
  have H2 : 0 < H ^ 2 := by positivity
  set A := Al f₁ f₂ f₃ f₄ with hA
  have cA : Continuous A := by
    have := Pr_cont c₁; have := Pr_cont c₂; have := Pr_cont c₃; have := Pr_cont c₄
    rw [hA]; unfold Al; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x₀) (b := x₁)).exists_bound_of_continuousOn cA.continuousOn
  have B1 : ∀ x ∈ Icc x₀ x₁, -B ≤ A x ∧ A x ≤ B := fun x hx => abs_le.1 (hB x hx)
  have m0 : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, h01⟩
  have m1 : x₁ ∈ Icc x₀ x₁ := ⟨h01, le_rfl⟩
  have near := fun {x a b : ℝ} (ha : Da f₂ f₃ (x, a, b) = 0) (hb : Db f₃ f₄ (x, a, b) = 0) => abs_le.1 (near_level (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ ha hb)
  -- a large box, for a level `K`
  have big : ∀ K : ℝ, ∃ R, 4 * H ≤ R ∧ (∀ x ∈ Icc x₀ x₁, ∀ a b, |a| = R → |b| ≤ H → P4 f₁ f₂ f₃ f₄ (x, a, b) ≤ K) := fun K => by
    refine ⟨4 * H + |B - K| + 2, by linarith [abs_nonneg (B - K)], fun x hx a b ha hb => ?_⟩
    have n := (abs_le.1 (P4_near (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ x a b)).2
    have w := le_abs_self (B - K)
    have w0 := abs_nonneg (B - K)
    set W := |B - K|
    have ab := abs_sub a b
    have b2 : b ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have a2 : a ^ 2 = (4 * H + W + 2) ^ 2 := by rw [← sq_abs, ha]
    have k : H / 2 * (|a| + |a - b| + |b|) ≤ H / 2 * (2 * (4 * H + W + 2) + 2 * H) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have := (B1 x hx).2
    have hw := mul_nonneg H0.le w0
    rw [← hA] at n
    nlinarith [sq_nonneg W]
  constructor
  · -- a pit
    by_contra! pit
    have p0 : A xm < A x₀ - 2 * H ^ 2 := pit.trans_le (by linarith [min_le_left (A x₀) (A x₁)])
    have p1 : A xm < A x₁ - 2 * H ^ 2 := pit.trans_le (by linarith [min_le_right (A x₀) (A x₁)])
    have Bm := (B1 xm hm).1
    obtain ⟨R, R1, far⟩ := big (-B - H ^ 2 / 2 - 1)
    have R0 : 0 < R := by linarith
    obtain ⟨Θ, h1, h2, h3, h4, -, -⟩ := box_deform c₁ c₂ c₃ c₄ r₂ r₃ r₄ H0 h01 N (K := -B - H ^ 2 / 2 - 1) (c := 1) (M := A xm + H ^ 2 / 2 - (-B - H ^ 2 / 2 - 1)) one_pos (by linarith) (fun x hx a b ha hb => by
      right
      have n := near ha hb
      rcases hx with rfl | rfl <;> linarith [n.1]) R1 far
    have mQ : ∀ a ∈ Icc (-R) R, ((xm, a, 0) : ℝ × ℝ × ℝ) ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R := fun a ha => ⟨hm, ha, by linarith, by linarith⟩
    have c : ContinuousOn (fun a : ℝ => (Θ (xm, a, 0)).2.1) (Icc (-R) R) := (continuous_fst.comp continuous_snd).comp_continuousOn (h1.comp (by fun_prop) mQ)
    have e1 : (Θ (xm, -R, 0)).2.1 = -R := by rw [h3 _ (mQ _ ⟨le_rfl, by linarith⟩) (far xm hm (-R) 0 (by rw [abs_neg, abs_of_pos R0]) (by simpa using H0.le))]
    have e2 : (Θ (xm, R, 0)).2.1 = R := by rw [h3 _ (mQ _ ⟨by linarith, le_rfl⟩) (far xm hm R 0 (abs_of_pos R0) (by simpa using H0.le))]
    have iv := intermediate_value_Icc (by linarith : -R ≤ R) c
    simp only [e1, e2] at iv
    obtain ⟨a, ha, ea⟩ := iv ⟨by linarith, R0.le⟩
    have l := h4 _ (mQ a ha) (by have := (path_level (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ xm a).2; linarith)
    have q := h2 _ (mQ a ha)
    have b := bar_level (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ (Θ (xm, a, 0)).1 (Θ (xm, a, 0)).2.2
    have e : Θ (xm, a, 0) = ((Θ (xm, a, 0)).1, 0, (Θ (xm, a, 0)).2.2) := by ext <;> simp [ea]
    rw [← e] at b
    linarith [(B1 _ q.1).1]
  · -- a peak
    by_contra! peak
    set T := max (A x₀) (A x₁) with hT
    have t0 : A x₀ ≤ T := le_max_left _ _
    have t1 : A x₁ ≤ T := le_max_right _ _
    have Bm := (B1 xm hm).2
    obtain ⟨R, R1, far⟩ := big (T + 3 / 2 * H ^ 2)
    have R0 : 0 < R := by linarith
    have TB : T ≤ B := max_le (B1 _ m0).2 (B1 _ m1).2
    obtain ⟨Θ, h1, h2, h3, h4, h5, h6⟩ := box_deform c₁ c₂ c₃ c₄ r₂ r₃ r₄ H0 h01 N (K := T + 3 / 2 * H ^ 2) (c := A xm - T - 2 * H ^ 2) (M := B + H ^ 2 / 2 - (T + 3 / 2 * H ^ 2)) (by linarith) (by linarith) (fun x hx a b ha hb => by
      left
      have n := near ha hb
      rcases hx with rfl | rfl <;> linarith [n.2]) R1 far
    -- Poincaré–Miranda on `[x₀, x₁] × [-R, R]`, for the coordinates `x` and `a` of the moved plane `b = 0`
    let P : (Fin 2 → ℝ) → ℝ × ℝ × ℝ := fun y => (x₀ + y 0 * (x₁ - x₀), -R + y 1 * (2 * R), 0)
    have cP : Continuous P := by fun_prop
    have mm : ∀ y ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ i, y i ∈ Icc (0 : ℝ) 1 := fun y hy i => ⟨hy.1 i, hy.2 i⟩
    have PQ : ∀ y ∈ Icc (0 : Fin 2 → ℝ) 1, P y ∈ Icc x₀ x₁ ×ˢ Icc (-R) R ×ˢ Icc (-R) R := fun y hy => by
      have y0 := mm y hy 0; have y1 := mm y hy 1
      have L0 : 0 ≤ x₁ - x₀ := by linarith
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by linarith, by linarith⟩ <;> simp only [P]
      · nlinarith [mul_nonneg y0.1 L0]
      · nlinarith [mul_le_mul_of_nonneg_right y0.2 L0]
      · nlinarith [mul_nonneg y1.1 R0.le]
      · nlinarith [mul_le_mul_of_nonneg_right y1.2 R0.le]
    have cT : ContinuousOn (fun y => Θ (P y)) (Icc (0 : Fin 2 → ℝ) 1) := h1.comp cP.continuousOn PQ
    have edge : ∀ a x, x ∈ Icc x₀ x₁ → |a| = R → Θ (x, a, 0) = (x, a, 0) := fun a x hx ha =>
      h3 _ ⟨hx, abs_le.1 ha.le, by linarith, by linarith⟩ (far x hx a 0 ha (by simpa using H0.le))
    obtain ⟨y, hy, z0⟩ := Gap.Miranda.poincareMiranda 2 0 1 zero_le_one (fun y => ![(Θ (P y)).1 - xm, (Θ (P y)).2.1]) (by
        refine continuousOn_pi.2 fun i => ?_
        fin_cases i
        · exact (continuous_fst.comp_continuousOn cT).sub continuousOn_const
        · exact (continuous_fst.comp continuous_snd).comp_continuousOn cT)
      (fun y hy i hi => by
        fin_cases i
        · have hi' : y 0 = 0 := hi
          show (Θ (P y)).1 - xm ≤ 0
          rw [h5 _ (PQ y hy) (by simp [P, hi'])]; linarith [hm.1]
        · have hi' : y 1 = 0 := hi
          show (Θ (P y)).2.1 ≤ 0
          have e : P y = (x₀ + y 0 * (x₁ - x₀), -R, 0) := by simp [P, hi']
          have m := (PQ y hy).1; rw [e] at m
          rw [e, edge _ _ m (by rw [abs_neg, abs_of_pos R0])]; simp only; linarith)
      (fun y hy i hi => by
        fin_cases i
        · have hi' : y 0 = 1 := hi
          show 0 ≤ (Θ (P y)).1 - xm
          rw [h6 _ (PQ y hy) (by simp [P, hi'])]; linarith [hm.2]
        · have hi' : y 1 = 1 := hi
          show 0 ≤ (Θ (P y)).2.1
          have e : P y = (x₀ + y 0 * (x₁ - x₀), R, 0) := by simp only [P, hi']; congr 2; ring
          have m := (PQ y hy).1; rw [e] at m
          rw [e, edge _ _ m (abs_of_pos R0)]; exact R0.le)
    have z1 : (Θ (P y)).1 - xm = 0 := congrFun z0 0
    have z2 : (Θ (P y)).2.1 = 0 := congrFun z0 1
    have l := h4 _ (PQ y hy) (by
      have := (path_level (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ (P y).1 (P y).2.1).2
      have := (B1 _ (PQ y hy).1).2
      change P4 f₁ f₂ f₃ f₄ (P y) ≤ _ at *
      linarith)
    have b := bar_level (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ xm (Θ (P y)).2.2
    have e : Θ (P y) = (xm, 0, (Θ (P y)).2.2) := by
      ext
      · simp only; linarith
      · simp only [z2]
      · rfl
    rw [← e] at b
    linarith

/-- **PROPOSITION 22.** `f₁` is continuous on `[x₀, x₁]`; `f₂`, `f₃`, `f₄` are continuous on `[x₀ - H, x₁ + H]` with values in an interval of length `H` (nothing is asked about the values of `f₁`, and nothing about slopes). No square, degenerate ones included, has corner `i` on the graph of `f_i` and `x_A ∈ [x₀, x₁]`. Then the alternating area `𝒜(x) = ∫_{x₀}^x (f₁ - f₂ + f₃ - f₄)` is monotone up to `2H²`: between its values at `x₀` (which is `0`) and at `x₁`, up to `2H²`. -/
theorem propD (H0 : 0 < H) (c₁ : ContinuousOn f₁ (Icc x₀ x₁)) (c₂ : ContinuousOn f₂ (Icc (x₀ - H) (x₁ + H))) (c₃ : ContinuousOn f₃ (Icc (x₀ - H) (x₁ + H))) (c₄ : ContinuousOn f₄ (Icc (x₀ - H) (x₁ + H)))
    (r₂ : ∀ x ∈ Icc (x₀ - H) (x₁ + H), h ≤ f₂ x ∧ f₂ x ≤ h + H) (r₃ : ∀ x ∈ Icc (x₀ - H) (x₁ + H), h ≤ f₃ x ∧ f₃ x ≤ h + H) (r₄ : ∀ x ∈ Icc (x₀ - H) (x₁ + H), h ≤ f₄ x ∧ f₄ x ≤ h + H)
    (N : ∀ xA ∈ Icc x₀ x₁, ∀ xB ∈ Icc (x₀ - H) (x₁ + H), ∀ xC ∈ Icc (x₀ - H) (x₁ + H), ∀ xD ∈ Icc (x₀ - H) (x₁ + H), ¬ Joint (pt f₁ xA) (pt f₂ xB) (pt f₃ xC) (pt f₄ xD)) (hm : xm ∈ Icc x₀ x₁) :
    min 0 (∫ t in x₀..x₁, (f₁ t - f₂ t + f₃ t - f₄ t)) - 2 * H ^ 2 ≤ (∫ t in x₀..xm, (f₁ t - f₂ t + f₃ t - f₄ t))
      ∧ (∫ t in x₀..xm, (f₁ t - f₂ t + f₃ t - f₄ t)) ≤ max 0 (∫ t in x₀..x₁, (f₁ t - f₂ t + f₃ t - f₄ t)) + 2 * H ^ 2 := by
  have h01 : x₀ ≤ x₁ := hm.1.trans hm.2
  have h01' : x₀ - H ≤ x₁ + H := by linarith
  -- extension by constants
  set g₁ := IccExtend h01 ((Icc x₀ x₁).domRestrict f₁) with e1
  set g₂ := IccExtend h01' ((Icc (x₀ - H) (x₁ + H)).domRestrict f₂) with e2
  set g₃ := IccExtend h01' ((Icc (x₀ - H) (x₁ + H)).domRestrict f₃) with e3
  set g₄ := IccExtend h01' ((Icc (x₀ - H) (x₁ + H)).domRestrict f₄) with e4
  have k₁ : Continuous g₁ := (continuousOn_iff_continuous_domRestrict.1 c₁).Icc_extend'
  have k₂ : Continuous g₂ := (continuousOn_iff_continuous_domRestrict.1 c₂).Icc_extend'
  have k₃ : Continuous g₃ := (continuousOn_iff_continuous_domRestrict.1 c₃).Icc_extend'
  have k₄ : Continuous g₄ := (continuousOn_iff_continuous_domRestrict.1 c₄).Icc_extend'
  have v₁ : ∀ x ∈ Icc x₀ x₁, g₁ x = f₁ x := fun x hx => by rw [e1, IccExtend_of_mem _ _ hx]; rfl
  have v : ∀ {f : ℝ → ℝ}, ∀ x ∈ Icc (x₀ - H) (x₁ + H), IccExtend h01' ((Icc (x₀ - H) (x₁ + H)).domRestrict f) x = f x := fun {f} x hx => by rw [IccExtend_of_mem _ _ hx]; rfl
  have s₂ : ∀ x, h ≤ g₂ x ∧ g₂ x ≤ h + H := fun x => r₂ _ (projIcc _ _ h01' x).2
  have s₃ : ∀ x, h ≤ g₃ x ∧ g₃ x ≤ h + H := fun x => r₃ _ (projIcc _ _ h01' x).2
  have s₄ : ∀ x, h ≤ g₄ x ∧ g₄ x ≤ h + H := fun x => r₄ _ (projIcc _ _ h01' x).2
  have key := propD_line k₁ k₂ k₃ k₄ s₂ s₃ s₄ H0 (x₀ := x₀) (x₁ := x₁) (xm := xm) (fun x hx a b ha hb hx' => by
    have J := crit_joint hx' ha hb
    simp only [Da, Db] at ha hb
    have q2 := s₂ (x + a); have q3 := s₃ (x + a - b); have q4 := s₄ (x - b)
    have mB : x + a ∈ Icc (x₀ - H) (x₁ + H) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have mC : x + a - b ∈ Icc (x₀ - H) (x₁ + H) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have mD : x - b ∈ Icc (x₀ - H) (x₁ + H) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine N x hx _ mB _ mC _ mD ?_
    simpa only [ParW366.pt, v₁ x hx, e2, e3, e4, v _ mB, v _ mC, v _ mD] using J) hm
  have al : ∀ y ∈ Icc x₀ x₁, (∫ t in x₀..y, (f₁ t - f₂ t + f₃ t - f₄ t)) = Al g₁ g₂ g₃ g₄ y - Al g₁ g₂ g₃ g₄ x₀ := fun y hy => by
    have I : ∀ {k : ℝ → ℝ}, Continuous k → ∀ a b, IntervalIntegrable k volume a b := fun ck a b => ck.intervalIntegrable a b
    have d : ∀ {k : ℝ → ℝ}, Continuous k → Pr k y - Pr k x₀ = ∫ t in x₀..y, k t := fun ck => intervalIntegral.integral_interval_sub_left (I ck _ _) (I ck _ _)
    have : (∫ t in x₀..y, (f₁ t - f₂ t + f₃ t - f₄ t)) = ∫ t in x₀..y, (g₁ t - g₂ t + g₃ t - g₄ t) := intervalIntegral.integral_congr fun t ht => by
      have m := uIcc_subset_Icc ⟨le_rfl, h01⟩ hy ht
      have m' : t ∈ Icc (x₀ - H) (x₁ + H) := ⟨by linarith [m.1], by linarith [m.2]⟩
      simp only [v₁ t m, e2, e3, e4, v _ m']
    rw [this, intervalIntegral.integral_sub (((I k₁ _ _).sub (I k₂ _ _)).add (I k₃ _ _)) (I k₄ _ _), intervalIntegral.integral_add ((I k₁ _ _).sub (I k₂ _ _)) (I k₃ _ _), intervalIntegral.integral_sub (I k₁ _ _) (I k₂ _ _), ← d k₁, ← d k₂, ← d k₃, ← d k₄]
    simp only [Al]; ring
  rw [al xm hm, al x₁ ⟨h01, le_rfl⟩]
  constructor
  · have := key.1
    rcases min_cases (Al g₁ g₂ g₃ g₄ x₀) (Al g₁ g₂ g₃ g₄ x₁) with c | c
    · linarith [min_le_left 0 (Al g₁ g₂ g₃ g₄ x₁ - Al g₁ g₂ g₃ g₄ x₀)]
    · linarith [min_le_right 0 (Al g₁ g₂ g₃ g₄ x₁ - Al g₁ g₂ g₃ g₄ x₀)]
  · have := key.2
    rcases max_cases (Al g₁ g₂ g₃ g₄ x₀) (Al g₁ g₂ g₃ g₄ x₁) with c | c
    · linarith [le_max_left 0 (Al g₁ g₂ g₃ g₄ x₁ - Al g₁ g₂ g₃ g₄ x₀)]
    · linarith [le_max_right 0 (Al g₁ g₂ g₃ g₄ x₁ - Al g₁ g₂ g₃ g₄ x₀)]

end PropD

/-! ## An example: the constant is not below 1 (Remark 13) -/

section Example

variable {φ : ℝ → ℝ} {η H : ℝ}

/-- **No joint square at all:** `f₁ = H`, `f₂ = f₄ = φ`, `f₃ = 0`, where `φ` has values in `[0, η]`, `η < H`, and is `0` outside `[0, η]`. -/
theorem no_joint (hη : η < H) (r : ∀ x, 0 ≤ φ x ∧ φ x ≤ η) (s : ∀ x, x ∉ Icc 0 η → φ x = 0) (xA xB xC xD : ℝ) : ¬ Joint (pt (fun _ => H) xA) (pt φ xB) (pt (fun _ => 0) xC) (pt φ xD) := by
  rintro ⟨h1, h2⟩
  have i1 := congrArg Complex.im h1; have r1 := congrArg Complex.re h1
  have i2 := congrArg Complex.im h2; have r2 := congrArg Complex.re h2
  simp [ParW366.pt] at i1 r1 i2 r2
  have qB := r xB; have qD := r xD
  have mB : xB ∈ Icc 0 η := by by_contra c; rw [s _ c] at *; linarith
  have mD : xD ∈ Icc 0 η := by by_contra c; rw [s _ c] at *; linarith
  linarith [mB.1, mB.2, mD.1, mD.2]

/-- A bump of height `η` on `[0, η]` with steep sides. -/
noncomputable def bump (η δ x : ℝ) : ℝ := max 0 (min η (η / δ * min x (η - x)))

lemma bump_cont (η δ : ℝ) : Continuous (bump η δ) := by unfold bump; fun_prop

/-- **The best constant is at least `1`.** For every `C < 1` there are continuous graphs on `ℝ` as in Proposition 22 (`H = 1`, all four with values in `[0, 1]`) without any joint square, for which `𝒜(x_m) > max(𝒜(x₀), 𝒜(x₁)) + C·H²`. -/
theorem constant_ge_one {C : ℝ} (hC : C < 1) : ∃ (φ : ℝ → ℝ) (x₀ x₁ xm : ℝ), Continuous φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ xm ∈ Icc x₀ x₁ ∧ (∀ xA xB xC xD, ¬ Joint (pt (fun _ => 1) xA) (pt φ xB) (pt (fun _ => 0) xC) (pt φ xD)) ∧
    max 0 (∫ t in x₀..x₁, (1 - φ t + 0 - φ t)) + C * 1 ^ 2 < ∫ t in x₀..xm, (1 - φ t + 0 - φ t) := by
  -- `η = 1 - e`, `δ = e`, `e` small
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 / 8 ∧ 8 * e < 1 - C := ⟨min (1 / 16) ((1 - C) / 16), lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num), by linarith [min_le_right (1 / 16) ((1 - C) / 16)]⟩
  have η0 : 0 < 1 - e := by linarith
  have q0 : 0 < (1 - e) / e := by positivity
  have r : ∀ x, 0 ≤ bump (1 - e) e x ∧ bump (1 - e) e x ≤ 1 - e := fun x => ⟨le_max_left _ _, max_le η0.le (min_le_left _ _)⟩
  have s : ∀ x, x ∉ Icc 0 (1 - e) → bump (1 - e) e x = 0 := fun x hx => by
    refine max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos q0.le ?_))
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with c | c
    · exact (min_le_left _ _).trans c.le
    · exact (min_le_right _ _).trans (by linarith)
  have top : ∀ x ∈ Icc e (1 - e - e), bump (1 - e) e x = 1 - e := fun x hx => by
    have : 1 - e ≤ (1 - e) / e * min x (1 - e - x) := by
      calc 1 - e = (1 - e) / e * e := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hx.1 (by linarith [hx.2])) q0.le
    rw [bump, min_eq_left this, max_eq_right η0.le]
  have cb := bump_cont (1 - e) e
  have I : ∀ a b, IntervalIntegrable (bump (1 - e) e) volume a b := fun a b => cb.intervalIntegrable a b
  have sp : ∀ a b, (∫ t in a..b, (1 - bump (1 - e) e t + 0 - bump (1 - e) e t)) = (b - a) - 2 * ∫ t in a..b, bump (1 - e) e t := fun a b => by
    have : (∫ t in a..b, (1 - bump (1 - e) e t + 0 - bump (1 - e) e t)) = ∫ t in a..b, (1 - 2 * bump (1 - e) e t) := intervalIntegral.integral_congr fun t _ => by ring
    rw [this, intervalIntegral.integral_sub (by simp) ((I a b).const_mul 2), intervalIntegral.integral_const_mul]; simp
  have z : (∫ t in (-2 : ℝ)..0, bump (1 - e) e t) = 0 := by
    have : (∫ t in (-2 : ℝ)..0, bump (1 - e) e t) = ∫ _ in (-2 : ℝ)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos q0.le ((min_le_left _ _).trans ht.2)))
    rw [this]; simp
  have big : (1 - e) * (1 - 3 * e) ≤ ∫ t in (0 : ℝ)..(1 - e), bump (1 - e) e t := by
    have a : (∫ t in e..(1 - e - e), bump (1 - e) e t) = (1 - e) * (1 - 3 * e) := by
      have : (∫ t in e..(1 - e - e), bump (1 - e) e t) = ∫ _ in e..(1 - e - e), (1 - e) := intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht; exact top t ht
      rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← a]
    exact intervalIntegral.integral_mono_interval e0.le (by linarith) (by linarith) (Eventually.of_forall fun t => (r t).1) (I _ _)
  have j := intervalIntegral.integral_add_adjacent_intervals (I (-2) 0) (I 0 (1 - e))
  refine ⟨bump (1 - e) e, -2, 1 - e, 0, cb, fun x => ⟨(r x).1, by linarith [(r x).2]⟩, ⟨by norm_num, η0.le⟩, no_joint (by linarith) r s, ?_⟩
  rw [sp, sp, z, ← j, z]
  have : max 0 (1 - e - -2 - 2 * (0 + ∫ t in (0 : ℝ)..(1 - e), bump (1 - e) e t)) ≤ 1 + 7 * e := max_le (by linarith) (by nlinarith)
  linarith

end Example

end Gap.ParW368
