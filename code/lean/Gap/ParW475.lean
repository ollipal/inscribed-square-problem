import Mathlib
import Gap.ParW470
import Gap.ParW473

/-!
# ParW475: cells in steep windows and in windows with large slope

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem B; compare Proposition 4.6 there.

In a window `g(x + tξ) = g(x) + κtξ + e·p(ξ)`: `t` size, `κ` slope, `e` roughness.
* `caseA_cell`, **`caseA`**: if a continuous function `P` has an essential level quadruple, and `g` is in a window close to `e·P` with `e` large against `t`, then `g` has an essential square there.
* **`caseB_cell`**: if `max(1, |κ|)·t` is large against `e`, the four values are linear up to `O(e)`, and their alternating sum is `-e·D`, `D` a mixed second difference of `p`. If `D` takes different values at two places, there is an essential square.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW475
open Gap.ParW470 Gap.ParW473

variable {g : ℝ → ℝ} {I C : Set ℝ}

lemma mulVec_bd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ∃ K, 0 ≤ K ∧ ∀ (w : Fin n → ℝ) (δ : ℝ), (∀ j, |w j| ≤ δ) → ∀ i, |M.mulVec w i| ≤ K * δ := by
  refine ⟨∑ i, ∑ j, |M i j|, by positivity, fun w δ h i => ?_⟩
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (h i)
  calc |M.mulVec w i| = |∑ j, M i j * w j| := rfl
    _ ≤ ∑ j, |M i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * δ := Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact h j
    _ = (∑ j, |M i j|) * δ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |M i j|) (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)) δ0

/-! ## Case (A): a steep cell of the rescaled function is a cell of true squares -/

/-- In the window `g(x + tξ) = g(x) + e·P(ξ)`. The labels of the true square are `c + e·Lab (t/e) P`. -/
theorem caseA_cell {P : ℝ → ℝ} {x t e s c c₀ T L : ℝ} (t0 : 0 < t) (e0 : 0 < e) (hs : e * s = t) (hC : ∀ r, |r - c| < c₀ → r ∈ C)
    (hg : ∀ ξ ∈ Icc (-T) T, x + t * ξ ∈ I ∧ g (x + t * ξ) = g x + e * P ξ)
    {h : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {M : Matrix (Fin 4) (Fin 4) ℝ} {v : Fin 4 → ℝ} (ch : ContinuousOn h (Q 4)) (ih : InjOn h (Q 4)) (dM : M.det ≠ 0)
    (hh : ∀ y ∈ Q 4, h y 1 ∈ Icc (-T) T ∧ h y 2 ∈ Icc (-T) T ∧ h y 3 ∈ Icc (-T) T ∧ h y 1 - h y 2 + h y 3 ∈ Icc (-T) T ∧ ¬ (h y 1 = h y 2 ∧ h y 2 = h y 3))
    (hL : ∀ y ∈ Q 4, ∀ j, |Lab s P (h y) j| ≤ L) (small : e * L < c₀) (H : TCell (fun y => M.mulVec (Lab s P (h y))) v) : EssT g I C := by
  let h' : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y => ![c + g x + e * h y 0, x + t * h y 1, x + t * h y 2, x + t * h y 3]
  have cc : ∀ i, ContinuousOn (fun y => h y i) (Q 4) := fun i => (continuous_apply i).comp_continuousOn ch
  have ch' : ContinuousOn h' (Q 4) := continuousOn_pi.2 fun i => by
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (cc 0))
    · exact continuousOn_const.add (continuousOn_const.mul (cc 1))
    · exact continuousOn_const.add (continuousOn_const.mul (cc 2))
    · exact continuousOn_const.add (continuousOn_const.mul (cc 3))
  have e4 : ∀ y, h' y 1 - h' y 2 + h' y 3 = x + t * (h y 1 - h y 2 + h y 3) := fun y => by simp only [h', Matrix.cons_val_one, Matrix.cons_val]; ring
  have lab : ∀ y ∈ Q 4, Lab 1 g (h' y) = (fun _ => c) + e • Lab s P (h y) := fun y hy => by
    obtain ⟨a1, a2, a3, a4, -⟩ := hh y hy
    funext j
    fin_cases j
    · show h' y 0 - g (h' y 1) = c + e * (h y 0 - P (h y 1))
      rw [show h' y 1 = x + t * h y 1 from rfl, (hg _ a1).2, show h' y 0 = c + g x + e * h y 0 from rfl]; ring
    · show h' y 0 + 1 * (h' y 3 - h' y 2) - g (h' y 2) = c + e * (h y 0 + s * (h y 3 - h y 2) - P (h y 2))
      rw [show h' y 2 = x + t * h y 2 from rfl, (hg _ a2).2, show h' y 0 = c + g x + e * h y 0 from rfl, show h' y 3 = x + t * h y 3 from rfl, ← hs]; ring
    · show h' y 0 + 1 * ((h' y 3 - h' y 2) - (h' y 2 - h' y 1)) - g (h' y 3) = c + e * (h y 0 + s * ((h y 3 - h y 2) - (h y 2 - h y 1)) - P (h y 3))
      rw [show h' y 3 = x + t * h y 3 from rfl, (hg _ a3).2, show h' y 0 = c + g x + e * h y 0 from rfl, show h' y 2 = x + t * h y 2 from rfl, show h' y 1 = x + t * h y 1 from rfl, ← hs]; ring
    · show h' y 0 - 1 * (h' y 2 - h' y 1) - g (h' y 1 - h' y 2 + h' y 3) = c + e * (h y 0 - s * (h y 2 - h y 1) - P (h y 1 - h y 2 + h y 3))
      rw [e4, (hg _ a4).2, show h' y 0 = c + g x + e * h y 0 from rfl, show h' y 2 = x + t * h y 2 from rfl, show h' y 1 = x + t * h y 1 from rfl, ← hs]; ring
  have T' := tcell_scale H e0 (M.mulVec fun _ => c)
  have ev : ∀ y ∈ Q 4, M.mulVec (Lab 1 g (h' y)) = M.mulVec (fun _ => c) + e • M.mulVec (Lab s P (h y)) := fun y hy => by
    rw [lab y hy, Matrix.mulVec_add, Matrix.mulVec_smul]
  refine ⟨h', M, M.mulVec (fun _ => c) + e • v, ch', fun y hy z hz k => ih hy hz ?_, dM, fun y hy => ?_, ?_⟩
  · have k0 : c + g x + e * h y 0 = c + g x + e * h z 0 := congrFun k 0
    have k1 : x + t * h y 1 = x + t * h z 1 := congrFun k 1
    have k2 : x + t * h y 2 = x + t * h z 2 := congrFun k 2
    have k3 : x + t * h y 3 = x + t * h z 3 := congrFun k 3
    funext i; fin_cases i
    · exact mul_left_cancel₀ e0.ne' (add_left_cancel k0)
    · exact mul_left_cancel₀ t0.ne' (add_left_cancel k1)
    · exact mul_left_cancel₀ t0.ne' (add_left_cancel k2)
    · exact mul_left_cancel₀ t0.ne' (add_left_cancel k3)
  · obtain ⟨a1, a2, a3, a4, nd⟩ := hh y hy
    refine ⟨(hg _ a1).1, (hg _ a2).1, (hg _ a3).1, by rw [e4]; exact (hg _ a4).1, fun k => nd ?_, fun j => hC _ ?_⟩
    · exact ⟨mul_left_cancel₀ t0.ne' (add_left_cancel k.1), mul_left_cancel₀ t0.ne' (add_left_cancel k.2)⟩
    · rw [lab y hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos e0]
      exact (mul_le_mul_of_nonneg_left (hL y hy j) e0.le).trans_lt small
  · exact ⟨T'.cont.congr fun y hy => ev y hy, fun i y hy p q => by
      simp only [ev y hy] at p ⊢; exact T'.lo i y hy p q, fun i y hy p q => by
      simp only [ev y hy] at p ⊢; exact T'.hi i y hy p q⟩

/-- **Case (A)**: near a function with an essential level quadruple, in a steep window, there is an essential square. -/
theorem caseA {P : ℝ → ℝ} (cP : Continuous P) (E : Ess P univ) : ∃ T ≥ 1, ∃ ε > 0, ∃ L > 0, ∀ (g : ℝ → ℝ) (I C : Set ℝ) (P' : ℝ → ℝ) (x t e s c c₀ : ℝ),
    0 < t → 0 < e → e * s = t → (∀ r, |r - c| < c₀ → r ∈ C) → ContinuousOn P' (Icc (-T) T) → (∀ ξ ∈ Icc (-T) T, x + t * ξ ∈ I ∧ g (x + t * ξ) = g x + e * P' ξ) →
    s ≤ ε → (∀ ξ ∈ Icc (-T) T, |P' ξ - P ξ| ≤ ε) → e * L < c₀ → EssT g I C := by
  obtain ⟨h, M, v, ch, ih, dM, hh, H⟩ := E
  obtain ⟨T₀, hT₀⟩ := (isCompact_Icc : IsCompact (Q 4)).exists_bound_of_continuousOn ch
  set T := 4 * max T₀ 1
  have T1 : 1 ≤ max T₀ 1 := le_max_right _ _
  have hT : ∀ y ∈ Q 4, ∀ i, |h y i| ≤ max T₀ 1 := fun y hy i => (norm_le_pi_norm _ i).trans ((hT₀ y hy).trans (le_max_left _ _))
  have cPsi : ContinuousOn (fun y => Psi P (h y)) (Q 4) := by
    simp only [← Lab_zero]
    exact Lab_cont cP.continuousOn ch fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩
  obtain ⟨L, hL⟩ := (isCompact_Icc : IsCompact (Q 4)).exists_bound_of_continuousOn cPsi
  obtain ⟨ε₀, ε00, near⟩ := tcell_near H
  obtain ⟨K, K0, hK⟩ := mulVec_bd M
  have T0 : 0 < T := by positivity
  let ε := min 1 (ε₀ / (K + 1)) / (T + 1)
  have ε0 : 0 < ε := by positivity
  have εe : ε * (T + 1) = min 1 (ε₀ / (K + 1)) := by simp only [ε]; field_simp
  refine ⟨T, by linarith, ε, ε0, max L 0 + 1, by positivity, fun g I C P' x t e s c c₀ t0 e0 hs hC cP' hg sε near' small => ?_⟩
  have s0 : 0 < s := pos_of_mul_pos_right (hs ▸ t0) e0.le
  have ab : ∀ y ∈ Q 4, h y 1 ∈ Icc (-T) T ∧ h y 2 ∈ Icc (-T) T ∧ h y 3 ∈ Icc (-T) T ∧ h y 1 - h y 2 + h y 3 ∈ Icc (-T) T := fun y hy => by
    have b1 := abs_le.1 (hT y hy 1); have b2 := abs_le.1 (hT y hy 2); have b3 := abs_le.1 (hT y hy 3)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [T] <;> linarith
  have dif : ∀ y ∈ Q 4, ∀ j, |Lab s P' (h y) j - Psi P (h y) j| ≤ min 1 (ε₀ / (K + 1)) := fun y hy j => by
    obtain ⟨a1, a2, a3, a4⟩ := ab y hy
    have b1 := abs_le.1 (hT y hy 1); have b2 := abs_le.1 (hT y hy 2); have b3 := abs_le.1 (hT y hy 3)
    have gen : ∀ r A B : ℝ, |r| ≤ T → |A - B| ≤ ε → |s * r - (A - B)| ≤ min 1 (ε₀ / (K + 1)) := fun r A B hr hAB => by
      rw [← εe]
      calc |s * r - (A - B)| ≤ |s * r| + |A - B| := abs_sub _ _
        _ ≤ ε * T + ε := by rw [abs_mul, abs_of_pos s0]; gcongr
        _ = _ := by ring
    fin_cases j
    · refine le_of_eq_of_le (congrArg abs ?_) (gen 0 _ _ (by simpa using T0.le) (near' _ a1))
      show h y 0 - P' (h y 1) - (h y 0 - P (h y 1)) = _; ring
    · refine le_of_eq_of_le (congrArg abs ?_) (gen (h y 3 - h y 2) _ _ (abs_le.2 ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩) (near' _ a2))
      show h y 0 + s * (h y 3 - h y 2) - P' (h y 2) - (h y 0 - P (h y 2)) = _; ring
    · refine le_of_eq_of_le (congrArg abs ?_) (gen ((h y 3 - h y 2) - (h y 2 - h y 1)) _ _ (abs_le.2 ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩) (near' _ a3))
      show h y 0 + s * ((h y 3 - h y 2) - (h y 2 - h y 1)) - P' (h y 3) - (h y 0 - P (h y 3)) = _; ring
    · refine le_of_eq_of_le (congrArg abs ?_) (gen (-(h y 2 - h y 1)) _ _ (abs_le.2 ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩) (near' _ a4))
      show h y 0 - s * (h y 2 - h y 1) - P' (h y 1 - h y 2 + h y 3) - (h y 0 - P (h y 1 - h y 2 + h y 3)) = _; ring
  refine caseA_cell (L := max L 0 + 1) t0 e0 hs hC hg ch ih dM (fun y hy => ?_) (fun y hy j => ?_) small (near _ ?_ fun y hy i => ?_)
  · obtain ⟨a1, a2, a3, a4⟩ := ab y hy
    exact ⟨a1, a2, a3, a4, (hh y hy).2.2.2.2⟩
  · have l1 := (norm_le_pi_norm _ j).trans (hL y hy)
    rw [Real.norm_eq_abs] at l1
    have := abs_sub_abs_le_abs_sub (Lab s P' (h y) j) (Psi P (h y) j)
    linarith [dif y hy j, min_le_left 1 (ε₀ / (K + 1)), le_max_left L 0]
  · have c1 := Lab_cont (s := s) cP' ch ab
    exact (Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn c1
  · have := hK (fun j => Lab s P' (h y) j - Psi P (h y) j) _ (dif y hy) i
    have e' : M.mulVec (fun j => Lab s P' (h y) j - Psi P (h y) j) = M.mulVec (Lab s P' (h y)) - M.mulVec (Psi P (h y)) := Matrix.mulVec_sub _ _ _
    rw [e'] at this
    refine this.trans ?_
    calc K * min 1 (ε₀ / (K + 1)) ≤ (K + 1) * (ε₀ / (K + 1)) := by gcongr <;> [linarith; exact min_le_right _ _]
      _ = ε₀ := by field_simp

/-! ## Case (B): slope or size large against the roughness -/

/-- The mixed second difference. -/
def D (p : ℝ → ℝ) (α ρ σ : ℝ) : ℝ := p α - p (α + σ) + p (α + ρ + σ) - p (α + ρ)

/-- **The cell of case (B)**: in the window `g(x + tξ) = g(x) + κtξ + e·p(ξ)`. The labels are, up to `O(e)`, linear with a kernel in the direction of the common shift; along the kernel the alternating sum `e·D` changes its side of `mid`. -/
theorem caseB_cell {p : ℝ → ℝ} {x t e κ c c₀ T K δ η a₀ a₁ mid : ℝ} (t0 : 0 < t) (e0 : 0 < e) (cg : ContinuousOn g I) (hC : ∀ r, |r - c| < c₀ → r ∈ C)
    (hg : ∀ ξ ∈ Icc (-T) T, x + t * ξ ∈ I ∧ g (x + t * ξ) = g x + κ * t * ξ + e * p ξ) (hp : ∀ ξ ∈ Icc (-T) T, |p ξ| ≤ K)
    (δ0 : 0 < δ) (hη : 4 * δ ≤ η) (ha0 : |a₀| + 4 * η ≤ T) (ha1 : |a₁| + 4 * η ≤ T) (ne : a₀ ≠ a₁)
    (rough : e * (2 * K) < δ * (max 1 |κ| * t)) (small : max 1 |κ| * t * (5 * η) + e * (6 * K) < c₀)
    (D0 : ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → D p a₀ ρ σ < mid) (D1 : ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → mid < D p a₁ ρ σ) : EssT g I C := by
  set m := max 1 |κ|
  have m1 : 1 ≤ m := le_max_left _ _
  have m0 : 0 < m := by linarith
  set u := 1 / m
  set w := κ / m
  have um : u * m = 1 := by simp only [u]; field_simp
  have wm : w * m = κ := by simp only [w]; field_simp
  have u0 : 0 < u := by positivity
  have u1 : |u| ≤ 1 := by rw [abs_of_pos u0]; exact (div_le_one m0).2 m1
  have w1 : |w| ≤ 1 := by rw [abs_div, abs_of_pos m0]; exact (div_le_one m0).2 (le_max_right _ _)
  set N := u * u + w * w
  have N1 : 1 ≤ N := by
    rcases le_total |κ| 1 with k | k
    · have : m = 1 := max_eq_left k
      have : u = 1 := by simp only [u, this, div_one]
      simp only [N, this]; nlinarith [mul_self_nonneg w]
    · have : m = |κ| := max_eq_right k
      have : |w| = 1 := by simp only [w]; rw [abs_div, abs_of_pos m0, this, div_self (by linarith)]
      have : w * w = 1 := by rw [← abs_mul_abs_self w, this, one_mul]
      simp only [N, this]; nlinarith [mul_self_nonneg u]
  have N0 : 0 < N := by linarith
  set S := m * t
  have S0 : 0 < S := by positivity
  have St : S * u = t := by simp only [S]; linear_combination t * um
  have Sk : S * w = κ * t := by simp only [S]; linear_combination t * wm
  clear_value S
  let α : (Fin 4 → ℝ) → ℝ := fun y => δ * (2 * y 1 - 1)
  let β : (Fin 4 → ℝ) → ℝ := fun y => δ * (2 * y 2 - 1)
  let ρ : (Fin 4 → ℝ) → ℝ := fun y => η + (u * α y + w * β y) / N
  let σ : (Fin 4 → ℝ) → ℝ := fun y => η + (u * β y - w * α y) / N
  let ξ : (Fin 4 → ℝ) → ℝ := fun y => a₀ + y 3 * (a₁ - a₀)
  let h : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y => ![c + g x + S * (w * ξ y + δ * (2 * y 0 - 1)), x + t * ξ y, x + t * (ξ y + σ y), x + t * (ξ y + ρ y + σ y)]
  have h3 : ∀ y, h y 1 - h y 2 + h y 3 = x + t * (ξ y + ρ y) := fun y => by simp only [h, Matrix.cons_val_one, Matrix.cons_val]; ring
  have cα : Continuous α := by fun_prop
  have cβ : Continuous β := by fun_prop
  have cρ : Continuous ρ := by fun_prop
  have cσ : Continuous σ := by fun_prop
  have cξ : Continuous ξ := by fun_prop
  have ch : Continuous h := continuous_pi fun i => by
    fin_cases i
    · show Continuous fun y => c + g x + S * (w * ξ y + δ * (2 * y 0 - 1)); fun_prop
    · show Continuous fun y => x + t * ξ y; fun_prop
    · show Continuous fun y => x + t * (ξ y + σ y); fun_prop
    · show Continuous fun y => x + t * (ξ y + ρ y + σ y); fun_prop
  have r1 : ∀ y, u * ρ y - w * σ y = (u - w) * η + α y := fun y => by simp only [ρ, σ]; field_simp; simp only [N]; ring
  have r2 : ∀ y, u * σ y + w * ρ y = (u + w) * η + β y := fun y => by simp only [ρ, σ]; field_simp; simp only [N]; ring
  have ab : ∀ y ∈ Q 4, ∀ i, |δ * (2 * y i - 1)| ≤ δ := fun y hy i => by
    have b0 := hy.1 i; have b1 := hy.2 i
    simp only at b0 b1
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have frac : ∀ A B : ℝ, |A| ≤ δ → |B| ≤ δ → |(u * A + w * B) / N| ≤ 2 * δ := fun A B hA hB => by
    rw [abs_div, abs_of_pos N0]
    refine (div_le_self (abs_nonneg _) N1).trans ?_
    calc |u * A + w * B| ≤ |u| * |A| + |w| * |B| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * δ + 1 * δ := by gcongr
      _ = _ := by ring
  have bρ : ∀ y ∈ Q 4, |ρ y - η| ≤ 2 * δ := fun y hy => by
    rw [show ρ y - η = (u * α y + w * β y) / N by simp only [ρ]; ring]
    exact frac _ _ (ab y hy 1) (ab y hy 2)
  have bσ : ∀ y ∈ Q 4, |σ y - η| ≤ 2 * δ := fun y hy => by
    rw [show σ y - η = (u * β y + w * -α y) / N by simp only [σ]; ring]
    exact frac _ _ (ab y hy 2) (by rw [abs_neg]; exact ab y hy 1)
  have bξ : ∀ y ∈ Q 4, |ξ y| + 4 * η ≤ T := fun y hy => by
    have b0 : 0 ≤ y 3 := hy.1 3; have b1 : y 3 ≤ 1 := hy.2 3
    have p0 := abs_le.1 (le_sub_iff_add_le.2 ha0); have p1 := abs_le.1 (le_sub_iff_add_le.2 ha1)
    refine le_sub_iff_add_le.1 (abs_le.2 ⟨?_, ?_⟩) <;> simp only [ξ] <;> nlinarith
  have dom : ∀ y ∈ Q 4, ξ y ∈ Icc (-T) T ∧ ξ y + σ y ∈ Icc (-T) T ∧ ξ y + ρ y + σ y ∈ Icc (-T) T ∧ ξ y + ρ y ∈ Icc (-T) T := fun y hy => by
    have b1 := abs_le.1 (bρ y hy); have b2 := abs_le.1 (bσ y hy); have b3 := abs_le.1 (le_sub_iff_add_le.2 (bξ y hy))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have L0 : ∀ y ∈ Q 4, Lab 1 g (h y) 0 = c + S * (δ * (2 * y 0 - 1)) - e * p (ξ y) := fun y hy => by
    show h y 0 - g (x + t * ξ y) = _
    rw [(hg _ (dom y hy).1).2, show h y 0 = c + g x + S * (w * ξ y + δ * (2 * y 0 - 1)) from rfl]
    linear_combination ξ y * Sk
  have L1 : ∀ y ∈ Q 4, Lab 1 g (h y) 1 = Lab 1 g (h y) 0 + S * ((u - w) * η + α y) - e * (p (ξ y + σ y) - p (ξ y)) := fun y hy => by
    show h y 0 + 1 * (x + t * (ξ y + ρ y + σ y) - (x + t * (ξ y + σ y))) - g (x + t * (ξ y + σ y)) = h y 0 - g (x + t * ξ y) + _ - _
    rw [(hg _ (dom y hy).1).2, (hg _ (dom y hy).2.1).2]
    linear_combination S * r1 y - ρ y * St + σ y * Sk
  have L3 : ∀ y ∈ Q 4, Lab 1 g (h y) 3 = Lab 1 g (h y) 0 - S * ((u + w) * η + β y) - e * (p (ξ y + ρ y) - p (ξ y)) := fun y hy => by
    show h y 0 - 1 * (x + t * (ξ y + σ y) - (x + t * ξ y)) - g (h y 1 - h y 2 + h y 3) = h y 0 - g (x + t * ξ y) - _ - _
    rw [h3, (hg _ (dom y hy).1).2, (hg _ (dom y hy).2.2.2).2]
    linear_combination -S * r2 y + σ y * St + ρ y * Sk
  have L2 : ∀ y ∈ Q 4, Lab 1 g (h y) 2 = Lab 1 g (h y) 1 + Lab 1 g (h y) 3 - Lab 1 g (h y) 0 - e * D p (ξ y) (ρ y) (σ y) := fun y hy => by
    show h y 0 + 1 * ((x + t * (ξ y + ρ y + σ y) - (x + t * (ξ y + σ y))) - (x + t * (ξ y + σ y) - (x + t * ξ y))) - g (x + t * (ξ y + ρ y + σ y)) =
      (h y 0 + 1 * (x + t * (ξ y + ρ y + σ y) - (x + t * (ξ y + σ y))) - g (x + t * (ξ y + σ y))) + (h y 0 - 1 * (x + t * (ξ y + σ y) - (x + t * ξ y)) - g (h y 1 - h y 2 + h y 3)) - (h y 0 - g (x + t * ξ y)) - _
    rw [h3, (hg _ (dom y hy).1).2, (hg _ (dom y hy).2.1).2, (hg _ (dom y hy).2.2.1).2, (hg _ (dom y hy).2.2.2).2]
    unfold D; ring
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![1 / S, 0, 0, 0; -1 / S, 1 / S, 0, 0; 1 / S, 0, 0, -1 / S; -1 / e, 1 / e, -1 / e, 1 / e]
  have ev : ∀ y ∈ Q 4, M.mulVec (Lab 1 g (h y)) = ![c / S + δ * (2 * y 0 - 1) - e / S * p (ξ y), (u - w) * η + α y - e / S * (p (ξ y + σ y) - p (ξ y)), (u + w) * η + β y + e / S * (p (ξ y + ρ y) - p (ξ y)), D p (ξ y) (ρ y) (σ y)] := fun y hy => by
    have q0 : M.mulVec (Lab 1 g (h y)) = ![Lab 1 g (h y) 0 / S, (Lab 1 g (h y) 1 - Lab 1 g (h y) 0) / S, (Lab 1 g (h y) 0 - Lab 1 g (h y) 3) / S, (Lab 1 g (h y) 1 + Lab 1 g (h y) 3 - Lab 1 g (h y) 0 - Lab 1 g (h y) 2) / e] := by
      funext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    rw [q0, L2 y hy, L1 y hy, L3 y hy, L0 y hy]
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp
    · show (_ : ℝ) / S = (u - w) * η + α y - e / S * (p (ξ y + σ y) - p (ξ y)); field_simp; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; field_simp; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; field_simp; ring
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hp _ (dom 0 ⟨le_rfl, fun _ => zero_le_one⟩).1)
  have err : e / S * (2 * K) < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ S0]; exact rough
  have eS : 0 < e / S := by positivity
  have e1 : ∀ s, |s| ≤ 2 * K → |e / S * s| < δ := fun s hs => by
    rw [abs_mul, abs_of_pos eS]; exact (mul_le_mul_of_nonneg_left hs eS.le).trans_lt err
  have pd : ∀ a ∈ Icc (-T) T, ∀ b ∈ Icc (-T) T, |p a - p b| ≤ 2 * K := fun a ha b hb => (abs_sub _ _).trans (by linarith [hp a ha, hp b hb])
  refine ⟨h, M, ![c / S, (u - w) * η, (u + w) * η, mid], ch.continuousOn, fun y hy z hz k => ?_, ?_, fun y hy => ?_, ?_⟩
  · have k0 : c + g x + S * (w * ξ y + δ * (2 * y 0 - 1)) = c + g x + S * (w * ξ z + δ * (2 * z 0 - 1)) := congrFun k 0
    have k1 : x + t * ξ y = x + t * ξ z := congrFun k 1
    have k2 : x + t * (ξ y + σ y) = x + t * (ξ z + σ z) := congrFun k 2
    have k3 : x + t * (ξ y + ρ y + σ y) = x + t * (ξ z + ρ z + σ z) := congrFun k 3
    have k1 := mul_left_cancel₀ t0.ne' (add_left_cancel k1)
    have k2 := mul_left_cancel₀ t0.ne' (add_left_cancel k2)
    have k3 := mul_left_cancel₀ t0.ne' (add_left_cancel k3)
    have k0 := mul_left_cancel₀ S0.ne' (add_left_cancel k0)
    have σσ : σ y = σ z := by linarith
    have ρρ : ρ y = ρ z := by linarith
    have αα : α y = α z := by have a := r1 y; have b := r1 z; rw [σσ, ρρ] at a; linarith
    have ββ : β y = β z := by have a := r2 y; have b := r2 z; rw [σσ, ρρ] at a; linarith
    rw [k1] at k0
    funext i; fin_cases i
    · show y 0 = z 0
      have := mul_left_cancel₀ δ0.ne' (add_left_cancel k0); linarith
    · show y 1 = z 1
      have := mul_left_cancel₀ δ0.ne' αα; linarith
    · show y 2 = z 2
      have := mul_left_cancel₀ δ0.ne' ββ; linarith
    · exact mul_right_cancel₀ (sub_ne_zero.2 ne.symm) (add_left_cancel k1)
  · refine Matrix.det_ne_zero_of_right_inverse (B := !![S, 0, 0, 0; S, S, 0, 0; S, S, -S, -e; S, 0, -S, 0]) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring
  · obtain ⟨d1, d2, d3, d4⟩ := dom y hy
    refine ⟨(hg _ d1).1, (hg _ d2).1, (hg _ d3).1, by rw [h3]; exact (hg _ d4).1, fun k => ?_, fun j => hC _ ?_⟩
    · have := mul_left_cancel₀ t0.ne' (add_left_cancel (show x + t * ξ y = x + t * (ξ y + σ y) from k.1))
      have b2 := abs_le.1 (bσ y hy); linarith
    · have ab0 := abs_le.1 (ab y hy 0); have ab1 := abs_le.1 (ab y hy 1); have ab2 := abs_le.1 (ab y hy 2)
      have uu := abs_le.1 u1; have ww := abs_le.1 w1
      have η0 : 0 ≤ η := by linarith
      have A0 : |Lab 1 g (h y) 0 - c| ≤ S * δ + e * K := by
        rw [L0 y hy, show c + S * (δ * (2 * y 0 - 1)) - e * p (ξ y) - c = S * (δ * (2 * y 0 - 1)) - e * p (ξ y) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul S, abs_mul e, abs_of_pos S0, abs_of_pos e0]
        gcongr <;> [exact ab y hy 0; exact hp _ d1]
      have A1 : |Lab 1 g (h y) 1 - Lab 1 g (h y) 0| ≤ S * (2 * η + δ) + e * (2 * K) := by
        rw [L1 y hy, show ∀ A B E : ℝ, A + B - E - A = B - E from fun _ _ _ => by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos S0, abs_of_pos e0]
        gcongr
        · refine (abs_add_le _ _).trans (add_le_add ?_ (ab y hy 1))
          rw [abs_mul, abs_of_nonneg η0]; gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩
        · exact pd _ d2 _ d1
      have A3 : |Lab 1 g (h y) 3 - Lab 1 g (h y) 0| ≤ S * (2 * η + δ) + e * (2 * K) := by
        rw [L3 y hy, show ∀ A B E : ℝ, A - B - E - A = -(B + E) from fun _ _ _ => by ring, abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos S0, abs_of_pos e0]
        gcongr
        · refine (abs_add_le _ _).trans (add_le_add ?_ (ab y hy 2))
          rw [abs_mul, abs_of_nonneg η0]; gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩
        · exact pd _ d4 _ d1
      have A2 : |Lab 1 g (h y) 2 - c| ≤ S * (5 * η) + e * (6 * K) := by
        have E : Lab 1 g (h y) 2 - c = S * (δ * (2 * y 0 - 1) + ((u - w) * η + α y) - ((u + w) * η + β y)) - e * p (ξ y + ρ y + σ y) := by
          rw [L2 y hy, L1 y hy, L3 y hy, L0 y hy]; unfold D; ring
        rw [E]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos S0, abs_of_pos e0]
        gcongr
        · refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [α, β] <;> nlinarith
        · exact (hp _ d3).trans (by linarith)
      have eK : 0 ≤ e * K := by positivity
      have Sδ : S * (4 * δ) ≤ S * η := mul_le_mul_of_nonneg_left hη S0.le
      have Sη : 0 ≤ S * η := by positivity
      refine lt_of_le_of_lt ?_ small
      fin_cases j
      · exact A0.trans (by linarith)
      · show |Lab 1 g (h y) 1 - c| ≤ _
        exact (abs_sub_le _ (Lab 1 g (h y) 0) _).trans (by linarith)
      · exact A2
      · show |Lab 1 g (h y) 3 - c| ≤ _
        exact (abs_sub_le _ (Lab 1 g (h y) 0) _).trans (by linarith)
  · have cL := Lab_cont (s := 1) (I := I) cg ch.continuousOn fun y hy => ⟨(hg _ (dom y hy).1).1, (hg _ (dom y hy).2.1).1, (hg _ (dom y hy).2.2.1).1, by rw [h3]; exact (hg _ (dom y hy).2.2.2).1⟩
    refine ⟨(Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn cL, fun i y hy _ q => ?_, fun i y hy _ q => ?_⟩
    all_goals
      simp only [ev y hy]
      obtain ⟨d1, d2, d3, d4⟩ := dom y hy
      have E0 := abs_lt.1 (e1 (p (ξ y)) ((hp _ d1).trans (by linarith)))
      have E1 := abs_lt.1 (e1 _ (pd _ d2 _ d1)); have E2 := abs_lt.1 (e1 _ (pd _ d4 _ d1))
      fin_cases i
    · have q : y 0 = 0 := q
      show c / S + δ * (2 * y 0 - 1) - e / S * p (ξ y) < c / S; rw [q]; linarith
    · have q : y 1 = 0 := q
      show (u - w) * η + δ * (2 * y 1 - 1) - _ < (u - w) * η; rw [q]; linarith
    · have q : y 2 = 0 := q
      show (u + w) * η + δ * (2 * y 2 - 1) + _ < (u + w) * η; rw [q]; linarith
    · have q : y 3 = 0 := q
      show D p (a₀ + y 3 * (a₁ - a₀)) (ρ y) (σ y) < mid
      rw [q, zero_mul, add_zero]; exact D0 _ _ (bρ y hy) (bσ y hy)
    · have q : y 0 = 1 := q
      show c / S < c / S + δ * (2 * y 0 - 1) - e / S * p (ξ y); rw [q]; linarith
    · have q : y 1 = 1 := q
      show (u - w) * η < (u - w) * η + δ * (2 * y 1 - 1) - _; rw [q]; linarith
    · have q : y 2 = 1 := q
      show (u + w) * η < (u + w) * η + δ * (2 * y 2 - 1) + _; rw [q]; linarith
    · have q : y 3 = 1 := q
      show mid < D p (a₀ + y 3 * (a₁ - a₀)) (ρ y) (σ y)
      rw [q, one_mul, add_sub_cancel]; exact D1 _ _ (bρ y hy) (bσ y hy)

end Gap.ParW475
