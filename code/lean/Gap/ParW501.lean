import Mathlib
import Gap.ParW470
import Gap.ParW473
import Gap.ParW475
import Gap.ParW500

/-!
# ParW501: windows with large slope, for a perturbed map

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem A.

**`caseB_pert`**: the statement of `ParW475.caseB_cell` for a map that differs by a small error from the four values there.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW501
open Gap.ParW470 Gap.ParW473 Gap.ParW475 Gap.ParW500

variable {g : ℝ → ℝ} {I C : Set ℝ}

/-- Points whose three abscissae lie in the window. -/
def Bx (x t T : ℝ) : Set (Fin 4 → ℝ) := {z | ∃ ξ₁ ξ₂ ξ₃ : ℝ, |ξ₁| ≤ T ∧ |ξ₂| ≤ T ∧ |ξ₃| ≤ T ∧ z 1 = x + t * ξ₁ ∧ z 2 = x + t * ξ₂ ∧ z 3 = x + t * ξ₃}

/-- **The cell of case (B) for a map near the labels** of the exact chart: `L` differs from `Lab 1 g` by `≤ θ`, `θ` small against the gap `γe` of the alternating sums. -/
theorem caseB_pert {L : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {Dm : Set (Fin 4 → ℝ)} {p : ℝ → ℝ} {x t e κ c c₀ T K δ η a₀ a₁ mid θ γ : ℝ} (t0 : 0 < t) (e0 : 0 < e)
    (cL : ContinuousOn L (Bx x t T)) (hθ : ∀ z ∈ Bx x t T, ∀ j, |L z j - Lab 1 g z j| ≤ θ) (hDm : ∀ z ∈ Bx x t T, W z ≠ 0 → (∀ j, |L z j - c| < c₀) → z ∈ Dm)
    (hg : ∀ ξ ∈ Icc (-T) T, g (x + t * ξ) = g x + κ * t * ξ + e * p ξ) (hp : ∀ ξ ∈ Icc (-T) T, |p ξ| ≤ K)
    (δ0 : 0 < δ) (hη : 4 * δ ≤ η) (ha0 : |a₀| + 4 * η ≤ T) (ha1 : |a₁| + 4 * η ≤ T) (ne : a₀ ≠ a₁)
    (rough : e * (2 * K) + 2 * θ < δ * (max 1 |κ| * t)) (small : max 1 |κ| * t * (5 * η) + e * (6 * K) + θ < c₀) (gap : 4 * θ ≤ e * γ)
    (D0 : ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → D p a₀ ρ σ < mid - γ) (D1 : ∀ ρ σ, |ρ - η| ≤ 2 * δ → |σ - η| ≤ 2 * δ → mid + γ < D p a₁ ρ σ) : EssG L Dm := by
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
    rw [hg _ (dom y hy).1, show h y 0 = c + g x + S * (w * ξ y + δ * (2 * y 0 - 1)) from rfl]
    linear_combination ξ y * Sk
  have L1 : ∀ y ∈ Q 4, Lab 1 g (h y) 1 = Lab 1 g (h y) 0 + S * ((u - w) * η + α y) - e * (p (ξ y + σ y) - p (ξ y)) := fun y hy => by
    show h y 0 + 1 * (x + t * (ξ y + ρ y + σ y) - (x + t * (ξ y + σ y))) - g (x + t * (ξ y + σ y)) = h y 0 - g (x + t * ξ y) + _ - _
    rw [hg _ (dom y hy).1, hg _ (dom y hy).2.1]
    linear_combination S * r1 y - ρ y * St + σ y * Sk
  have L3 : ∀ y ∈ Q 4, Lab 1 g (h y) 3 = Lab 1 g (h y) 0 - S * ((u + w) * η + β y) - e * (p (ξ y + ρ y) - p (ξ y)) := fun y hy => by
    show h y 0 - 1 * (x + t * (ξ y + σ y) - (x + t * ξ y)) - g (h y 1 - h y 2 + h y 3) = h y 0 - g (x + t * ξ y) - _ - _
    rw [h3, hg _ (dom y hy).1, hg _ (dom y hy).2.2.2]
    linear_combination -S * r2 y + σ y * St + ρ y * Sk
  have L2 : ∀ y ∈ Q 4, Lab 1 g (h y) 2 = Lab 1 g (h y) 1 + Lab 1 g (h y) 3 - Lab 1 g (h y) 0 - e * D p (ξ y) (ρ y) (σ y) := fun y hy => by
    show h y 0 + 1 * ((x + t * (ξ y + ρ y + σ y) - (x + t * (ξ y + σ y))) - (x + t * (ξ y + σ y) - (x + t * ξ y))) - g (x + t * (ξ y + ρ y + σ y)) =
      (h y 0 + 1 * (x + t * (ξ y + ρ y + σ y) - (x + t * (ξ y + σ y))) - g (x + t * (ξ y + σ y))) + (h y 0 - 1 * (x + t * (ξ y + σ y) - (x + t * ξ y)) - g (h y 1 - h y 2 + h y 3)) - (h y 0 - g (x + t * ξ y)) - _
    rw [h3, hg _ (dom y hy).1, hg _ (dom y hy).2.1, hg _ (dom y hy).2.2.1, hg _ (dom y hy).2.2.2]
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
  have eS : 0 < e / S := by positivity
  have pd : ∀ a ∈ Icc (-T) T, ∀ b ∈ Icc (-T) T, |p a - p b| ≤ 2 * K := fun a ha b hb => (abs_sub _ _).trans (by linarith [hp a ha, hp b hb])
  have aT : ∀ {ξ}, ξ ∈ Icc (-T) T → |ξ| ≤ T := fun h => abs_le.2 h
  have hB : ∀ y ∈ Q 4, h y ∈ Bx x t T := fun y hy => ⟨_, _, _, aT (dom y hy).1, aT (dom y hy).2.1, aT (dom y hy).2.2.1, rfl, rfl, rfl⟩
  let E : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y j => L (h y) j - Lab 1 g (h y) j
  have hE : ∀ y ∈ Q 4, ∀ j, |E y j| ≤ θ := fun y hy j => hθ _ (hB y hy) j
  have ev' : ∀ y ∈ Q 4, M.mulVec (L (h y)) = ![c / S + δ * (2 * y 0 - 1) - e / S * p (ξ y) + E y 0 / S, (u - w) * η + α y - e / S * (p (ξ y + σ y) - p (ξ y)) + (E y 1 - E y 0) / S, (u + w) * η + β y + e / S * (p (ξ y + ρ y) - p (ξ y)) + (E y 0 - E y 3) / S, D p (ξ y) (ρ y) (σ y) + (E y 1 + E y 3 - E y 0 - E y 2) / e] := fun y hy => by
    have q0 : M.mulVec (E y) = ![E y 0 / S, (E y 1 - E y 0) / S, (E y 0 - E y 3) / S, (E y 1 + E y 3 - E y 0 - E y 2) / e] := by
      funext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    have q1 : L (h y) = Lab 1 g (h y) + E y := by funext j; simp [E]
    rw [q1, Matrix.mulVec_add, ev y hy, q0]
    funext i; fin_cases i <;> rfl
  have err : e / S * (2 * K) + 2 * θ / S < δ := by rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ S0]; exact rough
  have e1 : ∀ s r, |s| ≤ 2 * K → |r| ≤ 2 * θ → |e / S * s| + |r / S| < δ := fun s r hs hr => by
    rw [abs_mul, abs_of_pos eS, abs_div, abs_of_pos S0]
    refine lt_of_le_of_lt ?_ err
    gcongr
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
    refine hDm _ (hB y hy) (W_ne.2 fun k => ?_) fun j => ?_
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
      have big : |Lab 1 g (h y) j - c| ≤ S * (5 * η) + e * (6 * K) := by
        fin_cases j
        · exact A0.trans (by linarith)
        · show |Lab 1 g (h y) 1 - c| ≤ _
          exact (abs_sub_le _ (Lab 1 g (h y) 0) _).trans (by linarith)
        · exact A2
        · show |Lab 1 g (h y) 3 - c| ≤ _
          exact (abs_sub_le _ (Lab 1 g (h y) 0) _).trans (by linarith)
      have := abs_sub_le (L (h y) j) (Lab 1 g (h y) j) c
      have := hθ _ (hB y hy) j
      linarith
  · refine ⟨(Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn (cL.comp ch.continuousOn fun y hy => hB y hy), fun i y hy _ q => ?_, fun i y hy _ q => ?_⟩
    all_goals
      simp only [ev' y hy]
      obtain ⟨d1, d2, d3, d4⟩ := dom y hy
      have t0 := abs_le.1 (hE y hy 0); have t1 := abs_le.1 (hE y hy 1); have t2 := abs_le.1 (hE y hy 2); have t3 := abs_le.1 (hE y hy 3)
      have E0 := e1 (p (ξ y)) (E y 0) ((hp _ d1).trans (by linarith)) (abs_le.2 ⟨by linarith, by linarith⟩)
      have E1 := e1 _ (E y 1 - E y 0) (pd _ d2 _ d1) (abs_le.2 ⟨by linarith, by linarith⟩)
      have E2 := e1 _ (E y 0 - E y 3) (pd _ d4 _ d1) (abs_le.2 ⟨by linarith, by linarith⟩)
      have E3 : |(E y 1 + E y 3 - E y 0 - E y 2) / e| ≤ γ := by
        rw [abs_div, abs_of_pos e0, div_le_iff₀ e0]
        exact (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ 4 * θ).trans (by linarith)
      have E3 := abs_le.1 E3
      have f0 := le_abs_self (e / S * p (ξ y)); have f0' := neg_abs_le (e / S * p (ξ y)); have g0 := le_abs_self (E y 0 / S); have g0' := neg_abs_le (E y 0 / S)
      have f1 := le_abs_self (e / S * (p (ξ y + σ y) - p (ξ y))); have f1' := neg_abs_le (e / S * (p (ξ y + σ y) - p (ξ y))); have g1 := le_abs_self ((E y 1 - E y 0) / S); have g1' := neg_abs_le ((E y 1 - E y 0) / S)
      have f2 := le_abs_self (e / S * (p (ξ y + ρ y) - p (ξ y))); have f2' := neg_abs_le (e / S * (p (ξ y + ρ y) - p (ξ y))); have g2 := le_abs_self ((E y 0 - E y 3) / S); have g2' := neg_abs_le ((E y 0 - E y 3) / S)
      fin_cases i
    · have q : y 0 = 0 := q
      show c / S + δ * (2 * y 0 - 1) - e / S * p (ξ y) + E y 0 / S < c / S; rw [q]; linarith
    · have q : y 1 = 0 := q
      show (u - w) * η + δ * (2 * y 1 - 1) - e / S * (p (ξ y + σ y) - p (ξ y)) + (E y 1 - E y 0) / S < (u - w) * η; rw [q]; linarith
    · have q : y 2 = 0 := q
      show (u + w) * η + δ * (2 * y 2 - 1) + e / S * (p (ξ y + ρ y) - p (ξ y)) + (E y 0 - E y 3) / S < (u + w) * η; rw [q]; linarith
    · have q : y 3 = 0 := q
      show D p (a₀ + y 3 * (a₁ - a₀)) (ρ y) (σ y) + _ < mid
      have := D0 _ _ (bρ y hy) (bσ y hy)
      rw [q, zero_mul, add_zero]; linarith
    · have q : y 0 = 1 := q
      show c / S < c / S + δ * (2 * y 0 - 1) - e / S * p (ξ y) + E y 0 / S; rw [q]; linarith
    · have q : y 1 = 1 := q
      show (u - w) * η < (u - w) * η + δ * (2 * y 1 - 1) - e / S * (p (ξ y + σ y) - p (ξ y)) + (E y 1 - E y 0) / S; rw [q]; linarith
    · have q : y 2 = 1 := q
      show (u + w) * η < (u + w) * η + δ * (2 * y 2 - 1) + e / S * (p (ξ y + ρ y) - p (ξ y)) + (E y 0 - E y 3) / S; rw [q]; linarith
    · have q : y 3 = 1 := q
      show mid < D p (a₀ + y 3 * (a₁ - a₀)) (ρ y) (σ y) + _
      have := D1 _ _ (bρ y hy) (bσ y hy)
      rw [q, one_mul, add_sub_cancel]; linarith

end Gap.ParW501
