import Mathlib
import Gap.ParW470
import Gap.ParW473
import Gap.ParW475
import Gap.ParW476
import Gap.ParW478
import Gap.ParW500
import Gap.ParW505

/-!
# ParW507: one size and one margin for a compact family of star-shaped curves

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem C.

`Fam a H κ B`: the functions `m` with period `2π`, `|m x - m y| ≤ H|x - y|^a`, oscillation `≥ κ`, and `|m x| ≤ B` at some place (the paper has `min m = 0` instead). `Rob`: an essential square together with a margin.

`essP_of`: if `K` is not a circle about the centre, there is an essential square in a sector as narrow as one likes. `rob_near`: an essential square of `m` is one, with a margin, for all near `m'`.
**`uniform`**: by compactness one margin and one lower bound of the size are enough for the whole family.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW507
open Gap.ParW470 Gap.ParW473 Gap.ParW474 Gap.ParW475 Gap.ParW476 Gap.ParW478 Gap.ParW500 Gap.ParW504 Gap.ParW505

variable {m : ℝ → ℝ} {C : Set ℝ}

/-! ## The family, and what is asked of one member -/

/-- The compact family: `2π`-periodic, Hölder with exponent `a` and constant `H`, oscillation `≥ κ`, normalised by `|m x| ≤ B` at some place. -/
structure Fam (a H κ B : ℝ) (m : ℝ → ℝ) : Prop where
  per : Function.Periodic m (2 * Real.pi)
  hol : ∀ x y, |m x - m y| ≤ H * |x - y| ^ a
  osc : ∃ x y, κ ≤ |m x - m y|
  nor : ∃ x, |m x| ≤ B

/-- **An essential square with margin `μ` and side `≥ s`**: a cell of squares of the chart (angles within `η` of `x₀`, labels in `C`, relative size `< r`, side `exp z₀·|w| ≥ s`), and every continuous map within `μ` of the four labels has the same cell, for the labels `v`. -/
def Rob (m : ℝ → ℝ) (C : Set ℝ) (r η s μ x₀ : ℝ) (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) : Prop :=
  ContinuousOn h (Q 4) ∧ InjOn h (Q 4) ∧ M.det ≠ 0 ∧ (∀ j, v j ∈ C) ∧
    (∀ x ∈ Q 4, W (h x) ≠ 0 ∧ ‖W (h x)‖ < r ∧ s ≤ Real.exp (h x 0) * ‖W (h x)‖ ∧ ∀ j, X (h x) j ∈ Icc (x₀ - η) (x₀ + η) ∧ LabP m (h x) j ∈ C) ∧
    ∀ w : (Fin 4 → ℝ) → (Fin 4 → ℝ), ContinuousOn w (Q 4) → (∀ x ∈ Q 4, ∀ j, |w x j - LabP m (h x) j| ≤ μ) → TCell (fun x => M.mulVec (w x)) (M.mulVec v)

/-- A curve that is not a circle has an essential square in a sector as narrow as one likes. -/
theorem essP_of (hm : Function.Periodic m (2 * Real.pi)) (hol : LocHol m univ) (oC : IsOpen C) (nC : C.Nonempty) {r η : ℝ} (r0 : 0 < r) (η0 : 0 < η) (na : ¬ ∃ c, ∀ x, m x = c) :
    ∃ x₀, EssP m (Icc (x₀ - η) (x₀ + η)) C r := by
  by_contra hno
  push Not at hno
  obtain ⟨k, b, hk⟩ := glue_dil (g := m) isOpen_univ ordConnected_univ fun x hx => by
    obtain ⟨a, H, ρ, ha, ha', ρ0, ρ1, -, hh⟩ := hol_of_loc isOpen_univ hol hx
    set ρ' := min ρ η
    have p0 : 0 < ρ' := lt_min ρ0 η0
    have l1 : ρ' ≤ ρ := min_le_left _ _
    have l2 : ρ' ≤ η := min_le_right _ _
    refine local_dil (A := x - ρ') (B := x + ρ') ha ha' (fun y hy z hz => hh y ⟨by linarith [hy.1], by linarith [hy.2]⟩ z ⟨by linarith [hz.1], by linarith [hz.2]⟩) oC nC r0
      (fun h => hno x (h.mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl le_rfl)) (by linarith) (by linarith)
  have k0 : k = 0 := entire fun x => (hk x (mem_univ x)).2
  subst k0
  set s := Real.tan b
  have d : ∀ x, HasDerivAt (fun x => m x - s * x) 0 x := fun x => by
    have := (hk x (mem_univ x)).1
    rw [zero_mul, zero_add] at this
    exact (this.sub ((hasDerivAt_id x).const_mul s)).congr_deriv (by simp [s])
  have cst := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) fun x => (d x).deriv
  have pp := Real.pi_pos
  have s0 : s = 0 := by
    have h1 := cst (2 * Real.pi) 0
    have h2 := hm 0
    rw [zero_add] at h2
    simp only [h2, mul_zero, sub_zero] at h1
    have : s * (2 * Real.pi) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  exact na ⟨m 0, fun x => by have := cst x 0; simp only [s0, zero_mul, sub_zero] at this; exact this⟩

/-- **Openness in the curve**: an essential square of `m` is one, with margin, for all near `m'`. -/
theorem rob_near (cm : Continuous m) (oC : IsOpen C) {r x₀ η : ℝ} (hr : r ≤ 1 / 2) (E : EssP m (Icc (x₀ - η) (x₀ + η)) C r) :
    ∃ ε > 0, ∀ m' : ℝ → ℝ, Continuous m' → (∀ x ∈ Icc (x₀ - η) (x₀ + η), |m' x - m x| ≤ ε) → ∃ h M v, Rob m' C r η ε ε x₀ h M v := by
  obtain ⟨h, M, V, ch, ih, dM, hh, T⟩ := E
  have hh' : ∀ x ∈ Q 4, ‖W (h x)‖ < 1 / 2 ∧ ∀ j, X (h x) j ∈ Icc (x₀ - η) (x₀ + η) := fun x hx => ⟨(hh x hx).2.1.trans_le hr, fun j => ((hh x hx).2.2 j).1⟩
  have cL : ContinuousOn (fun x => LabP m (h x)) (Q 4) := LabP_cont cm.continuousOn ch hh'
  obtain ⟨ε₀, ε00, near⟩ := tcell_near T
  obtain ⟨K, K0, hK⟩ := mulVec_bd M
  obtain ⟨xs, hxs, exs⟩ := tcell_zero T
  have ne : (Q 4).Nonempty := ⟨xs, hxs⟩
  -- distance of the labels from the complement of `C`
  obtain ⟨d, d0, hd⟩ : ∃ d > 0, ∀ x ∈ Q 4, ∀ j, ∀ t, |t - LabP m (h x) j| ≤ d → t ∈ C := by
    have cp : IsCompact (⋃ j : Fin 4, (fun x => LabP m (h x) j) '' Q 4) := isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn ((continuous_apply j).comp_continuousOn cL)
    obtain ⟨d, d0, hd⟩ := cp.exists_cthickening_subset_open oC (iUnion_subset fun j => by rintro _ ⟨x, hx, rfl⟩; exact ((hh x hx).2.2 j).2)
    exact ⟨d, d0, fun x hx j t ht => hd (Metric.mem_cthickening_of_dist_le t _ d _ (mem_iUnion.2 ⟨j, x, hx, rfl⟩) (by rw [Real.dist_eq]; exact ht))⟩
  obtain ⟨s, s0, hs⟩ : ∃ s > 0, ∀ x ∈ Q 4, s ≤ Real.exp (h x 0) * ‖W (h x)‖ := by
    have c1 : ContinuousOn (fun x => Real.exp (h x 0) * ‖W (h x)‖) (Q 4) := (Real.continuous_exp.comp_continuousOn ((continuous_apply 0).comp_continuousOn ch)).mul (W_cont.norm.comp_continuousOn ch)
    obtain ⟨z, hz, mz⟩ := isCompact_Icc.exists_isMinOn ne c1
    exact ⟨_, mul_pos (Real.exp_pos _) (norm_pos_iff.2 (hh z hz).1), fun x hx => isMinOn_iff.1 mz x hx⟩
  set ε := min (min (ε₀ / (K + 1) / 2) d) s
  have ε0 : 0 < ε := by positivity
  have e1 : ε ≤ ε₀ / (K + 1) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ s := min_le_right _ _
  refine ⟨ε, ε0, fun m' cm' hm' => ⟨h, M, LabP m (h xs), ch, ih, dM, fun j => ((hh xs hxs).2.2 j).2, fun x hx => ⟨(hh x hx).1, (hh x hx).2.1, e3.trans (hs x hx), fun j => ⟨((hh x hx).2.2 j).1, ?_⟩⟩, fun w cw hw => ?_⟩⟩
  all_goals
    have dif : ∀ x ∈ Q 4, ∀ j, |LabP m' (h x) j - LabP m (h x) j| ≤ ε := fun x hx j => by
      have := hm' _ ((hh x hx).2.2 j).1
      rwa [show LabP m' (h x) j - LabP m (h x) j = -(m' (X (h x) j) - m (X (h x) j)) by simp only [LabP]; ring, abs_neg]
  · exact hd x hx j _ ((dif x hx j).trans e2)
  · rw [show M.mulVec (LabP m (h xs)) = V from exs]
    refine near _ ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn cw) fun x hx i => ?_
    have := hK (fun j => w x j - LabP m (h x) j) (ε₀ / (K + 1)) (fun j => (abs_sub_le _ (LabP m' (h x) j) _).trans (by linarith [hw x hx j, dif x hx j])) i
    have e' : M.mulVec (fun j => w x j - LabP m (h x) j) = M.mulVec (w x) - M.mulVec (LabP m (h x)) := Matrix.mulVec_sub _ _ _
    rw [e'] at this
    refine this.trans ?_
    calc K * (ε₀ / (K + 1)) ≤ (K + 1) * (ε₀ / (K + 1)) := by gcongr; linarith
      _ = ε₀ := by field_simp

/-! ## Compactness -/

lemma Fam.cont {a H κ B : ℝ} (ha : 0 < a) (h : Fam a H κ B m) : Continuous m := continuous_iff_continuousAt.2 fun x => by
  have : Hol m H a (x - 1) (x + 1) := fun y _ z _ => h.hol y z
  exact (this.cont ha).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **For the whole family**: one size and one margin `ε` for all curves of the family. -/
theorem uniform {a H κ B r η : ℝ} (ha : 0 < a) (hκ : 0 < κ) (oC : IsOpen C) (nC : C.Nonempty) (r0 : 0 < r) (hr : r ≤ 1 / 2) (η0 : 0 < η) :
    ∃ ε > 0, ∀ m, Fam a H κ B m → ∃ x₀ h M v, Rob m C r η ε ε x₀ h M v := by
  by_contra hcon
  push Not at hcon
  have data : ∀ n : ℕ, ∃ m, Fam a H κ B m ∧ ∀ x₀ h M v, ¬ Rob m C r η (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) x₀ h M v := fun n => hcon _ (by positivity)
  choose f hf bad using data
  have pp := Real.pi_pos
  have H0 : 0 ≤ H := by
    have := (abs_nonneg _).trans ((hf 0).hol 1 0)
    simpa using this
  -- representatives in one period
  have rep : ∀ (n : ℕ) (x : ℝ), ∃ y ∈ Icc (-7 : ℝ) 7, f n y = f n x := fun n x => by
    obtain ⟨y, hy, e⟩ := (hf n).per.exists_mem_Ico₀ (by positivity) x
    exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_lt_d2]⟩, e.symm⟩
  let U := hyperfilter ℕ
  have hbd : ∀ (n : ℕ) (x : ℝ), |f n x| ≤ B + H * (|x| + 7) ^ a := fun n x => by
    obtain ⟨x₁, h1⟩ := (hf n).nor
    obtain ⟨y, hy, e⟩ := rep n x₁
    have k := (hf n).hol x y
    have k2 : |x - y| ≤ |x| + 7 := (abs_sub _ _).trans (by linarith [abs_le.2 hy])
    have k3 : H * |x - y| ^ a ≤ H * (|x| + 7) ^ a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) k2 ha.le) H0
    have k4 := abs_sub_abs_le_abs_sub (f n x) (f n y)
    rw [e] at k4; rw [e] at k; linarith
  choose q hq using fun x => ulim U (Eventually.of_forall fun n => hbd n x : ∀ᶠ n in (U : Filter ℕ), |f n x| ≤ B + H * (|x| + 7) ^ a)
  have qH : ∀ x y, |q x - q y| ≤ H * |x - y| ^ a := fun x y => le_of_tendsto' ((hq x).sub (hq y)).abs fun n => (hf n).hol x y
  have qp : Function.Periodic q (2 * Real.pi) := fun x => tendsto_nhds_unique (hq _) ((hq x).congr fun n => ((hf n).per x).symm)
  have unif : ∀ T : ℝ, ∀ ε > 0, ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ Icc (-T) T, |f n x - q x| ≤ ε := fun T ε ε0 =>
    uconv ha H0 (Eventually.of_forall fun n x _ y _ => (hf n).hol x y) (fun x _ y _ => qH x y) hq ε0
  have na : ¬ ∃ c, ∀ x, q x = c := fun ⟨c, hc⟩ => by
    obtain ⟨n, hn⟩ := (unif 7 (κ / 4) (by positivity)).exists
    obtain ⟨x, y, h1⟩ := (hf n).osc
    obtain ⟨x', hx', ex⟩ := rep n x
    obtain ⟨y', hy', ey⟩ := rep n y
    have k1 := hn x' hx'; have k2 := hn y' hy'
    rw [hc, ex] at k1; rw [hc, ey] at k2
    have := abs_sub_le (f n x) c (f n y)
    rw [abs_sub_comm c] at this; linarith
  have lq : LocHol q univ := fun x _ => ⟨a, ha, H, 1, one_pos, fun y _ z _ => qH y z⟩
  obtain ⟨x₀, E⟩ := essP_of qp lq oC nC r0 η0 na
  have cq : Continuous q := continuous_iff_continuousAt.2 fun x => by
    have : Hol q H a (x - 1) (x + 1) := fun y _ z _ => qH y z
    exact (this.cont ha).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, ε0, hε⟩ := rob_near cq oC hr E
  have small : ∀ᶠ n : ℕ in (U : Filter ℕ), 1 / ((n : ℝ) + 1) < ε := Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ε0)
  obtain ⟨n, h1, h2⟩ := ((unif (|x₀| + η) ε ε0).and small).exists
  obtain ⟨h, M, v, a1, a2, a3, a4, a5, a6⟩ := hε (f n) ((hf n).cont ha) fun x hx => h1 x ⟨by linarith [hx.1, neg_abs_le x₀], by linarith [hx.2, le_abs_self x₀]⟩
  exact bad n x₀ h M v ⟨a1, a2, a3, a4, fun x hx => ⟨(a5 x hx).1, (a5 x hx).2.1, h2.le.trans (a5 x hx).2.2.1, (a5 x hx).2.2.2⟩, fun w cw hw => a6 w cw fun x hx j => (hw x hx j).trans h2.le⟩

end Gap.ParW507
