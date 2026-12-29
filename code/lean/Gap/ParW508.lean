import Mathlib
import Gap.ParW470
import Gap.ParW500
import Gap.ParW504
import Gap.ParW506
import Gap.ParW507

/-!
# ParW508: a square on one curve

Paper: "Homothets and translates of a Hölder curve without stable squares", Theorem C.

* **`strands`**: four paths, given by angle and logarithm of the radius, that cross the sector of a cell from one side to the other and stay near the four dilates, carry the corners of a square of the cell.
* `Turn m G c R η δ l`: a path in the set `G`, seen from `c` at the scale `R`, whose angle grows by at least `2π + η` and which stays within `δ` of the dilate with the factor `exp l`.
* **`corollary53`**: for `a, κ, η > 0`, `q > 1` there are `μ, s > 0` that depend on `a, H, κ, B, q, η` only: if `G` has such turns near the dilates for a dense enough set of `l ∈ (0, log q)`, `G` contains the corners of a square with sides `≥ s·R`.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW508
open Gap.ParW470 Gap.ParW473 Gap.ParW500 Gap.ParW504 Gap.ParW506 Gap.ParW507

variable {m : ℝ → ℝ} {C : Set ℝ}

/-! ## Four strands near four leaves carry a square -/

/-- **Strands**: four paths `(θ_j, y_j)` (angle, log-radius) that cross the sector, with label within `μ` of `v_j` while they are in the sector: some square of the cell has its corners on the four paths. -/
theorem strands (cm : Continuous m) {r η s μ x₀ : ℝ} (hr : r ≤ 1 / 2) {h M v} (R : Rob m C r η s μ x₀ h M v) {θ y : Fin 4 → ℝ → ℝ} (cθ : ∀ j, Continuous (θ j)) (cy : ∀ j, Continuous (y j))
    (l0 : ∀ j, θ j 0 < x₀ - η) (l1 : ∀ j, x₀ + η < θ j 1) (near : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, θ j u ∈ Icc (x₀ - η) (x₀ + η) → |y j u - m (θ j u) - v j| ≤ μ) :
    ∃ x ∈ Q 4, ∃ u : Fin 4 → ℝ, ∀ j, u j ∈ Icc (0 : ℝ) 1 ∧ X (h x) j = θ j (u j) ∧ Y (h x) j = y j (u j) := by
  obtain ⟨ch, -, dM, -, hh, rob⟩ := R
  have hh' : ∀ x ∈ Q 4, ‖W (h x)‖ < 1 / 2 ∧ ∀ j, X (h x) j ∈ Icc (x₀ - η) (x₀ + η) := fun x hx => ⟨(hh x hx).2.1.trans_le hr, fun j => ((hh x hx).2.2.2 j).1⟩
  have cL : ContinuousOn (fun x => LabP m (h x)) (Q 4) := LabP_cont cm.continuousOn ch hh'
  let P1 : (Fin (4 + 4) → ℝ) → (Fin 4 → ℝ) := fun z j => z (Fin.castAdd 4 j)
  let P2 : (Fin (4 + 4) → ℝ) → (Fin 4 → ℝ) := fun z j => z (Fin.natAdd 4 j)
  have c1 : Continuous P1 := by fun_prop
  have c2 : Continuous P2 := by fun_prop
  have m2 : ∀ z ∈ Q (4 + 4), P2 z ∈ Q 4 := fun z hz => ⟨fun j => hz.1 _, fun j => hz.2 _⟩
  have m1 : ∀ z ∈ Q (4 + 4), ∀ j, P1 z j ∈ Icc (0 : ℝ) 1 := fun z hz j => ⟨hz.1 _, hz.2 _⟩
  let er : (Fin (4 + 4) → ℝ) → Fin 4 → ℝ := fun z j => y j (P1 z j) - m (θ j (P1 z j)) - v j
  have cer : Continuous er := continuous_pi fun j => by
    have := cy j; have := cθ j; have : Continuous fun z => P1 z j := (continuous_apply j).comp c1
    exact (((cy j).comp this).sub (cm.comp ((cθ j).comp this))).sub continuous_const
  let F : (Fin (4 + 4) → ℝ) → (Fin (4 + 4) → ℝ) := fun z => Fin.append (fun j => θ j (P1 z j) - X (h (P2 z)) j) (M.mulVec (LabP m (h (P2 z)) - er z))
  let V : Fin (4 + 4) → ℝ := Fin.append (fun _ => 0) (M.mulVec v)
  have F1 : ∀ z j, F z (Fin.castAdd 4 j) = θ j (P1 z j) - X (h (P2 z)) j := fun z j => Fin.append_left _ _ _
  have F2 : ∀ z j, F z (Fin.natAdd 4 j) = M.mulVec (LabP m (h (P2 z)) - er z) j := fun z j => Fin.append_right _ _ _
  have V1 : ∀ j, V (Fin.castAdd 4 j) = 0 := fun j => Fin.append_left _ _ _
  have V2 : ∀ j, V (Fin.natAdd 4 j) = M.mulVec v j := fun j => Fin.append_right _ _ _
  have cX : ∀ j, ContinuousOn (fun z => X (h (P2 z)) j) (Q (4 + 4)) := fun j =>
    ((XY_cont j).1.comp ch fun x hx => (hh' x hx).1).comp c2.continuousOn m2
  have cF : ContinuousOn F (Q (4 + 4)) := continuousOn_pi.2 fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [F1]; exact ((cθ j).comp ((continuous_apply j).comp c1)).continuousOn.sub (cX j)
    · simp only [F2]
      exact (continuous_apply j).comp_continuousOn ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn ((cL.comp c2.continuousOn m2).sub cer.continuousOn))
  -- if the first four components vanish, the angles agree and the errors are small
  have ang : ∀ z ∈ Q (4 + 4), (∀ j : Fin 4, F z (Fin.castAdd 4 j) = 0) → ∀ j, θ j (P1 z j) = X (h (P2 z)) j ∧ |er z j| ≤ μ := fun z hz e j => by
    have k := e j; rw [F1] at k
    have k : θ j (P1 z j) = X (h (P2 z)) j := by linarith
    exact ⟨k, near j _ (m1 z hz j) (by rw [k]; exact (hh' _ (m2 z hz)).2 j)⟩
  have lt1 : ∀ i j : Fin 4, Fin.castAdd 4 j < Fin.natAdd 4 i := fun i j => by rw [Fin.lt_def]; simp; omega
  have lt2 : ∀ i j : Fin 4, j < i → Fin.natAdd 4 j < Fin.natAdd 4 i := fun i j hj => by rw [Fin.lt_def] at *; simp; exact hj
  have cellz : ∀ z ∈ Q (4 + 4), (∀ j : Fin 4, F z (Fin.castAdd 4 j) = 0) → TCell (fun x => M.mulVec (LabP m (h x) - er z)) (M.mulVec v) := fun z hz e =>
    rob (fun x => LabP m (h x) - er z) (cL.sub continuousOn_const) fun x hx j => by
      simp only [Pi.sub_apply, sub_sub_cancel_left, abs_neg]; exact (ang z hz e j).2
  have T : TCell F V := by
    refine ⟨cF, fun i => ?_, fun i => ?_⟩ <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> intro z hz e q
    · have q : P1 z j = 0 := q
      have := ((hh' _ (m2 z hz)).2 j).1
      rw [F1, V1, q]; linarith [l0 j]
    · have e1 : ∀ j', F z (Fin.castAdd 4 j') = 0 := fun j' => (e _ (lt1 j j')).trans (V1 j')
      rw [F2, V2]
      exact (cellz z hz e1).lo j (P2 z) (m2 z hz) (fun j' hj => by have := e _ (lt2 j j' hj); rwa [F2, V2] at this) q
    · have q : P1 z j = 1 := q
      have := ((hh' _ (m2 z hz)).2 j).2
      rw [F1, V1, q]; linarith [l1 j]
    · have e1 : ∀ j', F z (Fin.castAdd 4 j') = 0 := fun j' => (e _ (lt1 j j')).trans (V1 j')
      rw [F2, V2]
      exact (cellz z hz e1).hi j (P2 z) (m2 z hz) (fun j' hj => by have := e _ (lt2 j j' hj); rwa [F2, V2] at this) q
  obtain ⟨z, hz, ez⟩ := tcell_zero T
  have e1 : ∀ j, F z (Fin.castAdd 4 j) = 0 := fun j => (congrFun ez _).trans (V1 j)
  have e2 : M.mulVec (LabP m (h (P2 z)) - er z) = M.mulVec v := by funext j; rw [← F2, ez, V2]
  have e3 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 dM)) e2
  refine ⟨P2 z, m2 z hz, P1 z, fun j => ⟨m1 z hz j, ((ang z hz e1 j).1).symm, ?_⟩⟩
  have k := congrFun e3 j
  simp only [Pi.sub_apply, LabP, er] at k
  rw [(ang z hz e1 j).1] at k
  linarith

/-! ## A square on one curve -/

/-- **A turn** of the set `G`, seen from `c` at scale `R`, near the dilate `λK`, `l = log λ`: a path in `G` whose angle grows by at least `2π + η` and whose label stays within `δ` of `l`. -/
def Turn (m : ℝ → ℝ) (G : Set ℂ) (c : ℂ) (R η δ l : ℝ) : Prop :=
  ∃ θ y : ℝ → ℝ, Continuous θ ∧ Continuous y ∧ θ 0 + 2 * Real.pi + η ≤ θ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, |y u - m (θ u) - l| ≤ δ ∧ c + R * Complex.exp (⟨y u, θ u⟩ : ℂ) ∈ G

/-- **A square on one curve (Theorem C).** There are `μ, s > 0`, depending on `a, H, κ, B, q, η` only: if a set `G` has, for a `μ/2`-dense set of `l = log λ` in `(0, log q)`, a turn within `μ/2` of `λK`, `K = {r = exp (m θ)}`, `m` in the family, then `G` contains the corners of a square of side `≥ s·R`. -/
theorem corollary53 {a H κ B q η : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hq : 1 < q) (η0 : 0 < η) :
    ∃ μ > 0, ∃ s > 0, ∀ m, Fam a H κ B m → ∀ (G : Set ℂ) (c : ℂ) (R : ℝ), 0 < R →
      (∀ t ∈ Ioo 0 (Real.log q), ∃ l, |l - t| ≤ μ / 2 ∧ Turn m G c R η (μ / 2) l) →
      ∃ p w : ℂ, s * R ≤ ‖w‖ ∧ p ∈ G ∧ p + w ∈ G ∧ p + (1 + Complex.I) * w ∈ G ∧ p + Complex.I * w ∈ G := by
  have pp := Real.pi_pos
  obtain ⟨ε, ε0, hε⟩ := uniform (a := a) (H := H) (κ := κ) (B := B) (C := Ioo 0 (Real.log q)) (r := 1 / 2) (η := η / 4) ha hκ isOpen_Ioo (nonempty_Ioo.2 (Real.log_pos hq)) (by norm_num) le_rfl (by positivity)
  refine ⟨ε, ε0, ε, ε0, fun m hm G c R R0 dense => ?_⟩
  obtain ⟨x₀, h, M, v, rob⟩ := hε m hm
  have str : ∀ j, ∃ θ y : ℝ → ℝ, Continuous θ ∧ Continuous y ∧ θ 0 < x₀ - η / 4 ∧ x₀ + η / 4 < θ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, |y u - m (θ u) - v j| ≤ ε ∧ c + R * Complex.exp (⟨y u, θ u⟩ : ℂ) ∈ G := fun j => by
    obtain ⟨l, hl, θ, y, cθ, cy, len, hu⟩ := dense (v j) (rob.2.2.2.1 j)
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2 * Real.pi by positivity) (x₀ - η / 4) (θ 0)
    simp only [zsmul_eq_mul] at hn
    refine ⟨fun u => θ u - n * (2 * Real.pi), y, by fun_prop, cy, by linarith [hn.1], by linarith [hn.2], fun u hu' => ⟨?_, ?_⟩⟩
    · rw [hm.per.sub_int_mul_eq n]
      have := abs_sub_le (y u - m (θ u)) l (v j)
      linarith [(hu u hu').1]
    · have e : Complex.exp (⟨y u, θ u - n * (2 * Real.pi)⟩ : ℂ) = Complex.exp (⟨y u, θ u⟩ : ℂ) := by
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
        apply Complex.ext <;> simp; ring
      rw [e]; exact (hu u hu').2
  choose θ y cθ cy l0 l1 hu using str
  obtain ⟨x, hx, u, hj⟩ := strands (hm.cont ha) le_rfl rob cθ cy l0 l1 fun j u hu' _ => (hu j u hu').1
  obtain ⟨-, -, -, -, hh, -⟩ := rob
  obtain ⟨w0, w1, w2, -⟩ := hh x hx
  have cor : ∀ j, c + R * corner (Complex.exp (EL (h x)), Complex.exp (EL (h x)) * W (h x)) j ∈ G := fun j => by
    rw [corner_chart (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (small_norm w1 j)))]
    have : Φ j (h x) = ⟨y j (u j), θ j (u j)⟩ := by
      apply Complex.ext
      · rw [Φ_re]; exact (hj j).2.2
      · rw [Φ_im]; exact (hj j).2.1
    rw [this]; exact (hu j _ (hj j).1).2
  refine ⟨c + R * Complex.exp (EL (h x)), R * (Complex.exp (EL (h x)) * W (h x)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg R0.le, Complex.norm_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left w2 R0.le
  · have := cor 0; simpa [corner, cz] using this
  · have := cor 1; simp only [corner, cz, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] at this
    convert this using 1; ring
  · have := cor 2; simp only [corner, cz, Matrix.cons_val] at this
    convert this using 1; ring
  · have := cor 3; simp only [corner, cz, Matrix.cons_val] at this
    convert this using 1; ring

end Gap.ParW508
