import Mathlib
import Gap.Round42

/-!
# ParW470: stable level quadruples as cells

Paper: "Homothets and translates of a Hölder curve without stable squares", Section 2 and Theorem 3.1.

**Level quadruple** of `P`: a height `η` and four abscissae with `ξ₀ - ξ₁ + ξ₂ - ξ₃ = 0`. `Psi P (η, ξ₀, ξ₁, ξ₂) = (η - P ξ_j)_{j = 0..3}`, `ξ₃ = ξ₀ - ξ₁ + ξ₂`, are its four values.

**How "stable" is read.** The paper asks for a non-zero Brouwer degree. The degree does not occur here; its place is taken by cells, on which the degree is `±1`.
* `TCell F v`: `F` is continuous on the cube `[0,1]ⁿ` and satisfies there the sign conditions of Lemma 2.3 for the value `v`.
* `Ess P I`: an injective continuous image of the 4-cube in the space of `(η, ξ₀, ξ₁, ξ₂)`, all abscissae in `I` and never all equal, on which the four values form a cell after an invertible linear map.
  The files call such a quadruple *essential*.

**Proved.** `tcell_zero`: a cell contains a zero (from the theorem of Poincaré and Miranda). `tcell_open`: it stays a cell for near values. `not_ess_affine`: affine functions have no essential level quadruple.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW470

/-- The cube. -/
def Q (n : ℕ) : Set (Fin n → ℝ) := Icc (fun _ => 0) (fun _ => 1)

/-- A triangular cell. -/
structure TCell {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) : Prop where
  cont : ContinuousOn F (Q n)
  lo : ∀ i, ∀ x ∈ Q n, (∀ j < i, F x j = v j) → x i = 0 → F x i < v i
  hi : ∀ i, ∀ x ∈ Q n, (∀ j < i, F x j = v j) → x i = 1 → v i < F x i

variable {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {v : Fin n → ℝ}

/-- The defect of the components before `i`. -/
noncomputable def sm (F : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.Iio i, |F x j - v j|

lemma sm_nonneg (i : Fin n) (x) : 0 ≤ sm F v i x := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma sm_zero {i : Fin n} {x} (h : sm F v i x = 0) : ∀ j < i, F x j = v j := fun j hj => by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 h j (Finset.mem_Iio.2 hj)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

lemma sm_cont (h : ContinuousOn F (Q n)) (i : Fin n) : ContinuousOn (sm F v i) (Q n) :=
  continuousOn_finset_sum _ fun j _ => (((continuous_apply j).comp_continuousOn h).sub continuousOn_const).abs

/-- A common margin. -/
lemma TCell.margin (h : TCell F v) : ∃ m > 0, ∀ i, ∀ x ∈ Q n, (x i = 0 → m ≤ max (sm F v i x) (v i - F x i)) ∧ (x i = 1 → m ≤ max (sm F v i x) (F x i - v i)) := by
  have cp : ∀ (i : Fin n) (a : ℝ), IsCompact (Q n ∩ {x | x i = a}) := fun i a => isCompact_Icc.inter_right (isClosed_eq (continuous_apply i) continuous_const)
  have key : ∀ (i : Fin n) (a : ℝ) (g : (Fin n → ℝ) → ℝ), ContinuousOn g (Q n) → (∀ x ∈ Q n, x i = a → 0 < g x) → ∃ m > 0, ∀ x ∈ Q n, x i = a → m ≤ g x := fun i a g cg pos => by
    rcases (Q n ∩ {x | x i = a}).eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, fun x hx hx' => absurd (e ▸ (⟨hx, hx'⟩ : x ∈ Q n ∩ {x | x i = a}) : x ∈ (∅ : Set (Fin n → ℝ))) (notMem_empty x)⟩
    · obtain ⟨z, hz, mz⟩ := (cp i a).exists_isMinOn e (cg.mono inter_subset_left)
      exact ⟨g z, pos z hz.1 hz.2, fun x hx hx' => isMinOn_iff.1 mz x ⟨hx, hx'⟩⟩
  have ci : ∀ i, ContinuousOn (fun x => F x i) (Q n) := fun i => (continuous_apply i).comp_continuousOn h.cont
  have pos : ∀ (i : Fin n) (x) (c : ℝ), ((∀ j < i, F x j = v j) → 0 < c) → 0 < max (sm F v i x) c := fun i x c hc => by
    rcases (sm_nonneg (F := F) (v := v) i x).eq_or_lt with e | e
    · exact lt_max_of_lt_right (hc (sm_zero e.symm))
    · exact lt_max_of_lt_left e
  have ev : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ i, ∀ x ∈ Q n, (x i = 0 → m ≤ max (sm F v i x) (v i - F x i)) ∧ (x i = 1 → m ≤ max (sm F v i x) (F x i - v i)) := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨m₁, p1, h1⟩ := key i 0 (fun x => max (sm F v i x) (v i - F x i)) ((sm_cont h.cont i).sup (continuousOn_const.sub (ci i))) (fun x hx hx' => pos i x _ fun e => by linarith [h.lo i x hx e hx'])
    obtain ⟨m₂, p2, h2⟩ := key i 1 (fun x => max (sm F v i x) (F x i - v i)) ((sm_cont h.cont i).sup ((ci i).sub continuousOn_const)) (fun x hx hx' => pos i x _ fun e => by linarith [h.hi i x hx e hx'])
    filter_upwards [Ioc_mem_nhdsGT (lt_min p1 p2)] with m hm x hx
    exact ⟨fun e => (hm.2.trans (min_le_left _ _)).trans (h1 x hx e), fun e => (hm.2.trans (min_le_right _ _)).trans (h2 x hx e)⟩
  obtain ⟨m, hm, m0⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨m, m0, hm⟩

/-- **A cell contains a zero.** -/
theorem tcell_zero (h : TCell F v) : ∃ x ∈ Q n, F x = v := by
  obtain ⟨m, m0, hm⟩ := h.margin
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Q n)).exists_bound_of_continuousOn (h.cont.sub continuousOn_const : ContinuousOn (fun x => F x - v) (Q n))
  have hC' : ∀ x ∈ Q n, ∀ i, |F x i - v i| ≤ max C 0 := fun x hx i => (norm_le_pi_norm (F x - v) i).trans ((hC x hx).trans (le_max_left _ _))
  set K := max C 0
  have K0 : 0 ≤ K := le_max_right _ _
  have l0 : 0 ≤ K / m := by positivity
  have big : ∀ s : ℝ, m ≤ s → K ≤ K / m * s := fun s hs => by
    calc K = K / m * m := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨x, hx, zx⟩ := Gap.Round42.poincareMiranda n (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one) (fun x i => F x i - v i + K / m * (2 * x i - 1) * sm F v i x) (by
    refine continuousOn_pi.2 fun i => ?_
    exact (((continuous_apply i).comp_continuousOn h.cont).sub continuousOn_const).add ((Continuous.continuousOn (by fun_prop)).mul (sm_cont h.cont i))) (fun x hx i e => by
      have e : x i = 0 := e
      have b := abs_le.1 (hC' x hx i)
      show F x i - v i + K / m * (2 * x i - 1) * sm F v i x ≤ 0
      rw [e]
      rcases le_max_iff.1 ((hm i x hx).1 e) with g | g
      · linarith [big _ g, b.2]
      · linarith [mul_nonneg l0 (sm_nonneg (F := F) (v := v) i x)]) (fun x hx i e => by
      have e : x i = 1 := e
      have b := abs_le.1 (hC' x hx i)
      show 0 ≤ F x i - v i + K / m * (2 * x i - 1) * sm F v i x
      rw [e]
      rcases le_max_iff.1 ((hm i x hx).2 e) with g | g
      · linarith [big _ g, b.1]
      · linarith [mul_nonneg l0 (sm_nonneg (F := F) (v := v) i x)])
  refine ⟨x, hx, ?_⟩
  have : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → F x i = v i := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      have s0 : sm F v i x = 0 := Finset.sum_eq_zero fun j hj => by
        have hj := Finset.mem_Iio.1 hj
        rw [ih j (by rw [← hi]; exact hj) j rfl, sub_self, abs_zero]
      have := congrFun zx i
      simp only [s0, mul_zero, add_zero, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
  exact funext fun i => this i i rfl

/-- **Stability**: near values have the same cell. -/
theorem tcell_open (h : TCell F v) : ∃ ε > 0, ∀ v' : Fin n → ℝ, (∀ i, |v' i - v i| ≤ ε) → TCell F v' := by
  obtain ⟨m, m0, hm⟩ := h.margin
  have n0 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨m / (2 * (n + 1)), by positivity, fun v' hv => ⟨h.cont, fun i x hx e e0 => ?_, fun i x hx e e0 => ?_⟩⟩
  all_goals
    have b := abs_le.1 (hv i)
    have q1 : m / (2 * ((n : ℝ) + 1)) ≤ m / 2 := by gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have s : sm F v i x < m := by
      calc sm F v i x ≤ ∑ j ∈ Finset.Iio i, m / (2 * ((n : ℝ) + 1)) := Finset.sum_le_sum fun j hj => by rw [e j (Finset.mem_Iio.1 hj)]; exact hv j
        _ = (i : ℕ) * (m / (2 * ((n : ℝ) + 1))) := by rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (m / (2 * ((n : ℝ) + 1))) := by
          gcongr
          have : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.2.le
          linarith
        _ = m / 2 := by field_simp
        _ < m := by linarith
  · rcases le_max_iff.1 ((hm i x hx).1 e0) with g | g
    · linarith
    · linarith [b.1]
  · rcases le_max_iff.1 ((hm i x hx).2 e0) with g | g
    · linarith
    · linarith [b.2]

/-! ## Steep squares -/

/-- The four labels of a level quadruple; `z = (η, ξ₀, ξ₁, ξ₂)`. -/
def Psi (P : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 0 - P (z 1), z 0 - P (z 2), z 0 - P (z 3), z 0 - P (z 1 - z 2 + z 3)]

/-- **An essential level quadruple** with abscissae in `I`. -/
def Ess (P : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ), ContinuousOn h (Q 4) ∧ InjOn h (Q 4) ∧ M.det ≠ 0 ∧
    (∀ x ∈ Q 4, h x 1 ∈ I ∧ h x 2 ∈ I ∧ h x 3 ∈ I ∧ h x 1 - h x 2 + h x 3 ∈ I ∧ ¬ (h x 1 = h x 2 ∧ h x 2 = h x 3)) ∧ TCell (fun x => M.mulVec (Psi P (h x))) v

lemma Ess.mono {P : ℝ → ℝ} {I J : Set ℝ} (h : Ess P I) (hI : I ⊆ J) : Ess P J := by
  obtain ⟨h, M, v, ch, ih, dM, hh, T⟩ := h
  exact ⟨h, M, v, ch, ih, dM, fun x hx => by obtain ⟨a, b, c, d, e⟩ := hh x hx; exact ⟨hI a, hI b, hI c, hI d, e⟩, T⟩

/-- **Affine functions have no essential level quadruple**: their four labels satisfy one linear equation, but the values of a cell fill an open set. -/
theorem not_ess_affine {P : ℝ → ℝ} {I : Set ℝ} {m c : ℝ} (hP : ∀ x ∈ I, P x = m * x + c) : ¬ Ess P I := by
  rintro ⟨h, M, v, ch, ih, dM, hh, T⟩
  have lin : ∀ x ∈ Q 4, Psi P (h x) 0 - Psi P (h x) 1 + Psi P (h x) 2 - Psi P (h x) 3 = 0 := fun x hx => by
    obtain ⟨a, b, c', d, -⟩ := hh x hx
    simp only [Psi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hP _ a, hP _ b, hP _ c', hP _ d]; ring
  have inj : ∀ w w' : Fin 4 → ℝ, M.mulVec w = M.mulVec w' → w = w' := fun w w' e => Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 dM)) e
  obtain ⟨ε, ε0, op⟩ := tcell_open T
  obtain ⟨x, hx, ex⟩ := tcell_zero T
  let e : Fin 4 → ℝ := ![1, 0, 0, 0]
  set B := ‖M.mulVec e‖
  have B0 : 0 ≤ B := norm_nonneg _
  let t := ε / (B + 1)
  have t0 : 0 < t := by positivity
  obtain ⟨y, hy, ey⟩ := tcell_zero (op (v + t • M.mulVec e) fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos t0]
    calc t * |M.mulVec e i| ≤ t * (B + 1) := by gcongr; exact (norm_le_pi_norm (M.mulVec e) i).trans (by linarith)
      _ = ε := by simp only [t]; field_simp)
  have ex : M.mulVec (Psi P (h x)) = v := ex
  have ey : M.mulVec (Psi P (h y)) = v + t • M.mulVec e := ey
  have := inj (Psi P (h y)) (Psi P (h x) + t • e) (by rw [ey, Matrix.mulVec_add, Matrix.mulVec_smul, ex])
  have l1 := lin y hy; have l2 := lin x hx
  rw [this] at l1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero] at l1
  linarith

end Gap.ParW470
