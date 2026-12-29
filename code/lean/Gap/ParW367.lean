import Gap.ParW366

/-!
# ParW367: on which side of a strand a point lies

Paper: "Folded arcs in thin strips contain small squares". Tools for the rules (3b) and (3c) of Theorem 3 (`ParW369`) and for Corollary 21 (`ParW370`).

A *strand* is an arc that enters the picture on one side and leaves it on the same or on the other side. A *cap* is a turn of the paper, a *run* a branch.

* `HasS`: the number of turns with which a point sees a strand, measured against fixed branches of the angle at its two ends. It tells the side.
* `side_fun`: a continuous function that vanishes exactly on the strand and has different signs on its two sides.
* `pass_side`, `cap_outside`, `cap_inside`, `PS.sides`: its signs at points that see the strand only above or only below them.
* Reflections of sets and graphs, and squares under reflections.
-/

namespace Gap.ParW367

open Set Filter Topology MeasureTheory
open Complex (I)
open scoped Real
open Gap.ParW366

/-! ## The second integer: `C` sees the arc from `D` to `B` -/

section Second

variable {γ : ℝ → ℂ} {z z₀ : ℝ × ℝ} {k k' : ℤ}

/-- Two continuous angles of the same function that agree at `0` agree at `1`. -/
lemma angles_agree {θ θ' : ℝ → ℝ} (c : ContinuousOn θ (Icc 0 1)) (c' : ContinuousOn θ' (Icc 0 1)) (h : ∀ l ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, θ l = θ' l + 2 * π * n) (h0 : θ 0 = θ' 0) : θ 1 = θ' 1 := by
  have hp := Real.pi_pos
  by_contra hne
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨n, hn⟩ := h 1 m1
  have n0 : n ≠ 0 := fun e => hne (by rw [hn, e]; simp)
  have n1 : (1 : ℝ) ≤ (|n| : ℤ) := by exact_mod_cast Int.one_le_abs n0
  have cd : ContinuousOn (fun l => |θ l - θ' l|) (Icc 0 1) := (c.sub c').abs
  obtain ⟨y, hy, e⟩ : ∃ y ∈ Icc (0 : ℝ) 1, |θ y - θ' y| = π := by
    refine intermediate_value_Icc (zero_le_one (α := ℝ)) cd ⟨by rw [h0]; simp [hp.le], ?_⟩
    rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← Int.cast_abs]
    nlinarith
  obtain ⟨j, hj⟩ := h y hy
  rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← Int.cast_abs] at e
  have h2 : 2 * |j| = 1 := by
    have : (2 : ℝ) * (|j| : ℤ) = 1 := by nlinarith
    exact_mod_cast this
  omega

/-- **From a sign to a function.** A sign that is locally constant off `𝒜` is the sign of a continuous function that vanishes exactly on `𝒜`. (The argument of `Good.route`.) -/
theorem route_of_sign {X : Type*} [PseudoMetricSpace X] {A R : Set X} {σ : X → ℝ} (ab : ∀ z, |σ z| = 1) (loc : ∀ z₀ ∈ R, z₀ ∉ A → ∀ᶠ z in 𝓝[R] z₀, z ∉ A ∧ σ z = σ z₀) :
    ∃ u : X → ℝ, ContinuousOn u R ∧ (∀ z ∈ R, u z = 0 ↔ z ∈ A) ∧ (∀ z, σ z = -1 → u z ≤ 0) ∧ ∀ z, σ z = 1 → 0 ≤ u z := by
  obtain ⟨d, cd, d0, dS⟩ : ∃ d : X → ℝ, Continuous d ∧ (∀ z, 0 ≤ d z) ∧ ∀ z, d z = 0 ↔ z ∈ closure (A ∩ R) := by
    rcases (A ∩ R).eq_empty_or_nonempty with e | e
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun z => by simp [e]⟩
    · exact ⟨fun z => Metric.infDist z (A ∩ R), Metric.continuous_infDist_pt _, fun _ => Metric.infDist_nonneg, fun z => (Metric.mem_closure_iff_infDist_zero e).symm⟩
  have dz : ∀ z ∈ R, z ∈ A → d z = 0 := fun z hz h => (dS z).2 (subset_closure ⟨h, hz⟩)
  refine ⟨fun z => σ z * d z, fun z hz => ?_, fun z hz => ⟨fun h => ?_, fun h => by simp only [dz z hz h, mul_zero]⟩, fun z h => by simp only [h]; linarith [d0 z], fun z h => by simp only [h]; linarith [d0 z]⟩
  · by_cases hA : z ∈ A
    · show Tendsto _ _ (𝓝 (σ z * d z))
      rw [dz z hz hA, mul_zero]
      refine squeeze_zero_norm (a := d) (fun y => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, ab, one_mul, abs_of_nonneg (d0 y)]
      · have := (cd.tendsto z).mono_left (nhdsWithin_le_nhds (s := R))
        rwa [dz z hz hA] at this
    · have c : ContinuousWithinAt (fun y => σ z * d y) R z := (continuous_const.mul cd).continuousWithinAt
      exact c.congr_of_eventuallyEq ((loc z hz hA).mono fun y hy => by simp only [hy.2]) rfl
  · by_contra hA
    have h0 : d z = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · have := ab z; rw [h] at this; simp at this
      · exact h
    have mc := (dS z).1 h0
    have nT := loc z hz hA
    rw [eventually_nhdsWithin_iff] at nT
    obtain ⟨y, hy, h1⟩ := ((mem_closure_iff_frequently.1 mc).and_eventually nT).exists
    exact (h1 hy.2).1 hy.1

end Second

/-! ## The side of a strand -/

section Sides

variable {δ : ℝ → ℂ} {g₀ g₁ : ℝ} {c c₀ : ℂ} {k k' : ℤ}

/-- **A branch of the angle** on an open set `Z` of directions. -/
structure Branch (E : ℂ → ℝ) (Z : Set ℂ) : Prop where
  op : IsOpen Z
  cont : ContinuousOn E Z
  ang : ∀ w ∈ Z, w ≠ 0 ∧ w = ‖w‖ * Complex.exp (E w * I)

/-- Directions to the right: the angle in `(-π/2, π/2)`. -/
lemma branch_right : Branch Complex.arg {w | 0 < w.re} where
  op := isOpen_lt continuous_const Complex.continuous_re
  cont w hw := (Complex.continuousAt_arg (Or.inl hw)).continuousWithinAt
  ang w hw := ⟨fun e => by simp [e] at hw, (Complex.norm_mul_exp_arg_mul_I w).symm⟩

/-- The angle in `(π/2, 3π/2)` for directions to the left. -/
noncomputable def argL (w : ℂ) : ℝ := Complex.arg (-w) + π

lemma branch_left : Branch argL {w | w.re < 0} where
  op := isOpen_lt Complex.continuous_re continuous_const
  cont w hw := by
    have : -w ∈ Complex.slitPlane := Or.inl (by simpa using hw)
    exact ((ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => -w) (Complex.continuousAt_arg this) continuous_neg.continuousAt).add continuousAt_const).continuousWithinAt
  ang w hw := ⟨fun e => by simp [e] at hw, by
    have := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg] at this
    rw [argL]; push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    linear_combination this⟩

lemma argL_bounds {w : ℂ} (h : w.re < 0) : π / 2 < argL w ∧ argL w < 3 * π / 2 := by
  have := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using h : 0 < (-w).re)))
  rw [argL]; constructor <;> linarith [this.1, this.2]

/-- `δ(r) - c`, `r = g₀ + l(g₁ - g₀)`. -/
noncomputable def nG (δ : ℝ → ℂ) (g₀ g₁ : ℝ) (c : ℂ) (l : ℝ) : ℂ := δ (g₀ + l * (g₁ - g₀)) - c

/-- **The number of turns with which `c` sees the strand `δ[g₀, g₁]`,** measured against fixed branches `E₀`, `E₁` of the angle at its two ends. Off the strand it tells the side. -/
def HasS (δ : ℝ → ℂ) (g₀ g₁ : ℝ) (E₀ E₁ : ℂ → ℝ) (c : ℂ) (k : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ (∀ l ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ nG δ g₀ g₁ c l = ρ * Complex.exp (θ l * I)) ∧ θ 0 = E₀ (δ g₀ - c) ∧ θ 1 = E₁ (δ g₁ - c) + 2 * π * k

variable {E₀ E₁ : ℂ → ℝ} {Z₀ Z₁ : Set ℂ}

lemma nG_zero : nG δ g₀ g₁ c 0 = δ g₀ - c := by simp [nG]
lemma nG_one : nG δ g₀ g₁ c 1 = δ g₁ - c := by simp [nG]
lemma nG_cont (cδ : Continuous δ) : Continuous (nG δ g₀ g₁ c) := by unfold nG; fun_prop

lemma HasS.unique (h : HasS δ g₀ g₁ E₀ E₁ c k) (h' : HasS δ g₀ g₁ E₀ E₁ c k') : k = k' := by
  obtain ⟨θ, cθ, e, s, f⟩ := h
  obtain ⟨θ', cθ', e', s', f'⟩ := h'
  have := angles_agree cθ cθ' (fun l hl => by
    obtain ⟨ρ, r0, r⟩ := e l hl
    obtain ⟨ρ', r0', r'⟩ := e' l hl
    exact ang_int r0 r0' (r.symm.trans r')) (s.trans s'.symm)
  rw [f, f'] at this
  have : (k : ℝ) = k' := by nlinarith [Real.pi_pos]
  exact_mod_cast this

/-- From any continuous angle: it is enough that it is right at the start. -/
lemma HasS.of_angle (b₁ : Branch E₁ Z₁) (h₁ : δ g₁ - c ∈ Z₁) {θ : ℝ → ℝ} (cθ : ContinuousOn θ (Icc 0 1)) (e : ∀ l ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ nG δ g₀ g₁ c l = ρ * Complex.exp (θ l * I)) (s : θ 0 = E₀ (δ g₀ - c)) :
    ∃ k, HasS δ g₀ g₁ E₀ E₁ c k := by
  obtain ⟨ρ, r0, r⟩ := e 1 (by simp)
  rw [nG_one] at r
  obtain ⟨n1, q⟩ := b₁.ang _ h₁
  obtain ⟨n, hn⟩ := ang_int r0 (norm_pos_iff.2 n1) (r.symm.trans q)
  exact ⟨n, θ, cθ, e, s, hn⟩

lemma HasS.exists (cδ : Continuous δ) (b₀ : Branch E₀ Z₀) (b₁ : Branch E₁ Z₁) (h₀ : δ g₀ - c ∈ Z₀) (h₁ : δ g₁ - c ∈ Z₁) (h : ∀ l ∈ Icc (0 : ℝ) 1, nG δ g₀ g₁ c l ≠ 0) : ∃ k, HasS δ g₀ g₁ E₀ E₁ c k := by
  have m : ∀ l : ℝ, ((projIcc (0 : ℝ) 1 zero_le_one l : ℝ)) ∈ Icc (0 : ℝ) 1 := fun l => (projIcc (0 : ℝ) 1 zero_le_one l).2
  have cp : Continuous fun l : ℝ => (projIcc (0 : ℝ) 1 zero_le_one l : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have pr : ∀ l ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one l : ℝ) = l := fun l hl => by rw [projIcc_of_mem _ hl]
  obtain ⟨Λ, cΛ, hΛ⟩ := Basic.exists_log (f := fun l => nG δ g₀ g₁ c (projIcc (0 : ℝ) 1 zero_le_one l)) ((nG_cont cδ).comp cp) fun l => h _ (m l)
  have e0 := hΛ 0
  simp only [pr 0 (by simp), nG_zero] at e0
  obtain ⟨n0, q⟩ := b₀.ang _ h₀
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (Λ 0).im = E₀ (δ g₀ - c) + 2 * π * n := by
    refine ang_int (Real.exp_pos (Λ 0).re) (norm_pos_iff.2 n0) ?_
    rw [← q, ← e0, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  refine HasS.of_angle b₁ h₁ (θ := fun l => (Λ l).im - 2 * π * n) ((Complex.continuous_im.comp cΛ).sub continuous_const).continuousOn (fun l hl => ⟨Real.exp (Λ l).re, Real.exp_pos _, ?_⟩) (by simp only [hn]; ring)
  have e := hΛ l
  simp only [pr l hl] at e
  have e2 : Complex.exp (((Λ l).im - 2 * π * n : ℝ) * I) = Complex.exp ((Λ l).im * I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-n, by push_cast; ring⟩
  rw [e2, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, e]

/-- Two angles of one number that are near are equal. -/
lemma near_eq {a b ρ ρ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ') (e : (ρ : ℂ) * Complex.exp (a * I) = ρ' * Complex.exp (b * I)) (n : |a - b| < 2 * π) : a = b := by
  obtain ⟨j, hj⟩ := ang_int h h' e
  have hp := Real.pi_pos
  rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← Int.cast_abs] at n
  have : ((|j| : ℤ) : ℝ) < 1 := by by_contra! q; nlinarith
  have : |j| < 1 := by exact_mod_cast this
  rw [hj, Int.abs_lt_one_iff.1 this]; simp

/-- **The number is locally constant.** -/
lemma HasS.nhds (cδ : Continuous δ) (b₀ : Branch E₀ Z₀) (b₁ : Branch E₁ Z₁) (h₀ : δ g₀ - c₀ ∈ Z₀) (h₁ : δ g₁ - c₀ ∈ Z₁) (h : HasS δ g₀ g₁ E₀ E₁ c₀ k) : ∀ᶠ c in 𝓝 c₀, HasS δ g₀ g₁ E₀ E₁ c k := by
  obtain ⟨θ, cθ, e, s, f⟩ := h
  have hp := Real.pi_pos
  have a0 : ∀ l ∈ Icc (0 : ℝ) 1, nG δ g₀ g₁ c₀ l ≠ 0 := fun l hl => by
    obtain ⟨ρ, r0, r⟩ := e l hl
    rw [r]; exact mul_ne_zero (by exact_mod_cast r0.ne') (Complex.exp_ne_zero _)
  have c1 : Continuous fun q : ℂ × ℝ => nG δ g₀ g₁ q.1 q.2 := by unfold nG; fun_prop
  have c3 : Continuous fun q : ℂ × ℝ => nG δ g₀ g₁ c₀ q.2 := by unfold nG; fun_prop
  have tube := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := c₀) (K := Icc (0 : ℝ) 1) (P := fun c l => ‖nG δ g₀ g₁ c l - nG δ g₀ g₁ c₀ l‖ < ‖nG δ g₀ g₁ c₀ l‖) (fun l hl =>
    (isOpen_lt (c1.sub c3).norm c3.norm).mem_nhds (by
      show ‖nG δ g₀ g₁ c₀ l - nG δ g₀ g₁ c₀ l‖ < _
      rw [sub_self, norm_zero]; exact norm_pos_iff.2 (a0 l hl)))
  have near : ∀ {E : ℂ → ℝ} {Z : Set ℂ} {y : ℂ}, Branch E Z → y - c₀ ∈ Z → ∀ᶠ c in 𝓝 c₀, y - c ∈ Z ∧ |E (y - c) - E (y - c₀)| < π := fun {E Z y} b hy => by
    have t : Tendsto (fun c : ℂ => y - c) (𝓝 c₀) (𝓝 (y - c₀)) := (by fun_prop : Continuous fun c : ℂ => y - c).tendsto c₀
    have k := (b.cont.continuousAt (b.op.mem_nhds hy)).tendsto.comp t
    have k2 := (Metric.tendsto_nhds.1 k) π hp
    filter_upwards [t.eventually (b.op.mem_nhds hy), k2] with c h1 h2
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  filter_upwards [tube, near b₀ h₀, near b₁ h₁] with c hc n0 n1
  let w : ℝ → ℂ := fun l => nG δ g₀ g₁ c l / nG δ g₀ g₁ c₀ l
  have re : ∀ l ∈ Icc (0 : ℝ) 1, 0 < (w l).re := fun l hl => by
    have : ‖w l - 1‖ < 1 := by
      have : w l - 1 = (nG δ g₀ g₁ c l - nG δ g₀ g₁ c₀ l) / nG δ g₀ g₁ c₀ l := by simp only [w]; rw [sub_div, div_self (a0 l hl)]
      rw [this, norm_div, div_lt_one (norm_pos_iff.2 (a0 l hl))]; exact hc l hl
    have k := (Complex.abs_re_le_norm (w l - 1)).trans_lt this
    rw [Complex.sub_re, Complex.one_re, abs_lt] at k; linarith [k.1]
  have small : ∀ l ∈ Icc (0 : ℝ) 1, |Complex.arg (w l)| < π / 2 := fun l hl => Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re l hl))
  have q : ∀ l ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ nG δ g₀ g₁ c l = ρ * Complex.exp ((θ l + Complex.arg (w l) : ℝ) * I) := fun l hl => by
    obtain ⟨ρ, r0, r⟩ := e l hl
    have wn : 0 < ‖w l‖ := norm_pos_iff.2 fun e => by have := re l hl; rw [e] at this; simp at this
    refine ⟨ρ * ‖w l‖, by positivity, ?_⟩
    have wa := Complex.norm_mul_exp_arg_mul_I (w l)
    have we : nG δ g₀ g₁ c l = w l * nG δ g₀ g₁ c₀ l := (div_mul_cancel₀ _ (a0 l hl)).symm
    rw [we, r]
    conv_lhs => rw [← wa]
    push_cast
    rw [add_mul, Complex.exp_add]; ring
  refine ⟨fun l => θ l + Complex.arg (w l), fun l hl => ?_, q, ?_, ?_⟩
  · exact (cθ l hl).add ((Complex.continuousAt_arg (Or.inl (re l hl))).comp ((nG_cont cδ).continuousAt.div (nG_cont cδ).continuousAt (a0 l hl))).continuousWithinAt
  · obtain ⟨ρ, r0, r⟩ := q 0 (by simp)
    rw [nG_zero] at r
    obtain ⟨m0, q0⟩ := b₀.ang _ n0.1
    refine near_eq r0 (norm_pos_iff.2 m0) (r.symm.trans q0) ?_
    have i1 := abs_lt.1 (small 0 (by simp))
    have i2 := abs_lt.1 n0.2
    show |θ 0 + Complex.arg (w 0) - _| < _
    rw [s, abs_lt]; constructor <;> linarith [i1.1, i1.2, i2.1, i2.2]
  · obtain ⟨ρ, r0, r⟩ := q 1 (by simp)
    rw [nG_one] at r
    obtain ⟨m0, q0⟩ := b₁.ang _ n1.1
    have r' : (ρ : ℂ) * Complex.exp ((θ 1 + Complex.arg (w 1) - 2 * π * k : ℝ) * I) = ‖δ g₁ - c‖ * Complex.exp (E₁ (δ g₁ - c) * I) := by
      have e2 : Complex.exp ((θ 1 + Complex.arg (w 1) - 2 * π * k : ℝ) * I) = Complex.exp ((θ 1 + Complex.arg (w 1) : ℝ) * I) := by
        rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-k, by push_cast; ring⟩
      rw [e2]; exact r.symm.trans q0
    have := near_eq r0 (norm_pos_iff.2 m0) r' (by
      have i1 := abs_lt.1 (small 1 (by simp))
      have i2 := abs_lt.1 n1.2
      rw [f, abs_lt]; constructor <;> linarith [i1.1, i1.2, i2.1, i2.2])
    simp only; linarith

/-- **The side function of a strand.** On the set of the points that see the two ends in the directions `Z₀`, `Z₁` there is a continuous function that vanishes exactly on the strand, is `≤ 0` where the number is `0` and `≥ 0` where it is not. -/
theorem side_fun (cδ : Continuous δ) (hg : g₀ ≤ g₁) (b₀ : Branch E₀ Z₀) (b₁ : Branch E₁ Z₁) :
    ∃ s : ℂ → ℝ, ContinuousOn s {c | δ g₀ - c ∈ Z₀ ∧ δ g₁ - c ∈ Z₁} ∧ (∀ c, δ g₀ - c ∈ Z₀ → δ g₁ - c ∈ Z₁ → (s c = 0 ↔ ∃ r ∈ Icc g₀ g₁, δ r = c))
      ∧ (∀ c, HasS δ g₀ g₁ E₀ E₁ c 0 → s c ≤ 0) ∧ ∀ c k, k ≠ 0 → HasS δ g₀ g₁ E₀ E₁ c k → 0 ≤ s c := by
  classical
  let σ : ℂ → ℝ := fun c => if HasS δ g₀ g₁ E₀ E₁ c 0 then -1 else 1
  have so : ∀ {c k}, HasS δ g₀ g₁ E₀ E₁ c k → σ c = if k = 0 then -1 else 1 := fun {c k} hk => by
    simp only [σ]
    by_cases h1 : k = 0
    · subst h1; simp [hk]
    · rw [ite_eq_right fun h => h1 (hk.unique h), ite_eq_right h1]
  have on : ∀ {c}, (∃ r ∈ Icc g₀ g₁, δ r = c) ↔ ∃ l ∈ Icc (0 : ℝ) 1, nG δ g₀ g₁ c l = 0 := fun {c} => by
    constructor
    · rintro ⟨r, hr, e⟩
      obtain ⟨l, hl, rfl⟩ := par_of hr
      exact ⟨l, hl, sub_eq_zero.2 e⟩
    · rintro ⟨l, hl, e⟩
      exact ⟨_, par_mem hg hl, sub_eq_zero.1 e⟩
  have not_on : ∀ {c k}, HasS δ g₀ g₁ E₀ E₁ c k → ¬ ∃ r ∈ Icc g₀ g₁, δ r = c := fun {c k} hk m => by
    obtain ⟨l, hl, e⟩ := on.1 m
    obtain ⟨θ, -, q, -⟩ := hk
    obtain ⟨ρ, r0, r⟩ := q l hl
    rw [r] at e
    exact mul_ne_zero (by exact_mod_cast r0.ne') (Complex.exp_ne_zero _) e
  obtain ⟨s, cs, s0, s1, s2⟩ := route_of_sign (A := {c | ∃ r ∈ Icc g₀ g₁, δ r = c}) (R := {c | δ g₀ - c ∈ Z₀ ∧ δ g₁ - c ∈ Z₁}) (σ := σ) (fun z => by simp only [σ]; split_ifs <;> simp) fun c₀ hc hA => by
    obtain ⟨k, hk⟩ := HasS.exists (c := c₀) cδ b₀ b₁ hc.1 hc.2 fun l hl e => hA (on.2 ⟨l, hl, e⟩)
    filter_upwards [nhdsWithin_le_nhds (hk.nhds cδ b₀ b₁ hc.1 hc.2)] with z h1
    exact ⟨not_on h1, by rw [so h1, so hk]⟩
  exact ⟨s, cs, fun c h1 h2 => s0 c ⟨h1, h2⟩, fun c hc => s1 c (by rw [so hc]; simp), fun c k h0 hk => s2 c (by rw [so hk]; simp [h0])⟩

/-- The angle with the cut downwards, in `(-π/2, 3π/2)`, and the one with the cut upwards, in `(π/2, 5π/2)`. -/
noncomputable def angD (w : ℂ) : ℝ := Complex.arg (-I * w) + π / 2
noncomputable def angU (w : ℂ) : ℝ := Complex.arg (I * w) + 3 * π / 2

lemma branch_D : Branch angD {w | 0 < w.im ∨ w.re ≠ 0} where
  op := (isOpen_lt continuous_const Complex.continuous_im).union (isOpen_ne_fun Complex.continuous_re continuous_const)
  cont w hw := by
    have : -I * w ∈ Complex.slitPlane := hw.imp (fun h => by simpa using h) fun h => by simpa using h
    exact ((ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => -I * w) (Complex.continuousAt_arg this) (by fun_prop)).add continuousAt_const).continuousWithinAt
  ang w hw := ⟨fun e => by simp [e] at hw, by
    have := Complex.norm_mul_exp_arg_mul_I (-I * w)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at this
    rw [angD]; push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    linear_combination (-I) * this + w * Complex.I_mul_I⟩

lemma branch_U : Branch angU {w | w.im < 0 ∨ w.re ≠ 0} where
  op := (isOpen_lt Complex.continuous_im continuous_const).union (isOpen_ne_fun Complex.continuous_re continuous_const)
  cont w hw := by
    have : I * w ∈ Complex.slitPlane := hw.imp (fun h => by simpa using h) fun h => by simpa using h
    exact ((ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => I * w) (Complex.continuousAt_arg this) (by fun_prop)).add continuousAt_const).continuousWithinAt
  ang w hw := ⟨fun e => by simp [e] at hw, by
    have := Complex.norm_mul_exp_arg_mul_I (I * w)
    rw [norm_mul, Complex.norm_I, one_mul] at this
    have e : Complex.exp ((3 * π / 2 : ℝ) * I) = -I := by
      rw [show ((3 * π / 2 : ℝ) : ℂ) * I = π * I + (π / 2 : ℂ) * I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    rw [angU]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, e]
    linear_combination (I) * this + w * Complex.I_mul_I⟩

/-- Two branches agree at a direction if their values are less than `2π` apart. -/
lemma Branch.agree {E E' : ℂ → ℝ} {Z Z' : Set ℂ} (b : Branch E Z) (b' : Branch E' Z') {w : ℂ} (h : w ∈ Z) (h' : w ∈ Z') (n : |E w - E' w| < 2 * π) : E w = E' w :=
  near_eq (norm_pos_iff.2 (b.ang w h).1) (norm_pos_iff.2 (b.ang w h).1) ((b.ang w h).2.symm.trans (b'.ang w h').2) n

lemma angD_bounds (w : ℂ) : -(π / 2) < angD w ∧ angD w ≤ 3 * π / 2 := by
  rw [angD]; constructor <;> linarith [Complex.neg_pi_lt_arg (-I * w), Complex.arg_le_pi (-I * w)]
lemma angU_bounds (w : ℂ) : π / 2 < angU w ∧ angU w ≤ 5 * π / 2 := by
  rw [angU]; constructor <;> linarith [Complex.neg_pi_lt_arg (I * w), Complex.arg_le_pi (I * w)]

lemma agree_L {w : ℂ} (h : w.re < 0) : angD w = argL w ∧ angU w = argL w := by
  have hp := Real.pi_pos
  have a := argL_bounds h
  have d := angD_bounds w
  have u := angU_bounds w
  exact ⟨branch_D.agree branch_left (Or.inr h.ne) h (by rw [abs_lt]; constructor <;> linarith [a.1, a.2, d.1, d.2]), branch_U.agree branch_left (Or.inr h.ne) h (by rw [abs_lt]; constructor <;> linarith [a.1, a.2, u.1, u.2])⟩

lemma agree_R {w : ℂ} (h : 0 < w.re) : angD w = Complex.arg w ∧ angU w = Complex.arg w + 2 * π := by
  have hp := Real.pi_pos
  have a := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  have d := angD_bounds w
  have u := angU_bounds w
  refine ⟨branch_D.agree branch_right (Or.inr h.ne') h (by rw [abs_lt]; constructor <;> linarith [a.1, a.2, d.1, d.2]), ?_⟩
  have e := (branch_U.ang w (Or.inr h.ne')).2
  have n := norm_pos_iff.2 (branch_right.ang w h).1
  have e2 : Complex.exp ((angU w - 2 * π : ℝ) * I) = Complex.exp (angU w * I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-1, by push_cast; ring⟩
  have := near_eq n n (a := angU w - 2 * π) (b := Complex.arg w) (by rw [e2, ← e]; exact (branch_right.ang w h).2) (by rw [abs_lt]; constructor <;> linarith [a.1, a.2, u.1, u.2])
  linarith

/-- An angle read from one branch along a piece of the strand. -/
lemma nG_branch (cδ : Continuous δ) {E : ℂ → ℝ} {Z : Set ℂ} (b : Branch E Z) {a a' : ℝ} (h : ∀ l ∈ Icc a a', nG δ g₀ g₁ c l ∈ Z) :
    ContinuousOn (fun l => E (nG δ g₀ g₁ c l)) (Icc a a') ∧ ∀ l ∈ Icc a a', ∃ ρ : ℝ, 0 < ρ ∧ nG δ g₀ g₁ c l = ρ * Complex.exp (E (nG δ g₀ g₁ c l) * I) :=
  ⟨b.cont.comp (nG_cont cδ).continuousOn h, fun l hl => ⟨_, norm_pos_iff.2 (b.ang _ (h l hl)).1, (b.ang _ (h l hl)).2⟩⟩

/-- **Strands that pass** (left end to the left of `c`, right end to the right): the number is `0` if the strand meets the vertical line through `c` only above `c`, and `1` if only below. -/
lemma pass_side (cδ : Continuous δ) (hg : g₀ ≤ g₁) (h₀ : (δ g₀).re < c.re) (h₁ : c.re < (δ g₁).re) :
    ((∀ r ∈ Icc g₀ g₁, (δ r).re = c.re → c.im < (δ r).im) → HasS δ g₀ g₁ argL Complex.arg c 0) ∧ ((∀ r ∈ Icc g₀ g₁, (δ r).re = c.re → (δ r).im < c.im) → HasS δ g₀ g₁ argL Complex.arg c 1) := by
  have l0 : (δ g₀ - c).re < 0 := by rw [Complex.sub_re]; linarith
  have l1 : 0 < (δ g₁ - c).re := by rw [Complex.sub_re]; linarith
  constructor <;> intro h
  · obtain ⟨q1, q2⟩ := nG_branch (g₀ := g₀) (g₁ := g₁) (c := c) cδ branch_D (a := 0) (a' := 1) fun l hl => by
      by_cases e : (δ (g₀ + l * (g₁ - g₀))).re = c.re
      · exact Or.inl (by rw [nG, Complex.sub_im]; linarith [h _ (par_mem hg hl) e])
      · exact Or.inr (by rw [nG, Complex.sub_re]; exact sub_ne_zero.2 e)
    exact ⟨_, q1, q2, by simp only [nG_zero, (agree_L l0).1], by simp only [nG_one, (agree_R l1).1]; simp⟩
  · obtain ⟨q1, q2⟩ := nG_branch (g₀ := g₀) (g₁ := g₁) (c := c) cδ branch_U (a := 0) (a' := 1) fun l hl => by
      by_cases e : (δ (g₀ + l * (g₁ - g₀))).re = c.re
      · exact Or.inl (by rw [nG, Complex.sub_im]; linarith [h _ (par_mem hg hl) e])
      · exact Or.inr (by rw [nG, Complex.sub_re]; exact sub_ne_zero.2 e)
    exact ⟨_, q1, q2, by simp only [nG_zero, (agree_L l0).2], by simp only [nG_one, (agree_R l1).2]; simp⟩

/-- **Right caps** (both ends to the left of `c`), `c` outside: the number is `0` if the arc meets the vertical line through `c` only above `c`, or only below. -/
lemma cap_outside (cδ : Continuous δ) (hg : g₀ ≤ g₁) (h₀ : (δ g₀).re < c.re) (h₁ : (δ g₁).re < c.re)
    (h : (∀ r ∈ Icc g₀ g₁, (δ r).re = c.re → c.im < (δ r).im) ∨ (∀ r ∈ Icc g₀ g₁, (δ r).re = c.re → (δ r).im < c.im)) : HasS δ g₀ g₁ argL argL c 0 := by
  have l0 : (δ g₀ - c).re < 0 := by rw [Complex.sub_re]; linarith
  have l1 : (δ g₁ - c).re < 0 := by rw [Complex.sub_re]; linarith
  rcases h with h | h
  · obtain ⟨q1, q2⟩ := nG_branch (g₀ := g₀) (g₁ := g₁) (c := c) cδ branch_D (a := 0) (a' := 1) fun l hl => by
      by_cases e : (δ (g₀ + l * (g₁ - g₀))).re = c.re
      · exact Or.inl (by rw [nG, Complex.sub_im]; linarith [h _ (par_mem hg hl) e])
      · exact Or.inr (by rw [nG, Complex.sub_re]; exact sub_ne_zero.2 e)
    exact ⟨_, q1, q2, by simp only [nG_zero, (agree_L l0).1], by simp only [nG_one, (agree_L l1).1]; simp⟩
  · obtain ⟨q1, q2⟩ := nG_branch (g₀ := g₀) (g₁ := g₁) (c := c) cδ branch_U (a := 0) (a' := 1) fun l hl => by
      by_cases e : (δ (g₀ + l * (g₁ - g₀))).re = c.re
      · exact Or.inl (by rw [nG, Complex.sub_im]; linarith [h _ (par_mem hg hl) e])
      · exact Or.inr (by rw [nG, Complex.sub_re]; exact sub_ne_zero.2 e)
    exact ⟨_, q1, q2, by simp only [nG_zero, (agree_L l0).2], by simp only [nG_one, (agree_L l1).2]; simp⟩

/-- **Right caps, `c` inside:** up to a place `r` to the right of `c` the arc meets the vertical line through `c` only on one side of `c`, and from there on only on the other side. Then the number is not `0`. -/
lemma cap_inside (cδ : Continuous δ) (h₀ : (δ g₀).re < c.re) (h₁ : (δ g₁).re < c.re) {r : ℝ} (hr : r ∈ Icc g₀ g₁) (hrc : c.re < (δ r).re)
    (h : ((∀ r' ∈ Icc g₀ r, (δ r').re = c.re → c.im < (δ r').im) ∧ ∀ r' ∈ Icc r g₁, (δ r').re = c.re → (δ r').im < c.im) ∨ ((∀ r' ∈ Icc g₀ r, (δ r').re = c.re → (δ r').im < c.im) ∧ ∀ r' ∈ Icc r g₁, (δ r').re = c.re → c.im < (δ r').im)) :
    ∃ k, k ≠ 0 ∧ HasS δ g₀ g₁ argL argL c k := by
  have l0 : (δ g₀ - c).re < 0 := by rw [Complex.sub_re]; linarith
  have l1 : (δ g₁ - c).re < 0 := by rw [Complex.sub_re]; linarith
  obtain ⟨m, hm, em⟩ := par_of hr
  have gg : 0 < g₁ - g₀ := by
    rcases (hr.1.trans hr.2).eq_or_lt with e | e
    · have : r = g₀ := le_antisymm (by linarith [hr.2]) hr.1
      rw [this] at hrc; linarith
    · linarith
  have mR : 0 < (nG δ g₀ g₁ c m).re := by rw [nG, em, Complex.sub_re]; linarith
  have lo : ∀ l ∈ Icc 0 m, g₀ + l * (g₁ - g₀) ∈ Icc g₀ r := fun l hl => ⟨by nlinarith [hl.1], by rw [← em]; nlinarith [hl.2]⟩
  have hi : ∀ l ∈ Icc m 1, g₀ + l * (g₁ - g₀) ∈ Icc r g₁ := fun l hl => ⟨by rw [← em]; nlinarith [hl.1], by nlinarith [hl.2]⟩
  have mD : ∀ {l : ℝ}, ((δ (g₀ + l * (g₁ - g₀))).re = c.re → c.im < (δ (g₀ + l * (g₁ - g₀))).im) → nG δ g₀ g₁ c l ∈ {w : ℂ | 0 < w.im ∨ w.re ≠ 0} := fun {l} q => by
    by_cases e : (δ (g₀ + l * (g₁ - g₀))).re = c.re
    · exact Or.inl (by rw [nG, Complex.sub_im]; linarith [q e])
    · exact Or.inr (by rw [nG, Complex.sub_re]; exact sub_ne_zero.2 e)
  have mU : ∀ {l : ℝ}, ((δ (g₀ + l * (g₁ - g₀))).re = c.re → (δ (g₀ + l * (g₁ - g₀))).im < c.im) → nG δ g₀ g₁ c l ∈ {w : ℂ | w.im < 0 ∨ w.re ≠ 0} := fun {l} q => by
    by_cases e : (δ (g₀ + l * (g₁ - g₀))).re = c.re
    · exact Or.inl (by rw [nG, Complex.sub_im]; linarith [q e])
    · exact Or.inr (by rw [nG, Complex.sub_re]; exact sub_ne_zero.2 e)
  -- gluing two branches at `m`
  have glue : ∀ {E E' : ℂ → ℝ} {Z Z' : Set ℂ} {κ : ℤ}, Branch E Z → Branch E' Z' → (∀ l ∈ Icc 0 m, nG δ g₀ g₁ c l ∈ Z) → (∀ l ∈ Icc m 1, nG δ g₀ g₁ c l ∈ Z') → E (nG δ g₀ g₁ c m) = E' (nG δ g₀ g₁ c m) + 2 * π * κ →
      E (δ g₀ - c) = argL (δ g₀ - c) → E' (δ g₁ - c) = argL (δ g₁ - c) → HasS δ g₀ g₁ argL argL c κ := fun {E E' Z Z' κ} b b' h1 h2 e e0 e1 => by
    obtain ⟨p1, p2⟩ := nG_branch cδ b h1
    obtain ⟨q1, q2⟩ := nG_branch cδ b' h2
    have c2 : ContinuousOn (fun l => E' (nG δ g₀ g₁ c l) + 2 * π * κ) (Icc m 1) := q1.add continuousOn_const
    refine ⟨fun l => if l ≤ m then E (nG δ g₀ g₁ c l) else E' (nG δ g₀ g₁ c l) + 2 * π * κ, ?_, fun l hl => ?_, ?_, ?_⟩
    · have : Icc (0 : ℝ) 1 = Icc 0 m ∪ Icc m 1 := (Icc_union_Icc_eq_Icc hm.1 hm.2).symm
      rw [this]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact p1.congr fun l hl => ite_eq_left hl.2
      · refine c2.congr fun l hl => ?_
        rcases hl.1.eq_or_lt with q | q
        · rw [← q]; simp only [le_refl, ite_true, e]
        · exact ite_eq_right (not_le.2 q)
    · by_cases q : l ≤ m
      · simp only [q, ite_true]; exact p2 l ⟨hl.1, q⟩
      · simp only [q, ite_false]
        obtain ⟨ρ, r0, r⟩ := q2 l ⟨(not_le.1 q).le, hl.2⟩
        refine ⟨ρ, r0, r.trans ?_⟩
        congr 1
        rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-κ, by push_cast; ring⟩
    · simp only [hm.1, ite_true, nG_zero, e0]
    · have : ¬ (1 : ℝ) ≤ m := fun q => by
        have : m = 1 := le_antisymm hm.2 q
        rw [this, nG_one] at mR; linarith
      simp only [this, ite_false, nG_one, e1]
  obtain ⟨a1, a2⟩ := agree_R mR
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨-1, by norm_num, glue branch_D branch_U (fun l hl => mD (h1 _ (lo l hl))) (fun l hl => mU (h2 _ (hi l hl))) (by rw [a1, a2]; push_cast; ring) (agree_L l0).1 (agree_L l1).2⟩
  · exact ⟨1, by norm_num, glue branch_U branch_D (fun l hl => mU (h1 _ (lo l hl))) (fun l hl => mD (h2 _ (hi l hl))) (by rw [a1, a2]; push_cast; ring) (agree_L l0).2 (agree_L l1).1⟩

end Sides

/-! ## Sets without small squares -/

section Reflect

variable {L R H h x y : ℝ} {f g r : ℝ → ℝ} {S : Set ℂ} {κ κ' ℓ ℓ' : ℝ}

/-- No square of side `< H` with its corners on `S`. -/
def NoSq (S : Set ℂ) (H : ℝ) : Prop := ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S, Basic.IsSquare A B C D → ¬ ‖D - A‖ < H
/-- The graph of `f` over `[L, R]` is part of `S`. -/
def InS (S : Set ℂ) (L R : ℝ) (f : ℝ → ℝ) : Prop := ∀ X ∈ Icc L R, pt f X ∈ S

end Reflect

/-! ## Strands that pass, as sets -/

section OneCap

variable {L R H h X x₁ x₂ : ℝ} {f g r r' : ℝ → ℝ} {S A G : Set ℂ} {γ : ℝ → ℂ}

/-- **A strand that passes,** as a set: from `x ≤ L` to `x ≥ X`, over `(L, R)` only on the graph of `r`. -/
def PS (G : Set ℂ) (L R X : ℝ) (r : ℝ → ℝ) : Prop :=
  ∃ (δ : ℝ → ℂ) (g₀ g₁ : ℝ), Continuous δ ∧ g₀ ≤ g₁ ∧ (δ g₀).re ≤ L ∧ X ≤ (δ g₁).re ∧ (∀ t ∈ Icc g₀ g₁, L < (δ t).re → (δ t).re < R → (δ t).im = r (δ t).re) ∧ δ '' Icc g₀ g₁ = G

/-- The reflection in the `x`-axis. -/
def flip (z : ℂ) : ℂ := ⟨z.re, -z.im⟩
/-- The reflection in the `y`-axis. -/
def flop (z : ℂ) : ℂ := ⟨-z.re, z.im⟩
@[simp] lemma flip_re (z : ℂ) : (flip z).re = z.re := rfl
@[simp] lemma flip_im (z : ℂ) : (flip z).im = -z.im := rfl
@[simp] lemma flop_re (z : ℂ) : (flop z).re = -z.re := rfl
@[simp] lemma flop_im (z : ℂ) : (flop z).im = z.im := rfl
lemma flip_flip (z : ℂ) : flip (flip z) = z := by apply Complex.ext <;> simp
lemma flop_flop (z : ℂ) : flop (flop z) = z := by apply Complex.ext <;> simp
lemma flip_cont : Continuous flip := by
  have : flip = fun z : ℂ => (z.re : ℂ) + (-z.im : ℝ) * I := by funext z; apply Complex.ext <;> simp
  rw [this]; fun_prop
lemma flop_cont : Continuous flop := by
  have : flop = fun z : ℂ => ((-z.re : ℝ) : ℂ) + (z.im : ℝ) * I := by funext z; apply Complex.ext <;> simp
  rw [this]; fun_prop
lemma flip_inj : Function.Injective flip := fun a b e => by rw [← flip_flip a, e, flip_flip]
lemma flop_inj : Function.Injective flop := fun a b e => by rw [← flop_flop a, e, flop_flop]

lemma PS.flip (h : PS G L R X r) : PS (flip '' G) L R X (fun x => -r x) := by
  obtain ⟨δ, g₀, g₁, c, o, e0, e1, k, im⟩ := h
  exact ⟨fun t => ParW367.flip (δ t), g₀, g₁, flip_cont.comp c, o, e0, e1, fun t ht h1 h2 => by simp only [flip_re, flip_im] at h1 h2 ⊢; rw [k t ht h1 h2], by rw [← im, image_image]⟩

/-- **The sides of a strand that passes:** `< 0` below it, `> 0` above it. -/
theorem PS.sides (h : PS G L R X r) : ∃ s : ℂ → ℝ, ContinuousOn s {c | L < c.re ∧ c.re < X} ∧ (∀ c ∈ {c : ℂ | L < c.re ∧ c.re < X}, s c = 0 ↔ c ∈ G) ∧
    (∀ c : ℂ, L < c.re → c.re < R → c.re < X → c.im < r c.re → s c < 0) ∧ ∀ c : ℂ, L < c.re → c.re < R → c.re < X → r c.re < c.im → 0 < s c := by
  obtain ⟨δ, g₀, g₁, cδ, o, e0, e1, k, im⟩ := h
  have dom : ∀ c : ℂ, L < c.re ∧ c.re < X → δ g₀ - c ∈ {w : ℂ | w.re < 0} ∧ δ g₁ - c ∈ {w : ℂ | 0 < w.re} := fun c hc =>
    ⟨by simp only [mem_ofPred_eq, Complex.sub_re]; linarith [hc.1], by simp only [mem_ofPred_eq, Complex.sub_re]; linarith [hc.2]⟩
  obtain ⟨s, cs, s0, s1, s2⟩ := side_fun (δ := δ) (g₀ := g₀) (g₁ := g₁) cδ o branch_left branch_right
  have on : ∀ c : ℂ, L < c.re → c.re < R → ∀ t ∈ Icc g₀ g₁, (δ t).re = c.re → (δ t).im = r c.re := fun c h1 h2 t ht e => by
    rw [k t ht (by rw [e]; exact h1) (by rw [e]; exact h2), e]
  have z : ∀ c : ℂ, L < c.re → c.re < R → c.re < X → c.im ≠ r c.re → s c ≠ 0 := fun c h1 h2 h2' h3 e => by
    obtain ⟨t, ht, et⟩ := (s0 c (dom c ⟨h1, h2'⟩).1 (dom c ⟨h1, h2'⟩).2).1 e
    exact h3 (by rw [← on c h1 h2 t ht (by rw [et]), et])
  refine ⟨s, cs.mono fun c hc => dom c hc, fun c hc => by rw [s0 c (dom c hc).1 (dom c hc).2, ← im]; rfl, fun c h1 h2 h3 h4 => ?_, fun c h1 h2 h3 h4 => ?_⟩
  · refine lt_of_le_of_ne (s1 c ((pass_side cδ o (by linarith) (by linarith)).1 fun t ht e => ?_)) (z c h1 h2 h3 h4.ne)
    rw [on c h1 h2 t ht e]; exact h4
  · refine lt_of_le_of_ne (s2 c 1 one_ne_zero ((pass_side cδ o (by linarith) (by linarith)).2 fun t ht e => ?_)) (z c h1 h2 h3 h4.ne').symm
    rw [on c h1 h2 t ht e]; exact h4

end OneCap

/-! ## Reflections -/

section Order

variable {L R H h X x₁ x₂ : ℝ} {f g p q r f₁ f₂ f₃ f₄ : ℝ → ℝ} {S A G : Set ℂ}

/-- `f` is below `g` everywhere. -/
def Bl (f g : ℝ → ℝ) : Prop := ∀ x, f x < g x
/-- The graph reflected in the `x`-axis. -/
def nn (f : ℝ → ℝ) (x : ℝ) : ℝ := -f x
/-- The graph reflected in the `y`-axis. -/
def mir (f : ℝ → ℝ) (x : ℝ) : ℝ := f (-x)
lemma Bl.nn (h : Bl f g) : Bl (nn g) (nn f) := fun x => neg_lt_neg (h x)
lemma Bl.mir (h : Bl f g) : Bl (mir f) (mir g) := fun x => h (-x)
lemma nn_Lp (h : Lp f) : Lp (nn f) := fun x y => by rw [nn, nn, show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact h x y
lemma mir_Lp (h : Lp f) : Lp (mir f) := fun x y => (h (-x) (-y)).trans (by rw [show -x - -y = -(x - y) by ring, abs_neg])

/-- Squares go to squares (with the other orientation). -/
lemma nosq_refl {φ : ℂ → ℂ} (inv : ∀ z, φ (φ z) = z) (d : ∀ z w, ‖φ z - φ w‖ = ‖z - w‖) (sq : ∀ A B C D, Basic.IsSquare A B C D → Basic.IsSquare (φ A) (φ D) (φ C) (φ B)) (N : NoSq S H) : NoSq (φ '' S) H := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ q
  have q' := sq _ _ _ _ q
  simp only [inv] at q'
  have := N A hA D hD C hC B hB q'
  rwa [q.2.1, norm_mul, Complex.norm_I, one_mul, d]

lemma flip_sq (A B C D : ℂ) (h : Basic.IsSquare A B C D) : Basic.IsSquare (flip A) (flip D) (flip C) (flip B) := by
  obtain ⟨h1, h2, h3⟩ := h
  have r2 := congrArg Complex.re h2; have i2 := congrArg Complex.im h2
  have r3 := congrArg Complex.re h3; have i3 := congrArg Complex.im h3
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at r2 i2 r3 i3
  refine ⟨fun e => h1 ?_, ?_, ?_⟩
  · have e' := flip_inj e
    rw [e', sub_self] at r2 i2
    apply Complex.ext <;> rw [e'] <;> linarith
  · apply Complex.ext <;> simp <;> linarith
  · apply Complex.ext <;> simp <;> linarith

lemma flop_sq (A B C D : ℂ) (h : Basic.IsSquare A B C D) : Basic.IsSquare (flop A) (flop D) (flop C) (flop B) := by
  obtain ⟨h1, h2, h3⟩ := h
  have r2 := congrArg Complex.re h2; have i2 := congrArg Complex.im h2
  have r3 := congrArg Complex.re h3; have i3 := congrArg Complex.im h3
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at r2 i2 r3 i3
  refine ⟨fun e => h1 ?_, ?_, ?_⟩
  · have e' := flop_inj e
    rw [e', sub_self] at r2 i2
    apply Complex.ext <;> rw [e'] <;> linarith
  · apply Complex.ext <;> simp <;> linarith
  · apply Complex.ext <;> simp <;> linarith

lemma flip_dist (z w : ℂ) : ‖flip z - flip w‖ = ‖z - w‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]; congr 1; simp; ring
lemma flop_dist (z w : ℂ) : ‖flop z - flop w‖ = ‖z - w‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]; congr 1; simp; ring

end Order

/-! ## A finite step -/

section Stacks

variable {γ : ℝ → ℂ} {L R H h p q x₁ x₂ : ℝ} {m : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℕ → ℝ}

lemma image_sub {u v : ℝ} (h1 : p ≤ u) (h2 : v ≤ q) : γ '' Icc u v ⊆ γ '' Icc p q := image_mono (Icc_subset_Icc h1 h2)

variable (hLR : L ≤ R) (LR : 12 * H ≤ R - L) (N : NoSq (γ '' Icc p q) H)

include LR N

omit hLR LR N in
/-- **The finite part of the proof.** A sequence of comparisons that begins with a descent and ends with an ascent, with never both at one place, has a local minimum. -/
lemma local_min {m : ℕ} (hm : 2 ≤ m) {D E : ℕ → Prop} (tot : ∀ k, k + 2 ≤ m → D k ∨ E k) (asy : ∀ k, k + 2 ≤ m → D k → E k → False) (h0 : D 0) (h1 : E (m - 2)) : ∃ j, j + 3 ≤ m ∧ D j ∧ E (j + 1) := by
  classical
  have ex : ∃ k, k + 2 ≤ m ∧ E k := ⟨m - 2, by omega, h1⟩
  obtain ⟨k1, k2⟩ := Nat.find_spec ex
  rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
  · rw [z] at k2; exact (asy 0 hm h0 k2).elim
  · have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    refine ⟨Nat.find ex - 1, by omega, (tot _ (by omega)).resolve_right fun h => this ⟨by omega, h⟩, ?_⟩
    rwa [Nat.sub_add_cancel z]

end Stacks

end Gap.ParW367
