import Gap.ParW614

/-!
# ParW615: a fold inside a fold gives Lipschitz leaves (Case B)

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `two_dir`: `F` without local extremum, not falling along two independent directions ⟹ the leaves are Lipschitz graphs.
* **`two_folds`**: `F` folds at `p`, and also at a point `p'` on the side `> 0` of the first fold line ⟹ `LipAt F q` for some `q` near `p'`.
* `Fold.pull`, `LipAt.pull`: both notions are carried from the coordinate `x` to the plane `z = z₀ + ax`.

**Used:** `F` continuous without local extremum on the disc. `Chords` is not used.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW615

open Set Filter Topology Metric Complex
open Gap.ParW613 Gap.ParW614
open scoped RealInnerProductSpace

variable {F : ℂ → ℝ}

/-- `F` does not fall along `E` in `U`. -/
def UpAlong (F : ℂ → ℝ) (U : Set ℂ) (E : ℂ) : Prop := ∀ x ∈ U, ∀ τ : ℝ, 0 ≤ τ → x + τ • E ∈ U → F x ≤ F (x + τ • E)

/-- The cross product. -/
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma cr_cont (w : ℂ) : Continuous fun z => cr z w := by unfold cr; fun_prop
lemma cr_cont' (w : ℂ) : Continuous fun z => cr w z := by unfold cr; fun_prop

lemma cr_le (z w : ℂ) : |cr z w| ≤ ‖z‖ * ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  unfold cr; nlinarith [sq_nonneg (z.re * w.re + z.im * w.im)]

lemma cr_dec {E E' : ℂ} (h : cr E E' ≠ 0) (w : ℂ) : w = (cr w E' / cr E E') • E + (cr E w / cr E E') • E' := by
  have h1 : (cr E E' : ℝ) • w = cr w E' • E + cr E w • E' := by
    apply Complex.ext <;> simp [cr] <;> ring
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← h1, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- **Two independent directions.** -/
theorem two_dir {q E E' : ℂ} {r : ℝ} (r0 : 0 < r) (H : NoExt F q r) (hE : UpAlong F (ball q r) E) (hE' : UpAlong F (ball q r) E') (h : cr E E' ≠ 0) :
    LipAt F q := by
  set D := cr E E' with hD
  have D0 : 0 < |D| := abs_pos.2 h
  let M := ‖E‖ * ‖E'‖ / |D|
  have M0 : 0 ≤ M := by positivity
  have na : ∀ w : ℂ, |cr w E' / D| * ‖E‖ ≤ M * ‖w‖ := fun w => by
    have := cr_le w E'
    rw [abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right D0]
    nlinarith [norm_nonneg E]
  have nb : ∀ w : ℂ, |cr E w / D| * ‖E'‖ ≤ M * ‖w‖ := fun w => by
    have := cr_le E w
    rw [abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right D0]
    nlinarith [norm_nonneg E']
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ > 0, κ + 2 * M * (2 * κ) < r := ⟨r / (2 * (1 + 4 * M)), by positivity, by
    have : r / (2 * (1 + 4 * M)) * (1 + 4 * M) = r / 2 := by field_simp
    nlinarith⟩
  -- no chord has both coordinates positive
  have key : ∀ x ∈ ball q κ, ∀ y ∈ ball q κ, F x = F y → ¬ (0 < cr (y - x) E' / D ∧ 0 < cr E (y - x) / D) := by
    rintro x hx y hy hxy ⟨a0, b0⟩
    have nw : ‖y - x‖ < 2 * κ := by
      rw [mem_ball, dist_eq_norm] at hx hy
      have := norm_sub_le (y - q) (x - q); rw [sub_sub_sub_cancel_right] at this; linarith
    have d := cr_dec h (y - x)
    have ha := na (y - x)
    have hb := nb (y - x)
    rw [← hD] at d
    set a := cr (y - x) E' / D
    set b := cr E (y - x) / D
    rw [abs_of_pos a0] at ha
    rw [abs_of_pos b0] at hb
    have hy' : y = x + a • E + b • E' := by rw [add_assoc, ← d]; ring
    have inU : ∀ s t : ℝ, 0 ≤ s → s ≤ a → 0 ≤ t → t ≤ b → x + s • E + t • E' ∈ ball q r := fun s t s0 sa t0 tb => by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have e1 : x + s • E + t • E' - q = (x - q) + (s • E + t • E') := by ring
      have h1 : ‖s • E + t • E'‖ ≤ 2 * M * ‖y - x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg s0, Real.norm_of_nonneg t0]
        nlinarith [mul_le_mul_of_nonneg_right sa (norm_nonneg E), mul_le_mul_of_nonneg_right tb (norm_nonneg E')]
      have h2 : 2 * M * ‖y - x‖ ≤ 2 * M * (2 * κ) := by gcongr
      rw [e1]
      linarith [norm_add_le (x - q) (s • E + t • E')]
    -- `F` is constant in the open parallelogram
    have cst : ∀ s t : ℝ, 0 ≤ s → s ≤ a → 0 ≤ t → t ≤ b → F (x + s • E + t • E') = F x := fun s t s0 sa t0 tb => by
      have i0 := inU 0 0 le_rfl a0.le le_rfl b0.le
      have i1 := inU s 0 s0 sa le_rfl b0.le
      have i2 := inU s t s0 sa t0 tb
      have i3 := inU a t a0.le le_rfl t0 tb
      have i4 := inU a b a0.le le_rfl b0.le le_rfl
      simp only [zero_smul, add_zero] at i0 i1
      have e3 : x + s • E + t • E' + (a - s) • E = x + a • E + t • E' := by rw [sub_smul]; ring
      have e4 : x + a • E + t • E' + (b - t) • E' = x + a • E + b • E' := by rw [sub_smul]; ring
      refine le_antisymm ?_ ((hE x i0 s s0 i1).trans (hE' _ i1 t t0 i2))
      have k1 := hE _ i2 (a - s) (sub_nonneg.2 sa) (e3 ▸ i3)
      have k2 := hE' _ i3 (b - t) (sub_nonneg.2 tb) (e4 ▸ i4)
      rw [e3] at k1; rw [e4, ← hy', ← hxy] at k2
      exact k1.trans k2
    have ap : 0 < a / 2 := by positivity
    have bp : 0 < b / 2 := by positivity
    have zc := cst (a / 2) (b / 2) ap.le (by linarith) bp.le (by linarith)
    refine H _ (inU (a / 2) (b / 2) ap.le (by linarith) bp.le (by linarith)) (.inl ?_)
    set z := x + (a / 2) • E + (b / 2) • E' with hz
    have cz : z - x = (a / 2) • E + (b / 2) • E' := by rw [hz]; ring
    have l1 : Tendsto (fun z' => cr (z' - x) E' / D) (𝓝 z) (𝓝 (a / 2)) := by
      have : Continuous fun z' => cr (z' - x) E' / D := ((cr_cont E').comp (continuous_id.sub continuous_const)).div_const D
      refine this.tendsto' _ _ ?_
      rw [cz, div_eq_iff h]; simp [hD, cr]; ring
    have l2 : Tendsto (fun z' => cr E (z' - x) / D) (𝓝 z) (𝓝 (b / 2)) := by
      have : Continuous fun z' => cr E (z' - x) / D := ((cr_cont' E).comp (continuous_id.sub continuous_const)).div_const D
      refine this.tendsto' _ _ ?_
      rw [cz, div_eq_iff h]; simp [hD, cr]; ring
    filter_upwards [l1.eventually (Ioo_mem_nhds ap (show a / 2 < a by linarith)), l2.eventually (Ioo_mem_nhds bp (show b / 2 < b by linarith))] with z' h1 h2
    have := cst _ _ h1.1.le h1.2.le h2.1.le h2.2.le
    rw [add_assoc, ← cr_dec h (z' - x), add_sub_cancel] at this
    rw [this, zc]
  -- the direction
  let Q : ℂ := E + E'
  refine ⟨((‖E‖ + ‖E'‖) / D) • ((Q.im : ℂ) - Q.re * I), κ, κ0, fun x hx y hy hxy => ?_⟩
  have k1 := key x hx y hy hxy
  have k2 := key y hy x hx hxy.symm
  have d := cr_dec h (y - x)
  rw [← hD] at d
  have e1 : cr (x - y) E' / D = -(cr (y - x) E' / D) := by rw [← neg_div]; congr 1; simp [cr]; ring
  have e2 : cr E (x - y) / D = -(cr E (y - x) / D) := by rw [← neg_div]; congr 1; simp [cr]; ring
  rw [e1, e2] at k2
  have ip : ⟪y - x, ((‖E‖ + ‖E'‖) / D) • ((Q.im : ℂ) - Q.re * I)⟫ = (‖E‖ + ‖E'‖) * (cr (y - x) E' / D - cr E (y - x) / D) := by
    rw [real_inner_smul_right]
    have : ⟪y - x, (Q.im : ℂ) - Q.re * I⟫ = cr (y - x) E' - cr E (y - x) := by simp [Complex.inner, cr, Q]; ring
    rw [this]; ring
  rw [ip, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖E‖ + ‖E'‖)]
  set a := cr (y - x) E' / D
  set b := cr E (y - x) / D
  have ab : |a| ≤ |a - b| ∧ |b| ≤ |a - b| := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rcases ha.eq_or_lt with ha | ha
      · rw [ha]; simp
      rcases hb.eq_or_lt with hb | hb
      · rw [hb]; simp
      exact absurd ⟨by linarith, by linarith⟩ k2
    · rw [abs_of_nonpos ha, abs_of_pos hb, abs_of_neg (by linarith : a - b < 0)]; constructor <;> linarith
    · rw [abs_of_pos ha, abs_of_nonpos hb, abs_of_pos (by linarith : 0 < a - b)]; constructor <;> linarith
    · exact absurd ⟨ha, hb⟩ k1
  rw [d]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_right ab.1 (norm_nonneg E), mul_le_mul_of_nonneg_right ab.2 (norm_nonneg E')]

/-- Not falling along `E` and along `-E`. -/
theorem one_dir {q E : ℂ} {r : ℝ} (hF : ContinuousOn F (ball q r)) (r0 : 0 < r) (H : NoExt F q r) (E0 : E ≠ 0) (h1 : UpAlong F (ball q r) E)
    (h2 : UpAlong F (ball q r) (-E)) : LipAt F q := by
  have n0 : 0 < ‖E‖ := norm_pos_iff.2 E0
  have up : ∀ x ∈ ball q r, ∀ τ : ℝ, x + τ • ((‖E‖⁻¹ : ℝ) • E) ∈ ball q r → F x ≤ F (x + τ • ((‖E‖⁻¹ : ℝ) • E)) := fun x hx τ hy => by
    rw [smul_smul] at hy ⊢
    rcases le_total 0 τ with t | t
    · exact h1 x hx _ (by positivity) hy
    · have e : (τ * ‖E‖⁻¹) • E = (-τ * ‖E‖⁻¹) • -E := by rw [smul_neg, ← neg_smul]; ring_nf
      rw [e] at hy ⊢
      exact h2 x hx _ (mul_nonneg (by linarith) (by positivity)) hy
  refine const_lip hF r0 (e := (‖E‖⁻¹ : ℝ) • E) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) H fun x hx τ hy => ?_
  refine le_antisymm ?_ (up x hx τ hy)
  have e : x + τ • ((‖E‖⁻¹ : ℝ) • E) + (-τ) • ((‖E‖⁻¹ : ℝ) • E) = x := by rw [neg_smul]; abel
  have := up _ hy (-τ) (by rwa [e])
  rwa [e] at this

/-- **A fold inside a fold.** -/
theorem two_folds {p E N : ℂ} {r : ℝ} (hF : ContinuousOn F (ball p r)) (H : NoExt F p r) (E0 : E ≠ 0) (h : FoldOn F p E N r)
    {p' : ℂ} (hp' : p' ∈ ball p r) (hs : 0 < ⟪p' - p, N⟫) (h' : Fold F p') : ∃ q ∈ ball p r, LipAt F q := by
  obtain ⟨E', N', E0', N0', r', r0', h'⟩ := h'
  have op : IsOpen (ball p r ∩ {x | 0 < ⟪x - p, N⟫}) := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨r₁, r₁0, hr₁⟩ := Metric.isOpen_iff.1 op p' ⟨hp', hs⟩
  let ρ := min r₁ r'
  have ρ0 : 0 < ρ := lt_min r₁0 r0'
  have n0 : 0 < ‖N'‖ := norm_pos_iff.2 N0'
  -- `F` does not fall along `E` in `ball p' ρ`
  have uE : ∀ U ⊆ ball p' ρ, UpAlong F U E := fun U hU x hx τ t0 hy => by
    have a := hr₁ (ball_subset_ball (min_le_left _ _) (hU hx))
    have b := hr₁ (ball_subset_ball (min_le_left _ _) (hU hy))
    exact (h x a.1 τ t0 b.1).1 a.2 b.2
  -- the two half discs at `p'`
  have hb : ∀ σ : ℝ, |σ| = 1 → ball (p' + (σ * (ρ / 2) / ‖N'‖) • N') (ρ / 2) ⊆ ball p' ρ ∩ {x | 0 < σ * ⟪x - p', N'⟫} := fun σ hσ x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have e1 : x - p' = (x - (p' + (σ * (ρ / 2) / ‖N'‖) • N')) + (σ * (ρ / 2) / ‖N'‖) • N' := by ring
    have n1 : ‖(σ * (ρ / 2) / ‖N'‖) • N'‖ = ρ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hσ, abs_norm, div_mul_cancel₀ _ n0.ne', one_mul, abs_of_pos (by positivity)]
    constructor
    · rw [mem_ball, dist_eq_norm, e1]
      linarith [norm_add_le (x - (p' + (σ * (ρ / 2) / ‖N'‖) • N')) ((σ * (ρ / 2) / ‖N'‖) • N')]
    · change 0 < σ * ⟪x - p', N'⟫
      set y := x - (p' + (σ * (ρ / 2) / ‖N'‖) • N')
      have ss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      rw [e1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have e2 : σ * (⟪y, N'⟫ + σ * (ρ / 2) / ‖N'‖ * ‖N'‖ ^ 2) = σ * ⟪y, N'⟫ + (σ * σ) * (ρ / 2) * ‖N'‖ := by field_simp
      rw [e2, ss, one_mul]
      have h1 := abs_real_inner_le_norm y N'
      have h2 : |σ * ⟪y, N'⟫| ≤ ‖y‖ * ‖N'‖ := by rwa [abs_mul, hσ, one_mul]
      nlinarith [(abs_le.1 h2).1]
  have sub : ball p' ρ ⊆ ball p r := fun x hx => (hr₁ (ball_subset_ball (min_le_left _ _) hx)).1
  have sub' : ball p' ρ ⊆ ball p' r' := ball_subset_ball (min_le_right _ _)
  have B1 := hb 1 (by simp)
  have B2 := hb (-1) (by simp)
  set q₁ := p' + (1 * (ρ / 2) / ‖N'‖) • N'
  set q₂ := p' + (-1 * (ρ / 2) / ‖N'‖) • N'
  have ρ2 : 0 < ρ / 2 := by positivity
  have good : ∀ q, ball q (ρ / 2) ⊆ ball p' ρ → NoExt F q (ρ / 2) ∧ ContinuousOn F (ball q (ρ / 2)) ∧ q ∈ ball p r := fun q hq =>
    ⟨fun x hx => H x (sub (hq hx)), hF.mono (hq.trans sub), sub (hq (mem_ball_self ρ2))⟩
  have u1 : UpAlong F (ball q₁ (ρ / 2)) E' := fun x hx τ t0 hy =>
    (h' x (sub' (B1 hx).1) τ t0 (sub' (B1 hy).1)).1 (by have : 0 < 1 * ⟪x - p', N'⟫ := (B1 hx).2; linarith)
      (by have : 0 < 1 * ⟪x + τ • E' - p', N'⟫ := (B1 hy).2; linarith)
  have u2 : ∀ x ∈ ball q₂ (ρ / 2), ∀ τ : ℝ, 0 ≤ τ → x + τ • E' ∈ ball q₂ (ρ / 2) → F (x + τ • E') ≤ F x := fun x hx τ t0 hy =>
    (h' x (sub' (B2 hx).1) τ t0 (sub' (B2 hy).1)).2 (by have : 0 < -1 * ⟪x - p', N'⟫ := (B2 hx).2; linarith)
      (by have : 0 < -1 * ⟪x + τ • E' - p', N'⟫ := (B2 hy).2; linarith)
  have s1 := B1.trans inter_subset_left
  have s2 := B2.trans inter_subset_left
  by_cases hc : cr E E' = 0
  swap
  · exact ⟨q₁, (good q₁ s1).2.2, two_dir ρ2 (good q₁ s1).1 (uE _ s1) u1 hc⟩
  -- parallel directions
  obtain ⟨c, hcE⟩ : ∃ c : ℝ, E' = c • E := by
    refine ⟨⟪E', E⟫ / ‖E‖ ^ 2, ?_⟩
    have nz : ‖E‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 E0)
    have h1 : (‖E‖ ^ 2) • E' = ⟪E', E⟫ • E := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      unfold cr at hc
      apply Complex.ext
      · simp [Complex.inner]; linear_combination (-E.im) * hc
      · simp [Complex.inner]; linear_combination (E.re) * hc
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ nz, one_smul]
  have c0 : c ≠ 0 := fun h => E0' (by rw [hcE, h, zero_smul])
  rcases lt_or_gt_of_ne c0 with c1 | c1
  · refine ⟨q₁, (good q₁ s1).2.2, one_dir (good q₁ s1).2.1 ρ2 (good q₁ s1).1 E0 (uE _ s1) fun x hx τ t0 hy => ?_⟩
    have e : τ • -E = (τ / -c) • E' := by rw [hcE, smul_smul, smul_neg, ← neg_smul]; congr 1; field_simp
    rw [e] at hy ⊢
    exact u1 x hx _ (div_nonneg t0 (by linarith)) hy
  · refine ⟨q₂, (good q₂ s2).2.2, one_dir (good q₂ s2).2.1 ρ2 (good q₂ s2).1 E0 (uE _ s2) fun x hx τ t0 hy => ?_⟩
    have e : x + τ • -E + (τ / c) • E' = x := by rw [hcE, smul_smul, div_mul_cancel₀ _ c0, smul_neg]; abel
    have := u2 _ hy (τ / c) (div_nonneg t0 c1.le) (by rwa [e])
    rwa [e] at this

/-! ## Change of coordinates -/

lemma inner_mul (a x y : ℂ) : ⟪a * x, a * y⟫ = ‖a‖ ^ 2 * ⟪x, y⟫ := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp [Complex.inner]; ring

/-- From the coordinate `x` to `z = z₀ + ax`, also if the two functions agree only near the point. -/
theorem Fold.pull {f : ℂ → ℝ} {z₀ a : ℂ} (ha : a ≠ 0) (e : ∀ᶠ x in 𝓝 (0 : ℂ), f x = F (z₀ + a * x)) (h : Fold f 0) : Fold F z₀ := by
  obtain ⟨E, N, E0, N0, r, r0, H⟩ := h
  obtain ⟨r', r0', hr'⟩ := Metric.eventually_nhds_iff.1 e
  have n0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have back : ∀ {z}, z ∈ ball z₀ (‖a‖ * min r r') → ‖(z - z₀) / a‖ < min r r' := fun {z} hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [norm_div, div_lt_iff₀ n0]; linarith
  have eq : ∀ {z}, z ∈ ball z₀ (‖a‖ * min r r') → f ((z - z₀) / a) = F z := fun {z} hz => by
    rw [hr' (by rw [dist_zero_right]; exact (back hz).trans_le (min_le_right _ _)), mul_div_cancel₀ _ ha, add_sub_cancel]
  have ip : ∀ z : ℂ, ⟪z - z₀, a * N⟫ = ‖a‖ ^ 2 * ⟪(z - z₀) / a - 0, N⟫ := fun z => by rw [← inner_mul, sub_zero, mul_div_cancel₀ _ ha]
  refine ⟨a * E, a * N, mul_ne_zero ha E0, mul_ne_zero ha N0, ‖a‖ * min r r', by positivity, fun z hz τ t0 hy => ?_⟩
  have e1 : (z + τ • (a * E) - z₀) / a = (z - z₀) / a + τ • E := by
    simp only [real_smul]; field_simp; ring
  have b1 := back hy
  have q1 := eq hy
  rw [ip, ip, ← eq hz, ← q1]
  rw [e1] at b1 ⊢
  have := H ((z - z₀) / a) (by rw [mem_ball_zero_iff]; exact (back hz).trans_le (min_le_left _ _)) τ t0
    (by rw [mem_ball_zero_iff]; exact b1.trans_le (min_le_left _ _))
  have a2 : 0 < ‖a‖ ^ 2 := by positivity
  exact ⟨fun h1 h2 => this.1 (pos_of_mul_pos_right h1 a2.le) (pos_of_mul_pos_right h2 a2.le), fun h1 h2 => this.2 (by nlinarith) (by nlinarith)⟩

theorem LipAt.pull {f : ℂ → ℝ} {z₀ a : ℂ} (ha : a ≠ 0) (e : ∀ᶠ x in 𝓝 (0 : ℂ), f x = F (z₀ + a * x)) (h : LipAt f 0) : LipAt F z₀ := by
  obtain ⟨E, r, r0, H⟩ := h
  obtain ⟨r', r0', hr'⟩ := Metric.eventually_nhds_iff.1 e
  have n0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have back : ∀ {z}, z ∈ ball z₀ (‖a‖ * min r r') → ‖(z - z₀) / a‖ < min r r' := fun {z} hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [norm_div, div_lt_iff₀ n0]; linarith
  have eq : ∀ {z}, z ∈ ball z₀ (‖a‖ * min r r') → f ((z - z₀) / a) = F z := fun {z} hz => by
    rw [hr' (by rw [dist_zero_right]; exact (back hz).trans_le (min_le_right _ _)), mul_div_cancel₀ _ ha, add_sub_cancel]
  have inb : ∀ {z}, z ∈ ball z₀ (‖a‖ * min r r') → (z - z₀) / a ∈ ball (0 : ℂ) r := fun {z} hz => by
    rw [mem_ball_zero_iff]; exact (back hz).trans_le (min_le_left _ _)
  refine ⟨(‖a‖⁻¹ : ℝ) • (a * E), ‖a‖ * min r r', by positivity, fun x hx y hy hxy => ?_⟩
  have := H _ (inb hx) _ (inb hy) (by rw [eq hx, eq hy, hxy])
  have e1 : (y - z₀) / a - (x - z₀) / a = (y - x) / a := by rw [← sub_div, sub_sub_sub_cancel_right]
  rw [e1] at this
  have e2 : y - x = a * ((y - x) / a) := by rw [mul_div_cancel₀ _ ha]
  rw [real_inner_smul_right]
  nth_rw 2 [e2]
  rw [inner_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 n0), abs_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 2)]
  rw [norm_div, div_le_iff₀ n0] at this
  have e3 : ‖a‖⁻¹ * (‖a‖ ^ 2 * |⟪(y - x) / a, E⟫|) = |⟪(y - x) / a, E⟫| * ‖a‖ := by field_simp
  rw [e3]; exact this

lemma Fold.of_neg {p : ℂ} (h : Fold (-F) p) : Fold F p := by
  obtain ⟨E, N, E0, N0, r, r0, H⟩ := h
  refine ⟨E, -N, E0, neg_ne_zero.2 N0, r, r0, fun x hx τ t0 hy => ?_⟩
  have := H x hx τ t0 hy
  rw [inner_neg_right, inner_neg_right]
  exact ⟨fun h1 h2 => neg_le_neg_iff.1 (this.2 (by linarith) (by linarith)), fun h1 h2 => neg_le_neg_iff.1 (this.1 (by linarith) (by linarith))⟩

#print axioms two_folds
#print axioms Fold.pull
#print axioms LipAt.pull

end Gap.ParW615
