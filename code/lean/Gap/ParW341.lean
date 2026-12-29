import Mathlib
import Gap.TurnsBasic
import Gap.ParW340

/-!
# ParW341: a square that moves with its corners on four curves

Paper: "The turning of a curve along a moving square", Theorem A, Lemma 6 and Remark 8. `ParW340` has the algebra; here the statements
are about curves.

The corners have the numbers `0, 1, 2, 3`, counter-clockwise. `θ_k` is a continuous angle of the tangent at corner `k`. The *rotated
tangent* at corner `k` is the tangent turned back by `k·45°`. "Parallel" means: equal angles up to multiples of `180°`.

* `corollary_A`, `corollary_A_four` (Theorem A): if at no time three of the four rotated tangents are parallel, the tangents at the
  four corners turn by the same angle, up to less than `180°`. The curves are `C¹` with derivative never 0; crossings are allowed;
  the square may rest, and one corner may rest while the others move. `exists_angles`: the continuous angles exist.
* `Moving.two_three` (Lemma 6): if two rotated tangents are parallel at some time, three are, unless the square rests for ever.
* `Moving.corollary_B`, `Moving.corollary_B_count` (Remark 8): four closed curves with turning numbers `τ_k`; the square returns after
  corner `k` has gone round `n_k` times. If three rotated tangents are never parallel, all `τ_k n_k` are equal. In general there are
  at least `2 |τ_j n_j - τ_k n_k|` moments at which the rotated tangents at `j` and `k` are parallel, and then a third one is parallel to both.
  `count_sharp`: this number is attained. `one_curve`: on one closed curve all `n_k` are equal, without a condition on tangents.

**Proof.** `form_zero_of_near`: squares that come close to a given one without being equal to it give, divided by their distance,
motions of the square that are almost tangent to the curves; so `|D| ≤ ε` for every `ε > 0`. There is no passage to a limit. `form_zero`: hence `D = 0` at every time;
if the square rests, go to the last time at which it is still in this place.

**Hypothesis.** The turning number of each closed curve is given. That it is `±1` for a simple closed curve is Hopf's theorem, which is not
used and not proved here.
-/

namespace Gap.ParW341

open Complex Set Filter Topology
open Gap.ParW340 (mot IsSquare4 N_zero_iff N_zero_iff_square harm psi Adm harm_quant two_three Tri N₁ N₂)

/-! ## Definitions -/

/-- `θ` is an angle of the vector `v`: `v = |v|·e^{iθ}`. -/
def IsAngle (θ : ℝ) (v : ℂ) : Prop := v = ‖v‖ * exp (θ * I)

/-- **Three of the four rotated tangents are parallel.** `θ k` is the angle of the tangent at corner `k = 0, 1, 2, 3`; the rotated angle is
`θ k − k·45°`; one corner `l` is left out, and the rotated angles of the other three agree up to multiples of `180°`. -/
def ThreeParallel (θ : Fin 4 → ℝ) : Prop :=
  ∃ l, ∀ j k, j ≠ l → k ≠ l → ∃ m : ℤ, (θ j - (j : ℕ) * (Real.pi / 4)) - (θ k - (k : ℕ) * (Real.pi / 4)) = m * Real.pi

lemma sin_zero_iff (x : ℝ) : Real.sin x = 0 ↔ ∃ m : ℤ, x = m * Real.pi := by
  rw [Real.sin_eq_zero_iff]; exact exists_congr fun m => eq_comm

/-! ## The relation of the four tangents while the square moves -/

/-- Near a point of the curve every chord is almost parallel to the tangent, and is not 0. (`e` is the unit tangent.) -/
lemma chord_tangent {γ : ℝ → ℂ} {v : ℂ} {x₀ θ : ℝ} (hγ : HasDerivAt γ v x₀) (hv : v ≠ 0) (hθ : IsAngle θ v) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ x in 𝓝 x₀, (x ≠ x₀ → γ x - γ x₀ ≠ 0) ∧ ∃ s : ℝ, ‖(γ x - γ x₀) - s * exp (θ * I)‖ ≤ η * ‖γ x - γ x₀‖ := by
  have a : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := (hasDerivAt_iff_isLittleO.1 hγ).def (show 0 < ‖v‖ * η / 2 by positivity)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs] at hx
  have low : ‖v‖ / 2 * |x - x₀| ≤ ‖γ x - γ x₀‖ := by
    have h1 : ‖(x - x₀) • v‖ = |x - x₀| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖(x - x₀) • v‖ - ‖γ x - γ x₀‖ ≤ ‖γ x - γ x₀ - (x - x₀) • v‖ := by
      rw [norm_sub_rev (γ x - γ x₀)]; exact norm_sub_norm_le _ _
    nlinarith [abs_nonneg (x - x₀), mul_nonneg a.le (abs_nonneg (x - x₀))]
  refine ⟨fun hne e => ?_, (x - x₀) * ‖v‖, ?_⟩
  · rw [e, norm_zero] at low
    have : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hne)
    nlinarith [mul_pos a this]
  · have e : (((x - x₀) * ‖v‖ : ℝ) : ℂ) * exp (θ * I) = (x - x₀) • v := by
      rw [real_smul, ofReal_mul, mul_assoc, ← hθ]
    rw [e]
    refine hx.trans ?_
    calc ‖v‖ * η / 2 * |x - x₀| = η * (‖v‖ / 2 * |x - x₀|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low hη.le

lemma isSquare_sub {w w' : Fin 4 → ℂ} (h : IsSquare4 w) (h' : IsSquare4 w') : IsSquare4 fun k => w k - w' k := fun k => by
  linear_combination h k - h' k

/-- **The step "nearby squares".** Squares `γ_k(u_k)` that come arbitrarily close (in the parameters) to the square `γ_k(p_k)` without being equal to it force the relation `D = 0`
for the four tangents at `γ_k(p_k)`. Some of the `u_k` may be equal to `p_k`; the four points `γ_k(p_k)` may even coincide. -/
theorem form_zero_of_near {ι : Type*} {F : Filter ι} {γ : Fin 4 → ℝ → ℂ} {p : Fin 4 → ℝ} {v : Fin 4 → ℂ} {θ : Fin 4 → ℝ} (hγ : ∀ k, HasDerivAt (γ k) (v k) (p k)) (hv : ∀ k, v k ≠ 0)
    (hθ : ∀ k, IsAngle (θ k) (v k)) (hp : IsSquare4 fun k => γ k (p k)) {u : ι → Fin 4 → ℝ} (hu : ∀ k, Tendsto (fun i => u i k) F (𝓝 (p k)))
    (hf : ∃ᶠ i in F, IsSquare4 (fun k => γ k (u i k)) ∧ ∃ k, u i k ≠ p k) : harm (psi θ) = 0 := by
  have key : ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → |harm (psi θ)| ≤ 8 * (2 * η) := by
    intro η h0 h1
    have ev : ∀ᶠ i in F, ∀ k, (u i k ≠ p k → γ k (u i k) - γ k (p k) ≠ 0) ∧ ∃ s : ℝ, ‖(γ k (u i k) - γ k (p k)) - s * exp (θ k * I)‖ ≤ η * ‖γ k (u i k) - γ k (p k)‖ :=
      eventually_all.2 fun k => (hu k).eventually (chord_tangent (hγ k) (hv k) (hθ k) h0 (by linarith))
    obtain ⟨i, ⟨hs, k₀, hk⟩, hi⟩ := (hf.and_eventually ev).exists
    obtain ⟨T, V, e⟩ := (N_zero_iff _).1 ((N_zero_iff_square _).2 (isSquare_sub hs hp))
    have e' : ∀ k, γ k (u i k) - γ k (p k) = mot T V k := fun k => congrFun e k
    have hn : 0 < ‖T‖ ^ 2 + ‖V‖ ^ 2 := by
      by_contra c
      have t0 : T = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖T‖, sq_nonneg ‖V‖, norm_nonneg T])
      have v0 : V = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖T‖, sq_nonneg ‖V‖, norm_nonneg V])
      exact (hi k₀).1 hk (by rw [e' k₀, t0, v0]; simp [mot])
    set n := √(‖T‖ ^ 2 + ‖V‖ ^ 2) with hnd
    have n0 : 0 < n := Real.sqrt_pos.2 hn
    have n2 : n ^ 2 = ‖T‖ ^ 2 + ‖V‖ ^ 2 := Real.sq_sqrt hn.le
    have nr : ‖((n : ℝ) : ℂ)‖ = n := by rw [norm_real, Real.norm_of_nonneg n0.le]
    have nc : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
    have scale : ∀ k, mot (T / n) (V / n) k = mot T V k / n := fun k => by simp only [mot]; field_simp
    refine harm_quant (T := T / n) (V := V / n) ⟨?_, fun k => ?_⟩ (by linarith)
    · rw [norm_div, norm_div, nr, div_pow, div_pow, ← add_div, ← n2, div_self (by positivity)]
    · obtain ⟨s, hs'⟩ := (hi k).2
      rw [e' k] at hs'
      refine ⟨s / n, ?_⟩
      have : mot (T / n) (V / n) k - ((s / n : ℝ) : ℂ) * exp (θ k * I) = (mot T V k - s * exp (θ k * I)) / n := by
        rw [scale, ofReal_div]; ring
      rw [this, norm_div, nr, div_le_iff₀ n0]
      have b : ‖mot T V k‖ ≤ 2 * n := by
        have b1 : ‖mot T V k‖ ≤ ‖T‖ + ‖V‖ := (norm_add_le _ _).trans (by rw [norm_mul, Gap.Corners.z_norm, one_mul])
        have b2 : ‖T‖ ≤ n := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖V‖])
        have b3 : ‖V‖ ≤ n := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖T‖])
        linarith
      nlinarith [mul_le_mul_of_nonneg_left b h0.le]
  by_contra c
  have c' := abs_pos.2 c
  have := key (min (1 / 4) (|harm (psi θ)| / 32)) (by positivity) (min_le_left _ _)
  linarith [min_le_right (1 / 4) (|harm (psi θ)| / 32)]

/-- Core of the next theorem: from `s₀` to the right. The square leaves its place for the last time before `s₁`; there `form_zero_of_near` applies. Rests are allowed. -/
lemma form_zero_right {γ γ' : Fin 4 → ℝ → ℂ} (hγ : ∀ k x, HasDerivAt (γ k) (γ' k x) x) (h0 : ∀ k x, γ' k x ≠ 0) {t : Fin 4 → ℝ → ℝ} {s₀ s₁ : ℝ} (h01 : s₀ ≤ s₁) (ht : ∀ k, ContinuousOn (t k) (Icc s₀ s₁))
    (hsq : ∀ s ∈ Icc s₀ s₁, IsSquare4 fun k => γ k (t k s)) (hm : ∃ k, t k s₁ ≠ t k s₀) {θ : Fin 4 → ℝ} (hθ : ∀ k, IsAngle (θ k) (γ' k (t k s₀))) : harm (psi θ) = 0 := by
  set A : Set ℝ := {s ∈ Icc s₀ s₁ | ∀ k, t k s = t k s₀} with hA
  have Ac : IsClosed A := by
    have : A = ⋂ k, (Icc s₀ s₁ ∩ t k ⁻¹' {t k s₀}) := by
      ext s; simp only [hA, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h k => ⟨h.1, h.2 k⟩, fun h => ⟨(h 0).1, fun k => (h k).2⟩⟩
    rw [this]
    exact isClosed_iInter fun k => (ht k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have Ab : BddAbove A := ⟨s₁, fun s hs => hs.1.2⟩
  have cA : sSup A ∈ A := Ac.csSup_mem ⟨s₀, ⟨le_rfl, h01⟩, fun _ => rfl⟩ Ab
  set c := sSup A
  have c1 : c < s₁ := lt_of_le_of_ne cA.1.2 fun e => by
    obtain ⟨k, hk⟩ := hm
    exact hk (e ▸ cA.2 k)
  have sub : Ioc c s₁ ⊆ Icc s₀ s₁ := fun s hs => ⟨cA.1.1.trans hs.1.le, hs.2⟩
  have nb : ∀ᶠ s in 𝓝[>] c, s ∈ Ioc c s₁ := Ioc_mem_nhdsGT c1
  refine form_zero_of_near (F := 𝓝[>] c) (p := fun k => t k c) (v := fun k => γ' k (t k c)) (u := fun s k => t k s) (fun k => hγ k _) (fun k => h0 k _) (fun k => by rw [cA.2 k]; exact hθ k) (hsq c cA.1)
    (fun k => ((ht k) c cA.1).tendsto.mono_left ?_) (Eventually.frequently (nb.mono fun s hs => ⟨hsq s (sub hs), ?_⟩))
  · exact nhdsWithin_le_iff.2 (nb.mono fun s hs => sub hs)
  · by_contra! e
    exact absurd (le_csSup Ab (show s ∈ A from ⟨sub hs, fun k => (e k).trans (cA.2 k)⟩)) (not_le.2 hs.1)

/-- **The relation of the four tangents.** A square moves continuously, corner `k` on the regular curve `γ_k` (rests are allowed), and is not at rest for the whole time `J`. Then at **every** time the four
tangents satisfy `sin(φ₀ − φ₁) sin(φ₂ − φ₃) + sin(φ₁ − φ₂) sin(φ₃ − φ₀) = 0`, `φ_k = θ_k − k·45°`. -/
theorem form_zero {γ γ' : Fin 4 → ℝ → ℂ} (hγ : ∀ k x, HasDerivAt (γ k) (γ' k x) x) (h0 : ∀ k x, γ' k x ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected) {t : Fin 4 → ℝ → ℝ} (ht : ∀ k, ContinuousOn (t k) J)
    (hsq : ∀ s ∈ J, IsSquare4 fun k => γ k (t k s)) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ J) (h₁ : s₁ ∈ J) (hm : ∃ k, t k s₁ ≠ t k s₀) {θ : Fin 4 → ℝ} (hθ : ∀ k, IsAngle (θ k) (γ' k (t k s₀))) :
    harm (psi θ) = 0 := by
  rcases le_total s₀ s₁ with h | h
  · have sub := hJ.out h₀ h₁
    exact form_zero_right hγ h0 h (fun k => (ht k).mono sub) (fun s hs => hsq s (sub hs)) hm hθ
  · have sub := hJ.out h₁ h₀
    have sub' : ∀ s ∈ Icc (-s₀) (-s₁), -s ∈ Icc s₁ s₀ := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact form_zero_right (t := fun k s => t k (-s)) (s₀ := -s₀) (s₁ := -s₁) hγ h0 (by linarith) (fun k => ((ht k).mono sub).comp continuousOn_neg sub')
      (fun s hs => hsq _ (sub (sub' s hs))) (by simpa using hm) (by simpa using hθ)

/-! ## Theorem A: the four tangents turn equally -/

/-- A continuous function on an interval whose sine never vanishes, or always vanishes, changes by less than `π`. -/
lemma change_lt_pi {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → ℝ} (hf : ContinuousOn f J) (h : (∀ s ∈ J, Real.sin (f s) ≠ 0) ∨ ∀ s ∈ J, Real.sin (f s) = 0) :
    ∀ s ∈ J, ∀ s' ∈ J, |f s - f s'| < Real.pi := by
  have pi := Real.pi_pos
  have main : ∀ s ∈ J, ∀ s' ∈ J, f s - f s' < Real.pi := by
    intro s hs s' hs'
    by_contra! c
    have I := (hJ.isPreconnected.image f hf).ordConnected.out (mem_image_of_mem f hs') (mem_image_of_mem f hs)
    set m := ⌈f s' / Real.pi⌉
    have m1 : f s' ≤ m * Real.pi := (div_le_iff₀ pi).1 (Int.le_ceil _)
    have m2 : m * Real.pi < f s' + Real.pi := by
      have := (Int.ceil_lt_add_one (f s' / Real.pi))
      calc m * Real.pi < (f s' / Real.pi + 1) * Real.pi := mul_lt_mul_of_pos_right this pi
        _ = _ := by field_simp
    rcases h with h | h
    · obtain ⟨r, hr, e⟩ := I ⟨m1, by linarith⟩
      exact h r hr (by rw [e]; exact Real.sin_int_mul_pi m)
    · -- a point strictly between two consecutive multiples of `π`
      obtain ⟨k, hk⟩ := (sin_zero_iff _).1 (h s' hs')
      obtain ⟨r, hr, e⟩ := I (show f s' + Real.pi / 2 ∈ Icc (f s') (f s) from ⟨by linarith, by linarith⟩)
      have := h r hr
      rw [e, Real.sin_add_pi_div_two, hk] at this
      have q := Real.sin_sq_add_cos_sq (k * Real.pi)
      rw [this, Real.sin_int_mul_pi] at q
      norm_num at q
  intro s hs s' hs'
  exact abs_sub_lt_iff.2 ⟨main s hs s' hs', main s' hs' s hs⟩

lemma isAngle_sin {a b c d : ℝ} {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (ha : IsAngle a v) (hb : IsAngle b w) (hc : IsAngle c v) (hd : IsAngle d w) (x : ℝ) :
    Real.sin (a - b + x) = Real.sin (c - d + x) := by
  have e : ∀ {a c : ℝ} {v : ℂ}, v ≠ 0 → IsAngle a v → IsAngle c v → ∃ m : ℤ, a = c + m * (2 * Real.pi) := fun {a c v} hv h h' => by
    have n : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hv).ne'
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ n (h.symm.trans h'))
    refine ⟨m, ?_⟩
    have := congrArg im hm
    simpa using this
  obtain ⟨m, rfl⟩ := e hv ha hc
  obtain ⟨n, rfl⟩ := e hw hb hd
  rw [show c + m * (2 * Real.pi) - (d + n * (2 * Real.pi)) + x = c - d + x + ((m - n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi]

/-- **The data of Theorem A and Remark 8.** `J` is an interval of time. Corner `k` runs on its own regular curve `γ k` (derivative `γ' k`, never 0; crossings allowed), at the parameter `t k s` at
time `s`. The four corners, in this order, form a square (counter-clockwise, `IsSquare4`). `θ k s` is a continuous angle of the tangent at corner `k`. Nothing else is asked: the square may rest,
one corner may rest while the others move, and the square may even shrink to a point. One curve for all corners: `γ k = γ`. -/
structure Moving (γ γ' : Fin 4 → ℝ → ℂ) (J : Set ℝ) (t θ : Fin 4 → ℝ → ℝ) : Prop where
  interval : J.OrdConnected
  deriv : ∀ k x, HasDerivAt (γ k) (γ' k x) x
  regular : ∀ k x, γ' k x ≠ 0
  cont : ∀ k, ContinuousOn (t k) J
  square : ∀ s ∈ J, IsSquare4 fun k => γ k (t k s)
  angle_cont : ∀ k, ContinuousOn (θ k) J
  angle : ∀ s ∈ J, ∀ k, IsAngle (θ k s) (γ' k (t k s))

variable {γ γ' : Fin 4 → ℝ → ℂ} {J : Set ℝ} {t θ : Fin 4 → ℝ → ℝ}

/-- At a time where two rotated tangents are parallel, three are, if the square is not at rest for ever. -/
theorem Moving.two_three (M : Moving γ γ' J t θ) {s s₁ : ℝ} (hs : s ∈ J) (h₁ : s₁ ∈ J) (hm : ∃ k, t k s₁ ≠ t k s) {j k : Fin 4} (hjk : j ≠ k)
    (h : Real.sin (psi (fun k => θ k s) j - psi (fun k => θ k s) k) = 0) :
    ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ a b, a ≠ l → b ≠ l → ∃ m : ℤ, (θ a s - (a : ℕ) * (Real.pi / 4)) - (θ b s - (b : ℕ) * (Real.pi / 4)) = m * Real.pi := by
  obtain ⟨l, h1, h2, h3⟩ := Gap.ParW340.two_three (form_zero M.deriv M.regular M.interval M.cont M.square hs h₁ hm (M.angle s hs)) hjk h
  exact ⟨l, h1, h2, fun a b ha hb => (sin_zero_iff _).1 (h3 a b ha hb)⟩

/-- **THEOREM A.** A square moves continuously, corner `k` on the regular curve `γ_k`. If at no time three of the four rotated tangents are parallel, then the tangents at the four corners turn by
the same angle, up to less than `180°`, however long the motion lasts. (No condition on rests is needed.) -/
theorem Moving.equal_turns (M : Moving γ γ' J t θ) (h3 : ∀ s ∈ J, ¬ ThreeParallel fun k => θ k s) (j k : Fin 4) :
    ∀ s ∈ J, ∀ s' ∈ J, |(θ j s - θ k s) - (θ j s' - θ k s')| < Real.pi := by
  intro s hs s' hs'
  by_cases hjk : j = k
  · subst hjk; simpa using Real.pi_pos
  have c : ContinuousOn (fun s => psi (fun k => θ k s) j - psi (fun k => θ k s) k) J := ((M.angle_cont j).sub continuousOn_const).sub ((M.angle_cont k).sub continuousOn_const)
  have r : ∀ s, psi (fun k => θ k s) j - psi (fun k => θ k s) k = θ j s - θ k s + ((k : ℕ) * (Real.pi / 4) - (j : ℕ) * (Real.pi / 4)) := fun s => by simp only [psi]; ring
  have := change_lt_pi M.interval c ?_ s hs s' hs'
  · convert this using 2; simp only [psi]; ring
  by_cases hm : ∃ a ∈ J, ∃ b ∈ J, ∃ k, t k a ≠ t k b
  · left
    intro x hx h
    have hm' : ∃ y ∈ J, ∃ k, t k y ≠ t k x := by
      obtain ⟨a, ha, b, hb, l, hl⟩ := hm
      by_cases q : t l a = t l x
      · exact ⟨b, hb, l, fun e => hl (q.trans e.symm)⟩
      · exact ⟨a, ha, l, q⟩
    obtain ⟨y, hy, hm'⟩ := hm'
    obtain ⟨l, -, -, hl⟩ := M.two_three hx hy hm' hjk h
    exact h3 x hx ⟨l, hl⟩
  · -- the square rests for the whole time
    push Not at hm
    have e : ∀ a ∈ J, ∀ b ∈ J, Real.sin (psi (fun k => θ k a) j - psi (fun k => θ k a) k) = Real.sin (psi (fun k => θ k b) j - psi (fun k => θ k b) k) := fun a ha b hb => by
      rw [r, r]
      refine isAngle_sin (M.regular j (t j b)) (M.regular k (t k b)) ?_ ?_ (M.angle b hb j) (M.angle b hb k) _
      · rw [← hm a ha b hb j]; exact M.angle a ha j
      · rw [← hm a ha b hb k]; exact M.angle a ha k
    by_cases z : Real.sin (psi (fun k => θ k s) j - psi (fun k => θ k s) k) = 0
    · exact Or.inr fun x hx => (e x hx s hs).trans z
    · exact Or.inl fun x hx q => z ((e s hs x hx).trans q)

/-- **Continuous angles exist** for a `C¹` curve (`J` an interval; Mathlib's lifting theorem through `AngleLift.exists_angle_lift`). -/
theorem exists_angles {γ' : Fin 4 → ℝ → ℂ} {J : Set ℝ} (hJ : J.OrdConnected) (hc : ∀ k, Continuous (γ' k)) (h0 : ∀ k x, γ' k x ≠ 0) {t : Fin 4 → ℝ → ℝ} (ht : ∀ k, ContinuousOn (t k) J) :
    ∃ θ : Fin 4 → ℝ → ℝ, (∀ k, ContinuousOn (θ k) J) ∧ ∀ s ∈ J, ∀ k, IsAngle (θ k s) (γ' k (t k s)) := by
  rcases J.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ _ => 0, fun _ => continuousOn_empty _, fun s hs => absurd hs (notMem_empty s)⟩
  have := fun k => Gap.AngleLift.exists_angle_lift hJ.convex ne ((hc k).comp_continuousOn (ht k)) (fun x _ => h0 k _)
  choose θ h1 h2 using this
  exact ⟨θ, h1, fun s hs k => h2 k s hs⟩

/-- The same for four curves, one for each corner. -/
theorem corollary_A_four {γ : Fin 4 → ℝ → ℂ} (hγ : ∀ k, ContDiff ℝ 1 (γ k)) (h0 : ∀ k x, deriv (γ k) x ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected) {t : Fin 4 → ℝ → ℝ} (ht : ∀ k, ContinuousOn (t k) J)
    (hsq : ∀ s ∈ J, IsSquare4 fun k => γ k (t k s)) :
    (∃ θ : Fin 4 → ℝ → ℝ, (∀ k, ContinuousOn (θ k) J) ∧ ∀ s ∈ J, ∀ k, IsAngle (θ k s) (deriv (γ k) (t k s))) ∧
    ∀ θ : Fin 4 → ℝ → ℝ, (∀ k, ContinuousOn (θ k) J) → (∀ s ∈ J, ∀ k, IsAngle (θ k s) (deriv (γ k) (t k s))) → (∀ s ∈ J, ¬ ThreeParallel fun k => θ k s) →
      ∀ j k, ∀ s ∈ J, ∀ s' ∈ J, |(θ j s - θ k s) - (θ j s' - θ k s')| < Real.pi :=
  ⟨exists_angles (γ' := fun k => deriv (γ k)) hJ (fun k => (hγ k).continuous_deriv le_rfl) h0 ht, fun _ h1 h2 h3 =>
    Moving.equal_turns (γ := γ) (γ' := fun k => deriv (γ k)) ⟨hJ, fun k x => ((hγ k).differentiable one_ne_zero x).hasDerivAt, h0, ht, hsq, h1, h2⟩ h3⟩

/-! ## Remark 8: closed families -/

/-- **The turning number** of a closed curve with derivative `γ'` and period `L`: along one period the tangent turns by `τ` full turns (counted with sign, counter-clockwise positive). -/
def TurningNumber (γ' : ℝ → ℂ) (L : ℝ) (τ : ℤ) : Prop :=
  ∃ Θ : ℝ → ℝ, Continuous Θ ∧ (∀ x, IsAngle (Θ x) (γ' x)) ∧ ∀ x, Θ (x + L) = Θ x + 2 * Real.pi * τ

/-- **The square returns, corner `k` after `n k` rounds on its closed curve: the angle of its tangent has changed by `τ_k·n_k` full turns.** -/
theorem Moving.turns (M : Moving γ γ' J t θ) {L : Fin 4 → ℝ} {τ n : Fin 4 → ℤ} (hτ : ∀ k, TurningNumber (γ' k) (L k) (τ k)) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ J) (h₁ : s₁ ∈ J)
    (ret : ∀ k, t k s₁ = t k s₀ + n k * L k) (k : Fin 4) : θ k s₁ - θ k s₀ = 2 * Real.pi * (τ k * n k : ℤ) := by
  obtain ⟨Θ, c, a, p⟩ := hτ k
  have pz : ∀ (m : ℤ) x, Θ (x + m * L k) = Θ x + 2 * Real.pi * (τ k * m : ℤ) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ i ih => intro x; have := p (x + (i : ℤ) * L k); rw [ih] at this; push_cast at *; rw [show x + (i + 1) * L k = x + i * L k + L k by ring, this]; ring
    | pred i ih => intro x; have := p (x + (-(i : ℤ) - 1 : ℤ) * L k); rw [show x + ((-(i : ℤ) - 1 : ℤ) : ℝ) * L k + L k = x + ((-(i : ℤ) : ℤ) : ℝ) * L k by push_cast; ring, ih] at this; push_cast at *; linarith
  have n0 : ((‖γ' k (t k s₀)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (M.regular k _)).ne'
  have := Gap.AngleLift.lift_unique M.interval.isPreconnected (M.angle_cont k) (c.comp_continuousOn (M.cont k)) (fun x hx => by
    have n0 : ((‖γ' k (t k x)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (M.regular k _)).ne'
    exact mul_left_cancel₀ n0 ((M.angle x hx k).symm.trans (a (t k x)))) h₀ s₁ h₁
  simp only [Function.comp_apply] at this
  rw [ret k, pz] at this
  linarith

/-- **REMARK 8.** Corner `k` runs on its own closed regular curve `γ_k`, of turning number `τ_k` (derivative `γ' k` with period `L k`). The square returns to its place after corner `k` has gone round
its curve `n_k` times (with sign). If at no time three of the four rotated tangents are parallel, all the products `τ_k·n_k` are equal. -/
theorem Moving.corollary_B (M : Moving γ γ' J t θ) {L : Fin 4 → ℝ} {τ n : Fin 4 → ℤ} (hτ : ∀ k, TurningNumber (γ' k) (L k) (τ k)) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ J) (h₁ : s₁ ∈ J)
    (ret : ∀ k, t k s₁ = t k s₀ + n k * L k) (h3 : ∀ s ∈ J, ¬ ThreeParallel fun k => θ k s) (j k : Fin 4) : τ j * n j = τ k * n k := by
  have a := M.equal_turns h3 j k s₁ h₁ s₀ h₀
  have b := M.turns hτ h₀ h₁ ret j
  have c := M.turns hτ h₀ h₁ ret k
  rw [show θ j s₁ - θ k s₁ - (θ j s₀ - θ k s₀) = Real.pi * (2 * (τ j * n j - τ k * n k) : ℤ) by push_cast at *; linarith, abs_mul, abs_of_pos Real.pi_pos] at a
  have a' : |((2 * (τ j * n j - τ k * n k) : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have a'' : |2 * (τ j * n j - τ k * n k)| < 1 := by exact_mod_cast a'
  have := Int.abs_lt_one_iff.1 a''
  omega

/-- A continuous function that changes by `N·π` upwards passes at least `N` multiples of `π`, the end not counted. -/
lemma count_up {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {N : ℕ} (h : f b = f a + N * Real.pi) :
    ∃ S : Finset ℝ, S.card = N ∧ ∀ s ∈ S, s ∈ Ico a b ∧ Real.sin (f s) = 0 := by
  have pi := Real.pi_pos
  set m := ⌈f a / Real.pi⌉
  have m1 : f a ≤ m * Real.pi := (div_le_iff₀ pi).1 (Int.le_ceil _)
  have m2 : m * Real.pi < f a + Real.pi := by
    calc m * Real.pi < (f a / Real.pi + 1) * Real.pi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one _) pi
      _ = _ := by field_simp
  have ex : ∀ i : Fin N, ∃ s ∈ Ico a b, f s = (m + (i : ℕ) : ℤ) * Real.pi := fun i => by
    have i1 : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
    have i2 := mul_le_mul_of_nonneg_right i1 pi.le
    have lt : ((m + (i : ℕ) : ℤ) : ℝ) * Real.pi < f b := by push_cast; rw [h]; linarith
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc hab hf (show ((m + (i : ℕ) : ℤ) : ℝ) * Real.pi ∈ Icc (f a) (f b) from
      ⟨by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ)) pi.le], lt.le⟩)
    exact ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun q => by rw [q] at e; exact lt.ne e.symm⟩, e⟩
  choose g g1 g2 using ex
  have inj : Function.Injective g := fun i i' q => by
    have e := (g2 i).symm.trans ((congrArg f q).trans (g2 i'))
    have e' := mul_right_cancel₀ pi.ne' e
    have : (m + (i : ℕ) : ℤ) = m + (i' : ℕ) := by exact_mod_cast e'
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.map ⟨g, inj⟩, by simp, fun s hs => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hs
  exact ⟨g1 i, by simp only [Function.Embedding.coeFn_mk]; rw [g2 i]; exact Real.sin_int_mul_pi _⟩

/-- **Remark 8, the count.** From `s₀` to `s₁` (one moment `s₀`, `s₁` counted once) there are at least `2·|τ_j n_j − τ_k n_k|` moments at which the rotated tangents at the corners `j` and `k` are
parallel, and at each of them a third one is parallel to both. For Jordan curves of the same sense this is `2·|n_j − n_k|`. -/
theorem Moving.corollary_B_count (M : Moving γ γ' J t θ) {L : Fin 4 → ℝ} {τ n : Fin 4 → ℤ} (hτ : ∀ k, TurningNumber (γ' k) (L k) (τ k)) {s₀ s₁ : ℝ} (h01 : s₀ ≤ s₁) (h₀ : s₀ ∈ J) (h₁ : s₁ ∈ J)
    (ret : ∀ k, t k s₁ = t k s₀ + n k * L k) (j k : Fin 4) :
    ∃ S : Finset ℝ, S.card = 2 * (τ j * n j - τ k * n k).natAbs ∧ ∀ s ∈ S, s ∈ Ico s₀ s₁ ∧
      ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ a b, a ≠ l → b ≠ l → ∃ m : ℤ, (θ a s - (a : ℕ) * (Real.pi / 4)) - (θ b s - (b : ℕ) * (Real.pi / 4)) = m * Real.pi := by
  by_cases z : τ j * n j - τ k * n k = 0
  · exact ⟨∅, by simp [z], fun s hs => by simp at hs⟩
  have hjk : j ≠ k := fun e => z (by rw [e, sub_self])
  have sub := M.interval.out h₀ h₁
  -- the square is not at rest
  have mv : ∃ i, t i s₁ ≠ t i s₀ := by
    by_contra! c
    have q : ∀ i, τ i * n i = 0 := fun i => by
      have a := M.turns hτ h₀ h₁ ret i
      obtain ⟨Θ, -, -, p⟩ := hτ i
      have r : (n i : ℝ) * L i = 0 := by have := ret i; rw [c i] at this; linarith
      rcases mul_eq_zero.1 r with r | r
      · have : n i = 0 := by exact_mod_cast r
        rw [this, mul_zero]
      · have := p 0
        rw [r, add_zero] at this
        have : (τ i : ℝ) = 0 := by
          have : 2 * Real.pi * τ i = 0 := by linarith
          simpa [Real.pi_ne_zero] using this
        have : τ i = 0 := by exact_mod_cast this
        rw [this, zero_mul]
    exact z (by rw [q, q, sub_self])
  have mv' : ∀ s, ∃ y ∈ J, ∃ i, t i y ≠ t i s := fun s => by
    obtain ⟨i, hi⟩ := mv
    by_cases q : t i s₁ = t i s
    · exact ⟨s₀, h₀, i, fun e => hi (q.trans e.symm)⟩
    · exact ⟨s₁, h₁, i, q⟩
  have b := M.turns hτ h₀ h₁ ret
  have cont : ∀ a b, ContinuousOn (fun s => psi (fun k => θ k s) a - psi (fun k => θ k s) b) (Icc s₀ s₁) := fun a b =>
    ((((M.angle_cont a).sub continuousOn_const).sub ((M.angle_cont b).sub continuousOn_const))).mono sub
  have fin : ∀ s ∈ Ico s₀ s₁, Real.sin (psi (fun k => θ k s) j - psi (fun k => θ k s) k) = 0 →
      ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ a b, a ≠ l → b ≠ l → ∃ m : ℤ, (θ a s - (a : ℕ) * (Real.pi / 4)) - (θ b s - (b : ℕ) * (Real.pi / 4)) = m * Real.pi := fun s hs h => by
    obtain ⟨y, hy, hm⟩ := mv' s
    exact M.two_three (sub ⟨hs.1, hs.2.le⟩) hy hm hjk h
  rcases le_total 0 (τ j * n j - τ k * n k) with c | c
  · obtain ⟨S, h1, h2⟩ := count_up (N := 2 * (τ j * n j - τ k * n k).natAbs) h01 (cont j k) (by
      have e : (((τ j * n j - τ k * n k).natAbs : ℕ) : ℝ) = τ j * n j - τ k * n k := by rw [Nat.cast_natAbs, abs_of_nonneg c]; push_cast; ring
      have := b j; have := b k
      push_cast [e, psi] at *; rw [e]; linarith)
    exact ⟨S, h1, fun s hs => ⟨(h2 s hs).1, fin s (h2 s hs).1 (h2 s hs).2⟩⟩
  · obtain ⟨S, h1, h2⟩ := count_up (N := 2 * (τ j * n j - τ k * n k).natAbs) h01 (cont k j) (by
      have e : (((τ j * n j - τ k * n k).natAbs : ℕ) : ℝ) = -(τ j * n j - τ k * n k) := by rw [Nat.cast_natAbs, abs_of_nonpos c]; push_cast; ring
      have := b j; have := b k
      push_cast [e, psi] at *; rw [e]; linarith)
    exact ⟨S, h1, fun s hs => ⟨(h2 s hs).1, fin s (h2 s hs).1 (by rw [← neg_sub, Real.sin_neg, (h2 s hs).2, neg_zero])⟩⟩

/-- **Why four curves:** on **one** closed curve (crossings allowed) with a square of positive size the corners are at all times four different points, so no corner can overtake another, and they go round
equally often without any hypothesis on tangents. -/
theorem one_curve {γ : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (per : ∀ x, γ (x + L) = γ x) {J : Set ℝ} (hJ : J.OrdConnected) {t : Fin 4 → ℝ → ℝ} (ht : ∀ k, ContinuousOn (t k) J)
    (hsq : ∀ s ∈ J, IsSquare4 fun k => γ (t k s)) (pos : ∀ s ∈ J, γ (t 0 s) ≠ γ (t 1 s)) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ J) (h₁ : s₁ ∈ J) {n : Fin 4 → ℤ}
    (ret : ∀ k, t k s₁ = t k s₀ + n k * L) (j k : Fin 4) : n j = n k := by
  by_cases hjk : j = k
  · rw [hjk]
  have pi := Real.pi_pos
  have P : Function.Periodic γ L := per
  have ne : ∀ s ∈ J, γ (t j s) ≠ γ (t k s) := fun s hs e => by
    obtain ⟨T, V, h⟩ := (N_zero_iff _).1 ((N_zero_iff_square _).2 (hsq s hs))
    have h' : ∀ k, γ (t k s) = mot T V k := fun k => congrFun h k
    have : (Gap.Corners.z j - Gap.Corners.z k) * V = 0 := by
      have := (h' j).symm.trans (e.trans (h' k)); simp only [mot] at this; linear_combination this
    have v : V = 0 := (mul_eq_zero.1 this).resolve_left fun q => by
      have := Gap.ParW340.z_dist hjk; rw [q, norm_zero] at this; linarith
    exact pos s hs (by rw [h', h', v]; simp [mot])
  have := change_lt_pi hJ (f := fun s => (t j s - t k s) / L * Real.pi) ((((ht j).sub (ht k)).div_const _).mul_const _) (Or.inl fun s hs q => by
    obtain ⟨m, hm⟩ := (sin_zero_iff _).1 q
    have := mul_right_cancel₀ pi.ne' hm
    rw [div_eq_iff hL.ne'] at this
    exact ne s hs (by rw [show t j s = t k s + m * L by linarith]; exact P.int_mul m _)) s₁ h₁ s₀ h₀
  simp only [ret] at this
  rw [show (t j s₀ + n j * L - (t k s₀ + n k * L)) / L * Real.pi - (t j s₀ - t k s₀) / L * Real.pi = Real.pi * ((n j - n k : ℤ) : ℝ) by push_cast; field_simp; ring, abs_mul, abs_of_pos pi] at this
  have a' : |((n j - n k : ℤ) : ℝ)| < 1 := by nlinarith
  have := Int.abs_lt_one_iff.1 (show |n j - n k| < 1 by exact_mod_cast a')
  omega

/-! ### The count is sharp -/

lemma isAngle_mul {r θ : ℝ} (hr : 0 < r) {v : ℂ} (h : v = r * exp (θ * I)) : IsAngle θ v := by
  have : ‖v‖ = r := by rw [h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  unfold IsAngle; rw [this, h]

/-- The parameters: corner 0 rests, the others run once round in time `2π`. -/
noncomputable def exT (k : Fin 4) (s : ℝ) : ℝ := ![0, s, s, s] k
/-- The angles of the tangents. -/
noncomputable def exA (k : Fin 4) (s : ℝ) : ℝ := ![Real.pi / 2, s + Real.pi / 2, s + 3 * Real.pi / 4, s + Real.pi] k
/-- The factors of the derivatives, and their angles and lengths. -/
noncomputable def exF (k : Fin 4) : ℂ := ![I, I, (1 + I) * I, I * I] k
noncomputable def exB (k : Fin 4) : ℝ := ![Real.pi / 2, Real.pi / 2, 3 * Real.pi / 4, Real.pi] k

lemma exF_eq (k : Fin 4) : ∃ r : ℝ, 0 < r ∧ exF k = r * exp (exB k * I) := by
  have h2 : exp ((Real.pi / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  fin_cases k
  · exact ⟨1, one_pos, by show I = ((1 : ℝ) : ℂ) * exp ((Real.pi / 2 : ℝ) * I); rw [h2]; simp⟩
  · exact ⟨1, one_pos, by show I = ((1 : ℝ) : ℂ) * exp ((Real.pi / 2 : ℝ) * I); rw [h2]; simp⟩
  · refine ⟨√2, by positivity, ?_⟩
    have e : exp ((3 * Real.pi / 4 : ℝ) * I) = (√2 / 2 : ℝ) * (1 + I) * I := by
      rw [show ((3 * Real.pi / 4 : ℝ) : ℂ) * I = ((Real.pi / 4 : ℝ) : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_add, h2, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have q : ((√2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by rw [← ofReal_mul, show √2 * (√2 / 2) = 1 by nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)], ofReal_one]
    show (1 + I) * I = (√2 : ℝ) * exp ((3 * Real.pi / 4 : ℝ) * I)
    rw [e]; linear_combination (-(1 + I) * I) * q
  · exact ⟨1, one_pos, by simp [exF, exB]⟩

lemma ex_angle (k : Fin 4) (x : ℝ) : IsAngle (x + exB k) (exF k * exp (x * I)) := by
  obtain ⟨r, h, e⟩ := exF_eq k
  exact isAngle_mul h (by rw [e]; push_cast; rw [add_mul, exp_add]; ring)

/-- **The count `2·|n_j − n_k|` is sharp:** all four curves are circles of turning number 1; in the time from 0 to `2πN` corner 0 goes round 0 times and corner 1 goes round `N` times, and there are exactly
`2N` moments at which the rotated tangents at the corners 0 and 1 are parallel. -/
theorem count_sharp (N : ℕ) : (∀ k, TurningNumber (fun x => exF k * exp (x * I)) (2 * Real.pi) 1) ∧
    (∀ k, exT k (N * (2 * Real.pi)) = exT k 0 + ((![0, N, N, N] k : ℤ) : ℝ) * (2 * Real.pi)) ∧
    {s ∈ Ico 0 (N * (2 * Real.pi)) | ∃ m : ℤ, (exA 0 s - ((0 : Fin 4) : ℕ) * (Real.pi / 4)) - (exA 1 s - ((1 : Fin 4) : ℕ) * (Real.pi / 4)) = m * Real.pi}.ncard = 2 * N := by
  have pi := Real.pi_pos
  refine ⟨fun k => ⟨fun x => x + exB k, by fun_prop, ex_angle k, fun x => by push_cast; ring⟩, fun k => by fin_cases k <;> simp [exT], ?_⟩
  have e : {s ∈ Ico 0 (N * (2 * Real.pi)) | ∃ m : ℤ, (exA 0 s - ((0 : Fin 4) : ℕ) * (Real.pi / 4)) - (exA 1 s - ((1 : Fin 4) : ℕ) * (Real.pi / 4)) = m * Real.pi} =
      (fun i : ℕ => Real.pi / 4 + i * Real.pi) '' (Finset.range (2 * N) : Set ℕ) := by
    ext s
    have r : (exA 0 s - ((0 : Fin 4) : ℕ) * (Real.pi / 4)) - (exA 1 s - ((1 : Fin 4) : ℕ) * (Real.pi / 4)) = Real.pi / 4 - s := by simp [exA]; ring
    simp only [mem_ofPred_eq, r, mem_image, Finset.coe_range, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨⟨a, b⟩, m, hm⟩
      have m0 : m < 1 := by
        have : (m : ℝ) < 1 := by nlinarith
        exact_mod_cast this
      have m1 : -(2 * N : ℤ) < m := by
        have : (-(2 * N : ℤ) : ℝ) < m := by push_cast; nlinarith
        exact_mod_cast this
      refine ⟨(-m).toNat, by omega, ?_⟩
      have : (((-m).toNat : ℕ) : ℝ) = -m := by
        have : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [this]; linarith
    · rintro ⟨i, hi, rfl⟩
      have : (i : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hi
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) pi.le
      exact ⟨⟨by positivity, by nlinarith⟩, -i, by push_cast; ring⟩
  rw [e, ncard_image_of_injective _ fun i i' h => ?_]
  · simp
  · have h' : (i : ℝ) * Real.pi = i' * Real.pi := by simpa using h
    exact_mod_cast mul_right_cancel₀ pi.ne' h'

/-! ## Approximate squares -/

lemma N_sub (w w' : Fin 4 → ℂ) : N₁ (fun k => w k - w' k) = N₁ w - N₁ w' ∧ N₂ (fun k => w k - w' k) = N₂ w - N₂ w' := by
  constructor <;> simp only [N₁, N₂] <;> ring

lemma N_le {w : Fin 4 → ℂ} {c : ℝ} (h : ∀ k, ‖w k‖ ≤ c) : ‖N₁ w‖ ≤ c ∧ ‖N₂ w‖ ≤ c := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have i : ∀ x : ℂ, ‖I * x‖ = ‖x‖ := fun x => by simp
  constructor
  · rw [N₁, norm_div, show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
    linarith [norm_sub_le (w 0 - w 1 + w 2) (w 3), norm_add_le (w 0 - w 1) (w 2), norm_sub_le (w 0) (w 1)]
  · rw [N₂, norm_div, show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
    linarith [norm_sub_le (w 0 + I * w 1 - w 2) (I * w 3), norm_sub_le (w 0 + I * w 1) (w 2), norm_add_le (w 0) (I * w 1), i (w 1), i (w 3)]

/-- The motion of the four corners along four directions `e^{iθ_k}`, and how far it is from the motion of a square. -/
noncomputable def dirL (θ : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℂ × ℂ where
  toFun x := (N₁ fun k => x k * exp (θ k * I), N₂ fun k => x k * exp (θ k * I))
  map_add' x y := by ext1 <;> simp only [N₁, N₂, Pi.add_apply, ofReal_add, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by ext1 <;> simp only [N₁, N₂, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, real_smul] <;> ring

lemma harm_le_two (p : Fin 4 → ℝ) : |harm p| ≤ 2 := by
  have h : ∀ a b : ℝ, |Real.sin a * Real.sin b| ≤ 1 := fun a b => by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one a, Real.abs_sin_le_one b, abs_nonneg (Real.sin a), abs_nonneg (Real.sin b)]
  exact (abs_add_le _ _).trans (by linarith [h (p 0 - p 1) (p 2 - p 3), h (p 1 - p 2) (p 3 - p 0)])

end Gap.ParW341

