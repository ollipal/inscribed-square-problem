import Mathlib

/-!
# ParW474: functions with small second differences

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem B; compare Section 4 there.

`d2 g x h = g(x + h) + g(x - h) - 2g(x)`, `sl g x h` is the slope of the chord over `[x - h, x + h]`, `om a T = max (T^a) (T^{3/2})`, `0 < a ≤ 1/2`.

`bd_of_d2`: a continuous function that vanishes at both ends of an interval is bounded by its second differences. `holder_of_d2`: second differences `≤ ρ·ω(h)` give a Hölder bound.
`slope_change`: they also bound the difference of the slopes of neighbouring windows.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW474

/-- The second difference. -/
def d2 (g : ℝ → ℝ) (x h : ℝ) : ℝ := g (x + h) + g (x - h) - 2 * g x

/-- The slope over the window `[x - h, x + h]`. -/
noncomputable def sl (g : ℝ → ℝ) (x h : ℝ) : ℝ := (g (x + h) - g (x - h)) / (2 * h)

/-- The admitted growth: `T^a` for `T ≤ 1`, `T^{3/2}` for `T ≥ 1`. -/
noncomputable def om (a T : ℝ) : ℝ := max (T ^ a) (T ^ (3 / 2 : ℝ))

variable {a T : ℝ} {g p : ℝ → ℝ}

/-! ## The growth function -/

lemma om_ge (a T : ℝ) : T ^ a ≤ om a T := le_max_left _ _

lemma om_pos (hT : 0 < T) : 0 < om a T := (Real.rpow_pos_of_pos hT a).trans_le (om_ge a T)

lemma om_of_le (ha' : a ≤ 1 / 2) (hT : 0 < T) (h : T ≤ 1) : om a T = T ^ a :=
  max_eq_left (Real.rpow_le_rpow_of_exponent_ge hT h (by linarith))

lemma om_of_ge (ha' : a ≤ 1 / 2) (h : 1 ≤ T) : om a T = T ^ (3 / 2 : ℝ) :=
  max_eq_right (Real.rpow_le_rpow_of_exponent_le h (by linarith))

lemma om_mono (ha : 0 < a) {T' : ℝ} (hT : 0 ≤ T) (h : T ≤ T') : om a T ≤ om a T' :=
  max_le_max (Real.rpow_le_rpow hT h ha.le) (Real.rpow_le_rpow hT h (by norm_num))

lemma om_one : om a 1 = 1 := by simp [om]

lemma sq_om (h : 1 ≤ T) : ∃ s, 1 ≤ s ∧ s * s = T ∧ T ^ (3 / 2 : ℝ) = T * s := by
  refine ⟨Real.sqrt T, Real.one_le_sqrt.2 h, Real.mul_self_sqrt (by linarith), ?_⟩
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]

/-- `ω(T) ≥ T`. -/
lemma le_om (ha : 0 < a) (ha' : a ≤ 1 / 2) (hT : 0 < T) : T ≤ om a T := by
  rcases le_total T 1 with h | h
  · rw [om_of_le ha' hT h]
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hT h (by linarith)
  · obtain ⟨s, s1, e, e'⟩ := sq_om h
    rw [om_of_ge ha' h, e']; nlinarith

/-- `T ≤ (ω(T)/T)³`. -/
lemma le_cube (ha : 0 < a) (ha' : a ≤ 1 / 2) (hT : 0 < T) : T ≤ (om a T / T) ^ 3 := by
  have m1 : 1 ≤ om a T / T := (one_le_div hT).2 (le_om ha ha' hT)
  rcases le_total T 1 with h | h
  · exact h.trans (one_le_pow₀ m1)
  · obtain ⟨s, s1, e, e'⟩ := sq_om h
    rw [om_of_ge ha' h, e', mul_div_cancel_left₀ _ hT.ne', ← e]
    nlinarith [mul_nonneg (mul_self_nonneg s) (sub_nonneg.2 s1)]

/-! ## From second differences to a Hölder bound -/

/-- A continuous function that vanishes at both ends is bounded by its second differences. -/
lemma bd_of_d2 {q : ℝ → ℝ} {A B Λ : ℝ} (hAB : A ≤ B) (cq : ContinuousOn q (Icc A B)) (qA : q A = 0) (qB : q B = 0) (Λ0 : 0 ≤ Λ)
    (h : ∀ x h, 0 < h → A ≤ x - h → x + h ≤ B → |d2 q x h| ≤ Λ) : ∀ x ∈ Icc A B, |q x| ≤ Λ := by
  obtain ⟨z, hz, mz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hAB) cq.abs
  have mz : ∀ x ∈ Icc A B, |q x| ≤ |q z| := fun x hx => isMaxOn_iff.1 mz x hx
  suffices |q z| ≤ Λ from fun x hx => (mz x hx).trans this
  rcases le_total (B - z) (z - A) with l | l
  · rcases hz.2.eq_or_lt with e | e
    · rw [e, qB, abs_zero]; exact Λ0
    · have d := h z (B - z) (by linarith) (by linarith) (by linarith)
      have w := mz (z - (B - z)) ⟨by linarith, by linarith⟩
      rw [d2, show z + (B - z) = B by ring, qB] at d
      have := abs_sub_abs_le_abs_sub (2 * q z) (q (z - (B - z)))
      rw [abs_mul, abs_two, abs_sub_comm (2 * q z), show q (z - (B - z)) - 2 * q z = 0 + q (z - (B - z)) - 2 * q z by ring] at this
      linarith
  · rcases hz.1.eq_or_lt with e | e
    · rw [← e, qA, abs_zero]; exact Λ0
    · have d := h z (z - A) (by linarith) (by linarith) (by linarith)
      have w := mz (z + (z - A)) ⟨by linarith, by linarith⟩
      rw [d2, show z - (z - A) = A by ring, qA] at d
      have := abs_sub_abs_le_abs_sub (2 * q z) (q (z + (z - A)))
      rw [abs_mul, abs_two, abs_sub_comm (2 * q z), show q (z + (z - A)) - 2 * q z = q (z + (z - A)) + 0 - 2 * q z by ring] at this
      linarith

/-- The constant. -/
noncomputable def CH (a T : ℝ) : ℝ := 4 * (1 + T) * om a T

lemma CH_ge (ha : 0 < a) (hT : 1 ≤ T) : 2 ≤ CH a T := by
  have : 1 ≤ om a T := om_one (a := a) ▸ om_mono ha zero_le_one hT
  unfold CH; nlinarith

/-- **Hölder bound**: `p(1) = p(-1)`, second differences `≤ ρ·ω(h)` on `[-T, T]` ⟹ `p` is Hölder there with constant `C(T)·ρ`. -/
theorem holder_of_d2 (ha : 0 < a) (ha' : a ≤ 1 / 2) (hT : 1 ≤ T) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (cp : ContinuousOn p (Icc (-T) T)) (h1 : p 1 = p (-1))
    (hd : ∀ x h, 0 < h → -T ≤ x - h → x + h ≤ T → |d2 p x h| ≤ ρ * om a h) : ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, |p x - p y| ≤ CH a T * ρ * |x - y| ^ a := by
  have T0 : 0 < T := by linarith
  have oT : 1 ≤ om a T := om_one (a := a) ▸ om_mono ha zero_le_one hT
  set Λ := ρ * om a T
  have Λ0 : 0 ≤ Λ := mul_nonneg ρ0 (by linarith)
  let μ := (p T - p (-T)) / (2 * T)
  let q : ℝ → ℝ := fun x => p x - p (-T) - μ * (x + T)
  have hq : ∀ x ∈ Icc (-T) T, |q x| ≤ Λ := by
    refine bd_of_d2 (by linarith) ((cp.sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop))) (by simp [q]) (by simp only [q, μ]; field_simp; ring) Λ0 fun x h h0 l r => ?_
    have : d2 q x h = d2 p x h := by simp only [d2, q]; ring
    rw [this]
    exact (hd x h h0 l r).trans (mul_le_mul_of_nonneg_left (om_mono ha h0.le (by linarith)) ρ0)
  have hμ : |μ| ≤ Λ := by
    have a1 := abs_le.1 (hq 1 ⟨by linarith, hT⟩); have a2 := abs_le.1 (hq (-1) ⟨by linarith, by linarith⟩)
    simp only [q] at a1 a2; rw [h1] at a1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have osc : ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, |p x - p y| ≤ 2 * Λ * (1 + T) := fun x hx y hy => by
    have e : p x - p y = q x - q y + μ * (x - y) := by simp only [q]; ring
    have d : |x - y| ≤ 2 * T := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    calc |p x - p y| ≤ |q x - q y| + |μ * (x - y)| := by rw [e]; exact abs_add_le _ _
      _ ≤ (|q x| + |q y|) + |μ| * |x - y| := by rw [abs_mul]; gcongr; exact abs_sub _ _
      _ ≤ (Λ + Λ) + Λ * (2 * T) := by gcongr <;> [exact hq x hx; exact hq y hy]
      _ = _ := by ring
  set C := CH a T * ρ
  have C1 : C = 2 * (2 * Λ * (1 + T)) := by simp only [C, CH, Λ]; ring
  have C2 : 2 * ρ ≤ C := mul_le_mul_of_nonneg_right (CH_ge ha hT) ρ0
  have key : ∀ k : ℕ, ∀ x h, 0 < h → 1 / 2 ≤ h * 2 ^ k → -T ≤ x → x + h ≤ T → |p (x + h) - p x| ≤ C * h ^ a := by
    have big : ∀ x h, 1 / 2 ≤ h → -T ≤ x → x + h ≤ T → |p (x + h) - p x| ≤ C * h ^ a := fun x h hh l r => by
      have : 1 / 2 ≤ h ^ a := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hh ha.le
      have o := osc (x + h) ⟨by linarith, r⟩ x ⟨l, by linarith⟩
      have D0 : 0 ≤ 2 * Λ * (1 + T) := by positivity
      rw [C1]; nlinarith
    intro k
    induction k with
    | zero => intro x h h0 hh l r; exact big x h (by simpa using hh) l r
    | succ k ih =>
      intro x h h0 hh l r
      rcases le_or_gt (1 / 2) h with b | b
      · exact big x h b l r
      have hh' : 1 / 2 ≤ (2 * h) * 2 ^ k := by rw [pow_succ] at hh; linarith
      have h20 : (0 : ℝ) < 2 * h := by linarith
      have ha0 : 0 < h ^ a := Real.rpow_pos_of_pos h0 a
      have tw : (2 * h) ^ a ≤ 3 / 2 * h ^ a := by
        rw [Real.mul_rpow zero_le_two h0.le]
        gcongr
        calc (2 : ℝ) ^ a ≤ 2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two ha'
          _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
          _ ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have C0 : 0 ≤ C := by linarith
      have fin : ∀ N D E : ℝ, 2 * N = D - E → |D| ≤ C * (2 * h) ^ a → |E| ≤ ρ * om a h → |N| ≤ C * h ^ a := fun N D E e hD hE => by
        rw [om_of_le ha' h0 (by linarith)] at hE
        have : 2 * |N| ≤ |D| + |E| := by
          calc 2 * |N| = |2 * N| := by rw [abs_mul, abs_two]
            _ ≤ _ := by rw [e]; exact abs_sub _ _
        have := mul_le_mul_of_nonneg_left tw C0
        nlinarith
      rcases le_or_gt (x + 2 * h) T with c | c
      · refine fin _ (p (x + 2 * h) - p x) (d2 p (x + h) h) ?_ (ih x (2 * h) h20 hh' l c) (hd _ h h0 (by linarith) (by linarith))
        rw [d2, show x + h + h = x + 2 * h by ring, show x + h - h = x by ring]; ring
      · refine fin _ (p (x - h + 2 * h) - p (x - h)) (-d2 p x h) ?_ (ih (x - h) (2 * h) h20 hh' (by linarith) (by linarith)) (by rw [abs_neg]; exact hd _ h h0 (by linarith) (by linarith))
        rw [d2, show x - h + 2 * h = x + h by ring]; ring
  have key' : ∀ x y, x < y → -T ≤ x → y ≤ T → |p y - p x| ≤ C * |y - x| ^ a := fun x y l hx hy => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 2 / (y - x)) (one_lt_two : (1 : ℝ) < 2)
    have p0 : 0 < y - x := sub_pos.2 l
    have := key k x (y - x) p0 (by rw [div_lt_iff₀ p0] at hk; linarith) hx (by linarith)
    rw [show x + (y - x) = y by ring] at this
    rw [show |y - x| = y - x from abs_of_pos p0]; exact this
  intro x hx y hy
  rcases lt_trichotomy x y with l | l | l
  · rw [abs_sub_comm, abs_sub_comm x]; exact key' x y l hx.1 hy.2
  · rw [l]; simp [Real.zero_rpow ha.ne']
  · exact key' y x l hy.1 hx.2

/-! ## The slopes of neighbouring windows -/

/-- **Change of slope** inside a window of `S` times the size. -/
theorem slope_change (ha : 0 < a) (ha' : a ≤ 1 / 2) {S x t ρ : ℝ} (hS : 1 ≤ S) (t0 : 0 < t) (ρ0 : 0 ≤ ρ) (cg : ContinuousOn g (Icc (x - S * t) (x + S * t)))
    (hd : ∀ x' h, 0 < h → x - S * t ≤ x' - h → x' + h ≤ x + S * t → |d2 g x' h| ≤ ρ * t * om a (h / t))
    {x' t' : ℝ} (t0' : 0 < t') (l : x - S * t ≤ x' - t') (r : x' + t' ≤ x + S * t) :
    |sl g x' t' - sl g x t| ≤ CH a S * ρ * (om a (t' / t) / (t' / t)) := by
  let p : ℝ → ℝ := fun ξ => (g (x + t * ξ) - sl g x t * t * ξ) / t
  have st : S * t = t * S := mul_comm _ _
  have cp : ContinuousOn p (Icc (-S) S) := by
    refine ((cg.comp (f := fun ξ => x + t * ξ) (Continuous.continuousOn (by fun_prop)) fun ξ hξ => ⟨?_, ?_⟩).sub (Continuous.continuousOn (by fun_prop))).div_const t
    · nlinarith [mul_le_mul_of_nonneg_left hξ.1 t0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hξ.2 t0.le]
  have h1 : p 1 = p (-1) := by
    simp only [p, sl]; rw [show x + t * 1 = x + t by ring, show x + t * -1 = x - t by ring]; field_simp; ring
  have H := holder_of_d2 ha ha' hS ρ0 cp h1 (fun ξ h h0 l' r' => by
    have e : d2 p ξ h = d2 g (x + t * ξ) (t * h) / t := by
      simp only [d2, p]; rw [show x + t * (ξ + h) = x + t * ξ + t * h by ring, show x + t * (ξ - h) = x + t * ξ - t * h by ring]; field_simp; ring
    have := hd (x + t * ξ) (t * h) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left l' t0.le]) (by nlinarith [mul_le_mul_of_nonneg_left r' t0.le])
    rw [e, abs_div, abs_of_pos t0, div_le_iff₀ t0]
    rw [mul_div_cancel_left₀ _ t0.ne'] at this
    linarith)
  let T' := t' / t
  have T0 : 0 < T' := by positivity
  have e1 : t * T' = t' := by simp only [T']; field_simp
  let ξ := (x' - x) / t
  have e2 : t * ξ = x' - x := by simp only [ξ]; field_simp
  have m1 : ξ + T' ∈ Icc (-S) S := ⟨le_of_mul_le_mul_left (by linarith) t0, le_of_mul_le_mul_left (by linarith) t0⟩
  have m2 : ξ - T' ∈ Icc (-S) S := ⟨le_of_mul_le_mul_left (by linarith) t0, le_of_mul_le_mul_left (by linarith) t0⟩
  have H := H _ m1 _ m2
  have e3 : p (ξ + T') - p (ξ - T') = 2 * T' * (sl g x' t' - sl g x t) := by
    have k : sl g x' t' * (2 * t') = g (x' + t') - g (x' - t') := by unfold sl; field_simp
    simp only [p]
    rw [show x + t * (ξ + T') = x' + t' by linarith, show x + t * (ξ - T') = x' - t' by linarith]
    rw [← e1] at k ⊢
    field_simp
    linear_combination -k
  rw [e3, abs_mul, abs_of_pos (by positivity : 0 < 2 * T'), show ξ + T' - (ξ - T') = 2 * T' by ring, abs_of_pos (by positivity : 0 < 2 * T')] at H
  have tw : (2 * T') ^ a ≤ 2 * om a T' := by
    rw [Real.mul_rpow zero_le_two T0.le]
    have : (2 : ℝ) ^ a ≤ 2 := by
      calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul this (om_ge a T') (Real.rpow_nonneg T0.le a) zero_le_two
  have C0 : 0 ≤ CH a S * ρ := mul_nonneg (by linarith [CH_ge ha hS]) ρ0
  have := H.trans (mul_le_mul_of_nonneg_left tw C0)
  show _ ≤ CH a S * ρ * (om a T' / T')
  rw [← mul_div_assoc, le_div_iff₀ T0]
  linarith

end Gap.ParW474
