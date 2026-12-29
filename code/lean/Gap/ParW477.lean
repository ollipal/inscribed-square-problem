import Mathlib
import Gap.ParW473
import Gap.ParW474
import Gap.ParW476

/-!
# ParW477: a Hölder function without essential square is Lipschitz inside

Paper: "Homothets and translates of a Hölder curve without stable squares", for Theorem B. The proof differs from the one in Section 4 there.

The roughness of a window is `r = |Δ²_t g(x)|/t`. By `ParW476.key` a window with large `r` has in its surroundings a window that is rougher by a fixed factor; since `g` is Hölder, such a chain stops.
* **`zyg`**: `|Δ²_t g(x)| ≤ K·t` for centres `x` at a fixed distance from the ends.
* **`slope_bd`**: the slopes of the windows are bounded as well, as long as the window is far enough from the ends in comparison with its roughness.
* **`lip`**: `g` is Lipschitz on each `[A', B'] ⊂ (A, B)`.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW477
open Gap.ParW470 Gap.ParW471 Gap.ParW473 Gap.ParW474 Gap.ParW475 Gap.ParW476

variable {g : ℝ → ℝ} {C : Set ℝ} {a A B H : ℝ}

/-! ## The roughness is bounded -/

/-- **Zygmund bound**: without essential square, `|Δ²_t g(x)| ≤ K·t` for centres `x` at distance `≥ d` from the ends. -/
theorem zyg (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (nE : ¬ EssT g (Icc A B) C)
    {d : ℝ} (d0 : 0 < d) : ∃ K, 0 < K ∧ ∀ x t, 0 < t → A + d ≤ x → x + d ≤ B → A ≤ x - t → x + t ≤ B → |d2 g x t| ≤ K * t := by
  obtain ⟨S, R, τ, S1, R0, τ0, hk⟩ := key ha ha' hg hc hC nE
  set H₂ := 2 * max H 0 + 1
  have H20 : 0 < H₂ := by have := le_max_right H 0; simp only [H₂]; linarith
  set D := 2 * S * H₂
  have D0 : 0 < D := by positivity
  set K := R + H₂ + H₂ / τ + D / d
  have q1 : 0 < H₂ / τ := by positivity
  have q2 : 0 < D / d := by positivity
  have K0 : 0 < K := by positivity
  have hb : ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → |d2 g x t| ≤ H₂ * t ^ a := fun x t t0 l r => by
    refine (hg.d2_le t0 l r).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg t0.le a))
    have := le_max_left H 0; simp only [H₂]; linarith
  have claim : ∀ m : ℕ, ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → K * t < |d2 g x t| → A + D * (t / |d2 g x t|) ≤ x → x + D * (t / |d2 g x t|) ≤ B →
      H₂ * t ^ a < 2 ^ m * |d2 g x t| → False := by
    intro m
    induction m with
    | zero => intro x t t0 l r _ _ _ h; rw [pow_zero, one_mul] at h; exact absurd (hb x t t0 l r) (not_le.2 h)
    | succ m ih =>
      intro x t t0 l r rough dl dr h
      set e := |d2 g x t|
      have e0 : 0 < e := (by positivity : 0 < K * t).trans rough
      have t1 : t < 1 := by
        by_contra k; push Not at k
        have : t ^ a ≤ t := by
          calc t ^ a ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le k (by linarith)
            _ = t := Real.rpow_one t
        have := mul_le_mul_of_nonneg_left this H20.le
        have : H₂ * t ≤ K * t := by gcongr; simp only [K]; linarith
        linarith [hb x t t0 l r]
      have eH : e ≤ H₂ := (hb x t t0 l r).trans (by have := Real.rpow_le_one t0.le t1.le ha.le; nlinarith)
      set y := t / e
      have y0 : 0 < y := by positivity
      have ty : t ≤ H₂ * y := by simp only [y]; rw [← mul_div_assoc, le_div_iff₀ e0]; nlinarith
      have Ky : K * y < 1 := by simp only [y]; rw [← mul_div_assoc, div_lt_one e0]; exact rough
      have Sy : S * t ≤ D * y / 2 := by simp only [D]; nlinarith
      have tτ : t ≤ τ := by
        have : H₂ / τ * y ≤ 1 := (mul_le_mul_of_nonneg_right (by simp only [K]; linarith) y0.le).trans Ky.le
        have : H₂ * y ≤ τ := by rw [div_mul_eq_mul_div, div_le_one τ0] at this; exact this
        linarith
      have Dy : 0 < D * y := by positivity
      by_cases G : ∀ x' h, 0 < h → x - S * t ≤ x' - h → x' + h ≤ x + S * t → |d2 g x' h| ≤ 4 * om a (h / t) * |d2 g x t|
      · have := (hk x t t0 tτ (by linarith) (by linarith) (abs_pos.1 e0) G).1
        have : R * t ≤ K * t := by gcongr; simp only [K]; linarith
        linarith
      · push Not at G
        obtain ⟨x', t', t0', l', r', viol⟩ := G
        set T := t' / t
        have T0 : 0 < T := by positivity
        have tT : t' = T * t := by simp only [T]; field_simp
        have o1 := le_om ha ha' T0
        have o0 := om_pos (a := a) T0
        set e' := |d2 g x' t'|
        have viol : 4 * om a T * e < e' := viol
        have e0' : 0 < e' := (by positivity : 0 < 4 * om a T * e).trans viol
        have y' : t' / e' ≤ y / 4 := by
          rw [div_le_iff₀ e0', tT]
          have : y * e = t := by simp only [y]; field_simp
          calc T * t ≤ om a T * t := by gcongr
            _ = y / 4 * (4 * om a T * e) := by rw [← this]; ring
            _ ≤ _ := by gcongr
        have y0' : 0 < t' / e' := by positivity
        refine ih x' t' t0' (by linarith) (by linarith) ?_ ?_ ?_ ?_
        · have : K * (t' / e') < 1 := (mul_le_mul_of_nonneg_left (y'.trans (by linarith)) K0.le).trans_lt Ky
          rwa [← mul_div_assoc, div_lt_one e0'] at this
        · have := mul_le_mul_of_nonneg_left y' D0.le
          show A + D * (t' / e') ≤ x'; linarith
        · have := mul_le_mul_of_nonneg_left y' D0.le
          show x' + D * (t' / e') ≤ B; linarith
        · have Ta : 0 < T ^ a := Real.rpow_pos_of_pos T0 a
          have p2 : (0 : ℝ) < 2 ^ m := by positivity
          rw [show t' ^ a = T ^ a * t ^ a by rw [tT, Real.mul_rpow T0.le t0.le]]
          have h : H₂ * t ^ a < 2 ^ m * 2 * e := by rw [← pow_succ]; exact h
          have k1 := mul_lt_mul_of_pos_left h Ta
          have k2 : 4 * T ^ a * e ≤ 4 * om a T * e := by gcongr; exact om_ge a T
          have k3 := mul_lt_mul_of_pos_left (k2.trans_lt viol) p2
          have : 0 < T ^ a * (2 ^ m * 2 * e) := by positivity
          calc H₂ * (T ^ a * t ^ a) = T ^ a * (H₂ * t ^ a) := by ring
            _ < T ^ a * (2 ^ m * 2 * e) := k1
            _ ≤ 2 ^ m * (4 * T ^ a * e) := by linarith
            _ < _ := k3
  refine ⟨K, K0, fun x t t0 l r l' r' => ?_⟩
  by_contra k; push Not at k
  have e0 : 0 < |d2 g x t| := (by positivity : 0 < K * t).trans k
  have Dd : D * (t / |d2 g x t|) ≤ d := by
    have : D / d * t ≤ |d2 g x t| := (mul_le_mul_of_nonneg_right (by simp only [K]; linarith) t0.le).trans k.le
    rw [← mul_div_assoc, div_le_iff₀ e0]
    rw [div_mul_eq_mul_div, div_le_iff₀ d0] at this; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (H₂ * t ^ a / |d2 g x t|) (one_lt_two : (1 : ℝ) < 2)
  exact claim m x t t0 l' r' k (by linarith) (by linarith) ((div_lt_iff₀ e0).1 hm)

/-! ## The slope is bounded, except in very smooth windows -/

/-- **Bounded slopes**: with a Zygmund bound, `|slope| ≤ N` on every window `(x, t)` with `D·t·(t/|Δ²|)³ ≤` distance of `x` from the ends. -/
theorem slope_bd (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (nE : ¬ EssT g (Icc A B) C)
    {K : ℝ} (K0 : 0 < K) (hK : ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → |d2 g x t| ≤ K * t) :
    ∃ N D, 0 < N ∧ 0 < D ∧ ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → d2 g x t ≠ 0 → A + D * (t * (t / |d2 g x t|) ^ 3) ≤ x → x + D * (t * (t / |d2 g x t|) ^ 3) ≤ B → |sl g x t| ≤ N := by
  obtain ⟨S, R, τ, S1, R0, τ0, hk⟩ := key ha ha' hg hc hC nE
  have CS := CH_ge ha S1
  set L := 4 * CH a S
  have L0 : 0 < L := by simp only [L]; linarith
  set D := (2 * S + |B - A| / τ) * K ^ 3
  have D0 : 0 < D := by positivity
  set N := (R + L) * K
  have claim : ∀ m : ℕ, ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → d2 g x t ≠ 0 → A + D * (t * (t / |d2 g x t|) ^ 3) ≤ x → x + D * (t * (t / |d2 g x t|) ^ 3) ≤ B →
      K * t < 2 ^ m * |d2 g x t| → |sl g x t| + L * (|d2 g x t| / t) ≤ N := by
    intro m
    induction m with
    | zero => intro x t t0 l r _ _ _ h; rw [pow_zero, one_mul] at h; exact absurd (hK x t t0 l r) (not_le.2 h)
    | succ m ih =>
      intro x t t0 l r ne dl dr h
      have e0 : 0 < |d2 g x t| := abs_pos.2 ne
      set e := |d2 g x t|
      set y := t / e
      have y0 : 0 < y := by positivity
      have ye : y * e = t := by simp only [y]; field_simp
      have Ky : 1 ≤ K * y := by simp only [y]; rw [← mul_div_assoc, one_le_div e0]; exact hK x t t0 l r
      have Ky3 : 1 ≤ K ^ 3 * y ^ 3 := by rw [← mul_pow]; exact one_le_pow₀ Ky
      set Y := D * (t * y ^ 3)
      have Y1 : (2 * S + |B - A| / τ) * t ≤ Y := by
        calc (2 * S + |B - A| / τ) * t ≤ (2 * S + |B - A| / τ) * t * (K ^ 3 * y ^ 3) := le_mul_of_one_le_right (by positivity) Ky3
          _ = Y := by simp only [Y, D]; ring
      have Y2 : S * t ≤ Y / 2 := by have : 0 ≤ |B - A| / τ * t := by positivity
                                    linarith
      have tτ : t ≤ τ := by
        have k1 : |B - A| / τ * t ≤ |B - A| / 2 := by
          have : 0 ≤ S * t := by positivity
          have : 0 < Y := by positivity
          have := le_abs_self (B - A); linarith
        have k2 : 0 < |B - A| := abs_pos.2 (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ τ0] at k1
        have : |B - A| * t ≤ |B - A| * τ := by nlinarith
        exact le_of_mul_le_mul_left this k2
      have lS : A ≤ x - S * t := by have : 0 < Y := by positivity
                                    linarith
      have rS : x + S * t ≤ B := by have : 0 < Y := by positivity
                                    linarith
      by_cases G : ∀ x' h, 0 < h → x - S * t ≤ x' - h → x' + h ≤ x + S * t → |d2 g x' h| ≤ 4 * om a (h / t) * |d2 g x t|
      · have k1 := (hk x t t0 tτ lS rS ne G).2
        have k2 : e / t ≤ K := (div_le_iff₀ t0).2 (hK x t t0 l r)
        have k3 : |sl g x t| ≤ R * K := by
          refine le_of_mul_le_mul_right (k1.trans ?_) t0
          have := mul_le_mul_of_nonneg_left (hK x t t0 l r) R0.le; linarith
        have := mul_le_mul_of_nonneg_left k2 L0.le
        simp only [N]; linarith
      · push Not at G
        obtain ⟨x₁, h₁, h0₁, l₁, r₁, viol⟩ := G
        let V : Set ℝ := {z | ∃ x' h, 0 < h ∧ x - S * t ≤ x' - h ∧ x' + h ≤ x + S * t ∧ z = |d2 g x' h| / (t * om a (h / t))}
        have bV : BddAbove V := ⟨K, by
          rintro z ⟨x', h, h0, l', r', rfl⟩
          have T0 : 0 < h / t := by positivity
          have o0 := om_pos (a := a) T0
          rw [div_le_iff₀ (by positivity)]
          refine (hK x' h h0 (by linarith) (by linarith)).trans ?_
          have := mul_le_mul_of_nonneg_left (le_om ha ha' T0) t0.le
          rw [mul_div_cancel₀ _ t0.ne'] at this
          gcongr⟩
        have mV : |d2 g x₁ h₁| / (t * om a (h₁ / t)) ∈ V := ⟨x₁, h₁, h0₁, l₁, r₁, rfl⟩
        set ρ := sSup V
        have ρ4 : 4 * (e / t) < ρ := by
          refine lt_of_lt_of_le ?_ (le_csSup bV mV)
          have o0 := om_pos (a := a) (show 0 < h₁ / t by positivity)
          rw [lt_div_iff₀ (by positivity)]
          refine lt_of_eq_of_lt ?_ viol
          show 4 * (e / t) * (t * om a (h₁ / t)) = 4 * om a (h₁ / t) * e
          field_simp
        have r0 : 0 < e / t := by positivity
        have ρ0 : 0 < ρ := by linarith
        obtain ⟨z, ⟨x', t', t0', l', r', rfl⟩, hz⟩ := exists_lt_of_lt_csSup ⟨_, mV⟩ (show ρ / 2 < sSup V by linarith)
        have change := slope_change ha ha' S1 t0 ρ0.le ((hg.cont ha).mono (Icc_subset_Icc lS rS)) (fun x' h h0 l r => by
          have o0 := om_pos (a := a) (show 0 < h / t by positivity)
          have := le_csSup bV (show |d2 g x' h| / (t * om a (h / t)) ∈ V from ⟨x', h, h0, l, r, rfl⟩)
          rw [div_le_iff₀ (by positivity)] at this
          exact this.trans (le_of_eq (by ring))) t0' l' r'
        set T := t' / t
        have T0 : 0 < T := by positivity
        have tT : t' = T * t := by simp only [T]; field_simp
        have o0 := om_pos (a := a) T0
        set μ := om a T / T
        have μ0 : 0 < μ := by positivity
        have μ1 : 1 ≤ μ := (one_le_div T0).2 (le_om ha ha' T0)
        have μT : μ * T = om a T := by simp only [μ]; field_simp
        set e' := |d2 g x' t'|
        have hz : ρ / 2 * μ < e' / t' := by
          rw [lt_div_iff₀ (by positivity)] at hz
          rw [lt_div_iff₀ t0', tT]
          calc ρ / 2 * μ * (T * t) = ρ / 2 * (t * (μ * T)) := by ring
            _ < e' := by rw [μT]; exact hz
        have r2 : 2 * μ * (e / t) < e' / t' := by
          refine lt_trans ?_ hz
          have := mul_lt_mul_of_pos_right ρ4 μ0; linarith
        have r3 : 2 * (e / t) < e' / t' := by
          refine lt_of_le_of_lt ?_ r2
          have := mul_le_mul_of_nonneg_right μ1 r0.le; linarith
        have e0' : 0 < e' := by
          have : 0 < e' / t' := by linarith
          exact (div_pos_iff_of_pos_right t0').1 this
        have y2 : t' / e' ≤ y / (2 * μ) := by
          rw [show t' / e' = (e' / t')⁻¹ by rw [inv_div], show y / (2 * μ) = (2 * μ * (e / t))⁻¹ by simp only [y]; field_simp]
          exact inv_anti₀ (by positivity) r2.le
        have dY : D * (t' * (t' / e') ^ 3) ≤ Y / 8 := by
          have k1 : (t' / e') ^ 3 ≤ (y / (2 * μ)) ^ 3 := pow_le_pow_left₀ (by positivity) y2 3
          have k2 : T ≤ μ ^ 3 := le_cube ha ha' T0
          calc D * (t' * (t' / e') ^ 3) ≤ D * (t' * (y / (2 * μ)) ^ 3) := by gcongr
            _ = D * (t * y ^ 3) / 8 * (T / μ ^ 3) := by rw [tT]; field_simp; norm_num
            _ ≤ D * (t * y ^ 3) / 8 * 1 := by gcongr; exact (div_le_one (by positivity)).2 k2
            _ = Y / 8 := mul_one _
        have Yp : 0 < Y := by positivity
        have IH := ih x' t' t0' (by linarith) (by linarith) (abs_pos.1 e0') (by linarith) (by linarith) (by
          have k1 : K < 2 ^ m * (2 * (e / t)) := by
            have : K < 2 ^ m * 2 * e / t := by rw [lt_div_iff₀ t0, ← pow_succ]; exact h
            exact this.trans_eq (by ring)
          have k2 : K < 2 ^ m * (e' / t') := k1.trans (mul_lt_mul_of_pos_left r3 (by positivity))
          have := mul_lt_mul_of_pos_right k2 t0'
          rwa [mul_assoc, div_mul_cancel₀ _ t0'.ne'] at this)
        have ch2 : |sl g x' t' - sl g x t| ≤ L / 2 * (e' / t') := by
          refine change.trans ?_
          calc CH a S * ρ * μ = 2 * CH a S * (ρ / 2 * μ) := by ring
            _ ≤ 2 * CH a S * (e' / t') := by gcongr
            _ = _ := by simp only [L]; ring
        have s1 := abs_sub_abs_le_abs_sub (sl g x t) (sl g x' t')
        rw [abs_sub_comm] at s1
        have s2 := mul_lt_mul_of_pos_left r3 L0
        have IH : |sl g x' t'| + L * (e' / t') ≤ N := IH
        linarith
  refine ⟨N, D, by positivity, D0, fun x t t0 l r ne dl dr => ?_⟩
  have e0 : 0 < |d2 g x t| := abs_pos.2 ne
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K * t / |d2 g x t|) (one_lt_two : (1 : ℝ) < 2)
  have := claim m x t t0 l r ne dl dr ((div_lt_iff₀ e0).1 hm)
  have : 0 ≤ L * (|d2 g x t| / t) := by positivity
  linarith

/-! ## Lipschitz -/

/-- **Lipschitz bound** on `[A', B']`, `A < A' < B' < B`. -/
theorem lip (ha : 0 < a) (ha' : a ≤ 1 / 2) (hg : Hol g H a A B) {c c₀ : ℝ} (hc : 0 < c₀) (hC : ∀ r, |r - c| < c₀ → r ∈ C) (nE : ¬ EssT g (Icc A B) C)
    {K : ℝ} (K0 : 0 < K) (hK : ∀ x t, 0 < t → A ≤ x - t → x + t ≤ B → |d2 g x t| ≤ K * t) {A' B' : ℝ} (hA : A < A') (hAB : A' < B') (hB : B' < B) :
    ∃ N, 0 < N ∧ ∀ u ∈ Icc A' B', ∀ v ∈ Icc A' B', |g v - g u| ≤ N * |v - u| := by
  obtain ⟨N₀, D, N0, D0, hN⟩ := slope_bd ha ha' hg hc hC nE K0 hK
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc A B)).exists_bound_of_continuousOn (hg.cont ha)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM A' ⟨hA.le, by linarith⟩)
  set d := min (A' - A) (B - B')
  have d0 : 0 < d := lt_min (by linarith) (by linarith)
  set G := (D / d) ^ (1 / 3 : ℝ)
  have G0 : 0 < G := by positivity
  set ℓ := (B' - A') / 8
  have ℓ0 : 0 < ℓ := by simp only [ℓ]; linarith
  set N₁ := N₀ + K + M / ℓ
  have M' : 0 ≤ M / ℓ := by positivity
  let s : ℝ → ℝ := fun t => t ^ (1 / 3 : ℝ)
  have s0 : ∀ t, 0 < t → 0 < s t := fun t h => Real.rpow_pos_of_pos h _
  have s2 : ∀ t, 0 < t → 5 / 4 * s t ≤ s (2 * t) := fun t h => by
    simp only [s]; rw [Real.mul_rpow zero_le_two h.le]
    gcongr
    calc (5 / 4 : ℝ) = ((5 / 4) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  have s2' : ∀ t, 0 < t → s (2 * t) ≤ 2 * s t := fun t h => by
    simp only [s]; rw [Real.mul_rpow zero_le_two h.le]
    gcongr
    calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  set Z := N₁ + 4 * G * s (B' - A')
  have sm : ∀ t, 0 < t → t ≤ B' - A' → s t ≤ s (B' - A') := fun t h h' => Real.rpow_le_rpow h.le h' (by norm_num)
  have par : ∀ x t, 0 < t → A' ≤ x - t → x + t ≤ B' → (|sl g x t| ≤ N₀) ∨ |d2 g x t| / t ≤ G * s t := fun x t t0 l r => by
    by_cases ne : d2 g x t = 0
    · right; rw [ne, abs_zero, zero_div]; exact (mul_pos G0 (s0 t t0)).le
    have e0 : 0 < |d2 g x t| := abs_pos.2 ne
    by_cases k : D * (t * (t / |d2 g x t|) ^ 3) ≤ d
    · left
      have := min_le_left (A' - A) (B - B'); have := min_le_right (A' - A) (B - B')
      exact hN x t t0 (by linarith) (by linarith) ne (by linarith) (by linarith)
    · right
      push Not at k
      set r := |d2 g x t| / t
      have r0 : 0 < r := by positivity
      have e1 : t / |d2 g x t| = r⁻¹ := by simp only [r]; rw [inv_div]
      have r3 : r ^ 3 ≤ D / d * t := by
        rw [e1, inv_pow] at k
        have : d * r ^ 3 < D * t := by
          have := mul_lt_mul_of_pos_right k (pow_pos r0 3)
          rwa [mul_assoc D, mul_assoc t, inv_mul_cancel₀ (pow_pos r0 3).ne', mul_one] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
      calc r = (r ^ 3) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul r0.le]; norm_num
        _ ≤ (D / d * t) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) r3 (by norm_num)
        _ = G * s t := Real.mul_rpow (by positivity) t0.le
  have claim : ∀ j : ℕ, ∀ x t, 0 < t → A' ≤ x - t → x + t ≤ B' → ℓ ≤ t * 2 ^ j → |sl g x t| + 4 * G * s t ≤ Z := by
    have base : ∀ x t, 0 < t → A' ≤ x - t → x + t ≤ B' → ℓ ≤ t → |sl g x t| + 4 * G * s t ≤ Z := fun x t t0 l r h => by
      have h1 := hM (x + t) ⟨by linarith, by linarith⟩; have h2 := hM (x - t) ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs] at h1 h2
      have k1 : |sl g x t| ≤ M / ℓ := by
        unfold sl
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t), div_le_div_iff₀ (by positivity) ℓ0]
        have k2 : |g (x + t) - g (x - t)| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
        calc |g (x + t) - g (x - t)| * ℓ ≤ 2 * M * t := by gcongr
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left (sm t t0 (by linarith)) (by positivity : 0 ≤ 4 * G)
      simp only [Z, N₁]; linarith
    intro j
    induction j with
    | zero => intro x t t0 l r h; exact base x t t0 l r (by simpa using h)
    | succ j ih =>
      intro x t t0 l r h
      rcases le_or_gt ℓ t with k | k
      · exact base x t t0 l r k
      have t20 : 0 < 2 * t := by positivity
      have h' : ℓ ≤ 2 * t * 2 ^ j := by rw [pow_succ] at h; linarith
      have fin : ∀ x', A' ≤ x' - 2 * t → x' + 2 * t ≤ B' → |sl g x t - sl g x' (2 * t)| ≤ |d2 g x' (2 * t)| / (2 * t) / 2 → |sl g x t| + 4 * G * s t ≤ Z := fun x' l' r' hs => by
        have a1 := abs_sub_abs_le_abs_sub (sl g x t) (sl g x' (2 * t))
        rcases par x' (2 * t) t20 l' r' with p | p
        · have k1 : |d2 g x' (2 * t)| / (2 * t) ≤ K := (div_le_iff₀ t20).2 (hK x' (2 * t) t20 (by linarith) (by linarith))
          have := mul_le_mul_of_nonneg_left (sm t t0 (by linarith)) (by positivity : 0 ≤ 4 * G)
          simp only [Z, N₁]; linarith
        · have IH := ih x' (2 * t) t20 l' r' h'
          have b1 := mul_le_mul_of_nonneg_left (s2 t t0) G0.le
          have b2 := mul_le_mul_of_nonneg_left (s2' t t0) G0.le
          linarith
      rcases le_or_gt (x + 3 * t) B' with q | q
      · refine fin (x + t) (by linarith) (by linarith) (le_of_eq ?_)
        rw [abs_sub_comm, show sl g (x + t) (2 * t) - sl g x t = d2 g (x + t) (2 * t) / (2 * t) / 2 by
          unfold sl d2; rw [show x + t - 2 * t = x - t by ring]; field_simp; ring, abs_div, abs_div, abs_two, abs_of_pos t20]
      · refine fin (x - t) (by simp only [ℓ] at k; linarith) (by linarith) (le_of_eq ?_)
        rw [show sl g x t - sl g (x - t) (2 * t) = d2 g (x - t) (2 * t) / (2 * t) / 2 by
          unfold sl d2; rw [show x - t + 2 * t = x + t by ring]; field_simp; ring, abs_div, abs_div, abs_two, abs_of_pos t20]
  have Z0 : 0 < Z := by have := s0 (B' - A') (by linarith); positivity
  have key' : ∀ u v, A' ≤ u → v ≤ B' → u < v → |g v - g u| ≤ Z * |v - u| := fun u v hu hv l => by
    have t0 : 0 < (v - u) / 2 := by linarith
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (ℓ / ((v - u) / 2)) (one_lt_two : (1 : ℝ) < 2)
    have := claim j ((u + v) / 2) ((v - u) / 2) t0 (by linarith) (by linarith) (by rw [div_lt_iff₀ t0] at hj; linarith)
    have q := s0 _ t0
    have : |sl g ((u + v) / 2) ((v - u) / 2)| ≤ Z := by have : 0 < 4 * G * s ((v - u) / 2) := by positivity
                                                        linarith
    unfold sl at this
    rw [show (u + v) / 2 + (v - u) / 2 = v by ring, show (u + v) / 2 - (v - u) / 2 = u by ring, show 2 * ((v - u) / 2) = v - u by ring, abs_div, div_le_iff₀ (abs_pos.2 (by linarith))] at this
    exact this
  refine ⟨Z, Z0, fun u hu v hv => ?_⟩
  rcases lt_trichotomy u v with l | l | l
  · exact key' u v hu.1 hv.2 l
  · rw [l]; simp
  · rw [abs_sub_comm, abs_sub_comm v]; exact key' v u hv.1 hu.2 l

end Gap.ParW477
