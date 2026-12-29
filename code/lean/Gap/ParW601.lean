import Mathlib
import Gap.ParW569
import Gap.ParW600


/-!
# ParW601: a Harnack inequality for the slopes, and rigidity in the plane

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). `Sys` (ParW561) is the family in the turned coordinates: chords have slope `≤ 0` there.

* **`harnack`**: slopes in `[-η, 0]` in the disc of radius `R` about `c`. Then slopes `a` at `c` and `b` at `q`, `|q - c| ≤ R / 100`, over one small length satisfy `b ≥ 2 a - κ`, where `κ² ≥ 40000 η³`. *Reason:* the equation of slopes in second order is not satisfied by `x² + y²` (`flex`, ParW560), so the second difference of the slopes at `2c - q, c, q` is `O(η^{3/2})`, and the slope at `2c - q` is `≤ 0`.
* **`spread`**: if all members in ONE disc about `c` are graphs with constant `η ≤ η₀(K)`, then in every disc about `c` they are graphs with constant `4 η`. *Reason:* go outward a fixed number of times (`outward`, ParW569; the constant grows by a fixed factor), then `harnack` with the small slope at `c`.
* **`rigid`**: if boxes of every small flatness exist (`BoxFlat`, at any place and any scale), every member is a horizontal line.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW561 Gap.ParW562 Gap.ParW563 Gap.ParW565 Gap.ParW566 Gap.ParW567 Gap.ParW568 Gap.ParW560 Gap.ParW600
namespace Gap.ParW601

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ' : ℝ × ℝ → ℝ} {c z p q u : ℝ × ℝ} {η η' R R' w m ω ρ δ a b κ : ℝ} {f : ℝ → ℝ}

/-- **Harnack inequality for the slopes**: a small slope at the centre forces small slopes in a smaller disc. -/
theorem harnack (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (R0 : 0 < R) (w0 : 0 < w) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (η2 : 2000000 * η ≤ 1) (κ0 : 0 < κ) (κ1 : η ^ 3 ≤ κ) (κ2 : 40000 * η ^ 3 ≤ κ ^ 2) :
    ∃ ρ₀ > 0, ρ₀ ≤ w ∧ ∀ q, InD c (R / 100) q → ∀ ρ a b, 0 < ρ → ρ ≤ ρ₀ → (∃ σ ∈ 𝒮, Val σ c ρ a) → (∃ σ ∈ 𝒮, Val σ q ρ b) → 2 * a - κ ≤ b := by
  have K0 := H.K0
  have η3 : 0 < η ^ 3 := by positivity
  obtain ⟨r, r0, hr⟩ := unif H G R0 w0 η0 η1 η2 η3
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = min w (min (r / 2) (R / 200)) := ⟨_, rfl⟩
  have w20 : 0 < w₂ := by rw [hw₂]; exact lt_min w0 (lt_min (by linarith) (by linarith))
  have a1 : w₂ ≤ w := by rw [hw₂]; exact min_le_left _ _
  have a2 : w₂ ≤ r / 2 := by rw [hw₂]; exact (min_le_right _ _).trans (min_le_left _ _)
  have a3 : w₂ ≤ R / 200 := by rw [hw₂]; exact (min_le_right _ _).trans (min_le_right _ _)
  have cc : InD c 0 c := by simp [InD]
  refine ⟨w₂ / 4, by linarith, by linarith, fun q hq ρ a b ρ0 ρ1 ⟨σ, hσ, va⟩ ⟨σ', hσ', vb⟩ => ?_⟩
  have ra := range H G η1 η0 (InD.mono cc le_rfl R0.le) hσ ρ0 (by linarith) va
  by_cases far : w₂ < |q.1 - c.1| ∨ w₂ < |q.2 - c.2|
  · obtain ⟨q1, q2⟩ := InD.box hq (by linarith)
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, u = (q.1 - c.1, q.2 - c.2) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, p = (c.1 - u.1, c.2 - u.2) := ⟨_, rfl⟩
    have u1 : |u.1| ≤ R / 100 := by rw [hu]; exact q1
    have u2 : |u.2| ≤ R / 100 := by rw [hu]; exact q2
    have ip : InD c (R / 50) p := cc.near le_rfl (u := R / 100) (by rw [hp]; simpa using u1) (by rw [hp]; simpa using u2) (by linarith)
    have L1 : L p u 1 0 = c := by rw [hp]; ext <;> simp [L]
    have L2 : L p u 2 0 = q := by rw [hp, hu]; ext <;> simp [L] <;> ring
    have hL : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → InD c (R / 2) (L p u j k) := fun j k => L_in ip (by linarith) u1 u2 (by linarith)
    have hL' : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → InD c R (L p u j k) := fun j k hj hk => InD.mono (hL j k hj hk) (by linarith) (by linarith)
    have G' := G.mono R0.le le_rfl a1
    have O' : Osc 𝒮 c R w₂ (-η) η := fun p hp σ hσ ρ a r0 r1 v => by have := range H G' η1 η0 hp hσ r0 r1 v; exact ⟨this.1, by linarith⟩
    have big : w₂ < |u.1| ∨ w₂ < |u.2| := by rw [hu]; exact far
    obtain ⟨a₀, h0⟩ := exv H G' (by linarith) (hL' 0 0 (by norm_num) (by norm_num)) ρ0 (by linarith)
    obtain ⟨v, hv, v0, v1, v2⟩ := fam H G' (by linarith) ρ0 (by linarith) hL' (a₁ := a) (a₂ := b) h0 (by rw [L1]; exact ⟨σ, hσ, va⟩) (by rw [L2]; exact ⟨σ', hσ', vb⟩)
    have η4 : η ≤ 1 / 16 := by linarith
    have S := small H G' O' η0 η1 w20 (by linarith) (by linarith) η0.le (by linarith) (by linarith) ρ0 ρ1 big hL hv
    have G2 := G'.mono (R' := R / 2) (by linarith) (by linarith) le_rfl
    have T : ∀ m n e f : ℤ, |m| ≤ 2 → |n| ≤ 2 → ((e = 1 ∧ f = 0) ∨ (e = 1 ∧ f = 1)) → |Alt v m n e f + Dia v m n e f| ≤ 102 * η ^ 3 := fun m n e f hm hn hef => by
      rw [abs_le] at hm hn
      have ef : 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ f ∧ f ≤ 1 := by omega
      have b0 : |m| ≤ 6 ∧ |n| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
      have b1 : |m + e| ≤ 6 ∧ |n + f| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
      have b2 : |m + e - f| ≤ 6 ∧ |n + f + e| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
      have b3 : |m - f| ≤ 6 ∧ |n + e| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
      exact eq_two H G2 η0 η1 w20 (L_squ big m n hef) (hL _ _ b0.1 b0.2) (hL _ _ b1.1 b1.2) (hL _ _ b2.1 b2.2) (hL _ _ b3.1 b3.2) ρ0 ρ1
        (fun z hz => by obtain ⟨m, O⟩ := hr z hz; exact ⟨m, O.mono (by linarith) (by linarith) (by linarith)⟩) (hv _ _ b0.1 b0.2) (hv _ _ b1.1 b1.2) (hv _ _ b2.1 b2.2) (hv _ _ b3.1 b3.2)
    have F := flex (v := v) (e := 96 * η ^ 2) (e₃ := 102 * η ^ 3) (a := -η) (ω := η) (fun m n hm hn => S m n (hm.trans (by norm_num)) (hn.trans (by norm_num)))
      (fun j k j0 j3 k0 k3 => by
        have hj : |j| ≤ 6 := abs_le.2 ⟨by omega, by omega⟩
        have hk : |k| ≤ 6 := abs_le.2 ⟨by omega, by omega⟩
        obtain ⟨τ, hτ, x⟩ := hv j k hj hk
        exact O' _ (hL' j k hj hk) τ hτ ρ _ ρ0 (by linarith) x)
      (fun m n m0 m2 n0 n2 => ⟨T m n 1 0 (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) (by simp), fun _ _ => T m n 1 1 (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) (by simp)⟩)
    rw [v0, v1, v2] at F
    obtain ⟨τ, hτ, x⟩ := h0
    have r0 := (range H G' η1 η0 (hL' 0 0 (by norm_num) (by norm_num)) hτ ρ0 (by linarith) x).2
    have F2 : (a₀ - 2 * a + b) ^ 2 ≤ κ ^ 2 := by
      have : η ^ 4 ≤ η ^ 3 * (1 / 2000000) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) η3.le
      nlinarith
    have := (abs_le.1 (abs_le_of_sq_le_sq F2 κ0.le)).1
    linarith
  · push Not at far
    obtain ⟨m, O⟩ := hr c (InD.mono cc le_rfl (by linarith))
    have o := O c (InD.mono cc le_rfl r0.le) σ hσ ρ a ρ0 (by linarith) va
    have o' := O q (cc.near le_rfl far.1 far.2 (by linarith)) σ' hσ' ρ b ρ0 (by linarith) vb
    linarith [o.2, o'.1, ra.2]

/-- Lower bounds for the slopes give graphs with that Lipschitz constant. -/
theorem tight (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (R0 : 0 < R') (RR : R' < R) (w0 : 0 < w) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (η'0 : 0 < η') {ρ₀ : ℝ} (ρ0 : 0 < ρ₀)
    (h : ∀ p, InD c R p → ∀ σ ∈ 𝒮, ∀ ρ a, 0 < ρ → ρ ≤ ρ₀ → Val σ p ρ a → -η' ≤ a) : ∃ w' > 0, Gra 𝒮 c R' η' w' := by
  have K0 := H.K0
  have η2 : η ≤ 1 := by nlinarith
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = min w ρ₀ := ⟨_, rfl⟩
  have w10 : 0 < w₁ := by rw [hw₁]; exact lt_min w0 ρ0
  have a1 : w₁ ≤ w := by rw [hw₁]; exact min_le_left _ _
  have a2 : w₁ ≤ ρ₀ := by rw [hw₁]; exact min_le_right _ _
  have O : Osc 𝒮 c R w₁ (-η') η' := fun p hp σ hσ ρ a r0 r1 v => ⟨h p hp σ hσ ρ a r0 (r1.trans a2) v, by linarith [(range H G η1 η0 hp hσ r0 (r1.trans a1) v).2]⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = min (w₁ / 2) ((R - R') / 2) := ⟨_, rfl⟩
  have w'0 : 0 < w' := by rw [hw']; exact lt_min (by linarith) (by linarith)
  have b1 : 2 * w' ≤ w₁ := by rw [hw']; linarith [min_le_left (w₁ / 2) ((R - R') / 2)]
  have b2 : 2 * w' ≤ R - R' := by rw [hw']; linarith [min_le_right (w₁ / 2) ((R - R') / 2)]
  refine ⟨w', w'0, fun p hp σ hσ e => ?_⟩
  obtain ⟨f, g⟩ := G p (InD.mono hp R0.le RR.le) σ hσ e
  have g := g.mono a1
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun t => max (p.1 - w') (min (p.1 + w') t) := ⟨_, rfl⟩
  have P1 : ∀ t, |P t - p.1| ≤ w' := fun t => by
    rw [hP, abs_le]; dsimp only
    exact ⟨by linarith [le_max_left (p.1 - w') (min (p.1 + w') t)], by linarith [max_le (show p.1 - w' ≤ p.1 + w' by linarith) (min_le_left (p.1 + w') t)]⟩
  have P2 : ∀ t, |t - p.1| ≤ w' → P t = t := fun t ht => by
    rw [abs_le] at ht
    rw [hP]; dsimp only; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have P3 : ∀ t t', |P t - P t'| ≤ |t - t'| := fun t t' => by
    rw [hP]; dsimp only
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
  have Q : ∀ t t', |t - p.1| ≤ w' → |t' - p.1| ≤ w' → |f t - f t'| ≤ η' * |t - t'| := by
    have : ∀ t t', |t - p.1| ≤ w' → |t' - p.1| ≤ w' → t ≤ t' → |f t - f t'| ≤ η' * |t - t'| := fun t t' ht ht' tt => by
      have := g.quot hσ O hp R0.le η0.le η2 b1 (by linarith) ht ht' tt
      rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.2 tt), abs_le]
      constructor <;> linarith [this.1, this.2]
    intro t t' ht ht'
    rcases le_total t t' with j | j
    · exact this t t' ht ht' j
    · rw [abs_sub_comm, abs_sub_comm t]; exact this t' t ht' ht j
  exact ⟨fun t => f (P t), fun t t' => (Q _ _ (P1 t) (P1 t')).trans (mul_le_mul_of_nonneg_left (P3 t t') η'0.le), by rw [P2 p.1 (by simp [w'0.le]), g.val],
    fun t ht => by rw [P2 t ht]; exact g.zero t (by linarith), fun t s ht hs k => g.pos t s (by linarith) (by linarith) (by rwa [P2 t ht] at k),
    fun t s ht hs k => g.neg t s (by linarith) (by linarith) (by rwa [P2 t ht] at k)⟩

/-- Outward `n` times. -/
theorem outs (H : Sys K 𝒮) (η0 : 0 < η) (R0 : 0 < R) (w0 : 0 < w) (G : Gra 𝒮 c R η w) : ∀ n : ℕ, 12288 * (K + 1) ^ 2 * ((192 * (K + 1)) ^ n * η) ≤ 1 → ∃ w' > 0, Gra 𝒮 c ((11 / 10) ^ n * R) ((192 * (K + 1)) ^ n * η) w' := fun n => by
  have K0 := H.K0
  induction n with
  | zero => intro _; exact ⟨w, w0, by simpa using G⟩
  | succ n ih =>
    intro h
    have h' : 12288 * (K + 1) ^ 2 * ((192 * (K + 1)) ^ n * η) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_succ n)) η0.le) (by positivity)) h
    obtain ⟨w', w'0, G'⟩ := ih h'
    obtain ⟨w'', w''0, G''⟩ := ParW569.outward H G' (by positivity) w'0 (by positivity) h'
    refine ⟨w'', w''0, ?_⟩
    rwa [show 11 / 10 * ((11 / 10) ^ n * R) = (11 / 10) ^ (n + 1) * R by ring, show 192 * (K + 1) * ((192 * (K + 1)) ^ n * η) = (192 * (K + 1)) ^ (n + 1) * η by ring] at G''

/-- **A small slope at one point keeps the slopes small in every disc about it.** -/
theorem spread (H : Sys K 𝒮) : ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ c R w, 0 < R → 0 < w → Gra 𝒮 c R η w → ∀ R', ∃ w' > 0, Gra 𝒮 c R' (4 * η) w' := by
  have K0 := H.K0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (220 : ℝ) (show (1 : ℝ) < 11 / 10 by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = (192 * (K + 1)) ^ N := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ (by linarith)
  have B3 : B ≤ B ^ 3 := by nlinarith [mul_nonneg (show 0 ≤ B - 1 by linarith) (show 0 ≤ B * (B + 1) by positivity)]
  have k1 : 1 ≤ (K + 1) ^ 2 := one_le_pow₀ (by linarith)
  have k2 : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  refine ⟨1 / (100000000 * ((K + 1) ^ 2 * B ^ 3)), by positivity, fun η η0 η1 c R w R0 w0 G => ?_⟩
  rw [le_div_iff₀ (by positivity)] at η1
  have x1 : (K + 1) ^ 2 * (B * η) * 100000000 ≤ 1 := le_trans (by nlinarith [mul_le_mul_of_nonneg_left B3 (show 0 ≤ (K + 1) ^ 2 * η * 100000000 by positivity)]) η1
  have x2 : B ^ 3 * η * 100000000 ≤ 1 := le_trans (by nlinarith [mul_le_mul_of_nonneg_right k1 (show 0 ≤ B ^ 3 * η * 100000000 by positivity)]) η1
  have Bη : 0 < B * η := by positivity
  have x3 : B * η * 100000000 ≤ 1 := le_trans (by nlinarith [mul_le_mul_of_nonneg_right k1 (show 0 ≤ B * η * 100000000 by positivity)]) x1
  have x4 : (K + 1) * (B * η) * 100000000 ≤ 1 := le_trans (by nlinarith [mul_le_mul_of_nonneg_right k2 (show 0 ≤ B * η * 100000000 by positivity)]) x1
  have x5 : (K + 1) * η * 100000000 ≤ 1 := le_trans (by nlinarith [mul_le_mul_of_nonneg_right B1 (show 0 ≤ (K + 1) * η * 100000000 by positivity)]) x4
  have cc : ∀ {R : ℝ}, 0 ≤ R → InD c R c := fun h => by simp [InD]; positivity
  -- one step
  have step : ∀ R w, 0 < R → 0 < w → Gra 𝒮 c R (4 * η) w → ∃ w' > 0, Gra 𝒮 c (11 / 10 * R) (4 * η) w' := fun R₁ w₁ R1 w1 G₁ => by
    obtain ⟨w₂, w20, G₂⟩ := outs H (by positivity) R1 w1 G₁ N (by rw [← hB]; nlinarith)
    rw [← hB] at G₂
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = B * (4 * η) := ⟨_, rfl⟩
    rw [← hζ] at G₂
    have ζ0 : 0 < ζ := by rw [hζ]; positivity
    have R2 : 220 * R₁ < (11 / 10) ^ N * R₁ := mul_lt_mul_of_pos_right hN R1
    have ζ3 : ζ ^ 3 = 64 * (B ^ 3 * η) * η ^ 2 := by rw [hζ]; ring
    have ηη : 0 < η ^ 2 := by positivity
    have small3 : 40000 * ζ ^ 3 ≤ (2 * η) ^ 2 := by rw [ζ3]; nlinarith
    have η1' : η ≤ 1 := by nlinarith
    obtain ⟨ρ₀, ρ0, ρw, h⟩ := harnack H G₂ (by positivity) w20 ζ0 (by rw [hζ]; linarith) (by rw [hζ]; linarith) (κ := 2 * η) (by linarith) (by nlinarith) small3
    have G₃ := G₂.mono (R' := 11 / 5 * R₁) (by positivity) (by linarith) le_rfl
    refine tight H G₃ (by positivity) (by linarith) w20 ζ0 (by rw [hζ]; linarith) (by positivity) (ρ₀ := min ρ₀ w) (lt_min ρ0 w0) fun p hp σ hσ ρ b r0 r1 v => ?_
    obtain ⟨a, τ, hτ, va⟩ := exv H G (by linarith) (cc R0.le) r0 (r1.trans (min_le_right _ _))
    have ra := (range H G (by linarith) η0 (cc R0.le) hτ r0 (r1.trans (min_le_right _ _)) va).1
    have := h p (InD.mono hp (by positivity) (by linarith)) ρ a b r0 (r1.trans (min_le_left _ _)) ⟨τ, hτ, va⟩ ⟨σ, hσ, v⟩
    linarith
  have ind : ∀ n : ℕ, ∃ w' > 0, Gra 𝒮 c ((11 / 10) ^ n * R) (4 * η) w' := fun n => by
    induction n with
    | zero => exact ⟨w, w0, fun p hp σ hσ e => by
        obtain ⟨f, g⟩ := G p (by simpa using hp) σ hσ e
        exact ⟨f, fun t t' => (g.lip t t').trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)), g.val, g.zero, g.pos, g.neg⟩⟩
    | succ n ih =>
      obtain ⟨w', w'0, G'⟩ := ih
      obtain ⟨w'', w''0, G''⟩ := step _ w' (by positivity) w'0 G'
      exact ⟨w'', w''0, by rwa [show 11 / 10 * ((11 / 10) ^ n * R) = (11 / 10) ^ (n + 1) * R by ring] at G''⟩
  intro R'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|R'| / R) (show (1 : ℝ) < 11 / 10 by norm_num)
  rw [div_lt_iff₀ R0] at hn
  obtain ⟨w', w'0, G'⟩ := ind n
  refine ⟨w', w'0, fun p hp => G' p ?_⟩
  exact InD.mono (R := |R'|) (by unfold InD at *; rwa [sq_abs]) (abs_nonneg _) hn.le

/-- **Rigidity in the plane.** If boxes of any small flatness exist, all members are horizontal lines. -/
theorem rigid (H : Sys K 𝒮) (F : ∀ ε > 0, ∃ c : ℝ × ℝ, ∃ R : ℝ, 0 < R ∧ BoxFlat 𝒮 c R ε) : ∀ σ ∈ 𝒮, ∀ t s t', σ (t, s) = 0 → σ (t', s) = 0 := by
  have K0 := H.K0
  obtain ⟨η₀, η00, sp⟩ := spread H
  intro σ hσ t s t' h
  obtain ⟨T, hT⟩ : ∃ T, T = t' - t := ⟨_, rfl⟩
  have near : ∀ e > 0, ∃ s', |s' - s| ≤ e ∧ σ (t', s') = 0 := fun e e0 => by
    obtain ⟨η, hη⟩ : ∃ η, η = min η₀ (min (1 / (16 * (K + 1))) (e / (4 * (|T| + 1)))) := ⟨_, rfl⟩
    have T0 := abs_nonneg T
    have η0 : 0 < η := by rw [hη]; exact lt_min η00 (lt_min (by positivity) (by positivity))
    have a1 : η ≤ η₀ := by rw [hη]; exact min_le_left _ _
    have a2 : η ≤ 1 / (16 * (K + 1)) := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
    have a3 : η ≤ e / (4 * (|T| + 1)) := by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at a2 a3
    have η1 : η ≤ 1 := by nlinarith
    -- the first disc
    obtain ⟨ε, ε0, κ, κ0, dc⟩ := disc H η0 (by nlinarith)
    obtain ⟨c, R, R0, B⟩ := F ε ε0
    have κR : 0 < κ * R := by positivity
    have G : Gra 𝒮 c (κ * R / 2) η (κ * R / 2 / (4 * (K + 1))) := fun p hp τ hτ e => by
      obtain ⟨p1, p2⟩ := InD.box hp (by linarith)
      refine graph H hτ e η0 η1 (r := κ * R / 2) (by linarith) (fun q hq q1 q2 => (dc c R R0 B q ?_ ?_ τ hτ hq).mono (by linarith)) (by field_simp; rfl) (by positivity)
      · have := abs_add_le (q.1 - p.1) (p.1 - c.1); rw [sub_add_sub_cancel] at this; linarith
      · have := abs_add_le (q.2 - p.2) (p.2 - c.2); rw [sub_add_sub_cancel] at this; linarith
    obtain ⟨w, w0, G⟩ := sp η η0 a1 c _ _ (by linarith) (by positivity) G (|t - c.1| + |s - c.2| + 2 * (|T| + e))
    obtain ⟨N, hN⟩ := exists_nat_gt (|T| / w)
    rw [div_lt_iff₀ w0] at hN
    have N0 : (0 : ℝ) < N := by by_contra k; push Not at k; nlinarith
    have dN : |T / N| = |T| / N := by rw [abs_div, abs_of_pos N0]
    have ind : ∀ k : ℕ, k ≤ N → ∃ s', |s' - s| ≤ k * (4 * η * (|T| / N)) ∧ σ (t + k * (T / N), s') = 0 := fun k => by
      induction k with
      | zero => intro _; exact ⟨s, by simp, by simpa using h⟩
      | succ k ih =>
        intro hk
        obtain ⟨s', h1, h2⟩ := ih (by omega)
        have kN : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
        have q1 : (k : ℝ) * (|T| / N) ≤ |T| := by
          rw [mul_div_assoc', div_le_iff₀ N0, mul_comm |T|]; exact mul_le_mul_of_nonneg_right kN T0
        have inn : InD c (|t - c.1| + |s - c.2| + 2 * (|T| + e)) (t + k * (T / N), s') := by
          have : InD c (|t - c.1| + |s - c.2|) (t, s) := by
            unfold InD; simp only []
            nlinarith [sq_abs (t - c.1), sq_abs (s - c.2), mul_nonneg (abs_nonneg (t - c.1)) (abs_nonneg (s - c.2))]
          refine this.near (by positivity) (u := |T| + e) ?_ ?_ (by linarith)
          · simp only [add_sub_cancel_left]
            rw [abs_mul, dN, abs_of_nonneg (by positivity)]; linarith
          · simp only []; nlinarith
        obtain ⟨f, g⟩ := G _ inn σ hσ h2
        have st : |T / N| ≤ w := by rw [dN, div_le_iff₀ N0]; linarith
        refine ⟨f (t + k * (T / N) + T / N), ?_, ?_⟩
        · have l := g.lip (t + k * (T / N) + T / N) (t + k * (T / N))
          have v := g.val
          simp only [] at v
          rw [v, add_sub_cancel_left, dN] at l
          have := abs_add_le (f (t + k * (T / N) + T / N) - s') (s' - s)
          rw [sub_add_sub_cancel] at this
          push_cast; linarith
        · have := g.zero (t + k * (T / N) + T / N) (by simp only [add_sub_cancel_left]; exact st)
          rw [show t + ((k + 1 : ℕ) : ℝ) * (T / N) = t + k * (T / N) + T / N by push_cast; ring]
          exact this
    obtain ⟨s', h1, h2⟩ := ind N le_rfl
    rw [mul_div_cancel₀ _ N0.ne', hT, add_sub_cancel] at h2
    refine ⟨s', h1.trans ?_, h2⟩
    rw [show (N : ℝ) * (4 * η * (|T| / N)) = 4 * η * |T| by field_simp]
    nlinarith
  have cl : IsClosed {s' | σ (t', s') = 0} := isClosed_eq ((H.cont σ hσ).comp (by fun_prop)) continuous_const
  have : s ∈ closure {s' | σ (t', s') = 0} := Metric.mem_closure_iff.2 fun e e0 => by
    obtain ⟨s', a, b⟩ := near (e / 2) (by linarith)
    exact ⟨s', b, by rw [dist_comm, Real.dist_eq]; linarith⟩
  rwa [cl.closure_eq] at this

#print axioms harnack
#print axioms spread
#print axioms rigid
end Gap.ParW601
