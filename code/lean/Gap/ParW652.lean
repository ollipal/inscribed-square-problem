import Gap.ParW646
import Gap.ParW650

/-!
# ParW652: the strip does not thin out, in polar coordinates: the formula for `S`

Paper: "Folded spirals without inscribed squares", proof of Theorem 6: formulas (9) and (7). The form over a line is in `ParW650`; the area law in polar coordinates is in `ParW646`.

**Setting** (`Strip`). Outer graph `r = W(θ)` (in the paper `v`), legs `r = C(θ)` and `r = C₀(θ)`, angles are real numbers, areas `½∫ r² dθ`. For every angle `y` of `[α, γ]` there are two squares with two corners on the outer graph and free corner over `y`: the short one with corner `R` on `C`, the long one with `R` on `C₀`.
The free corner is above `C` for the short ones and below `C₀` for the long ones. `p₁(y) ≤ p₂(y)`: the angles from `y` to `R`. The two squares are joined by a path of squares with two corners on the outer graph and free corner over `y`; its corner `R` runs along a curve `r = E(θ)` between the two legs.

* **`S_law`, formula (9):** `S(y) = 𝒬⁻(y) - 𝒬⁺(y) = area H[y, y + p₁] + ½∫_{y+p₁}^{y+p₂} (E² - C₀²) dθ`.
* **`S_mono`, (7):** `S` does not fall.
* `S_between`: `area H[y, y + p₁(y)] ≤ S(y) ≤ area H[y, y + p₂(y)]`.
* `nowhere`: `area H[y, y + p₁(y)] ≤ area H[y', y' + p₂(y')]` for all `y ≤ y'`.
* `covering`: if `p₂ ≤ P` and `p₂(y') ≤ κ·p₁(y)` for `y' ≥ y + τ`, then `area H[β, γ] ≥ (γ - β - τ - P)/(κ(β - α + P))·area H[α, β]`.
* `lemma14`: the case `κ = 4`, `τ = 2π`, `P ≤ 2π`. The paper has a better bound; see `ParW655`.

**Hypotheses, not proved here:** the squares and the joining paths exist and are absolutely continuous in the angle `y`, and `C₀ ≤ E ≤ C`; the signs; in `lemma14` also `p₂(y') ≤ 4p₁(y)` for `y' ≥ y + 2π`.
-/

namespace Gap.ParW652

open Set MeasureTheory
open Gap.ParW646 (Path Q Ar Ar_split law_integral Q_anti Q_mono)
open Gap.ParW650 (fill_ge fill_le)

variable {σ : ℂ} {W C C₀ : ℝ → ℝ} {r₁ θ₁ r₂ θ₂ : Fin 4 → ℝ → ℝ} {α β γ : ℝ}

/-- The area `½∫ (C² - C₀²) dθ` of the strip between two angles. -/
noncomputable def area (C C₀ : ℝ → ℝ) (x y : ℝ) : ℝ := (∫ s in x..y, (C s ^ 2 - C₀ s ^ 2)) / 2

/-- **The setting.** Corners `0, 1, 2, 3 = R, D, A, L`; `r₁, θ₁` the short squares, `r₂, θ₂` the long ones, by the angle `y` of the free corner. -/
structure Strip (σ : ℂ) (W C C₀ : ℝ → ℝ) (r₁ θ₁ r₂ θ₂ : Fin 4 → ℝ → ℝ) (α γ : ℝ) : Prop where
  S : ∀ y ∈ Icc α γ, ∀ y' ∈ Icc α γ, y ≤ y' → Path σ W C r₁ θ₁ y y'
  L : ∀ y ∈ Icc α γ, ∀ y' ∈ Icc α γ, y ≤ y' → Path σ W C₀ r₂ θ₂ y y'
  f₁ : ∀ y ∈ Icc α γ, θ₁ 3 y = y
  f₂ : ∀ y ∈ Icc α γ, θ₂ 3 y = y
  I : ∀ y ∈ Icc α γ, C y ^ 2 ≤ r₁ 3 y ^ 2
  I' : ∀ y ∈ Icc α γ, r₂ 3 y ^ 2 ≤ C₀ y ^ 2
  ord : ∀ y ∈ Icc α γ, θ₁ 0 y ≤ θ₂ 0 y
  join : ∀ y ∈ Icc α γ, ∃ E r θ, Path σ W E r θ 0 1 ∧ (∀ t ∈ uIcc (0 : ℝ) 1, θ 3 t = y) ∧ (∀ k, θ k 0 = θ₁ k y) ∧ (∀ k, θ k 1 = θ₂ k y) ∧
    ∀ s ∈ Icc (θ₁ 0 y) (θ₂ 0 y), C₀ s ^ 2 ≤ E s ^ 2 ∧ E s ^ 2 ≤ C s ^ 2

/-- `𝒬` does not change along squares with a fixed ray of the free corner, if `R` runs on `r = E(θ)`. -/
lemma Q_const {E : ℝ → ℝ} {r θ : Fin 4 → ℝ → ℝ} {y : ℝ} (H : Path σ W E r θ 0 1) (h : ∀ t ∈ uIcc (0 : ℝ) 1, θ 3 t = y) : Q W E θ 1 = Q W E θ 0 := by
  have e := law_integral H
  have z : ∫ t in (0 : ℝ)..1, (r 3 t ^ 2 - E (θ 3 t) ^ 2) / 2 * deriv (θ 3) t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have h3 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h3] with t h3 ht
    rw [uIoc_of_le zero_le_one] at ht
    have n : Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ⟨ht.1, lt_of_le_of_ne ht.2 h3⟩
    have : θ 3 =ᶠ[nhds t] fun _ => y := Filter.eventually_of_mem n fun s hs => h s (by rw [uIcc_of_le zero_le_one]; exact ⟨hs.1.le, hs.2.le⟩)
    rw [this.deriv_eq, deriv_const, mul_zero]
  rw [z] at e; linarith

/-- **Formula (9) of the paper.** -/
theorem S_law {E : ℝ → ℝ} {r θ : Fin 4 → ℝ → ℝ} {y : ℝ} (cC : Continuous C) (cC₀ : Continuous C₀) (H : Path σ W E r θ 0 1) (h : ∀ t ∈ uIcc (0 : ℝ) 1, θ 3 t = y) :
    Q W C₀ θ 1 - Q W C θ 0 = area C C₀ y (θ 0 0) + area E C₀ (θ 0 0) (θ 0 1) := by
  have e := Q_const H h
  have i : ∀ {f : ℝ → ℝ}, Continuous f → ∀ a b, IntervalIntegrable (fun s => f s ^ 2) volume a b := fun hf a b => (hf.pow 2).intervalIntegrable a b
  have a0 : θ 3 0 = y := h 0 left_mem_uIcc
  have a1 : θ 3 1 = y := h 1 right_mem_uIcc
  simp only [Q, a0, a1] at e ⊢
  have s1 := Ar_split H.cC y (θ 0 0); have s2 := Ar_split H.cC y (θ 0 1)
  have s3 := Ar_split cC₀ y (θ 0 1)
  have s4 := Ar_split cC₀ y (θ 0 0); have s5 := Ar_split cC₀ (θ 0 0) (θ 0 1); have s6 := Ar_split H.cC (θ 0 0) (θ 0 1)
  have t1 : area C C₀ y (θ 0 0) = Ar C y (θ 0 0) - Ar C₀ y (θ 0 0) := by simp only [area, Ar]; rw [intervalIntegral.integral_sub (i cC _ _) (i cC₀ _ _)]; ring
  have t2 : area E C₀ (θ 0 0) (θ 0 1) = Ar E (θ 0 0) (θ 0 1) - Ar C₀ (θ 0 0) (θ 0 1) := by simp only [area, Ar]; rw [intervalIntegral.integral_sub (i H.cC _ _) (i cC₀ _ _)]; ring
  rw [t1, t2]; linarith

/-- **The two one-sided estimates, without a factor.** -/
theorem S_between (H : Strip σ W C C₀ r₁ θ₁ r₂ θ₂ α γ) {y : ℝ} (hy : y ∈ Icc α γ) :
    area C C₀ y (θ₁ 0 y) ≤ Q W C₀ θ₂ y - Q W C θ₁ y ∧ Q W C₀ θ₂ y - Q W C θ₁ y ≤ area C C₀ y (θ₂ 0 y) := by
  have cC := (H.S y hy y hy le_rfl).cC; have cC₀ := (H.L y hy y hy le_rfl).cC
  obtain ⟨E, r, θ, P, c, k0, k1, B⟩ := H.join y hy
  have law := S_law cC cC₀ P c
  have q1 : Q W C₀ θ 1 = Q W C₀ θ₂ y := by simp only [Q, k1]
  have q0 : Q W C θ 0 = Q W C θ₁ y := by simp only [Q, k0]
  rw [q1, q0, k0, k1] at law
  have ih : ∀ a b, IntervalIntegrable (fun s => C s ^ 2 - C₀ s ^ 2) volume a b := fun a b => ((cC.pow 2).sub (cC₀.pow 2)).intervalIntegrable a b
  have ie : ∀ a b, IntervalIntegrable (fun s => E s ^ 2 - C₀ s ^ 2) volume a b := fun a b => ((P.cC.pow 2).sub (cC₀.pow 2)).intervalIntegrable a b
  have n := intervalIntegral.integral_nonneg (μ := volume) (H.ord y hy) fun s hs => sub_nonneg.2 (B s hs).1
  have m := intervalIntegral.integral_mono_on (μ := volume) (H.ord y hy) (ie _ _) (ih _ _) fun s hs => sub_le_sub_right (B s hs).2 (C₀ s ^ 2)
  have j := intervalIntegral.integral_add_adjacent_intervals (ih y (θ₁ 0 y)) (ih (θ₁ 0 y) (θ₂ 0 y))
  rw [law]; simp only [area]
  constructor <;> linarith

/-- **`S` does not fall.** -/
theorem S_mono (H : Strip σ W C C₀ r₁ θ₁ r₂ θ₂ α γ) {y y' : ℝ} (hy : y ∈ Icc α γ) (hy' : y' ∈ Icc α γ) (h : y ≤ y') : Q W C₀ θ₂ y - Q W C θ₁ y ≤ Q W C₀ θ₂ y' - Q W C θ₁ y' := by
  have sub : ∀ t ∈ uIcc y y', t ∈ Icc α γ := fun t ht => by rw [uIcc_of_le h] at ht; exact ⟨hy.1.trans ht.1, ht.2.trans hy'.2⟩
  have a1 := Q_anti (H.S y hy y' hy' h) h (fun s hs t ht st => by rw [H.f₁ s (sub s hs), H.f₁ t (sub t ht)]; exact st) (fun t ht => by rw [H.f₁ t (sub t ht)]; exact H.I t (sub t ht))
  have a2 := Q_mono (H.L y hy y' hy' h) h (fun s hs t ht st => by rw [H.f₂ s (sub s hs), H.f₂ t (sub t ht)]; exact st) (fun t ht => by rw [H.f₂ t (sub t ht)]; exact H.I' t (sub t ht))
  linarith

/-- **The strip fades nowhere.** -/
theorem nowhere (H : Strip σ W C C₀ r₁ θ₁ r₂ θ₂ α γ) {y y' : ℝ} (hy : y ∈ Icc α γ) (hy' : y' ∈ Icc α γ) (h : y ≤ y') : area C C₀ y (θ₁ 0 y) ≤ area C C₀ y' (θ₂ 0 y') :=
  (S_between H hy).1.trans ((S_mono H hy hy' h).trans (S_between H hy').2)

/-- **The covering.** -/
theorem covering (H : Strip σ W C C₀ r₁ θ₁ r₂ θ₂ α γ) {ε P κ τ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ) (hε : 0 < ε) (hκ : 0 < κ) (hτ : 0 ≤ τ) (o : ∀ s ∈ Icc α (γ + P), C₀ s ^ 2 ≤ C s ^ 2)
    (lo : ∀ y ∈ Icc α γ, ε ≤ θ₁ 0 y - y) (hi : ∀ y ∈ Icc α γ, θ₂ 0 y - y ≤ P) (cmp : ∀ y ∈ Icc α γ, ∀ y' ∈ Icc α γ, y + τ ≤ y' → θ₂ 0 y' - y' ≤ κ * (θ₁ 0 y - y)) :
    (γ - β - τ - P) / (κ * (β - α + P)) * area C C₀ α β ≤ area C C₀ β γ := by
  have iα : α ∈ Icc α γ := ⟨le_rfl, hαβ.trans hβγ⟩
  have cC := (H.S α iα α iα le_rfl).cC; have cC₀ := (H.L α iα α iα le_rfl).cC
  have ih : ∀ a b, IntervalIntegrable (fun s => C s ^ 2 - C₀ s ^ 2) volume a b := fun a b => ((cC.pow 2).sub (cC₀.pow 2)).intervalIntegrable a b
  have P0 : 0 < P := by linarith [lo α iα, hi α iα, H.ord α iα]
  let F : ℝ → ℝ := fun y => area C C₀ α y
  have dF : ∀ s t, F t - F s = area C C₀ s t := fun s t => by
    have := intervalIntegral.integral_interval_sub_left (ih α t) (ih α s)
    simp only [F, area]; linarith
  have mF : MonotoneOn F (Icc α (γ + P)) := fun s hs t ht h => by
    have := dF s t
    have := intervalIntegral.integral_nonneg (μ := volume) h fun z hz => sub_nonneg.2 (o z ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩)
    simp only [area] at *; linarith
  have big : ∀ y ∈ Icc α γ, y ∈ Icc α (γ + P) := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have st1 : ∀ y ∈ Icc α γ, θ₁ 0 y ∈ Icc α (γ + P) := fun y hy => ⟨by linarith [lo y hy, hy.1], by linarith [H.ord y hy, hi y hy, hy.2]⟩
  have ab : ∀ y ∈ Icc α β, y ∈ Icc α γ := fun y hy => ⟨hy.1, hy.2.trans hβγ⟩
  let X : Set ℝ := (fun y => (F (θ₁ 0 y) - F y) / (θ₁ 0 y - y)) '' Icc α β
  have tot : ∀ y ∈ Icc α γ, 0 ≤ F (θ₁ 0 y) - F y ∧ F (θ₁ 0 y) - F y ≤ F (γ + P) - F α := fun y hy => by
    have e : γ + P ∈ Icc α (γ + P) := ⟨by linarith, le_rfl⟩
    have := mF (big y hy) (st1 y hy) (by linarith [lo y hy])
    have := mF (st1 y hy) e (st1 y hy).2
    have := mF (big α iα) (big y hy) hy.1
    constructor <;> linarith
  have bX : BddAbove X := by
    refine ⟨(F (γ + P) - F α) / ε, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have t := tot y (ab y hy)
    exact div_le_div₀ (t.1.trans t.2) t.2 hε (lo y (ab y hy))
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = sSup X := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by
    rw [hμ]
    exact (div_nonneg (tot α iα).1 (by linarith [lo α iα])).trans (le_csSup bX (mem_image_of_mem (fun y => (F (θ₁ 0 y) - F y) / (θ₁ 0 y - y)) (⟨le_rfl, hαβ⟩ : α ∈ Icc α β)))
  have up := fill_le (F := F) (st := θ₁ 0) (P := P) (μ := μ) hε μ0 (mF.mono (Icc_subset_Icc le_rfl (by linarith))) (fun y hy => ⟨lo y (ab y hy), by linarith [H.ord y (ab y hy), hi y (ab y hy)]⟩)
    (fun y hy => by
      have : (F (θ₁ 0 y) - F y) / (θ₁ 0 y - y) ≤ μ := by rw [hμ]; exact le_csSup bX (mem_image_of_mem (fun y => (F (θ₁ 0 y) - F y) / (θ₁ 0 y - y)) hy)
      rwa [div_le_iff₀ (by linarith [lo y (ab y hy)])] at this) hαβ
  have e1 : area C C₀ α β = F β - F α := (dF α β).symm
  have e2 : area C C₀ β γ = F γ - F β := (dF β γ).symm
  have iβ : β ∈ Icc α γ := ⟨hαβ, hβγ⟩
  have iγ : γ ∈ Icc α γ := ⟨hαβ.trans hβγ, le_rfl⟩
  have a1 := mF (big α iα) (big β iβ) hαβ
  have a2 := mF (big β iβ) (big γ iγ) hβγ
  have q0 : 0 < κ * (β - α + P) := mul_pos hκ (by linarith)
  rw [e1, e2, div_mul_eq_mul_div, div_le_iff₀ q0]
  rcases le_or_gt (γ - β - τ - P) 0 with n | n
  · have x1 := mul_nonneg (neg_nonneg.2 n) (sub_nonneg.2 a1)
    have x2 := mul_nonneg (sub_nonneg.2 a2) q0.le
    linarith
  · have it : ∀ y' ∈ Icc (β + τ) γ, y' ∈ Icc α γ := fun y' hy' => ⟨by linarith [hy'.1], hy'.2⟩
    have dn := fill_ge (F := F) (st := θ₂ 0) (b := β + τ) (c := γ) (P := P) (ν := μ / κ) hε (div_nonneg μ0 hκ.le) (mF.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (fun y hy => ⟨by linarith [lo y (it y hy), H.ord y (it y hy)], hi y (it y hy)⟩)
      (fun y' hy' => by
        have i' := it y' hy'
        have pos : 0 < θ₂ 0 y' - y' := by linarith [lo y' i', H.ord y' i']
        have : μ ≤ κ * (F (θ₂ 0 y') - F y') / (θ₂ 0 y' - y') := by
          rw [hμ]
          refine csSup_le ((nonempty_Icc.2 hαβ).image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          have i := ab y hy
          have nw := nowhere H i i' (by linarith [hy.2, hy'.1])
          have c := cmp y i y' i' (by linarith [hy.2, hy'.1])
          rw [← dF, ← dF] at nw
          show (F (θ₁ 0 y) - F y) / (θ₁ 0 y - y) ≤ _
          rw [div_le_div_iff₀ (by linarith [lo y i]) pos]
          have t := (tot y i).1
          calc (F (θ₁ 0 y) - F y) * (θ₂ 0 y' - y') ≤ (F (θ₁ 0 y) - F y) * (κ * (θ₁ 0 y - y)) := mul_le_mul_of_nonneg_left c t
            _ ≤ (F (θ₂ 0 y') - F y') * (κ * (θ₁ 0 y - y)) := mul_le_mul_of_nonneg_right nw (mul_nonneg hκ.le (by linarith [lo y i]))
            _ = _ := by ring
        rw [le_div_iff₀ pos] at this
        rw [div_mul_eq_mul_div, div_le_iff₀ hκ]; linarith) (by linarith)
    have a3 := mF (big β iβ) (big (β + τ) ⟨by linarith, by linarith⟩) (by linarith)
    have x1 := mul_le_mul_of_nonneg_left up n.le
    have x3 : μ * (γ - (β + τ) - P) ≤ κ * (F γ - F (β + τ)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hκ] at dn; linarith
    have x4 : μ * (γ - (β + τ) - P) ≤ κ * (F γ - F β) := x3.trans (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
    have x2 := mul_le_mul_of_nonneg_right x4 (show 0 ≤ β - α + P by linarith)
    linarith

/-- The covering with `p₂(y') ≤ 4p₁(y)` one turn later and squares of less than one turn. -/
theorem lemma14 (H : Strip σ W C C₀ r₁ θ₁ r₂ θ₂ α γ) {ε : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ) (hε : 0 < ε) (o : ∀ s ∈ Icc α (γ + 2 * Real.pi), C₀ s ^ 2 ≤ C s ^ 2)
    (lo : ∀ y ∈ Icc α γ, ε ≤ θ₁ 0 y - y) (hi : ∀ y ∈ Icc α γ, θ₂ 0 y - y ≤ 2 * Real.pi) (cmp : ∀ y ∈ Icc α γ, ∀ y' ∈ Icc α γ, y + 2 * Real.pi ≤ y' → θ₂ 0 y' - y' ≤ 4 * (θ₁ 0 y - y)) :
    1 / 4 * ((γ - β - 4 * Real.pi) / (β - α + 2 * Real.pi)) * area C C₀ α β ≤ area C C₀ β γ := by
  have h := covering H hαβ hβγ hε (by norm_num : (0 : ℝ) < 4) (by positivity) o lo hi cmp
  have pos : 0 < β - α + 2 * Real.pi := by linarith [Real.pi_pos]
  have e : (γ - β - 2 * Real.pi - 2 * Real.pi) / (4 * (β - α + 2 * Real.pi)) = 1 / 4 * ((γ - β - 4 * Real.pi) / (β - α + 2 * Real.pi)) := by field_simp; ring
  rwa [e] at h

end Gap.ParW652
