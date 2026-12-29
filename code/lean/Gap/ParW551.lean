import Mathlib
import Gap.ParW550

/-!
# ParW551: shearing along a line of the largest slope

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Compare Lemma 3.2.

**`flat (h : FamS Λ F) (ns : NoSq F) (hℓ : ℓ ∈ F) (L : IsLine ℓ Λ β)`**: a closed ordered covering family whose chords all have slope `≤ Λ`, which contains a line of slope `Λ` and has no robust square, consists of lines of slope `Λ`. The only other members are `≡ ∞` and `≡ -∞`; a closed ordered family that covers the plane always contains them.

**Proved.**
* `shear_four`: corners 0, 1 on `ℓ`, corner 3 on `Y`, corner 2 on `Z`; if corner 2 changes its side of `Z` along the arc of `Y`, the square is robust. Four unknowns, a triangular cell; no degree is counted. `ht` is the height over `ℓ`; both signs are treated at once.
* **`shear`** (one step), `shear_iter` (all `n ≥ 0` steps): two points of one member on one side of `ℓ`, shifted by `n` times their heights, lie on one member. The separating member is `separate` (ParW550).
* `one_height`: a member has at most one height on each side of `ℓ`. `flat`: the conclusion.

(M) is not assumed. The improper members `≡ ±∞` are named; in Lemma 3.2 the members are functions, so they do not occur there.
**Assumed:** nothing beyond the hypotheses above. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473 Gap.ParW520 Gap.ParW521 Gap.ParW522 Gap.ParW523 Gap.ParW550
namespace Gap.ParW551

variable {Λ β : ℝ} {F : Set Mem} {Y Z ℓ : Mem}

/-- `Y` is the line `y = Λ x + β`. -/
def IsLine (Y : Mem) (Λ β : ℝ) : Prop := ∀ x, Y.lo x = ((Λ * x + β : ℝ) : EReal) ∧ Y.hi x = ((Λ * x + β : ℝ) : EReal)

lemma IsLine.on (h : IsLine ℓ Λ β) {x y : ℝ} : ℓ.On x y ↔ y = Λ * x + β := by
  unfold Mem.On; rw [(h x).1, (h x).2, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- Height above the line, in units of the direction `(-Λ, 1)`. -/
noncomputable def ht (Λ β x y : ℝ) : ℝ := (y - Λ * x - β) / (1 + Λ ^ 2)

lemma ht_shift (x y s : ℝ) : ht Λ β (x + s) (y + Λ * s) = ht Λ β x y := by unfold ht; congr 1; ring

/-- **The square on the line**, for ordered parameters: corners 0, 1 on `ℓ`, corner 3 on `Y`, corner 2 on `Z`. The shifted points `(x + s, y + Λ s)`, `s = ht`, of two points of `Y` on one side of `ℓ` lie strictly on different sides of `Z`: robust square. -/
theorem shear_four (sl : Slope Λ Y) (L : IsLine ℓ Λ β) {x₁ x₂ u₁ u₂ : ℝ} (o₁ : Y.On x₁ ((Λ + 1) * x₁ - u₁)) (o₂ : Y.On x₂ ((Λ + 1) * x₂ - u₂)) (uu : u₁ ≤ u₂)
    (sg : (0 < x₁ - u₁ - β ∧ 0 < x₂ - u₂ - β) ∨ (x₁ - u₁ - β < 0 ∧ x₂ - u₂ - β < 0)) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {s : ℝ × ℝ → ℝ} (hs : IsSide Z s)
    (n₁ : τ * s (x₁ + (x₁ - u₁ - β) / (1 + Λ ^ 2), (Λ + 1) * x₁ - u₁ + Λ * ((x₁ - u₁ - β) / (1 + Λ ^ 2))) < 0)
    (n₂ : 0 < τ * s (x₂ + (x₂ - u₂ - β) / (1 + Λ ^ 2), (Λ + 1) * x₂ - u₂ + Λ * ((x₂ - u₂ - β) / (1 + Λ ^ 2)))) : RobSq ![ℓ, ℓ, Z, Y] := by
  have κ0 : 0 < 1 + Λ ^ 2 := by positivity
  set κ := 1 + Λ ^ 2 with hκ
  have cs := hs.cont
  obtain ⟨X, cX, X1, X2, oX⟩ := curve sl o₁ o₂ uu
  -- the width of the strip around `Y`
  have q1 : ∀ᶠ w : ℝ in 𝓝 0, τ * s (x₁ + w + (x₁ - u₁ - β + w) / κ, (Λ + 1) * x₁ - u₁ + w * (Λ + 1) + Λ * ((x₁ - u₁ - β + w) / κ)) < 0 := by
    have c : Continuous fun w : ℝ => τ * s (x₁ + w + (x₁ - u₁ - β + w) / κ, (Λ + 1) * x₁ - u₁ + w * (Λ + 1) + Λ * ((x₁ - u₁ - β + w) / κ)) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa using n₁))
  have q2 : ∀ᶠ w : ℝ in 𝓝 0, 0 < τ * s (x₂ + w + (x₂ - u₂ - β + w) / κ, (Λ + 1) * x₂ - u₂ + w * (Λ + 1) + Λ * ((x₂ - u₂ - β + w) / κ)) := by
    have c : Continuous fun w : ℝ => τ * s (x₂ + w + (x₂ - u₂ - β + w) / κ, (Λ + 1) * x₂ - u₂ + w * (Λ + 1) + Λ * ((x₂ - u₂ - β + w) / κ)) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by simpa using n₂))
  have q3 : ∀ᶠ w : ℝ in 𝓝 0, (0 < x₁ - u₁ - β ∧ 0 < x₂ - u₂ - β ∧ 0 < x₂ - u₂ - β + w) ∨ (x₁ - u₁ - β + w < 0) := by
    have c1 : Continuous fun w : ℝ => x₂ - u₂ - β + w := by fun_prop
    have c2 : Continuous fun w : ℝ => x₁ - u₁ - β + w := by fun_prop
    rcases sg with ⟨a, b⟩ | ⟨a, b⟩
    · filter_upwards [c1.continuousAt.eventually (lt_mem_nhds (show 0 < x₂ - u₂ - β + 0 by linarith))] with w hw using Or.inl ⟨a, b, hw⟩
    · filter_upwards [c2.continuousAt.eventually (gt_mem_nhds (show x₁ - u₁ - β + 0 < 0 by linarith))] with w hw using Or.inr hw
  obtain ⟨ρ, ρ0, near⟩ := Metric.eventually_nhds_iff.1 (q1.and (q2.and q3))
  set δ := ρ / 2 with hδ
  have δ0 : 0 < δ := by linarith
  have wn : ∀ t ∈ Icc (0 : ℝ) 1, dist ((2 * t - 1) * δ) 0 < ρ := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨sl', hsl⟩ := ℓ.side
  obtain ⟨sy, hsy⟩ := Y.side
  -- parameters: `x 0`, `x 1` heights of corners 0, 1; `x 2` across `Y`; `x 3` along `Y`
  let u : (Fin 4 → ℝ) → ℝ := fun x => u₁ + x 3 * (u₂ - u₁)
  let v : (Fin 4 → ℝ) → ℝ := fun x => (2 * x 2 - 1) * δ
  let σ : (Fin 4 → ℝ) → ℝ := fun x => (X (u x) - u x - β + v x) / κ
  let t : (Fin 4 → ℝ) → ℝ := fun x => X (u x) + v x + Λ * σ x
  let h : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ![t x - Λ * (2 * x 0 - 1), Λ * t x + (2 * x 0 - 1) + β, σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1)), Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1))]
  have cu : Continuous u := by fun_prop
  have cv : Continuous v := by fun_prop
  have cσ : Continuous σ := ((((cX.comp cu).sub cu).sub continuous_const).add cv).div_const _
  have ct : Continuous t := ((cX.comp cu).add cv).add (continuous_const.mul cσ)
  have ch : Continuous h := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun x => t x - Λ * (2 * x 0 - 1); fun_prop
    · show Continuous fun x => Λ * t x + (2 * x 0 - 1) + β; fun_prop
    · show Continuous fun x => σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1)); fun_prop
    · show Continuous fun x => Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1)); fun_prop
  have σκ : ∀ x, σ x * κ = X (u x) - u x - β + v x := fun x => div_mul_cancel₀ _ κ0.ne'
  have m : ∀ x ∈ Q 4, ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun x hx i => ⟨hx.1 i, hx.2 i⟩
  have um : ∀ x ∈ Q 4, u x ∈ Icc u₁ u₂ := fun x hx => by
    have := m x hx 3; constructor
    · show u₁ ≤ u₁ + x 3 * (u₂ - u₁); nlinarith [this.1]
    · show u₁ + x 3 * (u₂ - u₁) ≤ u₂; nlinarith [this.2]
  let S : Fin 4 → ℝ × ℝ → ℝ := ![sl', sl', s, sy]
  have hS : ∀ j, IsSide (![ℓ, ℓ, Z, Y] j) (S j) := fun j => by fin_cases j <;> assumption
  -- the four corners
  have k0 : ∀ x, Psi S (h x) 0 = sl' (t x - Λ * (2 * x 0 - 1), Λ * t x + (2 * x 0 - 1) + β) := fun _ => rfl
  have k1 : ∀ x, Psi S (h x) 1 = sl' (t x + σ x - Λ * (2 * x 1 - 1), Λ * (t x + σ x) + (2 * x 1 - 1) + β) := fun x => by
    show sl' (t x - Λ * (2 * x 0 - 1) + (σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1))), Λ * t x + (2 * x 0 - 1) + β + (Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1)))) = _
    congr 2 <;> ring
  have z0 : ∀ x, Psi S (h x) 0 = 0 → 2 * x 0 - 1 = 0 := fun x e => by
    rw [k0] at e
    have := L.on.1 ((hsl.zero _ _).1 e)
    have : κ * (2 * x 0 - 1) = 0 := by rw [hκ]; linarith
    exact (mul_eq_zero.1 this).resolve_left κ0.ne'
  have z1 : ∀ x, Psi S (h x) 1 = 0 → 2 * x 1 - 1 = 0 := fun x e => by
    rw [k1] at e
    have := L.on.1 ((hsl.zero _ _).1 e)
    have : κ * (2 * x 1 - 1) = 0 := by rw [hκ]; linarith
    exact (mul_eq_zero.1 this).resolve_left κ0.ne'
  have k3 : ∀ x, 2 * x 0 - 1 = 0 → 2 * x 1 - 1 = 0 → Psi S (h x) 3 = sy (X (u x) + v x, (Λ + 1) * X (u x) - u x + v x * (Λ + 1)) := fun x a b => by
    show sy (t x - Λ * (2 * x 0 - 1) - (Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1))), Λ * t x + (2 * x 0 - 1) + β + (σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1)))) = _
    rw [a, b]
    have := σκ x
    congr 2
    · show X (u x) + v x + Λ * σ x - Λ * 0 - (Λ * σ x + (0 - 0)) = _; ring
    · show Λ * (X (u x) + v x + Λ * σ x) + 0 + β + (σ x - Λ * (0 - 0)) = _
      rw [hκ] at this; linarith
  have k2 : ∀ x, 2 * x 0 - 1 = 0 → 2 * x 1 - 1 = 0 → Psi S (h x) 2 = s (X (u x) + v x + σ x, (Λ + 1) * X (u x) - u x + v x * (Λ + 1) + Λ * σ x) := fun x a b => by
    show s (t x - Λ * (2 * x 0 - 1) + (σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1))) - (Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1))), Λ * t x + (2 * x 0 - 1) + β + (Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1))) + (σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1)))) = _
    rw [a, b]
    have := σκ x
    congr 2
    · show X (u x) + v x + Λ * σ x - Λ * 0 + (σ x - Λ * (0 - 0)) - (Λ * σ x + (0 - 0)) = _; ring
    · show Λ * (X (u x) + v x + Λ * σ x) + 0 + β + (Λ * σ x + (0 - 0)) + (σ x - Λ * (0 - 0)) = _
      rw [hκ] at this; linarith
  let T : Fin 4 → ℝ := ![1, 1, 1, τ]
  have one : ∀ {a : ℝ}, 1 * a = 0 → a = 0 := fun h => by linarith
  refine sq_of_cell hS ch (T := T) (fun i => by fin_cases i <;> simp [T, hτ]) (Equiv.swap 2 3) ⟨?_, fun i x hx E e0 => ?_, fun i x hx E e0 => ?_⟩ fun x hx => ?_
  · exact (continuous_pi fun i => continuous_const.mul ((continuous_apply _).comp ((Psi_cont fun j => (hS j).cont).comp ch))).continuousOn
  · fin_cases i
    · show 1 * Psi S (h x) 0 < 0
      rw [one_mul, k0, hsl.neg, (L _).1, show x 0 = 0 from e0, EReal.coe_lt_coe_iff]; nlinarith [sq_nonneg Λ]
    · show 1 * Psi S (h x) 1 < 0
      rw [one_mul, k1, hsl.neg, (L _).1, show x 1 = 0 from e0, EReal.coe_lt_coe_iff]; nlinarith [sq_nonneg Λ]
    · have a := z0 x (one (E 0 (by decide))); have b := z1 x (one (E 1 (by decide)))
      show 1 * Psi S (h x) 3 < 0
      rw [one_mul, k3 x a b, hsy.neg, show v x = -δ by show (2 * x 2 - 1) * δ = -δ; rw [show x 2 = 0 from e0]; ring]
      have := shift_below sl (oX _ (um x hx)) δ0
      rwa [sub_eq_add_neg (X (u x)), sub_eq_add_neg _ (δ * (Λ + 1)), ← neg_mul] at this
    · have a := z0 x (one (E 0 (by decide))); have b := z1 x (one (E 1 (by decide)))
      show τ * Psi S (h x) 2 < 0
      have eu : u x = u₁ := by show u₁ + x 3 * (u₂ - u₁) = u₁; rw [show x 3 = 0 from e0]; ring
      rw [k2 x a b, show σ x = (x₁ - u₁ - β + v x) / κ by show (X (u x) - u x - β + v x) / κ = _; rw [eu, X1], eu, X1]
      exact (near (wn _ (m x hx 2))).1
  · fin_cases i
    · show 0 < 1 * Psi S (h x) 0
      rw [one_mul, k0, hsl.pos, (L _).2, show x 0 = 1 from e0, EReal.coe_lt_coe_iff]; nlinarith [sq_nonneg Λ]
    · show 0 < 1 * Psi S (h x) 1
      rw [one_mul, k1, hsl.pos, (L _).2, show x 1 = 1 from e0, EReal.coe_lt_coe_iff]; nlinarith [sq_nonneg Λ]
    · have a := z0 x (one (E 0 (by decide))); have b := z1 x (one (E 1 (by decide)))
      show 0 < 1 * Psi S (h x) 3
      rw [one_mul, k3 x a b, hsy.pos, show v x = δ by show (2 * x 2 - 1) * δ = δ; rw [show x 2 = 1 from e0]; ring]
      exact shift_above sl (oX _ (um x hx)) δ0
    · have a := z0 x (one (E 0 (by decide))); have b := z1 x (one (E 1 (by decide)))
      show 0 < τ * Psi S (h x) 2
      have eu : u x = u₂ := by show u₁ + x 3 * (u₂ - u₁) = u₂; rw [show x 3 = 1 from e0]; ring
      rw [k2 x a b, show σ x = (x₂ - u₂ - β + v x) / κ by show (X (u x) - u x - β + v x) / κ = _; rw [eu, X2], eu, X2]
      exact (near (wn _ (m x hx 2))).2.1
  · rintro ⟨e2, e3⟩
    have e2 : σ x - Λ * ((2 * x 1 - 1) - (2 * x 0 - 1)) = 0 := e2
    have e3 : Λ * σ x + ((2 * x 1 - 1) - (2 * x 0 - 1)) = 0 := e3
    have σ0 : σ x * κ = 0 := by rw [hκ]; linear_combination e2 + Λ * e3
    rw [σκ] at σ0
    have hu := um x hx
    have r1 := par_mono sl o₁ (oX _ hu) hu.1
    have r2 := par_mono sl (oX _ hu) o₂ hu.2
    have σ0 : X (u x) - u x - β + (2 * x 2 - 1) * δ = 0 := σ0
    rcases (near (wn _ (m x hx 2))).2.2 with q | q
    · linarith [q.2.2, r2.2]
    · linarith [r1.2]

/-- No robust square with corners on members of `F`. -/
def NoSq (F : Set Mem) : Prop := ∀ Y : Fin 4 → Mem, (∀ j, Y j ∈ F) → ¬ RobSq Y

/-- **Shearing**: two points of one member on the same side of the line `ℓ`; their shifts by `s` along `ℓ`, `s` the height over `ℓ`, lie on one member. -/
theorem shear (h : FamS Λ F) (ns : NoSq F) (hℓ : ℓ ∈ F) (L : IsLine ℓ Λ β) (hY : Y ∈ F) {x₁ y₁ x₂ y₂ : ℝ} (o₁ : Y.On x₁ y₁) (o₂ : Y.On x₂ y₂)
    (sg : (0 < ht Λ β x₁ y₁ ∧ 0 < ht Λ β x₂ y₂) ∨ (ht Λ β x₁ y₁ < 0 ∧ ht Λ β x₂ y₂ < 0)) :
    ∃ V ∈ F, V.On (x₁ + ht Λ β x₁ y₁) (y₁ + Λ * ht Λ β x₁ y₁) ∧ V.On (x₂ + ht Λ β x₂ y₂) (y₂ + Λ * ht Λ β x₂ y₂) := by
  have κ0 : 0 < 1 + Λ ^ 2 := by positivity
  -- ordered parameters
  have key : ∀ x₁ y₁ x₂ y₂ : ℝ, Y.On x₁ y₁ → Y.On x₂ y₂ → ((0 < ht Λ β x₁ y₁ ∧ 0 < ht Λ β x₂ y₂) ∨ (ht Λ β x₁ y₁ < 0 ∧ ht Λ β x₂ y₂ < 0)) → (Λ + 1) * x₁ - y₁ ≤ (Λ + 1) * x₂ - y₂ →
      ∃ V ∈ F, V.On (x₁ + ht Λ β x₁ y₁) (y₁ + Λ * ht Λ β x₁ y₁) ∧ V.On (x₂ + ht Λ β x₂ y₂) (y₂ + Λ * ht Λ β x₂ y₂) := by
    intro x₁ y₁ x₂ y₂ o₁ o₂ sg uu
    have e : ∀ x y : ℝ, (Λ + 1) * x - ((Λ + 1) * x - y) = y := fun x y => by ring
    have e' : ∀ x y : ℝ, (x - ((Λ + 1) * x - y) - β) / (1 + Λ ^ 2) = ht Λ β x y := fun x y => by unfold ht; congr 1; ring
    have e'' : ∀ x y : ℝ, x - ((Λ + 1) * x - y) - β = ht Λ β x y * (1 + Λ ^ 2) := fun x y => by rw [← e', div_mul_cancel₀ _ κ0.ne']
    have four := fun (Z : Mem) (s : ℝ × ℝ → ℝ) (hs : IsSide Z s) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) => shear_four (Z := Z) (h.slope Y hY) L (x₁ := x₁) (x₂ := x₂) (u₁ := (Λ + 1) * x₁ - y₁) (u₂ := (Λ + 1) * x₂ - y₂)
      (by rwa [e]) (by rwa [e]) uu (by rw [e'', e'']; exact sg.imp (fun q => ⟨mul_pos q.1 κ0, mul_pos q.2 κ0⟩) fun q => ⟨mul_neg_of_neg_of_pos q.1 κ0, mul_neg_of_neg_of_pos q.2 κ0⟩) hτ hs
    simp only [e, e'] at four
    rcases separate h.fam (x₁ + ht Λ β x₁ y₁) (y₁ + Λ * ht Λ β x₁ y₁) (x₂ + ht Λ β x₂ y₂) (y₂ + Λ * ht Λ β x₂ y₂) with q | ⟨Z, hZ, a, b⟩ | ⟨Z, hZ, a, b⟩
    · exact q
    · obtain ⟨s, hs⟩ := Z.side
      exact absurd (four Z s hs (-1) (Or.inr rfl) (by linarith [(hs.pos _ _).2 a]) (by linarith [(hs.neg _ _).2 b])) (ns _ fun j => by fin_cases j <;> assumption)
    · obtain ⟨s, hs⟩ := Z.side
      exact absurd (four Z s hs 1 (Or.inl rfl) (by linarith [(hs.neg _ _).2 a]) (by linarith [(hs.pos _ _).2 b])) (ns _ fun j => by fin_cases j <;> assumption)
  rcases le_total ((Λ + 1) * x₁ - y₁) ((Λ + 1) * x₂ - y₂) with j | j
  · exact key _ _ _ _ o₁ o₂ sg j
  · obtain ⟨V, hV, a, b⟩ := key _ _ _ _ o₂ o₁ (sg.imp And.symm And.symm) j
    exact ⟨V, hV, b, a⟩

/-- Shearing `n` times. -/
theorem shear_iter (h : FamS Λ F) (ns : NoSq F) (hℓ : ℓ ∈ F) (L : IsLine ℓ Λ β) (hY : Y ∈ F) {x₁ y₁ x₂ y₂ : ℝ} (o₁ : Y.On x₁ y₁) (o₂ : Y.On x₂ y₂)
    (sg : (0 < ht Λ β x₁ y₁ ∧ 0 < ht Λ β x₂ y₂) ∨ (ht Λ β x₁ y₁ < 0 ∧ ht Λ β x₂ y₂ < 0)) (n : ℕ) :
    ∃ V ∈ F, V.On (x₁ + n * ht Λ β x₁ y₁) (y₁ + Λ * (n * ht Λ β x₁ y₁)) ∧ V.On (x₂ + n * ht Λ β x₂ y₂) (y₂ + Λ * (n * ht Λ β x₂ y₂)) := by
  induction n with
  | zero => exact ⟨Y, hY, by simpa using o₁, by simpa using o₂⟩
  | succ n ih =>
    obtain ⟨V, hV, a, b⟩ := ih
    obtain ⟨W, hW, a', b'⟩ := shear h ns hℓ L hV a b (by rwa [ht_shift, ht_shift])
    rw [ht_shift] at a' b'
    refine ⟨W, hW, ?_, ?_⟩
    · convert a' using 1 <;> push_cast <;> ring
    · convert b' using 1 <;> push_cast <;> ring

/-- **One height on each side.** -/
theorem one_height (h : FamS Λ F) (ns : NoSq F) (hℓ : ℓ ∈ F) (L : IsLine ℓ Λ β) (hY : Y ∈ F) {x₁ y₁ x₂ y₂ : ℝ} (o₁ : Y.On x₁ y₁) (o₂ : Y.On x₂ y₂)
    (sg : (0 < ht Λ β x₁ y₁ ∧ 0 < ht Λ β x₂ y₂) ∨ (ht Λ β x₁ y₁ < 0 ∧ ht Λ β x₂ y₂ < 0)) : ht Λ β x₁ y₁ ≤ ht Λ β x₂ y₂ := by
  by_contra k
  push Not at k
  have κ0 : 0 < 1 + Λ ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((x₂ - x₁) / (ht Λ β x₁ y₁ - ht Λ β x₂ y₂))
  rw [div_lt_iff₀ (by linarith)] at hn
  obtain ⟨V, hV, a, b⟩ := shear_iter h ns hℓ L hY o₁ o₂ sg n
  have := h.slope V hV _ _ (show x₂ + n * ht Λ β x₂ y₂ < x₁ + n * ht Λ β x₁ y₁ by linarith) _ _ b.1 a.2
  have k' : (y₂ - Λ * x₂ - β) < y₁ - Λ * x₁ - β := by unfold ht at k; exact (div_lt_div_iff_of_pos_right κ0).1 k
  linarith

/-- **One bounded side of the slopes.** A closed ordered covering family whose chords all have slope `≤ Λ`, which contains a line of slope `Λ` and has no robust square, consists of parallel lines; the only other members are the two improper ones `≡ ∞`, `≡ -∞`. -/
theorem flat (h : FamS Λ F) (ns : NoSq F) (hℓ : ℓ ∈ F) (L : IsLine ℓ Λ β) : ∀ Y ∈ F, (∃ β', IsLine Y Λ β') ∨ (∀ x, Y.lo x = ⊤ ∧ Y.hi x = ⊤) ∨ ∀ x, Y.lo x = ⊥ ∧ Y.hi x = ⊥ := by
  intro Y hY
  have κ0 : 0 < 1 + Λ ^ 2 := by positivity
  have sl := h.slope Y hY
  -- no interval of values of `y - Λ x`
  have thin : ∀ v₁ v₂ : ℝ, v₁ < v₂ → (∀ v ∈ Ioo v₁ v₂, ∃ x, Y.On x (Λ * x + v)) → False := fun v₁ v₂ vv H => by
    have hv : ∀ x v, ht Λ β x (Λ * x + v) = (v - β) / (1 + Λ ^ 2) := fun x v => by unfold ht; congr 1; ring
    have two : ∀ v v' : ℝ, v ∈ Ioo v₁ v₂ → v' ∈ Ioo v₁ v₂ → v' < v → ((β < v ∧ β < v') ∨ (v < β ∧ v' < β)) → False := fun v v' hv1 hv2 lt sg => by
      obtain ⟨x, o⟩ := H v hv1
      obtain ⟨x', o'⟩ := H v' hv2
      have := one_height h ns hℓ L hY o o' (by
        rw [hv, hv]
        exact sg.imp (fun q => ⟨div_pos (by linarith [q.1]) κ0, div_pos (by linarith [q.2]) κ0⟩) fun q => ⟨div_neg_of_neg_of_pos (by linarith [q.1]) κ0, div_neg_of_neg_of_pos (by linarith [q.2]) κ0⟩)
      rw [hv, hv] at this
      have := (div_le_div_iff_of_pos_right κ0).1 this
      linarith
    rcases lt_or_ge β v₂ with j | j
    · have a := le_max_left v₁ β; have b := le_max_right v₁ β
      have c : max v₁ β < v₂ := max_lt vv j
      exact two ((max v₁ β + 2 * v₂) / 3) ((2 * max v₁ β + v₂) / 3) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
    · exact two ((v₁ + 2 * v₂) / 3) ((2 * v₁ + v₂) / 3) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
  -- values between a high place and a later low place
  have fall : ∀ z z' v₁ v₂ : ℝ, z ≤ z' → v₁ < v₂ → ((Λ * z + v₂ : ℝ) : EReal) ≤ Y.hi z → Y.lo z' ≤ ((Λ * z' + v₁ : ℝ) : EReal) → False := fun z z' v₁ v₂ zz vv a b => thin v₁ v₂ vv fun v hv => by
    obtain ⟨x, -, o⟩ := cross_line Y (μ := Λ) (v := v) zz ((EReal.coe_le_coe_iff.2 (by linarith [hv.2])).trans a) (b.trans (EReal.coe_le_coe_iff.2 (by linarith [hv.1])))
    exact ⟨x, o⟩
  by_cases P : ∃ x y : ℝ, Y.On x y
  · obtain ⟨x₀, y₀, o⟩ := P
    refine Or.inl ⟨y₀ - Λ * x₀, fun x => ?_⟩
    have e0 : Λ * x₀ + (y₀ - Λ * x₀) = y₀ := by ring
    have lo : ((Λ * x + (y₀ - Λ * x₀) : ℝ) : EReal) ≤ Y.lo x := not_lt.1 fun k => by
      obtain ⟨y, k1, k2⟩ := EReal.lt_iff_exists_real_btwn.1 k
      have k2 := EReal.coe_lt_coe_iff.1 k2
      rcases lt_or_ge x x₀ with j | j
      · have := sl x x₀ j y y₀ k1.le o.2; linarith
      · exact fall x₀ x (y - Λ * x) (y₀ - Λ * x₀) j (by linarith) (by rw [e0]; exact o.2) (by rw [show Λ * x + (y - Λ * x) = y by ring]; exact k1.le)
    have hi : Y.hi x ≤ ((Λ * x + (y₀ - Λ * x₀) : ℝ) : EReal) := not_lt.1 fun k => by
      obtain ⟨y, k1, k2⟩ := EReal.lt_iff_exists_real_btwn.1 k
      have k1 := EReal.coe_lt_coe_iff.1 k1
      rcases lt_or_ge x₀ x with j | j
      · have := sl x₀ x j y₀ y o.1 k2.le; linarith
      · exact fall x x₀ (y₀ - Λ * x₀) (y - Λ * x) j (by linarith) (by rw [show Λ * x + (y - Λ * x) = y by ring]; exact k2.le) (by rw [e0]; exact o.1)
    exact ⟨le_antisymm ((Y.le x).trans hi) lo, le_antisymm hi (lo.trans (Y.le x))⟩
  · right
    push Not at P
    -- every fibre is `{∞}` or `{-∞}`
    have dich : ∀ x, Y.lo x = ⊤ ∨ Y.hi x = ⊥ := fun x => by
      by_contra k
      push Not at k
      have : ∃ y : ℝ, Y.lo x ≤ y ∧ (y : EReal) ≤ Y.hi x := by
        rcases (Y.le x).eq_or_lt with e | e
        · obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = Y.lo x := ⟨(Y.lo x).toReal, EReal.coe_toReal k.1 (e ▸ k.2)⟩
          exact ⟨r, hr.ge, (hr.trans e).le⟩
        · obtain ⟨r, a, b⟩ := EReal.lt_iff_exists_real_btwn.1 e
          exact ⟨r, a.le, b.le⟩
      obtain ⟨y, a, b⟩ := this
      exact P x y ⟨a, b⟩
    by_cases A : ∃ x, Y.lo x = ⊤
    · obtain ⟨x₀, a⟩ := A
      have a' : Y.hi x₀ = ⊤ := top_le_iff.1 (a ▸ Y.le x₀)
      have : ∀ x, Y.lo x = ⊤ := fun x => (dich x).resolve_right fun k => by
        have k' : Y.lo x = ⊥ := le_bot_iff.1 (k ▸ Y.le x)
        rcases lt_trichotomy x x₀ with j | j | j
        · have := sl x x₀ j 0 (Λ * (x₀ - x) + 1) (by rw [k']; exact bot_le) (by rw [a']; exact le_top); linarith
        · rw [j, a] at k'; exact absurd k' top_ne_bot
        · obtain ⟨z, -, o⟩ := cross_line Y (μ := Λ) (v := 0) j.le (by rw [a']; exact le_top) (by rw [k']; exact bot_le)
          exact P _ _ o
      exact Or.inl fun x => ⟨this x, top_le_iff.1 (this x ▸ Y.le x)⟩
    · push Not at A
      exact Or.inr fun x => ⟨le_bot_iff.1 (((dich x).resolve_left (A x)) ▸ Y.le x), (dich x).resolve_left (A x)⟩

#print axioms shear_four
#print axioms shear
#print axioms flat
end Gap.ParW551
