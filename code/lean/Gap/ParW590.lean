import Mathlib

/-!
# ParW590: four functions with sum zero on all images of four points are polynomials of degree ≤ 2

Not used by the theorems that the papers name; other files here import it. The equation is `Σ_j p_j(α + βz_j) = 0` for all `α, β ∈ ℂ`, called (4.2) here and in ParW591.

**In plain words.** Four real functions on the plane add up to zero at the corners of every square (one function for each corner). Then each of them is a polynomial of degree at most 2.

* `third_diff`: all third differences of each `p_j` vanish. Finite differences along the motions that fix one of the three other points; no smoothing and **no continuity**.
* `quadratic_of_third_diff`: a continuous real function with vanishing third differences is constant + linear + quadratic form (Fréchet's equation of order 3, on any real topological vector space).
* **`degree_le_two`**: the two together.

The points `z_j` need only be **distinct**: that they are the corners of a square is not used for the degree.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW590

/-- Equation (4.2). -/
def Sol (z : Fin 4 → ℂ) (p : Fin 4 → ℂ → ℝ) : Prop := ∀ α β : ℂ, ∑ j, p j (α + β * z j) = 0

/-- The third difference of `f` at `x` in the directions `h, k, l`. -/
def D3 {E : Type*} [Add E] (f : E → ℝ) (x h k l : E) : ℝ :=
  f (x + h + k + l) - f (x + h + k) - f (x + h + l) - f (x + k + l) + f (x + h) + f (x + k) + f (x + l) - f x

/-- **Third differences vanish.** For four distinct points; no continuity. -/
theorem third_diff {z : Fin 4 → ℂ} (hz : Function.Injective z) {p : Fin 4 → ℂ → ℝ} (H : Sol z p) (j : Fin 4) (x h k l : ℂ) :
    D3 (p j) x h k l = 0 := by
  -- the three other indices
  obtain ⟨a, b, c, ha, hb, hc, hs⟩ : ∃ a b c : Fin 4, a ≠ j ∧ b ≠ j ∧ c ≠ j ∧ ∀ F : Fin 4 → ℝ, ∑ i, F i = F j + F a + F b + F c := by
    fin_cases j
    · exact ⟨1, 2, 3, by decide, by decide, by decide, fun F => by simp [Fin.sum_univ_four]⟩
    · exact ⟨0, 2, 3, by decide, by decide, by decide, fun F => by simp [Fin.sum_univ_four]; ring⟩
    · exact ⟨0, 1, 3, by decide, by decide, by decide, fun F => by simp [Fin.sum_univ_four]; ring⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, fun F => by simp [Fin.sum_univ_four]; ring⟩
  have na : z j - z a ≠ 0 := sub_ne_zero.2 fun e => ha (hz e).symm
  have nb : z j - z b ≠ 0 := sub_ne_zero.2 fun e => hb (hz e).symm
  have nc : z j - z c ≠ 0 := sub_ne_zero.2 fun e => hc (hz e).symm
  obtain ⟨u, rfl⟩ : ∃ u, h = u * (z j - z a) := ⟨h / (z j - z a), by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, k = v * (z j - z b) := ⟨k / (z j - z b), by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, l = w * (z j - z c) := ⟨l / (z j - z c), by field_simp⟩
  -- the motion `x + βz - ...` in which the corner `j` moves by `s u, t v, q w`
  have key : ∀ s t q : ℂ, p j (x + s * (u * (z j - z a)) + t * (v * (z j - z b)) + q * (w * (z j - z c)))
      + p a (x + t * (v * (z a - z b)) + q * (w * (z a - z c))) + p b (x + s * (u * (z b - z a)) + q * (w * (z b - z c)))
      + p c (x + s * (u * (z c - z a)) + t * (v * (z c - z b))) = 0 := fun s t q => by
    have := H (x - s * u * z a - t * v * z b - q * w * z c) (s * u + t * v + q * w)
    rw [hs] at this
    rw [show x - s * u * z a - t * v * z b - q * w * z c + (s * u + t * v + q * w) * z j = x + s * (u * (z j - z a)) + t * (v * (z j - z b)) + q * (w * (z j - z c)) by ring,
      show x - s * u * z a - t * v * z b - q * w * z c + (s * u + t * v + q * w) * z a = x + t * (v * (z a - z b)) + q * (w * (z a - z c)) by ring,
      show x - s * u * z a - t * v * z b - q * w * z c + (s * u + t * v + q * w) * z b = x + s * (u * (z b - z a)) + q * (w * (z b - z c)) by ring,
      show x - s * u * z a - t * v * z b - q * w * z c + (s * u + t * v + q * w) * z c = x + s * (u * (z c - z a)) + t * (v * (z c - z b)) by ring] at this
    exact this
  have e000 := key 0 0 0
  have e100 := key 1 0 0
  have e010 := key 0 1 0
  have e001 := key 0 0 1
  have e110 := key 1 1 0
  have e101 := key 1 0 1
  have e011 := key 0 1 1
  have e111 := key 1 1 1
  simp only [zero_mul, one_mul, add_zero] at e000 e100 e010 e001 e110 e101 e011 e111
  unfold D3
  linarith

/-- **Fréchet's equation of order 3**: a continuous function whose third differences vanish is constant + linear + quadratic form. -/
theorem quadratic_of_third_diff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → ℝ} (hf : Continuous f) (H : ∀ x h k l, D3 f x h k l = 0) :
    ∃ (L : E →L[ℝ] ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ), (∀ x y, B x y = B y x) ∧ (∀ y, Continuous (B y)) ∧ ∀ x, f x = f 0 + L x + B x x := by
  let b : E → E → ℝ := fun x y => (f (x + y) - f x - f y + f 0) / 2
  have b_symm : ∀ x y, b x y = b y x := fun x y => by simp only [b, add_comm x y]; ring
  have b_add : ∀ x y y', b x (y + y') = b x y + b x y' := fun x y y' => by
    have := H 0 x y y'
    simp only [D3, zero_add] at this
    simp only [b, ← add_assoc]
    linarith
  have b_cont : ∀ x, Continuous (b x) := fun x => by fun_prop
  let B1 : E → E →L[ℝ] ℝ := fun x => (AddMonoidHom.mk' (b x) (b_add x)).toRealLinearMap (b_cont x)
  have B1a : ∀ x y, B1 x y = b x y := fun x y => rfl
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x => (B1 x : E →ₗ[ℝ] ℝ)
      map_add' := fun x x' => by
        ext y
        simp only [ContinuousLinearMap.coe_coe, LinearMap.add_apply, B1a]
        rw [b_symm, b_add, b_symm y x, b_symm y x']
      map_smul' := fun t x => by
        ext y
        simp only [ContinuousLinearMap.coe_coe, LinearMap.smul_apply, B1a, RingHom.id_apply]
        rw [b_symm, b_symm x y, ← B1a, ← B1a, map_smul] }
  have Ba : ∀ x y, B x y = b x y := fun x y => rfl
  let a : E → ℝ := fun x => f x - f 0 - b x x
  have a_add : ∀ x y, a (x + y) = a x + a y := fun x y => by
    have h1 : b (x + y) (x + y) = b x x + 2 * b x y + b y y := by
      rw [b_add, b_symm (x + y) x, b_symm (x + y) y, b_add, b_add, b_symm y x]; ring
    simp only [a, h1]
    simp only [b]
    ring
  have a_cont : Continuous a := by fun_prop
  refine ⟨(AddMonoidHom.mk' a a_add).toRealLinearMap a_cont, B, fun x y => b_symm x y, fun y => b_cont y, fun x => ?_⟩
  have : ((AddMonoidHom.mk' a a_add).toRealLinearMap a_cont) x = f x - f 0 - b x x := rfl
  rw [this, Ba]
  ring

/-- A real quadratic form on `ℂ` in the form `a|ζ|² + Re(bζ²)`. -/
lemma form_complex (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) :
    ∃ (a : ℝ) (b : ℂ), ∀ ζ : ℂ, B ζ ζ = a * Complex.normSq ζ + (b * ζ ^ 2).re := by
  refine ⟨(B 1 1 + B Complex.I Complex.I) / 2, ⟨(B 1 1 - B Complex.I Complex.I) / 2, -B 1 Complex.I⟩, fun ζ => ?_⟩
  have h : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by
    apply Complex.ext <;> simp
  have h1 : B ζ ζ = ζ.re ^ 2 * B 1 1 + 2 * ζ.re * ζ.im * B 1 Complex.I + ζ.im ^ 2 * B Complex.I Complex.I := by
    conv_lhs => rw [h]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB Complex.I 1]
    ring
  rw [h1]
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- A real linear form on `ℂ` in the form `Re(λ̄ζ)`. -/
lemma lin_complex (L : ℂ →L[ℝ] ℝ) : ∃ l : ℂ, ∀ ζ : ℂ, L ζ = ((starRingEnd ℂ) l * ζ).re := by
  refine ⟨⟨L 1, L Complex.I⟩, fun ζ => ?_⟩
  have h : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Continuous solutions of (4.2)**, for four distinct points: `p_j(ζ) = p_j(0) + Re(λ̄_jζ) + a_j|ζ|² + Re(b_jζ²)`. -/
theorem degree_le_two {z : Fin 4 → ℂ} (hz : Function.Injective z) {p : Fin 4 → ℂ → ℝ} (hp : ∀ j, Continuous (p j)) (H : Sol z p) :
    ∃ (l : Fin 4 → ℂ) (a : Fin 4 → ℝ) (b : Fin 4 → ℂ), ∀ j ζ,
      p j ζ = p j 0 + ((starRingEnd ℂ) (l j) * ζ).re + (a j * Complex.normSq ζ + (b j * ζ ^ 2).re) := by
  have : ∀ j, ∃ (l : ℂ) (a : ℝ) (b : ℂ), ∀ ζ, p j ζ = p j 0 + ((starRingEnd ℂ) l * ζ).re + (a * Complex.normSq ζ + (b * ζ ^ 2).re) := fun j => by
    obtain ⟨L, B, hB, -, h⟩ := quadratic_of_third_diff (hp j) (third_diff hz H j)
    obtain ⟨l, hl⟩ := lin_complex L
    obtain ⟨a, b, hab⟩ := form_complex B hB
    exact ⟨l, a, b, fun ζ => by rw [h ζ, hl, hab]⟩
  choose l a b h using this
  exact ⟨l, a, b, h⟩

end Gap.ParW590

#print axioms Gap.ParW590.third_diff
#print axioms Gap.ParW590.quadratic_of_third_diff
#print axioms Gap.ParW590.degree_le_two
