import Mathlib
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# ParW95: the Jacobian of the squares on the translates of one graph

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

**Chart.** The translates of the graph of `f` in the direction `(0, 1)`. Chart `(p, u, v)`: `p` is the abscissa of the centre of a square, `(u, v)` the half diagonal; the corners 0, 1, 2, 3 have the abscissae `p + u, p − v, p − u, p + v`.
The reduced corner map is `G(p,u,v) = (S_v − S_u, 2v − D_u, 2u + D_v)` with `S_u = f(p+u) + f(p−u)`, `D_u = f(p+u) − f(p−u)`. `a, b, c, d` are the slopes at `p + u, p − u, p + v, p − v`.

* (B) `det DG = 4E(a,b,c,d)` as a Fréchet derivative, for `f` differentiable at the four abscissae (`hasFDerivAt_G`, `det_DG`); `E(a,b,a,b) = −(a−b)²` on squares with a side along `(0, 1)`; `E` is multi-affine without a monomial `abcd`, and any three of the forms `x, y, z, w = x + y − z` are independent. For affine `f` the image of `G` lies in a plane.
* (A) Frequencies, in the algebra `ℂ[ℤ³]` (`AddMonoidAlgebra`): for `f′ = k + ψ`, `ψ` a finite trigonometric sum without constant term, the coefficient of `E(f′)` at `(n, 0, −n)` is `−2 ψ_n ψ_{−n}`; so the pairing of `𝒥 = 4E(f′)` with `cos(n(x − z))` is `−8|ψ_n|² = −8n²|f̂(n)|²`; the other monomials contribute 0.
* (A′) An odd integrand has the integral `0` (over `ℝ` and over `[−A, A]`); autocorrelations are even.
* (C) `sign(Ψ₁ − Ψ₂) = sign Δ` on `N` for `f` strictly increasing on `[−1,0]` and strictly decreasing on `[0,1]`; the far corners `A′, B′` form a square with `A, B`; `(α, β) ↦ (f(β) − f(α), β − α)` is injective.
-/

namespace Gap.ParW95

open Complex Real Set Filter Topology

/-! ## (B) The Jacobian `4E` -/

/-- The Jacobian polynomial. -/
def E (a b c d : ℝ) : ℝ :=
  a * b * (c + d) - c * d * (a + b) + (a + b) - (c + d) + (b - a) * (c - d)

/-- The reduced corner map of a translation bundle in the chart `X = (p, u, v)`. -/
def G (f : ℝ → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![f (X 0 + X 2) + f (X 0 - X 2) - f (X 0 + X 1) - f (X 0 - X 1),
    2 * X 2 - (f (X 0 + X 1) - f (X 0 - X 1)),
    2 * X 1 + (f (X 0 + X 2) - f (X 0 - X 2))]

/-- The matrix of partial derivatives (rows: components of `G`; columns: `p, u, v`). -/
def MG (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c + d - a - b, -(a - b), c - d;
     -(a - b), -(a + b), 2;
     c - d, 2, c + d]

/-- **Lemma 4.5, algebraic part**: `det = 4E`. -/
theorem det_MG (a b c d : ℝ) : (MG a b c d).det = 4 * E a b c d := by
  simp [MG, E, Matrix.det_fin_three]; ring

/-- Coordinate functional. -/
def pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma hd_comp {f : ℝ → ℝ} {s : ℝ} (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (X : Fin 3 → ℝ) (h : HasDerivAt f s (L X)) :
    HasFDerivAt (fun Y => f (L Y)) (s • L) X :=
  h.comp_hasFDerivAt (f := fun Y => L Y) X L.hasFDerivAt

/-- **Lemma 4.5 (analytic part)**: if `f` has derivatives `a, b, c, d` at `p + u, p − u, p + v, p − v`, then `G` is
Fréchet differentiable at `(p, u, v)` with matrix `MG a b c d`. -/
theorem hasFDerivAt_G (f : ℝ → ℝ) (X : Fin 3 → ℝ) (a b c d : ℝ)
    (ha : HasDerivAt f a (X 0 + X 1)) (hb : HasDerivAt f b (X 0 - X 1))
    (hc : HasDerivAt f c (X 0 + X 2)) (hd : HasDerivAt f d (X 0 - X 2)) :
    HasFDerivAt (G f) (LinearMap.toContinuousLinearMap (Matrix.toLin' (MG a b c d))) X := by
  have Ha := hd_comp (pr 0 + pr 1) X (by simpa [pr] using ha)
  have Hb := hd_comp (pr 0 - pr 1) X (by simpa [pr] using hb)
  have Hc := hd_comp (pr 0 + pr 2) X (by simpa [pr] using hc)
  have Hd := hd_comp (pr 0 - pr 2) X (by simpa [pr] using hd)
  simp only [pr, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.proj_apply] at Ha Hb Hc Hd
  have H2 : HasFDerivAt (fun Y : Fin 3 → ℝ => Y 2) (pr 2) X := (pr 2).hasFDerivAt
  have H1 : HasFDerivAt (fun Y : Fin 3 → ℝ => Y 1) (pr 1) X := (pr 1).hasFDerivAt
  refine hasFDerivAt_pi'' (fun i => ?_)
  fin_cases i
  · refine (((Hc.add Hd).sub Ha).sub Hb).congr_fderiv ?_
    ext h; simp [pr, MG, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · refine ((H2.const_mul 2).sub (Ha.sub Hb)).congr_fderiv ?_
    ext h; simp [pr, MG, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · refine ((H1.const_mul 2).add (Hc.sub Hd)).congr_fderiv ?_
    ext h; simp [pr, MG, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- **Lemma 4.5**: the Jacobian determinant of `G` is `4E(a, b, c, d)`. -/
theorem det_DG (f : ℝ → ℝ) (X : Fin 3 → ℝ) (a b c d : ℝ)
    (ha : HasDerivAt f a (X 0 + X 1)) (hb : HasDerivAt f b (X 0 - X 1))
    (hc : HasDerivAt f c (X 0 + X 2)) (hd : HasDerivAt f d (X 0 - X 2)) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), HasFDerivAt (G f) L X ∧
      LinearMap.det (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 4 * E a b c d :=
  ⟨_, hasFDerivAt_G f X a b c d ha hb hc hd, by
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin', det_MG]⟩

/-- Squares with a side along `e` (`u = v`: `c = a`, `d = b`): `E = −(a − b)²`, so `det DG = −4(a − b)²`. -/
theorem E_side (a b : ℝ) : E a b a b = -(a - b) ^ 2 := by unfold E; ring

/-- Known answer `f = x²` (slopes `2(p ± u)`, `u = v`): `det DG = −64u²`. -/
theorem E_square_known (p u : ℝ) : 4 * E (2 * (p + u)) (2 * (p - u)) (2 * (p + u)) (2 * (p - u)) = -64 * u ^ 2 := by
  unfold E; ring

/-- Known answer, Theorem 4.10's check: `f = x²/2` on the slice `z = x` (`c = a`, `d = b`, slopes `x, y`):
`E = −(x − y)²`. -/
theorem E_slice_half (x y : ℝ) : E x y x y = -(x - y) ^ 2 := E_side x y

/-- **Negative case (equal slopes)**: `E(k,k,k,k) = 0`. -/
theorem E_const (k : ℝ) : E k k k k = 0 := by unfold E; ring

/-- **Negative case (affine leaf)**: for `f x = k x + m`, `G₁ ≡ 0`: the image of `G` lies in the plane `{G₁ = 0}`. -/
theorem G_affine_first (k m : ℝ) (X : Fin 3 → ℝ) : G (fun x => k * x + m) X 0 = 0 := by
  simp [G]; ring

/-- ... hence no open set (in particular no neighbourhood of a value, as a non-zero local degree would require) lies
in the image of `G`: the point `G X + t e₁` is not a value for `t ≠ 0`. -/
theorem G_affine_not_open (k m : ℝ) (X : Fin 3 → ℝ) (t : ℝ) (ht : t ≠ 0) :
    ∀ Y, G (fun x => k * x + m) Y ≠ G (fun x => k * x + m) X + Pi.single 0 t := by
  intro Y hY
  have := congrFun hY 0
  rw [G_affine_first, Pi.add_apply, G_affine_first] at this
  simp at this; exact ht this.symm

/-! ### The tensor form: `E` is multi-affine with no `abcd` monomial -/

/-- `E` is affine in each slope (second differences vanish). -/
theorem E_affine (a b c d h : ℝ) :
    E (a + h) b c d - 2 * E a b c d + E (a - h) b c d = 0 ∧
    E a (b + h) c d - 2 * E a b c d + E a (b - h) c d = 0 ∧
    E a b (c + h) d - 2 * E a b c d + E a b (c - h) d = 0 ∧
    E a b c (d + h) - 2 * E a b c d + E a b c (d - h) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold E <;> ring

/-- No monomial of `E` involves all four slopes: the fourth mixed difference at `0` is `0`. -/
theorem E_no_abcd (a b c d : ℝ) :
    E a b c d - E 0 b c d - E a 0 c d - E a b 0 d - E a b c 0
      + E 0 0 c d + E 0 b 0 d + E 0 b c 0 + E a 0 0 d + E a 0 c 0 + E a b 0 0
      - E 0 0 0 d - E 0 0 c 0 - E 0 b 0 0 - E a 0 0 0 + E 0 0 0 0 = 0 := by
  unfold E; ring

/-- The four linear forms `x, y, z, w = x + y − z` (rows): any three are independent. -/
theorem forms_three_independent :
    (!![(1:ℝ), 0, 0; 0, 1, 0; 0, 0, 1]).det ≠ 0 ∧ (!![(1:ℝ), 0, 0; 0, 1, 0; 1, 1, -1]).det ≠ 0 ∧
    (!![(1:ℝ), 0, 0; 0, 0, 1; 1, 1, -1]).det ≠ 0 ∧ (!![(0:ℝ), 1, 0; 0, 0, 1; 1, 1, -1]).det ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_three]

/-- The abscissae: `x = p + u, y = p − u, z = p + v` and `w = p − v = x + y − z`. -/
theorem w_eq (p u v : ℝ) : p - v = (p + u) + (p - u) - (p + v) := by ring

/-! ## (A) Frequency bookkeeping in the frequency algebra `ℂ[ℤ³]`

Variables `(x, y, z)` on the 3-torus, `w = x + y − z`. A trigonometric polynomial in `(x, y, z)` is an element of
`AddMonoidAlgebra ℂ (ℤ × ℤ × ℤ)`: `single (m₁, m₂, m₃) r` is `r·e^{i(m₁x + m₂y + m₃z)}`, and multiplication is the
convolution of frequencies. `ψ(t) = Σ_{k ∈ S} c_k e^{ikt}` gives `ψ(x), ψ(y), ψ(z), ψ(w)` with frequencies
`(k,0,0), (0,k,0), (0,0,k), (k,k,−k)`. The evaluation map to functions is an algebra hom (`ev_*` below), so the
coefficients are the Fourier coefficients (orthogonality of characters; standard, not formalised here). -/

/-- The polynomial `E` over any commutative ring. -/
def Eg {R : Type*} [CommRing R] (a b c d : R) : R :=
  a * b * (c + d) - c * d * (a + b) + (a + b) - (c + d) + (b - a) * (c - d)

theorem E_eq_Eg (a b c d : ℝ) : E a b c d = Eg a b c d := rfl

theorem Eg_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (a b c d : R) :
    φ (Eg a b c d) = Eg (φ a) (φ b) (φ c) (φ d) := by
  simp [Eg, map_add, map_mul, map_sub]

/-- **Prop 4.6's expansion** of `E` at `f′ = k + ψ` (a ring identity): linear, `2k`-quadratic, the quadratic
`(ψ_y − ψ_x)(ψ_z − ψ_w)`, and the cubic part. -/
theorem Eg_expand {R : Type*} [CommRing R] (k X Y Z W : R) :
    Eg (k + X) (k + Y) (k + Z) (k + W) =
      (k ^ 2 + 1) * (X + Y - Z - W) + 2 * k * (X * Y - Z * W) + (Y - X) * (Z - W)
        + (X * Y * (Z + W) - Z * W * (X + Y)) := by
  unfold Eg; ring

/-- **Theorem 4.10 step 3, the grouping**: the cubic part is `ψ_xψ_z(ψ_y − ψ_w) + ψ_yψ_w(ψ_x − ψ_z)`. -/
theorem cubic_group {R : Type*} [CommRing R] (X Y Z W : R) :
    X * Y * (Z + W) - Z * W * (X + Y) = X * Z * (Y - W) + Y * W * (X - Z) := by ring

/-- The quadratic part contains `−ψ_xψ_z − ψ_yψ_w` and the four others. -/
theorem quad_split {R : Type*} [CommRing R] (X Y Z W : R) :
    (Y - X) * (Z - W) = -(X * Z) - Y * W + (X * W + Y * Z) := by ring

abbrev Fr := ℤ × ℤ × ℤ
abbrev TA := AddMonoidAlgebra ℂ Fr

open AddMonoidAlgebra in
/-- A one-variable trigonometric sum placed on the frequency line `g`. -/
noncomputable def tp (S : Finset ℤ) (c : ℤ → ℂ) (g : ℤ → Fr) : TA := ∑ k ∈ S, single (g k) (c k)

def gx (k : ℤ) : Fr := (k, 0, 0)
def gy (k : ℤ) : Fr := (0, k, 0)
def gz (k : ℤ) : Fr := (0, 0, k)
def gw (k : ℤ) : Fr := (k, k, -k)

open AddMonoidAlgebra

lemma coeff_tp (S : Finset ℤ) (c : ℤ → ℂ) (g : ℤ → Fr) (m : Fr) :
    (tp S c g).coeff m = ∑ i ∈ S, if g i = m then c i else 0 := by
  simp only [tp, coeff_sum, coeff_single, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

lemma tp_mul2 (S : Finset ℤ) (c : ℤ → ℂ) (g h : ℤ → Fr) :
    tp S c g * tp S c h = ∑ i ∈ S, ∑ j ∈ S, single (g i + h j) (c i * c j) := by
  simp [tp, Finset.sum_mul_sum, single_mul_single]

lemma tp_mul3 (S : Finset ℤ) (c : ℤ → ℂ) (g h l : ℤ → Fr) :
    tp S c g * tp S c h * tp S c l =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, single (g i + h j + l k) (c i * c j * c k) := by
  rw [tp_mul2, tp, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [single_mul_single]

lemma coeff2 (S : Finset ℤ) (c : ℤ → ℂ) (g h : ℤ → Fr) (m : Fr) :
    (tp S c g * tp S c h).coeff m = ∑ i ∈ S, ∑ j ∈ S, if g i + h j = m then c i * c j else 0 := by
  simp only [tp_mul2, coeff_sum, coeff_single, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

lemma coeff3 (S : Finset ℤ) (c : ℤ → ℂ) (g h l : ℤ → Fr) (m : Fr) :
    (tp S c g * tp S c h * tp S c l).coeff m =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if g i + h j + l k = m then c i * c j * c k else 0 := by
  simp only [tp_mul3, coeff_sum, coeff_single, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

/-- The target frequency of `cos(n(x − z))`: `(n, 0, −n)`. -/
def tgt (n : ℤ) : Fr := (n, 0, -n)

section Freq
variable (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ)

/-- Linear monomials never reach `(n, 0, −n)`, `n ≠ 0`. -/
theorem lin_zero (hn : n ≠ 0) :
    (tp S c gx).coeff (tgt n) = 0 ∧ (tp S c gy).coeff (tgt n) = 0 ∧
    (tp S c gz).coeff (tgt n) = 0 ∧ (tp S c gw).coeff (tgt n) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coeff_tp] <;> refine Finset.sum_eq_zero (fun i _ => ?_) <;>
    simp only [gx, gy, gz, gw, tgt, Prod.mk.injEq] <;> split_ifs with h <;> try rfl
  all_goals omega

/-- The four quadratic monomials `ψ_xψ_y, ψ_zψ_w, ψ_xψ_w, ψ_yψ_z` never reach `(n, 0, −n)`, `n ≠ 0`
(Theorem 4.10 step 1). -/
theorem quad_other_zero (hn : n ≠ 0) :
    (tp S c gx * tp S c gy).coeff (tgt n) = 0 ∧ (tp S c gz * tp S c gw).coeff (tgt n) = 0 ∧
    (tp S c gx * tp S c gw).coeff (tgt n) = 0 ∧ (tp S c gy * tp S c gz).coeff (tgt n) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coeff2] <;>
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_)) <;>
    simp only [gx, gy, gz, gw, tgt, Prod.mk_add_mk, Prod.mk.injEq] <;> split_ifs with h <;> try rfl
  all_goals omega

lemma dsum (hS : ∀ k ∉ S, c k = 0) (a b : ℤ) (F : ℤ → ℤ → ℂ) (hF : ∀ i j, (i ∉ S ∨ j ∉ S) → F i j = 0) :
    (∑ i ∈ S, ∑ j ∈ S, if i = a ∧ j = b then F i j else 0) = F a b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ite_and, Finset.sum_ite_eq', ha, hb]
  · simp [ite_and, Finset.sum_ite_eq', ha, hb, hF a b (Or.inr hb)]
  · simp [ite_and, Finset.sum_ite_eq', ha, hF a b (Or.inl ha)]
  · simp [ite_and, Finset.sum_ite_eq', ha, hF a b (Or.inl ha)]

/-- **The two quadratic monomials that reach `(n, 0, −n)`**: `ψ_xψ_z` with `ψ_nψ_{−n}` and `ψ_yψ_w` with
`ψ_{−n}ψ_n`. -/
theorem quad_xz (hS : ∀ k ∉ S, c k = 0) : (tp S c gx * tp S c gz).coeff (tgt n) = c n * c (-n) := by
  rw [coeff2]
  have : ∀ i j : ℤ, (gx i + gz j = tgt n) ↔ (i = n ∧ j = -n) := by
    intro i j; simp only [gx, gz, tgt, Prod.mk_add_mk, Prod.mk.injEq]; omega
  simp only [this]
  exact dsum S c hS n (-n) (fun i j => c i * c j) (by
    rintro i j (h | h) <;> simp [hS _ h])

theorem quad_yw (hS : ∀ k ∉ S, c k = 0) : (tp S c gy * tp S c gw).coeff (tgt n) = c (-n) * c n := by
  rw [coeff2]
  have : ∀ i j : ℤ, (gy i + gw j = tgt n) ↔ (i = -n ∧ j = n) := by
    intro i j; simp only [gy, gw, tgt, Prod.mk_add_mk, Prod.mk.injEq]; omega
  simp only [this]
  exact dsum S c hS (-n) n (fun i j => c i * c j) (by
    rintro i j (h | h) <;> simp [hS _ h])

/-- **The cubic monomials contribute exactly 0** at `(n, 0, −n)` when `ψ` has no constant term (`c 0 = 0`): every
solution of the frequency equation has an index equal to `0`. -/
theorem cubic_zero (h0 : c 0 = 0) :
    (tp S c gx * tp S c gy * tp S c gz).coeff (tgt n) = 0 ∧
    (tp S c gx * tp S c gy * tp S c gw).coeff (tgt n) = 0 ∧
    (tp S c gx * tp S c gz * tp S c gw).coeff (tgt n) = 0 ∧
    (tp S c gy * tp S c gz * tp S c gw).coeff (tgt n) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coeff3] <;>
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))) <;>
    simp only [gx, gy, gz, gw, tgt, Prod.mk_add_mk, Prod.mk.injEq] <;> split_ifs with h <;> try rfl
  · obtain ⟨-, rfl, -⟩ : i = n ∧ j = 0 ∧ k = -n := by omega
    simp [h0]
  · obtain ⟨rfl, -, -⟩ : i = 0 ∧ j = -n ∧ k = n := by omega
    simp [h0]
  · obtain rfl : k = 0 := by omega
    simp [h0]
  · obtain ⟨-, rfl, -⟩ : i = -n ∧ j = 0 ∧ k = n := by omega
    simp [h0]

end Freq

/-! ### Assembly: the coefficient of `E(f′)` and of `𝒥 = 4E(f′)` at `(n, 0, −n)` -/

section Assembly
variable (S : Finset ℤ) (c : ℤ → ℂ) (k : ℂ) (n : ℤ)

/-- The model of `E(f′(x), f′(y), f′(z), f′(w))` for `f′ = k + ψ`. -/
noncomputable def Emodel : TA :=
  Eg (algebraMap ℂ TA k + tp S c gx) (algebraMap ℂ TA k + tp S c gy)
     (algebraMap ℂ TA k + tp S c gz) (algebraMap ℂ TA k + tp S c gw)

/-- The model of the Jacobian distribution `𝒥_f = 4E(f′)`. -/
noncomputable def Jmodel : TA := (4 : ℂ) • Emodel S c k

lemma Emodel_split :
    Emodel S c k =
      (k ^ 2 + 1) • (tp S c gx + tp S c gy - tp S c gz - tp S c gw)
      + (2 * k) • (tp S c gx * tp S c gy - tp S c gz * tp S c gw)
      + (-(tp S c gx * tp S c gz) - tp S c gy * tp S c gw + tp S c gx * tp S c gw + tp S c gy * tp S c gz)
      + (tp S c gx * tp S c gy * tp S c gz + tp S c gx * tp S c gy * tp S c gw
          - tp S c gx * tp S c gz * tp S c gw - tp S c gy * tp S c gz * tp S c gw) := by
  rw [Emodel, Eg_expand]
  simp only [Algebra.smul_def, map_add, map_pow, map_one, map_mul, map_ofNat]
  ring

/-- **Prop 4.6 / Theorem 4.10, frequency bookkeeping**: for `n ≠ 0` the coefficient of `E(f′)` at `(n, 0, −n)` is
`−(ψ_nψ_{−n} + ψ_{−n}ψ_n)`: only `−ψ_xψ_z − ψ_yψ_w` reach it. -/
theorem Emodel_coeff (hS : ∀ j ∉ S, c j = 0) (h0 : c 0 = 0) (hn : n ≠ 0) :
    (Emodel S c k).coeff (tgt n) = -(c n * c (-n) + c (-n) * c n) := by
  rw [Emodel_split]
  simp only [coeff_add, coeff_sub, coeff_neg, coeff_smul, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨l1, l2, l3, l4⟩ := lin_zero S c n hn
  obtain ⟨q1, q2, q3, q4⟩ := quad_other_zero S c n hn
  obtain ⟨c1, c2, c3, c4⟩ := cubic_zero S c n h0
  rw [l1, l2, l3, l4, q1, q2, q3, q4, c1, c2, c3, c4, quad_xz S c n hS, quad_yw S c n hS]
  ring

/-- Pairing with `cos(n(x − z)) = (e^{i n(x−z)} + e^{−i n(x−z)})/2`, normalised by the volume of the torus: by
orthogonality it is the mean of the coefficients at `(n, 0, −n)` and `(−n, 0, n)`. -/
noncomputable def pairCos (n : ℤ) (P : TA) : ℂ := (P.coeff (tgt n) + P.coeff (tgt (-n))) / 2

/-- **The pairing of `𝒥_f` with `cos(n(x − z))` is `−8ψ_nψ_{−n}`** (`n ≠ 0`). -/
theorem Jmodel_pair (hS : ∀ j ∉ S, c j = 0) (h0 : c 0 = 0) (hn : n ≠ 0) :
    pairCos n (Jmodel S c k) = -8 * (c n * c (-n)) := by
  have h1 := Emodel_coeff S c k n hS h0 hn
  have h2 := Emodel_coeff S c k (-n) hS h0 (neg_ne_zero.mpr hn)
  rw [neg_neg] at h2
  simp only [pairCos, Jmodel, coeff_smul, Finsupp.smul_apply, smul_eq_mul, h1, h2]
  ring

/-- **Real leaf** (`ψ_{−n} = conj ψ_n`): the pairing is `−8|ψ_n|² ≤ 0`. -/
theorem Jmodel_pair_real (hS : ∀ j ∉ S, c j = 0) (h0 : c 0 = 0) (hn : n ≠ 0)
    (hreal : ∀ j, c (-j) = starRingEnd ℂ (c j)) :
    pairCos n (Jmodel S c k) = -8 * (Complex.normSq (c n) : ℂ) := by
  rw [Jmodel_pair S c k n hS h0 hn, hreal, Complex.mul_conj]

/-- With `ψ = f₀′`, `ψ_n = i n f̂₀(n)`: the pairing is `−8 n² |f̂₀(n)|²`. -/
theorem Jmodel_pair_f (fh : ℤ → ℂ) (hc : ∀ j, c j = I * j * fh j)
    (hS : ∀ j ∉ S, c j = 0) (hn : n ≠ 0) (hreal : ∀ j, fh (-j) = starRingEnd ℂ (fh j)) :
    pairCos n (Jmodel S c k) = -8 * ((n : ℂ) ^ 2 * (Complex.normSq (fh n) : ℂ)) := by
  have h0 : c 0 = 0 := by rw [hc]; simp
  rw [Jmodel_pair S c k n hS h0 hn, hc, hc, hreal]
  have hm : fh n * starRingEnd ℂ (fh n) = (Complex.normSq (fh n) : ℂ) := Complex.mul_conj _
  push_cast
  linear_combination (-8 * I ^ 2 * (-(n : ℂ)) * n) * hm + (8 * (n:ℂ) ^ 2 * (Complex.normSq (fh n) : ℂ)) * Complex.I_sq

/-- **Negative case**: a frequency outside the spectrum gives pairing `0`. -/
theorem Jmodel_pair_outside (hS : ∀ j ∉ S, c j = 0) (h0 : c 0 = 0) (hn : n ≠ 0) (hout : n ∉ S) :
    pairCos n (Jmodel S c k) = 0 := by
  rw [Jmodel_pair S c k n hS h0 hn, hS n hout]; ring

/-- **Theorem 4.10 (b), periodic version**: for a real trigonometric `ψ` (no constant term), if `𝒥_f` pairs to `0`
with every `cos(n(x − z))`, `n ≠ 0`, then `ψ = 0`: `f` is affine. -/
theorem Jmodel_rigid (hS : ∀ j ∉ S, c j = 0) (h0 : c 0 = 0)
    (hreal : ∀ j, c (-j) = starRingEnd ℂ (c j)) (hJ : ∀ n : ℤ, n ≠ 0 → pairCos n (Jmodel S c k) = 0) :
    ∀ j, c j = 0 := by
  intro j
  by_cases hj : j = 0
  · rw [hj, h0]
  · have := hJ j hj
    rw [Jmodel_pair_real S c k j hS h0 hj hreal] at this
    have h8 : (Complex.normSq (c j) : ℂ) = 0 := by
      have := congrArg (fun z => z / (-8)) this; simpa using this
    exact Complex.normSq_eq_zero.mp (by exact_mod_cast h8)

end Assembly

/-! ### Known answers: `ψ = cos t` -/

/-- `ψ = cos t`: `S = {1, −1}`, `c_{±1} = 1/2`. -/
noncomputable def cCos (j : ℤ) : ℂ := if j = 1 ∨ j = -1 then 1 / 2 else 0

lemma cCos_supp : ∀ j ∉ ({1, -1} : Finset ℤ), cCos j = 0 := by
  intro j hj; simp at hj; simp [cCos, hj.1, hj.2]

/-- **Known answer**: `ψ = cos t`, `n = 1`: pairing `−8·(1/2)² = −2`. -/
theorem cos_pair_one (k : ℂ) : pairCos 1 (Jmodel {1, -1} cCos k) = -2 := by
  rw [Jmodel_pair _ _ k 1 cCos_supp (by simp [cCos]) one_ne_zero]
  norm_num [cCos]

/-- **Negative case**: `ψ = cos t`, `n = 2` (outside the spectrum): pairing `0`. -/
theorem cos_pair_two (k : ℂ) : pairCos 2 (Jmodel {1, -1} cCos k) = 0 :=
  Jmodel_pair_outside _ _ k 2 cCos_supp (by simp [cCos]) two_ne_zero (by decide)

/-! ### The model is `E(f′)`: evaluation `ℂ[ℤ³] → (ℝ³ → ℂ)` is an algebra hom -/

/-- The character `e^{i(m₁x + m₂y + m₃z)}`. -/
noncomputable def chr : Multiplicative Fr →* ((ℝ × ℝ × ℝ) → ℂ) where
  toFun g := fun X => Complex.exp (I * (((Multiplicative.toAdd g).1 : ℂ) * X.1
      + ((Multiplicative.toAdd g).2.1 : ℂ) * X.2.1 + ((Multiplicative.toAdd g).2.2 : ℂ) * X.2.2))
  map_one' := by funext X; simp
  map_mul' a b := by
    funext X
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add, Pi.mul_apply, ← Complex.exp_add]
    congr 1; ring

/-- Evaluation of trigonometric polynomials. -/
noncomputable def ev : TA →ₐ[ℂ] ((ℝ × ℝ × ℝ) → ℂ) := AddMonoidAlgebra.lift ℂ ((ℝ × ℝ × ℝ) → ℂ) Fr chr

/-- The one-variable sum `ψ(t) = Σ c_k e^{ikt}`. -/
noncomputable def psi (S : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : ℂ := ∑ j ∈ S, c j * Complex.exp (I * j * t)

lemma ev_tp (S : Finset ℤ) (c : ℤ → ℂ) (g : ℤ → Fr) (X : ℝ × ℝ × ℝ) :
    ev (tp S c g) X = ∑ j ∈ S, c j * Complex.exp (I * (((g j).1 : ℂ) * X.1 + ((g j).2.1 : ℂ) * X.2.1
      + ((g j).2.2 : ℂ) * X.2.2)) := by
  simp only [tp, map_sum, ev, AddMonoidAlgebra.lift_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem ev_x (S : Finset ℤ) (c : ℤ → ℂ) (X : ℝ × ℝ × ℝ) : ev (tp S c gx) X = psi S c X.1 := by
  rw [ev_tp]; refine Finset.sum_congr rfl (fun j _ => ?_); simp [gx]; left; ring_nf
theorem ev_y (S : Finset ℤ) (c : ℤ → ℂ) (X : ℝ × ℝ × ℝ) : ev (tp S c gy) X = psi S c X.2.1 := by
  rw [ev_tp]; refine Finset.sum_congr rfl (fun j _ => ?_); simp [gy]; left; ring_nf
theorem ev_z (S : Finset ℤ) (c : ℤ → ℂ) (X : ℝ × ℝ × ℝ) : ev (tp S c gz) X = psi S c X.2.2 := by
  rw [ev_tp]; refine Finset.sum_congr rfl (fun j _ => ?_); simp [gz]; left; ring_nf
/-- `ψ(w)` with `w = x + y − z`. -/
theorem ev_w (S : Finset ℤ) (c : ℤ → ℂ) (X : ℝ × ℝ × ℝ) :
    ev (tp S c gw) X = psi S c (X.1 + X.2.1 - X.2.2) := by
  rw [ev_tp]; refine Finset.sum_congr rfl (fun j _ => ?_); simp [gw]; left; push_cast; ring_nf

/-- **The model represents `E(f′)` pointwise**: `ev(Emodel)(x,y,z) = E(k + ψ(x), k + ψ(y), k + ψ(z), k + ψ(w))`. -/
theorem ev_Emodel (S : Finset ℤ) (c : ℤ → ℂ) (k : ℂ) (X : ℝ × ℝ × ℝ) :
    ev (Emodel S c k) X = Eg (k + psi S c X.1) (k + psi S c X.2.1) (k + psi S c X.2.2)
      (k + psi S c (X.1 + X.2.1 - X.2.2)) := by
  have h := Eg_map ((Pi.evalRingHom (fun _ : ℝ × ℝ × ℝ => ℂ) X).comp (ev : TA →+* _))
    (algebraMap ℂ TA k + tp S c gx) (algebraMap ℂ TA k + tp S c gy)
    (algebraMap ℂ TA k + tp S c gz) (algebraMap ℂ TA k + tp S c gw)
  simp only [RingHom.comp_apply, Pi.evalRingHom_apply, map_add, AlgHom.coe_toRingHom, AlgHom.commutes] at h
  rw [Emodel, ← ev_x, ← ev_y, ← ev_z, ← ev_w]
  convert h using 2 <;> simp [Algebra.algebraMap_eq_smul_one]

/-! ## (A′) Theorem 4.10 step 3: even against odd, exactly -/

/-- An odd function integrates to `0` over `ℝ` (Bochner integral; holds also when not integrable). -/
theorem odd_integral_zero (g : ℝ → ℝ) (hg : ∀ s, g (-s) = -g s) : ∫ s, g s = 0 := by
  have h := MeasureTheory.integral_neg_eq_self g MeasureTheory.volume
  simp only [hg, MeasureTheory.integral_neg] at h
  linarith

/-- ... and over every symmetric interval `[−A, A]`. -/
theorem odd_intervalIntegral_zero (g : ℝ → ℝ) (hg : ∀ s, g (-s) = -g s) (A : ℝ) :
    ∫ s in -A..A, g s = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -A) (b := A) g
  simp only [neg_neg, hg, intervalIntegral.integral_neg] at h
  linarith

/-- **Theorem 4.10 step 3**: `∫ cos(nσ) R(σ) [m(σ) − m(−σ)] dσ = 0` for every even `R` and every `m`. -/
theorem step3_cancel (R m : ℝ → ℝ) (hR : ∀ s, R (-s) = R s) (n : ℝ) :
    ∫ s, Real.cos (n * s) * R s * (m s - m (-s)) = 0 :=
  odd_integral_zero _ (fun s => by simp only [mul_neg, Real.cos_neg, hR, neg_neg]; ring)

theorem step3_cancel_interval (R m : ℝ → ℝ) (hR : ∀ s, R (-s) = R s) (n A : ℝ) :
    ∫ s in -A..A, Real.cos (n * s) * R s * (m s - m (-s)) = 0 :=
  odd_intervalIntegral_zero _ (fun s => by simp only [mul_neg, Real.cos_neg, hR, neg_neg]; ring) A

/-- Autocorrelations `R(σ) = ∫ g(x) g(x + σ) dx` are even (translation invariance). -/
theorem autocorr_even (g : ℝ → ℝ) (σ : ℝ) :
    ∫ x, g x * g (x + -σ) = ∫ x, g x * g (x + σ) := by
  have h := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
    (fun x => g x * g (x + -σ)) σ
  simp only [add_neg_cancel_right] at h
  rw [← h]; congr 1; funext x; ring

/-- Negative case (the parity is needed): an even integrand need not integrate to `0`: `∫_{−1}^{1} 1 = 2`. -/
theorem even_not_zero : ∫ s in (-1 : ℝ)..1, (1 : ℝ) = 2 := by norm_num

/-! ## (C) Proposition 4.9: the sign step for unimodal leaves -/

section Unimodal
variable (f : ℝ → ℝ)

/-- The difference `Ψ₁ − Ψ₂ = [f(α) − f(α − d)] − [f(β) − f(β − d)]`. -/
def Dpsi (α β d : ℝ) : ℝ := (f α - f (α - d)) - (f β - f (β - d))

/-- **The sign step** on `N = {|d| < min(−α, β, 1 + α, 1 − β)}` for `f` strictly increasing on `[−1, 0]` and strictly
decreasing on `[0, 1]`: `d > 0 ⟹ Ψ₁ − Ψ₂ > 0`, `d < 0 ⟹ Ψ₁ − Ψ₂ < 0`. -/
theorem sign_step (hinc : StrictMonoOn f (Icc (-1) 0)) (hdec : StrictAntiOn f (Icc 0 1))
    (α β d : ℝ) (h1 : |d| < -α) (h2 : |d| < β) (h3 : |d| < 1 + α) (h4 : |d| < 1 - β) :
    (0 < d → 0 < Dpsi f α β d) ∧ (d < 0 → Dpsi f α β d < 0) := by
  have hd := abs_nonneg d
  have ha1 : -1 ≤ α := by linarith
  have ha2 : α ≤ 0 := by linarith
  have hb1 : 0 ≤ β := by linarith
  have hb2 : β ≤ 1 := by linarith
  constructor
  · intro hpos
    rw [abs_of_pos hpos] at h1 h2 h3 h4
    have e1 : f (α - d) < f α := hinc ⟨by linarith, by linarith⟩ ⟨ha1, ha2⟩ (by linarith)
    have e2 : f β < f (β - d) := hdec ⟨by linarith, by linarith⟩ ⟨hb1, hb2⟩ (by linarith)
    unfold Dpsi; linarith
  · intro hneg
    rw [abs_of_neg hneg] at h1 h2 h3 h4
    have e1 : f α < f (α - d) := hinc ⟨ha1, ha2⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have e2 : f (β - d) < f β := hdec ⟨hb1, hb2⟩ ⟨by linarith, by linarith⟩ (by linarith)
    unfold Dpsi; linarith

/-- The heights of the far corners above `Λ + ℓe`, with `Δ = f(β) − f(α)`. -/
def Psi1 (ℓ α β : ℝ) : ℝ := f α + (β - α) - ℓ - f (α - (f β - f α))
def Psi2 (ℓ α β : ℝ) : ℝ := f β + (β - α) - ℓ - f (β - (f β - f α))

theorem Psi_diff (ℓ α β : ℝ) : Psi1 f ℓ α β - Psi2 f ℓ α β = Dpsi f α β (f β - f α) := by
  unfold Psi1 Psi2 Dpsi; ring

/-- **Prop 4.9's sign statement**: `sign(Ψ₁ − Ψ₂) = sign Δ` on `N`. -/
theorem sign_Psi (hinc : StrictMonoOn f (Icc (-1) 0)) (hdec : StrictAntiOn f (Icc 0 1)) (ℓ α β : ℝ)
    (h1 : |f β - f α| < -α) (h2 : |f β - f α| < β) (h3 : |f β - f α| < 1 + α) (h4 : |f β - f α| < 1 - β) :
    SignType.sign (Psi1 f ℓ α β - Psi2 f ℓ α β) = SignType.sign (f β - f α) := by
  rw [Psi_diff]
  obtain ⟨hp, hn⟩ := sign_step f hinc hdec α β (f β - f α) h1 h2 h3 h4
  rcases lt_trichotomy (f β - f α) 0 with h | h | h
  · rw [sign_neg h, sign_neg (hn h)]
  · rw [h]; simp [Dpsi]
  · rw [sign_pos h, sign_pos (hp h)]

/-- On `{Δ = 0}`: `Ψ₁ = Ψ₂ = β − α − ℓ`. -/
theorem Psi_on_level (ℓ α β : ℝ) (h : f β = f α) :
    Psi1 f ℓ α β = β - α - ℓ ∧ Psi2 f ℓ α β = β - α - ℓ := by
  unfold Psi1 Psi2; rw [h]; constructor <;> simp only [sub_self, sub_zero, h] <;> ring

/-- The far corners: `A′ = A + i(B − A)`, `B′ = B + i(B − A)` sit over `α − Δ`, `β − Δ` at heights
`f(α) + β − α`, `f(β) + β − α`; `A, B, B′, A′` is a square (both sides `B − A`, `i(B − A)`). -/
theorem far_corners (α β : ℝ) :
    let A : ℂ := ⟨α, f α⟩
    let B : ℂ := ⟨β, f β⟩
    A + I * (B - A) = ⟨α - (f β - f α), f α + (β - α)⟩ ∧
    B + I * (B - A) = ⟨β - (f β - f α), f β + (β - α)⟩ := by
  constructor <;> apply Complex.ext <;> simp <;> ring

/-- **Injectivity** of `(α, β) ↦ (f(β) − f(α), β − α)` on `[−1, 0] × [0, 1]`. -/
theorem chart_injective (hinc : StrictMonoOn f (Icc (-1) 0)) (hdec : StrictAntiOn f (Icc 0 1))
    (α β α' β' : ℝ) (ha : α ∈ Icc (-1 : ℝ) 0) (ha' : α' ∈ Icc (-1 : ℝ) 0) (hb : β ∈ Icc (0 : ℝ) 1)
    (hb' : β' ∈ Icc (0 : ℝ) 1) (hs : β - α = β' - α') (hD : f β - f α = f β' - f α') :
    α = α' ∧ β = β' := by
  rcases lt_trichotomy α α' with h | h | h
  · exfalso
    have e1 := hinc ha ha' h
    have e2 := hdec hb hb' (by linarith)
    linarith
  · exact ⟨h, by linarith⟩
  · exfalso
    have e1 := hinc ha' ha h
    have e2 := hdec hb' hb (by linarith)
    linarith

/-- **Known answer**: the hat `f = −x²`, `α = −1/2`, `β = 1/4`: `Δ = 3/16 ∈ N` and `Ψ₁ − Ψ₂ = 9/32 > 0`. -/
theorem hat_known : Dpsi (fun x => -x ^ 2) (-1/2) (1/4) (3/16) = 9/32 ∧
    ((fun x : ℝ => -x ^ 2) (1/4) - (fun x : ℝ => -x ^ 2) (-1/2) = 3/16) := by
  constructor <;> norm_num [Dpsi]

end Unimodal

/-- **Negative case (unimodality is needed)**: `g(x) = (x + 1/2)²` is not increasing on `[−1, 0]` nor decreasing
on `[0, 1]`; at `α = −1/2, β = 1/2, d = 1/4 ∈ N` the sign step fails: `d > 0` but `Ψ₁ − Ψ₂ = −1/2 < 0`. -/
theorem sign_step_fails :
    Dpsi (fun x => (x + 1/2) ^ 2) (-1/2) (1/2) (1/4) = -1/2 ∧
    |(1/4 : ℝ)| < 1/2 ∧ ¬ StrictMonoOn (fun x : ℝ => (x + 1/2) ^ 2) (Icc (-1) 0) := by
  refine ⟨by norm_num [Dpsi], by norm_num [abs_of_pos], fun h => ?_⟩
  have := h (a := -1) (b := -1/2) ⟨le_refl _, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num at this


#print axioms det_MG
#print axioms hasFDerivAt_G
#print axioms det_DG
#print axioms E_side
#print axioms E_square_known
#print axioms E_slice_half
#print axioms E_const
#print axioms G_affine_first
#print axioms G_affine_not_open
#print axioms E_affine
#print axioms E_no_abcd
#print axioms forms_three_independent
#print axioms w_eq
#print axioms E_eq_Eg
#print axioms Eg_map
#print axioms Eg_expand
#print axioms cubic_group
#print axioms quad_split
#print axioms lin_zero
#print axioms quad_other_zero
#print axioms quad_xz
#print axioms quad_yw
#print axioms cubic_zero
#print axioms Emodel_coeff
#print axioms Jmodel_pair
#print axioms Jmodel_pair_real
#print axioms Jmodel_pair_f
#print axioms Jmodel_pair_outside
#print axioms Jmodel_rigid
#print axioms cos_pair_one
#print axioms cos_pair_two
#print axioms ev_x
#print axioms ev_y
#print axioms ev_z
#print axioms ev_w
#print axioms ev_Emodel
#print axioms odd_integral_zero
#print axioms odd_intervalIntegral_zero
#print axioms step3_cancel
#print axioms step3_cancel_interval
#print axioms autocorr_even
#print axioms even_not_zero
#print axioms sign_step
#print axioms Psi_diff
#print axioms sign_Psi
#print axioms Psi_on_level
#print axioms far_corners
#print axioms chart_injective
#print axioms hat_known
#print axioms sign_step_fails

#print axioms hd_comp
#print axioms coeff_tp
#print axioms tp_mul2
#print axioms tp_mul3
#print axioms coeff2
#print axioms coeff3
#print axioms dsum
#print axioms Emodel_split
#print axioms cCos_supp
#print axioms ev_tp

end Gap.ParW95
