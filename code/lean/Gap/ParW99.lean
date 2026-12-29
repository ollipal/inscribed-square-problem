import Mathlib
import Gap.ParW95
import Gap.ParW98

/-!
# ParW99: mirror points: equivariance of the corner map, and a congruence mod 2

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

Uses the chart `G(p,u,v) = (S_v − S_u, 2v − D_u, 2u + D_v)` of `Gap.ParW95` and `ParW98.G_mirror_symmetric`.

* (A) Equivariance, for `f` even only on `(x₀ − r, x₀ + r)`; the converse (equivariance at all squares forces `f` to be even about `x₀`); `ρ`, `σ` are involutions with the stated fixed lines; the version `ρ′, σ′` for a point symmetry about `(x₀, y₀)`; the bound `|v| ≤ |u*| + M`; `G(p, 0, 0) = 0`.
* (B) The piecewise linear `tri₄`, its pieces on `[0,4]`, period `4`, evenness about every odd integer; `f_a = Σ aⁿ tri₄(3ⁿx)` is even about every odd integer. `tri₄` is not even about `0` or about `2`.
* (C) (i) Two linear involutions of a finite-dimensional real space are conjugate iff their fixed spaces have equal dimension; (ii) a finite set invariant under an involution has as many points mod 2 as its fixed points, also with odd indices; (iii) `G` maps `Fix ρ` into `Fix σ`; (iv) `F₁ ∩ ρF₁` is invariant.
-/

namespace Gap.ParW99

open Gap.ParW95

/-! ## (A) Equivariance at a mirror point -/

/-- The reflection of square parameters about `x₀`: `ρ(p,u,v) = (2x₀ − p, v, u)`. -/
def rho (x₀ : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 * x₀ - X 0, X 2, X 1]

/-- The involution of the target: `σ(c₁,c₂,c₃) = (−c₁, c₃, c₂)`. -/
def sig (c : Fin 3 → ℝ) : Fin 3 → ℝ := ![-c 0, c 2, c 1]

theorem rho_invol (x₀ : ℝ) (X : Fin 3 → ℝ) : rho x₀ (rho x₀ X) = X := by
  funext i; fin_cases i <;> simp [rho]

theorem sig_invol (c : Fin 3 → ℝ) : sig (sig c) = c := by
  funext i; fin_cases i <;> simp [sig]

/-- `Fix ρ = {p = x₀, u = v}`. -/
theorem rho_fix_iff (x₀ : ℝ) (X : Fin 3 → ℝ) : rho x₀ X = X ↔ X 0 = x₀ ∧ X 1 = X 2 := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [rho] at h0 h1
    exact ⟨by linarith, h1.symm⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [rho, h0, h1]; ring

/-- `Fix σ = {c₁ = 0, c₂ = c₃}`. -/
theorem sig_fix_iff (c : Fin 3 → ℝ) : sig c = c ↔ c 0 = 0 ∧ c 1 = c 2 := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [sig] at h0 h1
    exact ⟨by linarith, h1.symm⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [sig, h0, h1]

/-- **Equivariance, local form.** If `f` is even about `x₀` on `(x₀ − r, x₀ + r)` and the four abscissae
`p ± u, p ± v` lie in that interval, then `G(ρP) = σ(G P)`. -/
theorem G_equivariant_local {f : ℝ → ℝ} {x₀ r : ℝ}
    (hf : ∀ x, |x - x₀| < r → f (2 * x₀ - x) = f x) {p u v : ℝ}
    (hu₁ : |p + u - x₀| < r) (hu₂ : |p - u - x₀| < r) (hv₁ : |p + v - x₀| < r) (hv₂ : |p - v - x₀| < r) :
    G f (rho x₀ ![p, u, v]) = sig (G f ![p, u, v]) := by
  have a1 : f (2 * x₀ - p + u) = f (p - u) := by rw [← hf _ hu₂]; congr 1; ring
  have a2 : f (2 * x₀ - p - u) = f (p + u) := by rw [← hf _ hu₁]; congr 1; ring
  have a3 : f (2 * x₀ - p + v) = f (p - v) := by rw [← hf _ hv₂]; congr 1; ring
  have a4 : f (2 * x₀ - p - v) = f (p + v) := by rw [← hf _ hv₁]; congr 1; ring
  funext i
  fin_cases i <;> simp [G, rho, sig, a1, a2, a3, a4] <;> ring

/-- Global form (no interval). -/
theorem G_equivariant {f : ℝ → ℝ} {x₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = f x) (P : Fin 3 → ℝ) :
    G f (rho x₀ P) = sig (G f P) := by
  have hP : P = ![P 0, P 1, P 2] := by funext i; fin_cases i <;> rfl
  have N1 := abs_nonneg (P 0 + P 1 - x₀); have N2 := abs_nonneg (P 0 - P 1 - x₀)
  have N3 := abs_nonneg (P 0 + P 2 - x₀); have N4 := abs_nonneg (P 0 - P 2 - x₀)
  rw [hP]
  exact G_equivariant_local (r := |P 0 + P 1 - x₀| + |P 0 - P 1 - x₀| + |P 0 + P 2 - x₀| + |P 0 - P 2 - x₀| + 1)
    (fun x _ => hf x) (by linarith [N1, N2, N3, N4]) (by linarith [N1, N2, N3, N4]) (by linarith [N1, N2, N3, N4])
    (by linarith [N1, N2, N3, N4])

/-- **Converse (negative case in its strongest form).** If `G ∘ ρ = σ ∘ G` at all squares, then `f` is even about
`x₀`. (Only the second component at the squares `(x₀ + t, 0, t)` is used.) -/
theorem even_of_equivariant {f : ℝ → ℝ} {x₀ : ℝ} (h : ∀ P, G f (rho x₀ P) = sig (G f P)) (x : ℝ) :
    f (2 * x₀ - x) = f x := by
  set t := (x - x₀) / 2
  have h1 := congrFun (h ![x₀ + t, 0, t]) 1
  simp [G, rho, sig] at h1
  have k1 : f (2 * x₀ - (x₀ + t) - t) = f (2 * x₀ - x) := by congr 1; simp only [t]; ring
  have k2 : f (2 * x₀ - (x₀ + t) + t) = f x₀ := by congr 1; ring
  have k3 : f (x₀ + t + t) = f x := by congr 1; simp only [t]; ring
  linarith

/-- Concrete negative case: `f = x` (not even about `0`): equivariance fails at `P = (1, 0, 1)`. -/
theorem equivariance_fails_id : G (fun x => x) (rho 0 ![1, 0, 1]) ≠ sig (G (fun x => x) ![1, 0, 1]) := by
  intro h
  have := congrFun h 1
  simp [G, rho, sig] at this
  norm_num at this

/-- `G(x₀, u, u) = (0, 2u, 2u)` (the symmetric squares are on the fixed line and map onto `y*(u)`). -/
theorem G_symm (f : ℝ → ℝ) {x₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = f x) (u : ℝ) :
    G f ![x₀, u, u] = ![0, 2 * u, 2 * u] :=
  Gap.ParW98.G_mirror_symmetric hf u

/-- On the fixed line the map is `u ↦ 2u`: its only zero at the value `y*(u*)` is `u*` (index `+1` on the line). -/
theorem fixed_line_unique_zero (f : ℝ → ℝ) {x₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = f x) (u u' : ℝ) :
    G f ![x₀, u, u] = ![0, 2 * u', 2 * u'] ↔ u = u' := by
  rw [G_symm f hf]
  constructor
  · intro h; have := congrFun h 1; simp at this; linarith
  · rintro rfl; rfl

/-- `G(p, 0, 0) = 0` for every `f` (used in the one-face criterion: `y* ≠ 0` is not hit there). -/
theorem G_zero_size (f : ℝ → ℝ) (p : ℝ) : G f ![p, 0, 0] = 0 := by
  funext i; fin_cases i <;> simp [G]

/-- One-face bound: for `|f| ≤ M`, a square of class `(·, 2u*, 2u*)` has `|v| ≤ |u*| + M` and `|u| ≤ |u*| + M`. -/
theorem one_face_bound {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) {p u v us : ℝ}
    (h1 : G f ![p, u, v] 1 = 2 * us) (h2 : G f ![p, u, v] 2 = 2 * us) :
    |v| ≤ |us| + M ∧ |u| ≤ |us| + M := by
  simp [G] at h1 h2
  have a := hM (p + u); have b := hM (p - u); have c := hM (p + v); have d := hM (p - v)
  rw [abs_le] at a b c d
  have hus := le_abs_self us; have hus' := neg_abs_le us
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ### Odd symmetry: point symmetry about `(x₀, y₀)` -/

/-- `ρ′(p,u,v) = (2x₀ − p, u, v)`. -/
def rho' (x₀ : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 * x₀ - X 0, X 1, X 2]

/-- `σ′(c) = (−c₁, c₂, c₃)`. -/
def sig' (c : Fin 3 → ℝ) : Fin 3 → ℝ := ![-c 0, c 1, c 2]

/-- If `f(2x₀ − x) = 2y₀ − f(x)` then `G ∘ ρ′ = σ′ ∘ G` (the constant `y₀` cancels). -/
theorem G_equivariant_odd {f : ℝ → ℝ} {x₀ y₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = 2 * y₀ - f x) (p u v : ℝ) :
    G f (rho' x₀ ![p, u, v]) = sig' (G f ![p, u, v]) := by
  have a1 : f (2 * x₀ - p + u) = 2 * y₀ - f (p - u) := by rw [← hf (p - u)]; congr 1; ring
  have a2 : f (2 * x₀ - p - u) = 2 * y₀ - f (p + u) := by rw [← hf (p + u)]; congr 1; ring
  have a3 : f (2 * x₀ - p + v) = 2 * y₀ - f (p - v) := by rw [← hf (p - v)]; congr 1; ring
  have a4 : f (2 * x₀ - p - v) = 2 * y₀ - f (p + v) := by rw [← hf (p + v)]; congr 1; ring
  funext i
  fin_cases i <;> simp [G, rho', sig', a1, a2, a3, a4] <;> ring

/-- `G` on the fixed plane `{p = x₀}` of `ρ′`: `(0, 2v − 2f(x₀+u) + 2y₀, 2u + 2f(x₀+v) − 2y₀)`; for `x₀ = y₀ = 0` this
is `(0, 2v − 2f(u), 2u + 2f(v))`. -/
theorem G_odd_fixed_plane {f : ℝ → ℝ} {x₀ y₀ : ℝ} (hf : ∀ x, f (2 * x₀ - x) = 2 * y₀ - f x) (u v : ℝ) :
    G f ![x₀, u, v] = ![0, 2 * v - 2 * f (x₀ + u) + 2 * y₀, 2 * u + 2 * f (x₀ + v) - 2 * y₀] := by
  have eu : f (x₀ - u) = 2 * y₀ - f (x₀ + u) := by rw [← hf (x₀ + u)]; congr 1; ring
  have ev : f (x₀ - v) = 2 * y₀ - f (x₀ + v) := by rw [← hf (x₀ + v)]; congr 1; ring
  funext i; fin_cases i <;> simp [G, eu, ev] <;> ring

/-- `ρ′`, `σ′` have determinant `−1` (fixed planes of dimension 2), unlike `ρ`, `σ` (determinant `+1`). -/
theorem det_rho'_sig' : Matrix.det !![(-1 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1] = -1 := by
  simp [Matrix.det_fin_three]


/-! ## (B) Scope: the exact `tri₄` and `f_a = Σ aⁿ tri₄(3ⁿ x)` -/

/-- `tri₄`: `t` on `[0,1]`, `2 − t` on `[1,3]`, `t − 4` on `[3,4]`, period `4`. -/
noncomputable def tri4 (t : ℝ) : ℝ := |4 * Int.fract ((t - 1) / 4) - 2| - 1

theorem tri4_periodic (t : ℝ) (k : ℤ) : tri4 (t + 4 * k) = tri4 t := by
  unfold tri4
  have : (t + 4 * k - 1) / 4 = (t - 1) / 4 + k := by ring
  rw [this, Int.fract_add_intCast]

theorem tri4_piece1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : tri4 t = t := by
  unfold tri4
  rcases eq_or_lt_of_le h1 with rfl | h1
  · norm_num
  · have hf : Int.fract ((t - 1) / 4) = (t - 1) / 4 + 1 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [hf, abs_of_nonneg (by linarith)]; ring

theorem tri4_fract_mid {t : ℝ} (h1 : 1 ≤ t) (h4 : t < 5) : Int.fract ((t - 1) / 4) = (t - 1) / 4 :=
  Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

theorem tri4_piece2 {t : ℝ} (h1 : 1 ≤ t) (h3 : t ≤ 3) : tri4 t = 2 - t := by
  unfold tri4; rw [tri4_fract_mid h1 (by linarith), abs_of_nonpos (by linarith)]; ring

theorem tri4_piece3 {t : ℝ} (h3 : 3 ≤ t) (h4 : t ≤ 4) : tri4 t = t - 4 := by
  unfold tri4; rw [tri4_fract_mid (by linarith) (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Known answers: `tri₄(0) = 0, tri₄(1) = 1, tri₄(2) = 0, tri₄(3) = −1, tri₄(−1) = −1`. -/
theorem tri4_values : tri4 0 = 0 ∧ tri4 1 = 1 ∧ tri4 2 = 0 ∧ tri4 3 = -1 ∧ tri4 (-1) = -1 := by
  refine ⟨tri4_piece1 le_rfl (by norm_num), tri4_piece1 (by norm_num) le_rfl, ?_, ?_, ?_⟩
  · rw [tri4_piece2 (by norm_num) (by norm_num)]; norm_num
  · rw [tri4_piece2 (by norm_num) le_rfl]; norm_num
  · have := tri4_periodic (-1) 1; push_cast at this; norm_num at this
    rw [← this, tri4_piece2 (by norm_num) le_rfl]; norm_num

/-- `tri₄` is even about `1`. -/
theorem tri4_even_one (x : ℝ) : tri4 (1 + x) = tri4 (1 - x) := by
  unfold tri4
  have e1 : (1 + x - 1) / 4 = x / 4 := by ring
  have e2 : (1 - x - 1) / 4 = -(x / 4) := by ring
  rw [e1, e2]
  by_cases h : Int.fract (x / 4) = 0
  · rw [h, (Int.fract_neg_eq_zero).mpr h]
  · rw [Int.fract_neg h]
    rw [show 4 * (1 - Int.fract (x / 4)) - 2 = -(4 * Int.fract (x / 4) - 2) by ring, abs_neg]

/-- **`tri₄` is even about every odd integer.** -/
theorem tri4_even_odd {k : ℤ} (hk : Odd k) (x : ℝ) : tri4 (k + x) = tri4 (k - x) := by
  obtain ⟨j, rfl⟩ := hk
  push_cast
  have h := tri4_even_one (2 * j + x)
  have e1 : (2 * (j : ℝ) + 1 + x) = 1 + (2 * j + x) := by ring
  rw [e1, h, ← tri4_periodic (1 - (2 * j + x)) j]
  congr 1; ring

/-- `f_a(x) = Σ aⁿ tri₄(3ⁿ x)` (as a `tsum`; for `|a| < 1` it converges, but no summability is used below). -/
noncomputable def fA (a x : ℝ) : ℝ := ∑' n : ℕ, a ^ n * tri4 (3 ^ n * x)

/-- **Scope claim: `f_a` is even about every odd integer**, for every `a`. -/
theorem fA_even_odd (a : ℝ) {k : ℤ} (hk : Odd k) (x : ℝ) : fA a (k + x) = fA a (k - x) := by
  unfold fA
  refine tsum_congr fun n => ?_
  have hodd : Odd ((3 : ℤ) ^ n * k) := (Odd.pow (by decide)).mul hk
  have := tri4_even_odd hodd (3 ^ n * x)
  push_cast at this
  rw [mul_add, mul_sub, this]

/-- Mirror form at `x₀ = k` odd: `f_a(2k − x) = f_a(x)`. -/
theorem fA_mirror (a : ℝ) {k : ℤ} (hk : Odd k) (x : ℝ) : fA a (2 * k - x) = fA a x := by
  have := fA_even_odd a hk (k - x)
  rw [show (k : ℝ) + (k - x) = 2 * k - x by ring, show (k : ℝ) - (k - x) = x by ring] at this
  exact this

/-- Hence Theorem M's equivariance holds for every `f_a` at `x₀ = 1`. -/
theorem fA_equivariant (a : ℝ) (P : Fin 3 → ℝ) : G (fA a) (rho 1 P) = sig (G (fA a) P) :=
  G_equivariant (fun x => by simpa using fA_mirror a (k := 1) (by decide) x) P

/-- Uniqueness: two functions that are `4ℤ`-periodic, even about `1`, and agree on `[−1, 1]` are equal. -/
theorem eq_of_period_even {F H : ℝ → ℝ} (pF : ∀ x (k : ℤ), F (x + 4 * k) = F x)
    (pH : ∀ x (k : ℤ), H (x + 4 * k) = H x) (eF : ∀ x, F (1 + x) = F (1 - x)) (eH : ∀ x, H (1 + x) = H (1 - x))
    (agree : ∀ x, -1 ≤ x → x ≤ 1 → F x = H x) : F = H := by
  have base : ∀ y, -1 ≤ y → y < 3 → F y = H y := by
    intro y h1 h3
    rcases le_or_gt y 1 with hy | hy
    · exact agree y h1 hy
    · have a := eF (y - 1); have b := eH (y - 1)
      rw [show 1 + (y - 1) = y by ring] at a b
      rw [a, b]; exact agree _ (by linarith) (by linarith)
  funext x
  set k := ⌊(x + 1) / 4⌋
  have hk1 := Int.floor_le ((x + 1) / 4)
  have hk2 := Int.lt_floor_add_one ((x + 1) / 4)
  have := base (x + 4 * (-k)) (by push_cast; linarith) (by push_cast; linarith)
  rwa [show x + 4 * -(k : ℝ) = x + 4 * ((-k : ℤ) : ℝ) by push_cast; ring, pF, pH] at this

/-- **Cross-check with `ParW98.tri4 = (2/π) arcsin(sin(πx/2))`: it is the piecewise `tri₄`.** -/
theorem tri4_eq_ParW98 : Gap.ParW98.tri4 = tri4 := by
  have per : ∀ x (k : ℤ), Gap.ParW98.tri4 (x + 4 * k) = Gap.ParW98.tri4 x := by
    intro x k; unfold Gap.ParW98.tri4
    rw [show Real.pi * (x + 4 * k) / 2 = Real.pi * x / 2 + k * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  have ev : ∀ x, Gap.ParW98.tri4 (1 + x) = Gap.ParW98.tri4 (1 - x) := fun x => by
    simpa using Gap.ParW98.tri4_even_odd 1 (by decide) x
  refine eq_of_period_even per tri4_periodic ev tri4_even_one (fun x h1 h2 => ?_)
  have hπ := Real.pi_pos
  have lhs : Gap.ParW98.tri4 x = x := by
    unfold Gap.ParW98.tri4
    rw [Real.arcsin_sin (by nlinarith) (by nlinarith)]
    field_simp
  rw [lhs]
  rcases le_or_gt 0 x with h0 | h0
  · exact (tri4_piece1 h0 h2).symm
  · have := tri4_periodic x 1
    push_cast at this
    rw [← this, tri4_piece3 (by linarith) (by linarith)]; ring

/-- `f_0 = tri₄` (the term `n = 0`). -/
theorem fA_zero (x : ℝ) : fA 0 x = tri4 x := by
  unfold fA
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp

/-- Negative cases: `tri₄` (= `f_0`) is not even about `0` nor about `2`; so the mirror points are the odd
integers, not every integer. -/
theorem tri4_not_even_zero : tri4 (0 + 1) ≠ tri4 (0 - 1) := by
  obtain ⟨-, h1, -, -, hm⟩ := tri4_values; norm_num [h1, hm]

theorem tri4_not_even_two : tri4 (2 + 1) ≠ tri4 (2 - 1) := by
  obtain ⟨-, h1, -, h3, -⟩ := tri4_values; norm_num [h1, h3]

theorem fA0_not_mirror_zero : fA 0 (2 * 0 - 1) ≠ fA 0 1 := by
  rw [fA_zero, fA_zero]; obtain ⟨-, h1, -, -, hm⟩ := tri4_values; norm_num [h1, hm]

/-! ## (C) The finite-dimensional and combinatorial parts of the mod 2 congruence -/

/-! ### (C.i) Linear involutions with fixed spaces of equal dimension are conjugate -/

section LinAlg

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The fixed space `Fix ρ = ker(ρ − 1)`. -/
def fixSp (ρ : V →ₗ[ℝ] V) : Submodule ℝ V := LinearMap.ker (ρ - LinearMap.id)

/-- The `(−1)`-eigenspace `ker(ρ + 1)`. -/
def negSp (ρ : V →ₗ[ℝ] V) : Submodule ℝ V := LinearMap.ker (ρ + LinearMap.id)

theorem mem_fixSp {ρ : V →ₗ[ℝ] V} {x : V} : x ∈ fixSp ρ ↔ ρ x = x := by
  simp [fixSp, sub_eq_zero]

theorem mem_negSp {ρ : V →ₗ[ℝ] V} {x : V} : x ∈ negSp ρ ↔ ρ x = -x := by
  simp [negSp, add_eq_zero_iff_eq_neg]

/-- `V = Fix ρ ⊕ ker(ρ + 1)` for an involution (`x = ½(x + ρx) + ½(x − ρx)`). -/
theorem isCompl_fix_neg {ρ : V →ₗ[ℝ] V} (hρ : ∀ x, ρ (ρ x) = x) : IsCompl (fixSp ρ) (negSp ρ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    rw [mem_fixSp] at h1; rw [mem_negSp] at h2
    have : x = -x := h1.symm.trans h2
    have h2x : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [this]; simp
    exact (smul_eq_zero.mp h2x).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = (2⁻¹ : ℝ) • (x + ρ x) + (2⁻¹ : ℝ) • (x - ρ x) := by
      rw [← smul_add, show x + ρ x + (x - ρ x) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_fixSp, map_smul, map_add, hρ, add_comm]
    · rw [mem_negSp, map_smul, map_sub, hρ, ← smul_neg, neg_sub]

/-- **Conjugacy.** Two linear involutions of a finite-dimensional real space whose fixed spaces have equal dimension
are conjugate: there is a linear automorphism `T` with `T ∘ ρ = σ ∘ T`. -/
theorem involutions_conjugate [FiniteDimensional ℝ V] {ρ σ : V →ₗ[ℝ] V}
    (hρ : ∀ x, ρ (ρ x) = x) (hσ : ∀ x, σ (σ x) = x)
    (hk : Module.finrank ℝ (fixSp ρ) = Module.finrank ℝ (fixSp σ)) :
    ∃ T : V ≃ₗ[ℝ] V, ∀ x, T (ρ x) = σ (T x) := by
  have cρ := isCompl_fix_neg hρ
  have cσ := isCompl_fix_neg hσ
  have hn : Module.finrank ℝ (negSp ρ) = Module.finrank ℝ (negSp σ) := by
    have a := Submodule.finrank_add_eq_of_isCompl cρ
    have b := Submodule.finrank_add_eq_of_isCompl cσ
    omega
  let ep := LinearEquiv.ofFinrankEq (fixSp ρ) (fixSp σ) hk
  let en := LinearEquiv.ofFinrankEq (negSp ρ) (negSp σ) hn
  let Φρ := Submodule.prodEquivOfIsCompl (fixSp ρ) (negSp ρ) cρ
  let Φσ := Submodule.prodEquivOfIsCompl (fixSp σ) (negSp σ) cσ
  refine ⟨Φρ.symm.trans ((ep.prodCongr en).trans Φσ), fun x => ?_⟩
  set y := Φρ.symm x with hy
  have hx : x = (y.1 : V) + y.2 := by
    rw [← Φρ.apply_symm_apply x, ← hy]; rfl
  have h1 : ρ y.1 = y.1 := mem_fixSp.mp y.1.2
  have h2 : ρ y.2 = -y.2 := mem_negSp.mp y.2.2
  have hρx : Φρ.symm (ρ x) = (y.1, -y.2) := by
    apply Φρ.injective
    rw [LinearEquiv.apply_symm_apply, Submodule.coe_prodEquivOfIsCompl', hx, map_add, h1, h2]
    simp
  have k1 : σ (ep y.1 : V) = ep y.1 := mem_fixSp.mp (ep y.1).2
  have k2 : σ (en y.2 : V) = -(en y.2 : V) := mem_negSp.mp (en y.2).2
  simp only [LinearEquiv.trans_apply, hρx]
  rw [← hy]
  rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add]
  simp only [LinearEquiv.prodCongr_apply]
  rw [k1, k2, map_neg]
  simp

/-- **Converse.** Conjugate involutions have fixed spaces of equal dimension (`T` maps `Fix ρ` onto `Fix σ`). -/
theorem finrank_fix_eq_of_conj {ρ σ : V →ₗ[ℝ] V} (T : V ≃ₗ[ℝ] V) (hT : ∀ x, T (ρ x) = σ (T x)) :
    Module.finrank ℝ (fixSp ρ) = Module.finrank ℝ (fixSp σ) := by
  have : (fixSp ρ).map (T : V →ₗ[ℝ] V) = fixSp σ := by
    ext z
    rw [Submodule.mem_map_equiv, mem_fixSp, mem_fixSp]
    constructor
    · intro h
      have := congrArg T h
      rw [hT, LinearEquiv.apply_symm_apply] at this; exact this
    · intro h
      apply T.injective
      rw [hT, LinearEquiv.apply_symm_apply, h]
  rw [← this, LinearEquiv.finrank_map_eq]

end LinAlg

/-- Negative case (unequal fixed dimensions `1` and `0`): `id` and `−id` on `ℝ` are not conjugate. -/
theorem id_neg_not_conjugate :
    ¬ ∃ T : ℝ ≃ₗ[ℝ] ℝ, ∀ x : ℝ, T ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) x) = (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (T x) := by
  rintro ⟨T, hT⟩
  have h := hT 1
  simp at h
  have : T 1 = 0 := by linarith
  exact one_ne_zero (T.injective (this.trans (map_zero T).symm))

/-- In Theorem M the two representations are literally equal: `ρ` at `x₀ = 0` is `σ` (same matrix), so the
conjugacy is trivial there (`T = id`); at a general mirror point `ρ` is `σ` conjugated by the translation by `x₀`. -/
theorem rho_zero_eq_sig : rho 0 = sig := by
  funext X i; fin_cases i <;> simp [rho, sig]

/-! ### (C.ii) The counting step (5): zeros off `Fix ρ` come in pairs -/

section Count

variable {α : Type*} [DecidableEq α]

/-- The points of a finite `g`-invariant set not fixed by the involution `g` are even in number. -/
theorem card_nonfixed_even (s : Finset α) (g : α → α) (hs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, g (g x) = x) :
    ((s.filter (fun x => g x ≠ x)).card : ZMod 2) = 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun a _ => g a) (fun a _ => by push_cast; decide) ?_ ?_ ?_
  · intro a ha _; exact (Finset.mem_filter.mp ha).2
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨hs a h1, ?_⟩
    rw [hg a h1]; exact fun h => h2 h.symm
  · intro a ha; exact hg a (Finset.mem_filter.mp ha).1

/-- **Counting step.** `|s| ≡ |s ∩ Fix g| (mod 2)` for a finite set invariant under an involution `g`. -/
theorem card_mod_two_fixed (s : Finset α) (g : α → α) (hs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, g (g x) = x) :
    (s.card : ZMod 2) = ((s.filter (fun x => g x = x)).card : ZMod 2) := by
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun x => g x = x), Nat.cast_add]
  have := card_nonfixed_even s g hs hg
  simp only [ne_eq] at this
  rw [this, add_zero]

/-- With indices: if every zero has an odd index (`±1` for non-degenerate zeros), the sum of the indices is `≡` the sum
over the fixed zeros (mod 2); no relation between `ind x` and `ind (g x)` is needed (`det ρ = det σ` only matters
for the integer degree). -/
theorem index_sum_mod_two (s : Finset α) (g : α → α) (hs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, g (g x) = x)
    (ind : α → ℤ) (hodd : ∀ x ∈ s, Odd (ind x)) :
    ((∑ x ∈ s, ind x : ℤ) : ZMod 2) = ((∑ x ∈ s.filter (fun x => g x = x), ind x : ℤ) : ZMod 2) := by
  have h1 : ∀ t ⊆ s, ((∑ x ∈ t, ind x : ℤ) : ZMod 2) = (t.card : ZMod 2) := by
    intro t ht
    rw [Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨m, hm⟩ := hodd x (ht hx)
    rw [hm]; push_cast
    rw [show (2 : ZMod 2) = 0 by decide]; ring
  rw [h1 s subset_rfl, h1 _ (Finset.filter_subset _ _), card_mod_two_fixed s g hs hg]

/-- Known answer: `{−2, −1, 0, 1, 2}` under `x ↦ −x`: 5 points, 1 fixed. Negative case: without invariance the count
fails (`{0, 1}` under `x ↦ −x`... `1 ↦ −1 ∉ s`: 2 points, 1 fixed). -/
example : (({-2, -1, 0, 1, 2} : Finset ℤ).filter (fun x => -x = x)).card = 1 ∧
    ({-2, -1, 0, 1, 2} : Finset ℤ).card = 5 := by decide

theorem count_needs_invariance :
    (({0, 1} : Finset ℤ).card : ZMod 2) ≠ ((({0, 1} : Finset ℤ).filter (fun x => -x = x)).card : ZMod 2) := by
  decide

end Count

/-! ### (C.iii) Equivariant maps: fixed sets, zero sets, the symmetrisation, the perturbations of steps (1)–(4) -/

section Equiv

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- `G` maps `Fix ρ` into `Fix σ`. -/
theorem maps_fix {G : X → Y} {ρ : X → X} {σ : Y → Y} (h : ∀ x, G (ρ x) = σ (G x)) {x : X} (hx : ρ x = x) :
    σ (G x) = G x := by rw [← h, hx]

/-- The zero set `G⁻¹(y*)` of a `σ`-fixed value, in a `ρ`-invariant domain, is `ρ`-invariant. -/
theorem zeros_invariant {G : X → Y} {ρ : X → X} {σ : Y → Y} (h : ∀ x, G (ρ x) = σ (G x)) {y : Y}
    (hy : σ y = y) {x : X} (hx : G x = y) : G (ρ x) = y := by rw [h, hx, hy]

/-- **Step (5) assembled (finite part).** A finite zero set `Z` of an equivariant `G` in a `ρ`-invariant domain `Ω`
(`ρ` an involution, `σ y* = y*`) has `|Z| ≡ |Z ∩ Fix ρ| (mod 2)`. -/
theorem zeros_mod_two [DecidableEq X] {G : X → Y} {ρ : X → X} {σ : Y → Y} (h : ∀ x, G (ρ x) = σ (G x))
    (hρ : ∀ x, ρ (ρ x) = x) {Ω : Set X} (hΩ : ∀ x ∈ Ω, ρ x ∈ Ω) {y : Y} (hy : σ y = y)
    (Z : Finset X) (hZ : ∀ x, x ∈ Z ↔ x ∈ Ω ∧ G x = y) :
    (Z.card : ZMod 2) = ((Z.filter (fun x => ρ x = x)).card : ZMod 2) := by
  refine card_mod_two_fixed Z ρ (fun x hx => ?_) (fun x _ => hρ x)
  obtain ⟨h1, h2⟩ := (hZ x).mp hx
  exact (hZ _).mpr ⟨hΩ x h1, zeros_invariant h hy h2⟩

/-- Step (1): the symmetrisation `½(G' + σ G' ρ)` of any map is equivariant (`σ` linear, both involutions). -/
theorem symmetrise_equivariant (G' : X → Y) {ρ : X → X} (σ : Y →ₗ[ℝ] Y) (hρ : ∀ x, ρ (ρ x) = x)
    (hσ : ∀ y, σ (σ y) = y) (x : X) :
    (2⁻¹ : ℝ) • (G' (ρ x) + σ (G' (ρ (ρ x)))) = σ ((2⁻¹ : ℝ) • (G' x + σ (G' (ρ x)))) := by
  rw [hρ, map_smul, map_add, hσ, add_comm]

/-- Step (2): `χ(P)·h(π₊P)` with `χ` `ρ`-invariant and `h` valued in `Fix σ` is equivariant (`π₊ = ½(1 + ρ)`). -/
theorem pert_fix_equivariant (ρ : X →ₗ[ℝ] X) (σ : Y →ₗ[ℝ] Y) (hρ : ∀ x, ρ (ρ x) = x) (χ : X → ℝ)
    (hχ : ∀ x, χ (ρ x) = χ x) (h : X → Y) (hh : ∀ z, σ (h z) = h z) (x : X) :
    χ (ρ x) • h ((2⁻¹ : ℝ) • (ρ x + ρ (ρ x))) = σ (χ x • h ((2⁻¹ : ℝ) • (x + ρ x))) := by
  rw [hρ, hχ, map_smul, hh, add_comm]

/-- Step (3): a linear map `A` with `A ρ = σ A` (the derivative at a fixed zero) is block diagonal: it maps `Fix ρ`
into `Fix σ` and `ker(ρ+1)` into `ker(σ+1)`. -/
theorem deriv_splits (ρ : X →ₗ[ℝ] X) (σ : Y →ₗ[ℝ] Y) (A : X →ₗ[ℝ] Y) (hA : ∀ x, A (ρ x) = σ (A x)) :
    (∀ x ∈ fixSp ρ, A x ∈ fixSp σ) ∧ (∀ x ∈ negSp ρ, A x ∈ negSp σ) := by
  constructor
  · intro x hx; rw [mem_fixSp] at hx ⊢; rw [← hA, hx]
  · intro x hx; rw [mem_negSp] at hx ⊢; rw [← hA, hx, map_neg]

/-- Step (3), the normal correction `χ_P(Q)·L π₋(Q − P)` (`P` fixed, `χ_P` invariant, `L` maps `ker(ρ+1)` into
`ker(σ+1)`, `π₋ = ½(1 − ρ)`) is equivariant. -/
theorem pert_normal_equivariant (ρ : X →ₗ[ℝ] X) (σ : Y →ₗ[ℝ] Y) (hρ : ∀ x, ρ (ρ x) = x) (L : X →ₗ[ℝ] Y)
    (hL : ∀ z ∈ negSp ρ, L z ∈ negSp σ) {P : X} (hP : ρ P = P) (χ : X → ℝ) (hχ : ∀ x, χ (ρ x) = χ x) (Q : X) :
    χ (ρ Q) • L ((2⁻¹ : ℝ) • ((ρ Q - P) - ρ (ρ Q - P))) =
      σ (χ Q • L ((2⁻¹ : ℝ) • ((Q - P) - ρ (Q - P)))) := by
  set z := (2⁻¹ : ℝ) • ((Q - P) - ρ (Q - P))
  have hz : z ∈ negSp ρ := by
    rw [mem_negSp]; simp only [z, map_smul, map_sub, hρ]; rw [← smul_neg, neg_sub]
  have e : (2⁻¹ : ℝ) • ((ρ Q - P) - ρ (ρ Q - P)) = -z := by
    simp only [z, map_sub, hρ, hP]; rw [← smul_neg]; congr 1; abel
  clear_value z
  rw [hχ, e, map_neg, map_smul σ, mem_negSp.mp (hL z hz), smul_neg]

/-- Step (4): on a set `Z` with `Z ∩ ρZ = ∅` (free part), any `k` extends to an equivariant map supported on
`Z ∪ ρZ` by `k(ρQ) := σ k(Q)`. -/
theorem free_extension (ρ : X → X) (σ : Y →ₗ[ℝ] Y) (hρ : ∀ x, ρ (ρ x) = x) (hσ : ∀ y, σ (σ y) = y)
    (Z : Set X) (hZ : ∀ x ∈ Z, ρ x ∉ Z) (k : X → Y) [DecidablePred (· ∈ Z)] :
    let K : X → Y := fun x => if x ∈ Z then k x else if ρ x ∈ Z then σ (k (ρ x)) else 0
    ∀ x, K (ρ x) = σ (K x) := by
  intro K x
  simp only [K]
  by_cases h1 : x ∈ Z
  · have h2 : ρ x ∉ Z := hZ x h1
    simp [h1, h2, hρ]
  · by_cases h2 : ρ x ∈ Z
    · simp [h1, h2, hσ]
    · simp [h1, h2, hρ]

end Equiv

/-! ### (C.iv) The clopen step of Theorem M -/

/-- For an involution `r`, `F₁ ∩ r(F₁)` is `r`-invariant, and contains a fixed point of `F₁`. -/
theorem inter_image_invariant {α : Type*} (r : α → α) (hr : ∀ x, r (r x) = x) (F₁ : Set α) :
    r '' (F₁ ∩ r '' F₁) = F₁ ∩ r '' F₁ := by
  have e : ∀ S : Set α, r '' S = r ⁻¹' S := fun S =>
    congrFun (Set.image_eq_preimage_of_inverse (fun x => hr x) (fun x => hr x)) S
  rw [e, e]; ext z; simp [hr, and_comm]

theorem fixed_mem_inter {α : Type*} (r : α → α) {F₁ : Set α} {P : α} (hP : r P = P) (h : P ∈ F₁) :
    P ∈ F₁ ∩ r '' F₁ := ⟨h, P, h, hP⟩

/-- For a continuous involution, `r(F₁) = r⁻¹(F₁)`; hence `r(F₁)` is closed (open) when `F₁` is, and `F₁ ∩ r(F₁)` is
again clopen. -/
theorem inv_image_isClosed {α : Type*} [TopologicalSpace α] {r : α → α} (hc : Continuous r)
    (hr : ∀ x, r (r x) = x) {F₁ : Set α} (h : IsClosed F₁) : IsClosed (F₁ ∩ r '' F₁) := by
  rw [Set.image_eq_preimage_of_inverse (fun x => hr x) (fun x => hr x)]
  exact h.inter (h.preimage hc)

theorem inv_image_isOpen {α : Type*} [TopologicalSpace α] {r : α → α} (hc : Continuous r)
    (hr : ∀ x, r (r x) = x) {F₁ : Set α} (h : IsOpen F₁) : IsOpen (F₁ ∩ r '' F₁) := by
  rw [Set.image_eq_preimage_of_inverse (fun x => hr x) (fun x => hr x)]
  exact h.inter (h.preimage hc)

/-! ## Axioms -/

#print axioms rho_invol
#print axioms sig_invol
#print axioms rho_fix_iff
#print axioms sig_fix_iff
#print axioms G_equivariant_local
#print axioms G_equivariant
#print axioms even_of_equivariant
#print axioms equivariance_fails_id
#print axioms G_symm
#print axioms fixed_line_unique_zero
#print axioms G_zero_size
#print axioms one_face_bound
#print axioms G_equivariant_odd
#print axioms G_odd_fixed_plane
#print axioms det_rho'_sig'
#print axioms tri4_periodic
#print axioms tri4_piece1
#print axioms tri4_fract_mid
#print axioms tri4_piece2
#print axioms tri4_piece3
#print axioms tri4_values
#print axioms tri4_even_one
#print axioms tri4_even_odd
#print axioms fA_even_odd
#print axioms fA_mirror
#print axioms fA_equivariant
#print axioms eq_of_period_even
#print axioms tri4_eq_ParW98
#print axioms fA_zero
#print axioms tri4_not_even_zero
#print axioms tri4_not_even_two
#print axioms fA0_not_mirror_zero
#print axioms mem_fixSp
#print axioms mem_negSp
#print axioms isCompl_fix_neg
#print axioms involutions_conjugate
#print axioms finrank_fix_eq_of_conj
#print axioms id_neg_not_conjugate
#print axioms rho_zero_eq_sig
#print axioms card_nonfixed_even
#print axioms card_mod_two_fixed
#print axioms index_sum_mod_two
#print axioms count_needs_invariance
#print axioms maps_fix
#print axioms zeros_invariant
#print axioms zeros_mod_two
#print axioms symmetrise_equivariant
#print axioms pert_fix_equivariant
#print axioms deriv_splits
#print axioms pert_normal_equivariant
#print axioms free_extension
#print axioms inter_image_invariant
#print axioms fixed_mem_inter
#print axioms inv_image_isClosed
#print axioms inv_image_isOpen

end Gap.ParW99
