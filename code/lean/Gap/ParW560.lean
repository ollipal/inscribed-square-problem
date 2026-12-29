import Mathlib

/-!
# ParW560: finite algebra on the lattice: decay, and a certificate against `x² + y²`

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

`v : ℤ → ℤ → ℝ` are values at the points of a square lattice; `Alt v m n e f` is the alternating sum over the square with corner `(m, n)` and side `(e, f)`; `Dia` is the product of the two diagonal differences. Only unit squares and squares with side `1 + i` are used.

**Proved.**
* `third`: alternating sums `≤ e` give third differences `≤ 8 e` along a line.
* **`decay`**: if moreover the values on `[-4, 4]` lie in an interval of length `ω`, neighbours differ by at most `3 ω / 16 + 1000 e`.
* `syzygy`: `A (S D v) = ((T - 1)² - (S - 1)² + A (T - S)) (A v)`, written out: four diagonal squares against four unit squares. `cert_quad`: the same combination of the second order terms is `-32 c²` on `c (x² + y²) + affine`.
* **`flex`**: if `Alt = -Dia` up to `e₃`, the second difference `δ` satisfies `δ² ≤ e₃ + 400 e (ω + 100 e)`.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
namespace Gap.ParW560

/-- Alternating sum over the lattice square with corner `(m, n)` and side `(e, f)`, counterclockwise. -/
def Alt (v : ℤ → ℤ → ℝ) (m n e f : ℤ) : ℝ := v m n - v (m + e) (n + f) + v (m + e - f) (n + f + e) - v (m - f) (n + e)

/-- Product of the two diagonal differences, the second order term. -/
def Dia (v : ℤ → ℤ → ℝ) (m n e f : ℤ) : ℝ := (v m n - v (m + e - f) (n + f + e)) * (v (m + e) (n + f) - v (m - f) (n + e))

/-- Alternating sums `≤ e` on the unit squares and on the diagonal squares with corner in the box of radius `N`. -/
def Small (v : ℤ → ℤ → ℝ) (N : ℤ) (e : ℝ) : Prop := ∀ m n : ℤ, |m| ≤ N → |n| ≤ N → |Alt v m n 1 0| ≤ e ∧ |Alt v m n 1 1| ≤ e

/-- **Third differences along a line are small.** -/
lemma third {v : ℤ → ℤ → ℝ} {N : ℤ} {e : ℝ} (h : Small v N e) {j : ℤ} (h1 : -N ≤ j) (h2 : j + 2 ≤ N) (h3 : 1 ≤ N) :
    |v (j + 3) 0 - 3 * v (j + 2) 0 + 3 * v (j + 1) 0 - v j 0| ≤ 8 * e := by
  have A : ∀ m n : ℤ, -N ≤ m → m ≤ N → -N ≤ n → n ≤ N → |Alt v m n 1 0| ≤ e ∧ |Alt v m n 1 1| ≤ e := fun m n a b c d => h m n (abs_le.2 ⟨a, b⟩) (abs_le.2 ⟨c, d⟩)
  have a0 := abs_le.1 (A j 0 (by linarith) (by linarith) (by linarith) (by linarith)).1
  have a1 := abs_le.1 (A (j + 1) 0 (by linarith) (by linarith) (by linarith) (by linarith)).1
  have a2 := abs_le.1 (A (j + 2) 0 (by linarith) (by linarith) (by linarith) (by linarith)).1
  have b0 := abs_le.1 (A j 1 (by linarith) (by linarith) (by linarith) (by linarith)).1
  have b1 := abs_le.1 (A (j + 1) 1 (by linarith) (by linarith) (by linarith) (by linarith)).1
  have d1 := abs_le.1 (A (j + 1) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
  have d2 := abs_le.1 (A (j + 2) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
  simp only [Alt, add_zero, sub_zero, zero_add, add_assoc, add_sub_cancel_right, add_sub_assoc] at a0 a1 a2 b0 b1 d1 d2
  norm_num at a0 a1 a2 b0 b1 d1 d2
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, b0.1, b0.2, b1.1, b1.2, d1.1, d1.2, d2.1, d2.2]

/-- **Decay**: values in an interval of length `ω` on the box, alternating sums `≤ e`: neighbours differ by at most `3 ω / 16 + 1000 e`. -/
theorem decay {v : ℤ → ℤ → ℝ} {e a ω : ℝ} (h : Small v 4 e) (hv : ∀ j : ℤ, |j| ≤ 4 → a ≤ v j 0 ∧ v j 0 ≤ a + ω) :
    |v 1 0 - v 0 0| ≤ 3 / 16 * ω + 1000 * e := by
  have t := fun j h1 h2 => abs_le.1 (third h (j := j) h1 h2 (by norm_num))
  have t0 := t (-4) (by norm_num) (by norm_num)
  have t1 := t (-3) (by norm_num) (by norm_num)
  have t2 := t (-2) (by norm_num) (by norm_num)
  have t3 := t (-1) (by norm_num) (by norm_num)
  have t4 := t 0 (by norm_num) (by norm_num)
  have t5 := t 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  have p := hv 4 (by norm_num)
  have q := hv (-4) (by norm_num)
  have r := hv 0 (by norm_num)
  have e0 : 0 ≤ e := (abs_nonneg _).trans (h 0 0 (by norm_num) (by norm_num)).1
  rw [abs_le]
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, p.1, p.2, q.1, q.2, r.1, r.2]

/-- **The syzygy**: one combination of the alternating sums over four diagonal and four unit squares vanishes for every function. -/
lemma syzygy (v : ℤ → ℤ → ℝ) : (Alt v 2 1 1 1 - Alt v 2 0 1 1 - Alt v 1 1 1 1 + Alt v 1 0 1 1) - (Alt v 1 2 1 0 - Alt v 2 1 1 0 - Alt v 0 1 1 0 + Alt v 1 0 1 0) = 0 := by
  simp only [Alt]; norm_num; ring

/-- The same combination of the second order terms. -/
def Cert (v : ℤ → ℤ → ℝ) : ℝ := (Dia v 2 1 1 1 - Dia v 2 0 1 1 - Dia v 1 1 1 1 + Dia v 1 0 1 1) - (Dia v 1 2 1 0 - Dia v 2 1 1 0 - Dia v 0 1 1 0 + Dia v 1 0 1 0)

/-- On `x² + y²`, up to affine functions, the combination is not zero. -/
lemma cert_quad (α β γ c : ℝ) : Cert (fun m n => α + β * m + γ * n + c * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) = -(32 * c ^ 2) := by
  simp only [Cert, Dia]; push_cast; ring

lemma alt_sub (v w : ℤ → ℤ → ℝ) (m n e f : ℤ) : Alt (fun j k => v j k - w j k) m n e f = Alt v m n e f - Alt w m n e f := by simp only [Alt]; ring

/-- The quadratic `x² + y²` and affine functions have alternating sum `0`. -/
lemma alt_quad (α β γ c : ℝ) (m n e f : ℤ) : Alt (fun m n => α + β * m + γ * n + c * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) m n e f = 0 := by
  simp only [Alt]; push_cast; ring

/-- A function that vanishes at four points and has small alternating sums is small on the box `[0,3]²`. -/
lemma fill {g : ℤ → ℤ → ℝ} {e : ℝ} (h : Small g 2 e) (h00 : g 0 0 = 0) (h10 : g 1 0 = 0) (h20 : g 2 0 = 0) (h01 : g 0 1 = 0) :
    ∀ j k : ℤ, 0 ≤ j → j ≤ 3 → 0 ≤ k → k ≤ 3 → |g j k| ≤ 100 * e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (h 0 0 (by norm_num) (by norm_num)).1
  have key : ∀ {x c : ℝ}, |x| ≤ c * e → c ≤ 100 → |x| ≤ 100 * e := fun h1 h2 => h1.trans (mul_le_mul_of_nonneg_right h2 e0)
  have A := fun m n h1 h2 => abs_le.1 (h m n h1 h2).1
  have B := fun m n h1 h2 => abs_le.1 (h m n h1 h2).2
  have a00 := A 0 0 (by norm_num) (by norm_num)
  have a10 := A 1 0 (by norm_num) (by norm_num)
  have a20 := A 2 0 (by norm_num) (by norm_num)
  have a01 := A 0 1 (by norm_num) (by norm_num)
  have a11 := A 1 1 (by norm_num) (by norm_num)
  have a21 := A 2 1 (by norm_num) (by norm_num)
  have a02 := A 0 2 (by norm_num) (by norm_num)
  have a12 := A 1 2 (by norm_num) (by norm_num)
  have a22 := A 2 2 (by norm_num) (by norm_num)
  have b10 := B 1 0 (by norm_num) (by norm_num)
  have b20 := B 2 0 (by norm_num) (by norm_num)
  have b11 := B 1 1 (by norm_num) (by norm_num)
  simp only [Alt] at a00 a10 a20 a01 a11 a21 a02 a12 a22 b10 b20 b11
  norm_num [h00, h10, h20, h01] at a00 a10 a20 a01 a11 a21 a02 a12 a22 b10 b20 b11
  have g11 : |g 1 1| ≤ 1 * e := by rw [abs_le]; constructor <;> linarith only [e0, a00.1, a00.2]
  have g21 : |g 2 1| ≤ 2 * e := by have this := abs_le.1 g11; rw [abs_le]; constructor <;> linarith only [e0, a10.1, a10.2, this.1, this.2]
  have g12 : |g 1 2| ≤ 3 * e := by have := abs_le.1 g21; rw [abs_le]; constructor <;> linarith only [e0, b10.1, b10.2, this.1, this.2]
  have q11 := abs_le.1 g11
  have q21 := abs_le.1 g21
  have q12 := abs_le.1 g12
  have g02 : |g 0 2| ≤ 5 * e := by rw [abs_le]; constructor <;> linarith only [e0, a01.1, a01.2, q11.1, q11.2, q12.1, q12.2]
  have g22 : |g 2 2| ≤ 7 * e := by rw [abs_le]; constructor <;> linarith only [e0, a11.1, a11.2, q11.1, q11.2, q12.1, q12.2, q21.1, q21.2]
  have q02 := abs_le.1 g02
  have q22 := abs_le.1 g22
  have g31 : |g 3 1| ≤ 9 * e := by rw [abs_le]; constructor <;> linarith only [e0, b20.1, b20.2, q11.1, q11.2, q22.1, q22.2]
  have q31 := abs_le.1 g31
  have g30 : |g 3 0| ≤ 12 * e := by rw [abs_le]; constructor <;> linarith only [e0, a20.1, a20.2, q21.1, q21.2, q31.1, q31.2]
  have g32 : |g 3 2| ≤ 19 * e := by rw [abs_le]; constructor <;> linarith only [e0, a21.1, a21.2, q21.1, q21.2, q31.1, q31.2, q22.1, q22.2]
  have g13 : |g 1 3| ≤ 14 * e := by rw [abs_le]; constructor <;> linarith only [e0, b11.1, b11.2, q11.1, q11.2, q22.1, q22.2, q02.1, q02.2]
  have q32 := abs_le.1 g32
  have q13 := abs_le.1 g13
  have g03 : |g 0 3| ≤ 23 * e := by rw [abs_le]; constructor <;> linarith only [e0, a02.1, a02.2, q02.1, q02.2, q12.1, q12.2, q13.1, q13.2]
  have g23 : |g 2 3| ≤ 25 * e := by rw [abs_le]; constructor <;> linarith only [e0, a12.1, a12.2, q12.1, q12.2, q22.1, q22.2, q13.1, q13.2]
  have q23 := abs_le.1 g23
  have g33 : |g 3 3| ≤ 52 * e := by rw [abs_le]; constructor <;> linarith only [e0, a22.1, a22.2, q22.1, q22.2, q32.1, q32.2, q23.1, q23.2]
  intro j k j0 j3 k0 k3
  have : |(0 : ℝ)| = 0 := abs_zero
  interval_cases j <;> interval_cases k <;> first
    | (simp only [h00, h10, h20, h01, abs_zero]; positivity)
    | exact key (by assumption) (by norm_num)

lemma mul_near {x y x' y' ω G : ℝ} (hx : |x| ≤ ω) (hy : |y| ≤ ω) (h1 : |x - x'| ≤ 2 * G) (h2 : |y - y'| ≤ 2 * G) : |x * y - x' * y'| ≤ 4 * G * (ω + G) := by
  have e : x * y - x' * y' = x * (y - y') + y * (x - x') - (x - x') * (y - y') := by ring
  have G0 : 0 ≤ G := by linarith [abs_nonneg (x - x')]
  have a : |x * (y - y')| ≤ ω * (2 * G) := by rw [abs_mul]; exact mul_le_mul hx h2 (abs_nonneg _) ((abs_nonneg _).trans hx)
  have b : |y * (x - x')| ≤ ω * (2 * G) := by rw [abs_mul]; exact mul_le_mul hy h1 (abs_nonneg _) ((abs_nonneg _).trans hx)
  have c : |(x - x') * (y - y')| ≤ 2 * G * (2 * G) := by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  rw [e]
  have := abs_sub (x * (y - y') + y * (x - x')) ((x - x') * (y - y'))
  have := abs_add_le (x * (y - y')) (y * (x - x'))
  nlinarith

/-- **The certificate against `x² + y²`.** Values in an interval of length `ω`, alternating sums `≤ e`, and equal to minus the second order term up to `e₃`: the second difference is at most of the order of `√(e₃ + e ω + e²)`. -/
theorem flex {v : ℤ → ℤ → ℝ} {e e₃ a ω : ℝ} (h : Small v 2 e) (hv : ∀ j k : ℤ, 0 ≤ j → j ≤ 3 → 0 ≤ k → k ≤ 3 → a ≤ v j k ∧ v j k ≤ a + ω)
    (h3 : ∀ m n : ℤ, 0 ≤ m → m ≤ 2 → 0 ≤ n → n ≤ 2 → |Alt v m n 1 0 + Dia v m n 1 0| ≤ e₃ ∧ (1 ≤ m → n ≤ 1 → |Alt v m n 1 1 + Dia v m n 1 1| ≤ e₃)) :
    (v 0 0 - 2 * v 1 0 + v 2 0) ^ 2 ≤ e₃ + 400 * e * (ω + 100 * e) := by
  set c := (v 0 0 - 2 * v 1 0 + v 2 0) / 2 with hc
  set P : ℤ → ℤ → ℝ := fun m n => v 0 0 + (v 1 0 - v 0 0 - c) * m + (v 0 1 - v 0 0 - c) * n + c * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) with hP
  have hg := fill (g := fun j k => v j k - P j k) (e := e) (fun m n a b => by
    rw [alt_sub, alt_sub, hP, alt_quad, alt_quad, sub_zero, sub_zero]; exact h m n a b)
    (by simp [hP]) (by simp [hP]; ring) (by simp [hP, hc]; ring) (by simp [hP]; ring)
  have dv : ∀ j k j' k' : ℤ, 0 ≤ j → j ≤ 3 → 0 ≤ k → k ≤ 3 → 0 ≤ j' → j' ≤ 3 → 0 ≤ k' → k' ≤ 3 → |v j k - v j' k'| ≤ ω ∧ |(v j k - v j' k') - (P j k - P j' k')| ≤ 2 * (100 * e) := fun j k j' k' a1 a2 a3 a4 b1 b2 b3 b4 => by
    have p := hv j k a1 a2 a3 a4
    have q := hv j' k' b1 b2 b3 b4
    have r := abs_le.1 (hg j k a1 a2 a3 a4)
    have s := abs_le.1 (hg j' k' b1 b2 b3 b4)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [r.1, s.2], by linarith [r.2, s.1]⟩⟩
  have near : ∀ m n e' f : ℤ, 0 ≤ m → m ≤ 3 → 0 ≤ n → n ≤ 3 → 0 ≤ m + e' - f → m + e' - f ≤ 3 → 0 ≤ n + f + e' → n + f + e' ≤ 3 → 0 ≤ m + e' → m + e' ≤ 3 → 0 ≤ n + f → n + f ≤ 3 → 0 ≤ m - f → m - f ≤ 3 → 0 ≤ n + e' → n + e' ≤ 3 →
      |Dia v m n e' f - Dia P m n e' f| ≤ 4 * (100 * e) * (ω + 100 * e) := fun m n e' f a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 => by
    have x := dv m n _ _ a1 a2 a3 a4 b1 b2 b3 b4
    have y := dv _ _ _ _ c1 c2 c3 c4 d1 d2 d3 d4
    exact mul_near x.1 y.1 x.2 y.2
  have n1 := abs_le.1 (near 2 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n2 := abs_le.1 (near 2 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n3 := abs_le.1 (near 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n4 := abs_le.1 (near 1 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n5 := abs_le.1 (near 1 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n6 := abs_le.1 (near 2 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n7 := abs_le.1 (near 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have n8 := abs_le.1 (near 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have s1 := abs_le.1 ((h3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num))
  have s2 := abs_le.1 ((h3 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num))
  have s3 := abs_le.1 ((h3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num))
  have s4 := abs_le.1 ((h3 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num))
  have s5 := abs_le.1 (h3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have s6 := abs_le.1 (h3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have s7 := abs_le.1 (h3 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have s8 := abs_le.1 (h3 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have sy := syzygy v
  have cq := cert_quad (v 0 0) (v 1 0 - v 0 0 - c) (v 0 1 - v 0 0 - c) c
  rw [← hP] at cq
  simp only [Cert] at cq
  have e1 : (v 0 0 - 2 * v 1 0 + v 2 0) ^ 2 = 4 * c ^ 2 := by rw [hc]; ring
  rw [e1]
  linarith only [cq, sy, n1.1, n1.2, n2.1, n2.2, n3.1, n3.2, n4.1, n4.2, n5.1, n5.2, n6.1, n6.2, n7.1, n7.2, n8.1, n8.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.1, s6.2, s7.1, s7.2, s8.1, s8.2]

#print axioms decay
#print axioms flex
end Gap.ParW560
