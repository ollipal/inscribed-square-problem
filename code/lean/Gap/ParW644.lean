import Gap.ParW394

/-!
# ParW644: two squares in one gap

Paper: "Folded spirals without inscribed squares", Lemma 3, for graphs over a line.

`u`, `v` are graphs over one line with slope bound `K`, and `A = (a, v a)`. A square with upper left corner `A` and upper side `s` has the corners `A`, `A + s` (upper right), `A + s - is` (lower right), `A - is` (lower left).
* *First kind* (`First`): upper right corner on `v`, lower right corner on `u`; the lower left corner `L` is free.
* *Second kind* (`Second`): both lower corners on `u`; the upper right corner `D'` is free.

**`lemma4`:** `L` lies above, on, below `u` if and only if `D'` lies above, on, below `v`.

* *Proof.* With `s₂ - s₁ = Δp + iΔq` the two lower right corners give `Δq - Δp = m(Δp + Δq)`, `|m| ≤ K`; the height of `L` over `u` is `Δp + n'Δq`, that of `D'` over `v` is `Δq - nΔp`, `|n|, |n'| ≤ K`. All three have the sign of `Δp`.
  The paper has another proof, by turning about `A`.
* *The smallness needed* is `2K + K² < 1`, that is `K < √2 - 1`, and it is sharp: `sharp` gives graphs `u < v` with `K = √2 - 1`, `L` strictly above `u` and `D'` on `v`.
* `u` below `v` is needed only for the existence of the squares (`first_exists_unique`, `second_exists_unique`: exactly one of each kind, both with `re s > 0`), not for the equivalence.
* `lemma4_on`: the slope bounds are used only at the abscissas of the corners. `lemma4_full` has everything for `K = 1/8`.
-/

namespace Gap.ParW644

open Set Complex
open Gap.ParW394 (Slope)
open Gap.ParW389.Geom (IsSq)

/-- The point `z` lies on the graph of `f`. -/
def On (f : ℝ → ℝ) (z : ℂ) : Prop := z.im = f z.re

/-- The point of the graph over `a`. -/
def pt (f : ℝ → ℝ) (a : ℝ) : ℂ := ⟨a, f a⟩

/-- **First kind:** upper left corner `A = pt v a`, upper side `s`, upper right corner `A + s` on `v`, lower right corner `A + s - is` on `u`. Free: `A - is`. -/
def First (u v : ℝ → ℝ) (a : ℝ) (s : ℂ) : Prop := On v (pt v a + s) ∧ On u (pt v a + s - I * s)

/-- **Second kind:** upper left corner `A = pt v a`, upper side `s`, both lower corners `A - is`, `A + s - is` on `u`. Free: `A + s`. -/
def Second (u v : ℝ → ℝ) (a : ℝ) (s : ℂ) : Prop := On u (pt v a - I * s) ∧ On u (pt v a + s - I * s)

variable {u v : ℝ → ℝ} {a K : ℝ} {s s₁ s₂ : ℂ}

lemma first_iff : First u v a s ↔ v a + s.im = v (a + s.re) ∧ v a + s.im - s.re = u (a + s.re + s.im) := by
  simp [First, On, pt]

lemma second_iff : Second u v a s ↔ v a - s.re = u (a + s.im) ∧ v a + s.im - s.re = u (a + s.re + s.im) := by
  simp [Second, On, pt]

/-- The differences `P`, `Q` of the two sides have one sign and are comparable. -/
lemma cone (h0 : 0 ≤ K) (hK : 2 * K + K ^ 2 < 1) {P Q : ℝ} (hP : 0 < P) (h : |Q - P| ≤ K * |P + Q|) : 0 < Q ∧ K * Q < P ∧ K * P < Q := by
  have K1 : K < 1 := by nlinarith
  have q0 : 0 < Q := by
    by_contra hc
    have hc := not_lt.1 hc
    have e : |P + Q| ≤ P - Q := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_sub_comm, abs_of_pos (by linarith)] at h
    have := h.trans (mul_le_mul_of_nonneg_left e h0)
    have := mul_lt_mul_of_pos_right K1 (show 0 < P - Q by linarith)
    linarith
  rw [abs_of_pos (by linarith : 0 < P + Q)] at h
  obtain ⟨r1, r2⟩ := abs_le.1 h
  have k : 0 < 1 - K := by linarith
  refine ⟨q0, lt_of_mul_lt_mul_left ?_ k.le, lt_of_mul_lt_mul_left ?_ k.le⟩
  · have a1 := mul_le_mul_of_nonneg_left (show (1 - K) * Q ≤ (1 + K) * P by linarith) h0
    have a2 := mul_lt_mul_of_pos_right hK hP
    linarith
  · have a1 := mul_le_mul_of_nonneg_left (show (1 - K) * P ≤ (1 + K) * Q by linarith) h0
    have a2 := mul_lt_mul_of_pos_right hK q0
    linarith

/-- **Lemma 3 of the paper over a line**, with the slope bounds only at the abscissas of the corners. -/
theorem lemma4_on (h0 : 0 ≤ K) (hK : 2 * K + K ^ 2 < 1) (h1 : First u v a s₁) (h2 : Second u v a s₂)
    (kR : |u (a + s₂.re + s₂.im) - u (a + s₁.re + s₁.im)| ≤ K * |a + s₂.re + s₂.im - (a + s₁.re + s₁.im)|)
    (kL : |u (a + s₂.im) - u (a + s₁.im)| ≤ K * |a + s₂.im - (a + s₁.im)|)
    (kD : |v (a + s₂.re) - v (a + s₁.re)| ≤ K * |a + s₂.re - (a + s₁.re)|) :
    (u (pt v a - I * s₁).re < (pt v a - I * s₁).im ↔ v (pt v a + s₂).re < (pt v a + s₂).im) ∧
    (On u (pt v a - I * s₁) ↔ On v (pt v a + s₂)) ∧
    ((pt v a - I * s₁).im < u (pt v a - I * s₁).re ↔ (pt v a + s₂).im < v (pt v a + s₂).re) := by
  obtain ⟨a1, a2⟩ := first_iff.1 h1
  obtain ⟨b1, b2⟩ := second_iff.1 h2
  have g1 : (pt v a - I * s₁).re = a + s₁.im := by simp [pt]
  have g2 : (pt v a - I * s₁).im = v a - s₁.re := by simp [pt]
  have g3 : (pt v a + s₂).re = a + s₂.re := by simp [pt]
  have g4 : (pt v a + s₂).im = v a + s₂.im := by simp [pt]
  simp only [On, g1, g2, g3, g4]
  -- `P`, `Q`: the differences of the two sides
  obtain ⟨P, hP⟩ : ∃ P, P = s₂.re - s₁.re := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = s₂.im - s₁.im := ⟨_, rfl⟩
  rw [show a + s₂.re + s₂.im - (a + s₁.re + s₁.im) = P + Q by rw [hP, hQ]; ring, ← a2, ← b2, show v a + s₂.im - s₂.re - (v a + s₁.im - s₁.re) = Q - P by rw [hP, hQ]; ring] at kR
  rw [show a + s₂.im - (a + s₁.im) = Q by rw [hQ]; ring, ← b1] at kL
  rw [show a + s₂.re - (a + s₁.re) = P by rw [hP]; ring, ← a1] at kD
  have K1 : K < 1 := by nlinarith
  obtain ⟨l1, l2⟩ := abs_le.1 kL
  obtain ⟨d1, d2⟩ := abs_le.1 kD
  -- all three have the sign of `P`
  rcases lt_trichotomy P 0 with h | h | h
  · obtain ⟨q0, t1, t2⟩ := cone h0 hK (P := -P) (Q := -Q) (by linarith) (by rw [show -Q - -P = -(Q - P) by ring, show -P + -Q = -(P + Q) by ring, abs_neg, abs_neg]; exact kR)
    rw [abs_of_neg (by linarith : Q < 0)] at l1 l2; rw [abs_of_neg h] at d1 d2
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · subst h
    have q0 : Q = 0 := by
      rw [zero_add, sub_zero] at kR
      by_contra hc
      nlinarith [abs_pos.2 hc]
    rw [q0, abs_zero, mul_zero] at l1 l2; rw [abs_zero, mul_zero] at d1 d2
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · obtain ⟨q0, t1, t2⟩ := cone h0 hK h kR
    rw [abs_of_pos q0] at l1 l2; rw [abs_of_pos h] at d1 d2
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- **Lemma 3 of the paper over a line.** The free corner `L = A - is₁` of the square of the first kind lies above (on, below) `u` if and only if the free corner `D' = A + s₂` of the square of the second kind lies above (on, below) `v`. -/
theorem lemma4 (h0 : 0 ≤ K) (hK : 2 * K + K ^ 2 < 1) (hu : Slope K u) (hv : Slope K v) (h1 : First u v a s₁) (h2 : Second u v a s₂) :
    (u (pt v a - I * s₁).re < (pt v a - I * s₁).im ↔ v (pt v a + s₂).re < (pt v a + s₂).im) ∧
    (On u (pt v a - I * s₁) ↔ On v (pt v a + s₂)) ∧
    ((pt v a - I * s₁).im < u (pt v a - I * s₁).re ↔ (pt v a + s₂).im < v (pt v a + s₂).re) :=
  lemma4_on h0 hK h1 h2 (hu _ _) (hu _ _) (hv _ _)

/-! ## Existence and uniqueness of the two squares -/

/-- A continuous function that grows at least at a fixed rate has exactly one zero. -/
lemma unique_zero {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (cf : Continuous f) (h : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) : ∃! x, f x = 0 := by
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range f := by
    have e : c * (|f 0| / c) = |f 0| := by field_simp
    have p : 0 ≤ |f 0| / c := by positivity
    refine mem_range_of_exists_le_of_exists_ge cf ⟨-(|f 0| / c), ?_⟩ ⟨|f 0| / c, ?_⟩
    · have := h (-(|f 0| / c)) 0 (by linarith); rw [zero_sub, neg_neg, e] at this; linarith [le_abs_self (f 0)]
    · have := h 0 (|f 0| / c) p; rw [sub_zero, e] at this; linarith [neg_abs_le (f 0)]
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total x y with l | l
  · have := h x y l; rw [hy, hx] at this; nlinarith
  · have := h y x l; rw [hy, hx] at this; nlinarith

lemma slope_cont (h0 : 0 ≤ K) (h : Slope K u) : Continuous u := (LipschitzWith.of_dist_le_mul (K := ⟨K, h0⟩) fun s t => h s t).continuous

/-- Exactly one square of the first kind at `A`, and its upper side points to the right. -/
theorem first_exists_unique (h0 : 0 ≤ K) (hK : 2 * K + K ^ 2 < 1) (hu : Slope K u) (hv : Slope K v) (h : u a < v a) : ∃! s, First u v a s ∧ 0 < s.re := by
  have cu := slope_cont h0 hu; have cv := slope_cont h0 hv
  have K1 : K < 1 := by nlinarith
  let f : ℝ → ℝ := fun p => p + u (a + p + (v (a + p) - v a)) - v (a + p)
  have hf : ∀ x y, x ≤ y → (1 - 2 * K - K ^ 2) * (y - x) ≤ f y - f x := fun x y hxy => by
    have e1 := hv (a + y) (a + x)
    rw [show a + y - (a + x) = y - x by ring, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - x)] at e1
    have e2 := hu (a + y + (v (a + y) - v a)) (a + x + (v (a + x) - v a))
    obtain ⟨c1, c2⟩ := abs_le.1 e1
    have e3 : |a + y + (v (a + y) - v a) - (a + x + (v (a + x) - v a))| ≤ (1 + K) * (y - x) := by
      rw [abs_le]; constructor <;> nlinarith
    have e4 := abs_le.1 (e2.trans (mul_le_mul_of_nonneg_left e3 h0))
    simp only [f]; linarith [e4.1]
  have f0 : f 0 < 0 := by simp only [f, add_zero, sub_self, zero_add]; linarith
  obtain ⟨p, hp, up⟩ := unique_zero (by linarith) (by fun_prop) hf
  have pp : 0 < p := by
    by_contra hc
    have := hf p 0 (not_lt.1 hc); nlinarith
  have hp' : p + u (a + p + (v (a + p) - v a)) - v (a + p) = 0 := hp
  refine ⟨⟨p, v (a + p) - v a⟩, ⟨first_iff.2 ⟨by ring, by simp only; linarith⟩, pp⟩, fun s ⟨hs, _⟩ => ?_⟩
  obtain ⟨a1, a2⟩ := first_iff.1 hs
  have e : s.im = v (a + s.re) - v a := by linarith
  have := up s.re (by simp only [f]; rw [← e]; linarith)
  exact Complex.ext this (by rw [e, this])

/-- Exactly one square of the second kind at `A`, and its upper side points to the right. -/
theorem second_exists_unique (h0 : 0 ≤ K) (hK : 2 * K + K ^ 2 < 1) (hu : Slope K u) (h : u a < v a) : ∃! s, Second u v a s ∧ 0 < s.re := by
  have cu := slope_cont h0 hu
  have K1 : K < 1 := by nlinarith
  let f : ℝ → ℝ := fun q => q + u (a + q) - u (a + (v a - u (a + q)) + q)
  have hf : ∀ x y, x ≤ y → (1 - 2 * K - K ^ 2) * (y - x) ≤ f y - f x := fun x y hxy => by
    have e1 := hu (a + y) (a + x)
    rw [show a + y - (a + x) = y - x by ring, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - x)] at e1
    have e2 := hu (a + (v a - u (a + y)) + y) (a + (v a - u (a + x)) + x)
    obtain ⟨c1, c2⟩ := abs_le.1 e1
    have e3 : |a + (v a - u (a + y)) + y - (a + (v a - u (a + x)) + x)| ≤ (1 + K) * (y - x) := by
      rw [abs_le]; constructor <;> nlinarith
    have e4 := abs_le.1 (e2.trans (mul_le_mul_of_nonneg_left e3 h0))
    simp only [f]; linarith [e4.2]
  obtain ⟨q, hq, uq⟩ := unique_zero (by linarith) (by fun_prop) hf
  have hq' : q + u (a + q) - u (a + (v a - u (a + q)) + q) = 0 := hq
  have sec : Second u v a ⟨v a - u (a + q), q⟩ := second_iff.2 ⟨by simp, by simp only; linarith⟩
  refine ⟨⟨v a - u (a + q), q⟩, ⟨sec, ?_⟩, fun s ⟨hs, _⟩ => ?_⟩
  · have e1 := hu (a + q) a
    have e2 := hu (a + (v a - u (a + q)) + q) (a + q)
    rw [show a + q - a = q by ring] at e1
    rw [show a + (v a - u (a + q)) + q - (a + q) = v a - u (a + q) by ring, show u (a + (v a - u (a + q)) + q) - u (a + q) = q by linarith] at e2
    show 0 < v a - u (a + q)
    by_contra hc
    rw [abs_of_nonpos (not_lt.1 hc)] at e2
    have := (abs_le.1 (e1.trans (mul_le_mul_of_nonneg_left e2 h0))).2
    nlinarith
  · obtain ⟨a1, a2⟩ := second_iff.1 hs
    have e : s.re = v a - u (a + s.im) := by linarith
    have := uq s.im (by simp only [f]; rw [← e]; linarith)
    exact Complex.ext (by rw [e, this]) this

/-- **Everything together**, slopes at most `1/8`: at every point `A` of `v` there is exactly one square of each kind, and the free corner of the first lies above (on) `u` if and only if that of the second lies above (on) `v`. -/
theorem lemma4_full (hu : Slope (1 / 8) u) (hv : Slope (1 / 8) v) (h : u a < v a) :
    ∃ s₁ s₂ : ℂ, (First u v a s₁ ∧ 0 < s₁.re ∧ ∀ s, First u v a s ∧ 0 < s.re → s = s₁) ∧ (Second u v a s₂ ∧ 0 < s₂.re ∧ ∀ s, Second u v a s ∧ 0 < s.re → s = s₂) ∧
      (u (pt v a - I * s₁).re < (pt v a - I * s₁).im ↔ v (pt v a + s₂).re < (pt v a + s₂).im) ∧ (On u (pt v a - I * s₁) ↔ On v (pt v a + s₂)) := by
  obtain ⟨s₁, ⟨a1, a2⟩, a3⟩ := first_exists_unique (by norm_num) (by norm_num) hu hv h
  obtain ⟨s₂, ⟨b1, b2⟩, b3⟩ := second_exists_unique (by norm_num) (by norm_num) hu h
  have := lemma4 (by norm_num) (by norm_num) hu hv a1 b1
  exact ⟨s₁, s₂, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, this.1, this.2.1⟩

/-- **`2K + K² < 1` is sharp.** For `K = √2 - 1` there are graphs `u < v` with slope bound `K` and squares of both kinds at `A = 0` such that `L` lies strictly above `u` and `D'` lies on `v`. -/
theorem sharp : ∃ u v : ℝ → ℝ, Slope (√2 - 1) u ∧ Slope (√2 - 1) v ∧ (∀ x, u x < v x) ∧ ∃ s₁ s₂ : ℂ, First u v 0 s₁ ∧ 0 < s₁.re ∧ Second u v 0 s₂ ∧ 0 < s₂.re ∧
    u (pt v 0 - I * s₁).re < (pt v 0 - I * s₁).im ∧ On v (pt v 0 + s₂) := by
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have r3 : √2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have k0 : 0 ≤ √2 - 1 := by linarith
  refine ⟨fun x => -1 - (√2 - 1) * |x - 1|, fun x => (√2 - 1) * max 0 (x - 1), fun s t => ?_, fun s t => ?_, fun x => ?_, 1, ⟨1 + √2 / 4, (2 - √2) / 4⟩, ?_, by simp, ?_, by simp only; positivity, ?_, ?_⟩
  · rw [show -1 - (√2 - 1) * |s - 1| - (-1 - (√2 - 1) * |t - 1|) = -((√2 - 1) * (|s - 1| - |t - 1|)) by ring, abs_neg, abs_mul, abs_of_nonneg k0]
    refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans (le_of_eq (by ring_nf))) k0
  · rw [← mul_sub, abs_mul, abs_of_nonneg k0]
    rw [max_comm 0 (s - 1), max_comm 0 (t - 1)]
    exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans (le_of_eq (by ring_nf))) k0
  · have := mul_nonneg k0 (abs_nonneg (x - 1)); have := mul_nonneg k0 (le_max_left 0 (x - 1)); simp only; linarith
  · rw [first_iff]; constructor <;> norm_num
  · rw [second_iff]; simp only
    have e0 : max (0 : ℝ) (0 - 1) = 0 := by norm_num
    rw [e0, zero_add, zero_add, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · simp [pt]; linarith
  · have e0 : max (0 : ℝ) (0 - 1) = 0 := by norm_num
    simp only [On, pt, add_im, add_re, e0]
    rw [zero_add, show 1 + √2 / 4 - 1 = √2 / 4 by ring, max_eq_right (by positivity)]
    linarith

end Gap.ParW644
