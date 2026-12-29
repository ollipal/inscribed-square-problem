import Gap.ParW303
import Gap.Round42
import Gap.ParW133

/-!
# ParW641: spirals with a logarithmic law about another circle contain squares

Paper: "Limit shapes of spirals without inscribed squares", Theorem B. Used from other files: `ParW303` (`dp_th`, `continuousOn_th`: squares with given levels), `Round42` (`poincareMiranda`), `ParW133` (`IsSq`).

**In words** (`theorem2`). Let `R = [X₁, X₂] ⊂ (0, ∞)`, `X₁ < X₂`, and let `e ≠ 0` be a real number outside `R` (below or above `R`, or negative). There are `k₀` and `ε₀ > 0`, depending on `R` and `e` only, such that: if `f` is
continuous and monotone on `R` (in either sense) and `|f(x) - b ∓ k log|x - e|| ≤ ε₀k` on `R` for some `k ≥ k₀`, some `b` and one of the signs, then the coil `√x e^{2πi f(x)}`, `x ∈ R`, contains the four vertices of a square
(`Gap.ParW133.IsSq`: `z₂ - z₁ = i(z₁ - z₀)`, `z₃ = z₀ + z₂ - z₁`, `z₀ ≠ z₁`).

The hypotheses are those of the paper.

**The proof** has the steps of the proof in the paper: one sign for each type; averages over `ηk` turns; a dense lattice; an identity about squares that is false for `e ≠ 0`.
* *The limit square has two equal pairs of levels*, `λ = (λ₁, λ₁, λ₂, λ₂)` with `λ₁/λ₂` irrational. For the type `(0, 0, n, n)` the averaged alternating sum is then exactly zero at every depth, and the finitely many turns `i₁, i₂` are
  fixed before `m → ∞`.
* *One orientation is enough:* it already gives `Pf(t) = Pf(1)`, where `Pf(t) = λ₁c₁ + λ₂(c₃ - c₂)` at the levels `e + σtλ`.
* *The identity is explicit.* `m/d = w(1 + i)` and `π Pf(t) = const + λ₂ arctan(w/(1-w)) - λ₁ arctan(w/(1+w))`, with `σt(λ₁-λ₂)/4 · (1 + 2w²) = (e + σt(λ₁+λ₂)/2) w`. Its derivative at `t = 1` is zero only if `e w = 0` (`Pf_ne`).
* No strict monotonicity and no inverse function: `Ui` is a generalised inverse, and only `Ui_le`, `le_Ui` are used. No extension of functions: `ω_j` depends on the levels `x₁, x₂, x₃` only and is defined for all of them in a short ring.
* The direction of `f` relative to the law need not be assumed; the wrong one is excluded by `ε₀ ≤ log(β/α)/4`.

**Checks of the statement.** `log_coil`: the hypotheses hold for `f = k log|x - e|`, all `k ≥ k₀`. `const_excluded`: they fail for constant `f` and `k ≥ k₀`, as they must (`no_square_const`). `Pf_const`: for `e = 0` the number `Pf` does not
depend on the depth, so the proof stops there. Not proved here: that the statement is false for `e = 0` (see Section 6 of the paper).
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
open scoped ComplexConjugate

namespace Gap.ParW641
open Gap.ParW303

/-! ## PART 1. The inverse function and its averages -/

/-- The generalised inverse of a nonincreasing `F` on `[α, β]`; no strict monotony is needed. -/
noncomputable def Ui (F : ℝ → ℝ) (α β y : ℝ) : ℝ := sSup (insert α {u | u ∈ Icc α β ∧ y ≤ F u})

section inverse
variable {F : ℝ → ℝ} {α β : ℝ}

lemma Ui_bdd (hab : α ≤ β) (y : ℝ) : BddAbove (insert α {u | u ∈ Icc α β ∧ y ≤ F u}) :=
  ⟨β, by rintro u (rfl | hu); exacts [hab, hu.1.2]⟩

lemma Ui_anti (hab : α ≤ β) : Antitone (Ui F α β) := fun y y' h =>
  csSup_le_csSup (Ui_bdd hab y) (insert_nonempty _ _) (insert_subset_insert fun u hu => ⟨hu.1, h.trans hu.2⟩)

lemma le_Ui (hab : α ≤ β) {u y : ℝ} (hu : u ∈ Icc α β) (h : y ≤ F u) : u ≤ Ui F α β y :=
  le_csSup (Ui_bdd hab y) (mem_insert_of_mem _ ⟨hu, h⟩)

lemma Ui_le (hF : AntitoneOn F (Icc α β)) {u y : ℝ} (hu : u ∈ Icc α β) (h : F u < y) : Ui F α β y ≤ u := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro v (rfl | hv)
  · exact hu.1
  · by_contra hc
    linarith [hF hu hv.1 (not_le.1 hc).le, hv.2]

lemma Ui_law (hα : 0 < α) (hab : α ≤ β) {k ε : ℝ} (hk : 0 < k) (h : ∀ u ∈ Icc α β, |F u + k * Real.log u| ≤ ε * k) {y : ℝ}
    (h1 : α ≤ Real.exp (-y / k - ε)) (h2 : Real.exp (-y / k + ε) ≤ β) (hε : 0 ≤ ε) :
    Real.exp (-y / k - ε) ≤ Ui F α β y ∧ Ui F α β y ≤ Real.exp (-y / k + ε) := by
  have m : Real.exp (-y / k - ε) ≤ Real.exp (-y / k + ε) := Real.exp_le_exp.2 (by linarith)
  constructor
  · refine le_Ui hab ⟨h1, m.trans h2⟩ ?_
    have := (abs_le.1 (h _ ⟨h1, m.trans h2⟩)).1
    rw [Real.log_exp] at this
    have e : k * (-y / k - ε) = -y - ε * k := by field_simp
    linarith
  · refine csSup_le (insert_nonempty _ _) ?_
    rintro v (rfl | hv)
    · exact h1.trans m
    · have h3 := (abs_le.1 (h _ hv.1)).2
      have v0 : 0 < v := hα.trans_le hv.1.1
      rw [← Real.log_le_iff_le_exp v0]
      have h4 : k * Real.log v ≤ k * (-y / k + ε) := by
        have e : k * (-y / k + ε) = -y + ε * k := by field_simp
        rw [e]; linarith [hv.2]
      exact le_of_mul_le_mul_left h4 hk
end inverse

/-- The sequences: `U m` the inverse functions, `k m` the rates, `ε m` the errors, `η m` the widths of the averages (in units of `k m`). -/
structure Law (U : ℕ → ℝ → ℝ) (k ε η : ℕ → ℝ) (la lb : ℝ) : Prop where
  anti : ∀ m, Antitone (U m)
  k0 : ∀ m, 0 < k m
  η0 : ∀ m, 0 < η m
  ε1 : Tendsto ε atTop (𝓝 0)
  η1 : Tendsto η atTop (𝓝 0)
  εη : Tendsto (fun m => ε m / η m) atTop (𝓝 0)
  kη : Tendsto (fun m => 1 / (k m * η m)) atTop (𝓝 0)
  law : ∀ᶠ m in atTop, ∀ y, -y / k m ∈ Icc la lb → Real.exp (-y / k m - ε m) ≤ U m y ∧ U m y ≤ Real.exp (-y / k m + ε m)

lemma exp_slope {r η : ℕ → ℝ} {c : ℝ} (h0 : Tendsto r atTop (𝓝 0)) (h1 : Tendsto (fun m => r m / η m) atTop (𝓝 c)) :
    Tendsto (fun m => (Real.exp (r m) - 1) / η m) atTop (𝓝 c) := by
  have h2 : Tendsto (fun m => (Real.exp (r m) - 1 - r m) / η m) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m => |r m| * |r m / η m|) atTop (𝓝 0) := by simpa using h0.abs.mul h1.abs
    refine squeeze_zero_norm' ?_ h3
    have h4 : ∀ᶠ m in atTop, |r m| < 1 := by
      have := h0.abs; rw [abs_zero] at this; exact this.eventually_lt_const one_pos
    filter_upwards [h4] with m hm
    rw [Real.norm_eq_abs, abs_div, abs_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    rw [← sq, sq_abs]; exact Real.abs_exp_sub_one_sub_id_le hm.le
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun m => ?_
  rw [← add_div]; congr 1; ring

section slope
variable {U : ℕ → ℝ → ℝ} {k ε η : ℕ → ℝ} {la lb : ℝ}

/-- `(U(p) - U(q))/η → e^w` when `-p/k → w` and `q - p ~ ηk`. -/
lemma Law.two (L : Law U k ε η la lb) {p q : ℕ → ℝ} {w : ℝ} (hw : w ∈ Ioo la lb) (hp : Tendsto (fun m => -(p m) / k m) atTop (𝓝 w))
    (hq : Tendsto (fun m => (q m - p m) / (k m * η m)) atTop (𝓝 1)) : Tendsto (fun m => (U m (p m) - U m (q m)) / η m) atTop (𝓝 (Real.exp w)) := by
  have k0 := fun m => (L.k0 m).ne'
  have η0 := fun m => (L.η0 m).ne'
  have a1 : Tendsto (fun m => -(q m - p m) / k m) atTop (𝓝 0) := by
    have := (hq.mul L.η1).neg
    rw [mul_zero, neg_zero] at this
    exact this.congr fun m => by have := k0 m; have := η0 m; field_simp
  have hq' : Tendsto (fun m => -(q m) / k m) atTop (𝓝 w) := by
    have := hp.add a1
    rw [add_zero] at this
    exact this.congr fun m => by have := k0 m; field_simp; ring
  have a2 : Tendsto (fun m => -(q m - p m) / k m / η m) atTop (𝓝 (-1)) := hq.neg.congr fun m => by have := k0 m; have := η0 m; field_simp
  have b1 : Tendsto (fun m => (Real.exp (ε m) - 1) / η m) atTop (𝓝 0) := exp_slope L.ε1 L.εη
  have b2 : Tendsto (fun m => (Real.exp (-ε m) - 1) / η m) atTop (𝓝 0) :=
    exp_slope (by simpa using L.ε1.neg) (by simpa [neg_div] using L.εη.neg)
  have b3 : Tendsto (fun m => (Real.exp (-(q m - p m) / k m - ε m) - 1) / η m) atTop (𝓝 (-1)) :=
    exp_slope (by simpa using a1.sub L.ε1) (by simpa [sub_div] using a2.sub L.εη)
  have b4 : Tendsto (fun m => (Real.exp (-(q m - p m) / k m + ε m) - 1) / η m) atTop (𝓝 (-1)) :=
    exp_slope (by simpa using a1.add L.ε1) (by simpa [add_div] using a2.add L.εη)
  have hE := (Real.continuous_exp.tendsto w).comp hp
  have c1 := hE.mul (b1.sub b3)
  have c2 := hE.mul (b2.sub b4)
  rw [show Real.exp w * (0 - -1) = Real.exp w by ring] at c1 c2
  have hI : Icc la lb ∈ 𝓝 w := Icc_mem_nhds hw.1 hw.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c2 c1 ?_ ?_
  · filter_upwards [L.law, hp hI, hq' hI] with m h1 h2 h3
    have h4 := (h1 _ h2).1; have h5 := (h1 _ h3).2
    have e1 : Real.exp (-p m / k m - ε m) = Real.exp (-p m / k m) * Real.exp (-ε m) := by rw [← Real.exp_add]; congr 1
    have e2 : Real.exp (-q m / k m + ε m) = Real.exp (-p m / k m) * Real.exp (-(q m - p m) / k m + ε m) := by
      rw [← Real.exp_add]; congr 1; have := k0 m; field_simp; ring
    simp only [Function.comp]
    rw [← sub_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (L.η0 m).le
    rw [e1] at h4; rw [e2] at h5; linarith
  · filter_upwards [L.law, hp hI, hq' hI] with m h1 h2 h3
    have h4 := (h1 _ h2).2; have h5 := (h1 _ h3).1
    have e1 : Real.exp (-p m / k m + ε m) = Real.exp (-p m / k m) * Real.exp (ε m) := by rw [← Real.exp_add]
    have e2 : Real.exp (-q m / k m - ε m) = Real.exp (-p m / k m) * Real.exp (-(q m - p m) / k m - ε m) := by
      rw [← Real.exp_add]; congr 1; have := k0 m; field_simp; ring
    simp only [Function.comp]
    rw [← sub_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (L.η0 m).le
    rw [e1] at h4; rw [e2] at h5; linarith

lemma int_bd {g : ℝ → ℝ} (hg : Antitone g) (y a : ℝ) : a * g (y + a) ≤ ∫ x in y..y + a, g x ∧ ∫ x in y..y + a, g x ≤ a * g y := by
  have hi : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b := fun a b => hg.intervalIntegrable
  have key : ∀ p q, p ≤ q → (q - p) * g q ≤ ∫ x in p..q, g x ∧ ∫ x in p..q, g x ≤ (q - p) * g p := fun p q h => by
    constructor
    · have := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := g q)) (hi p q) fun x hx => hg hx.2
      simpa using this
    · have := intervalIntegral.integral_mono_on h (hi p q) (intervalIntegrable_const (c := g p)) fun x hx => hg hx.1
      simpa using this
  rcases le_total 0 a with h | h
  · have := key y (y + a) (by linarith)
    rwa [add_sub_cancel_left] at this
  · have := key (y + a) y (by linarith)
    rw [intervalIntegral.integral_symm]
    constructor <;> linarith [this.1, this.2]

/-- **The averaged inverse function has a known slope.** -/
lemma Law.slope (L : Law U k ε η la lb) {y : ℕ → ℝ} {w : ℝ} (hw : w ∈ Ioo la lb) (hy : Tendsto (fun m => -(y m) / k m) atTop (𝓝 w)) (a b : ℝ) :
    Tendsto (fun m => 1 / η m * ∫ x in y m..y m + k m * η m, (U m (x + a) - U m (x + b))) atTop (𝓝 ((b - a) * Real.exp w)) := by
  have k0 := fun m => (L.k0 m).ne'
  have η0 := fun m => (L.η0 m).ne'
  have c1 : Tendsto (fun m => 1 / k m) atTop (𝓝 0) := by
    have := L.kη.mul L.η1
    rw [mul_zero] at this
    exact this.congr fun m => by have := k0 m; have := η0 m; field_simp
  have sh : ∀ s, Tendsto (fun m => -(y m + s) / k m) atTop (𝓝 w) := fun s => by
    have := hy.sub (c1.const_mul s)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun m => by have := k0 m; field_simp; ring
  have df : ∀ s t, Tendsto (fun m => (y m + s + k m * η m - (y m + t)) / (k m * η m)) atTop (𝓝 1) := fun s t => by
    have := (L.kη.const_mul (s - t)).const_add 1
    rw [mul_zero, add_zero] at this
    exact this.congr fun m => by have := k0 m; have := η0 m; field_simp; ring
  have lo := (L.two hw (sh b) (df a b)).const_mul (b - a)
  have hi := (L.two hw (sh a) (df b a)).const_mul (b - a)
  have eq : ∀ m, ∫ x in y m..y m + k m * η m, (U m (x + a) - U m (x + b)) =
      (∫ x in y m + a..y m + a + (b - a), U m x) - ∫ x in y m + a + k m * η m..y m + a + k m * η m + (b - a), U m x := fun m => by
    have hi : ∀ a b, IntervalIntegrable (U m) MeasureTheory.volume a b := fun a b => (L.anti m).intervalIntegrable
    have hs : ∀ s a b, IntervalIntegrable (fun x => U m (x + s)) MeasureTheory.volume a b := fun s a b =>
      Antitone.intervalIntegrable fun x x' h => L.anti m (by linarith)
    rw [intervalIntegral.integral_sub (hs _ _ _) (hs _ _ _), intervalIntegral.integral_comp_add_right (fun x => U m x), intervalIntegral.integral_comp_add_right (fun x => U m x),
      show y m + a + (b - a) = y m + b by ring, show y m + a + k m * η m = y m + k m * η m + a by ring, show y m + k m * η m + a + (b - a) = y m + k m * η m + b by ring]
    exact intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun m => ?_) fun m => ?_
  · have h1 := (int_bd (L.anti m) (y m + a) (b - a)).1
    have h2 := (int_bd (L.anti m) (y m + a + k m * η m) (b - a)).2
    rw [show y m + a + (b - a) = y m + b by ring] at h1
    show (b - a) * ((U m (y m + b) - U m (y m + a + k m * η m)) / η m) ≤ 1 / η m * _
    rw [eq, one_div, ← mul_div_assoc, div_eq_inv_mul, show y m + a + (b - a) = y m + b by ring]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (L.η0 m).le)
    linarith
  · have h1 := (int_bd (L.anti m) (y m + a) (b - a)).2
    have h2 := (int_bd (L.anti m) (y m + a + k m * η m) (b - a)).1
    show 1 / η m * _ ≤ (b - a) * ((U m (y m + a) - U m (y m + b + k m * η m)) / η m)
    rw [eq, one_div, ← mul_div_assoc, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (L.η0 m).le)
    rw [show y m + a + k m * η m + (b - a) = y m + b + k m * η m by ring] at h2 ⊢
    linarith

/-- The averages of the alternating sum over a window of `ηk` turns; the third and the fourth corner are `N` turns away from the first two. -/
lemma Law.window (L : Law U k ε η la lb) {y N : ℕ → ℝ} {w w' : ℝ} (hw : w ∈ Ioo la lb) (hw' : w' ∈ Ioo la lb) (hy : Tendsto (fun m => -(y m) / k m) atTop (𝓝 w))
    (hN : Tendsto (fun m => -(y m + N m) / k m) atTop (𝓝 w')) (a b c d : ℝ) :
    Tendsto (fun m => 1 / η m * ∫ x in y m..y m + k m * η m, (U m (x + a) - U m (x + b) + U m (x + N m + c) - U m (x + N m + d))) atTop
      (𝓝 ((b - a) * Real.exp w + (d - c) * Real.exp w')) := by
  refine ((L.slope hw hy a b).add (L.slope hw' hN c d)).congr fun m => ?_
  have hs : ∀ s a b, IntervalIntegrable (fun x => U m (x + s)) MeasureTheory.volume a b := fun s a b =>
    Antitone.intervalIntegrable fun x x' h => L.anti m (by linarith)
  have hs' : ∀ s a b, IntervalIntegrable (fun x => U m (x + N m + s)) MeasureTheory.volume a b := fun s a b =>
    Antitone.intervalIntegrable fun x x' h => L.anti m (by linarith)
  rw [← mul_add]
  congr 1
  have e := intervalIntegral.integral_comp_add_right (a := y m) (b := y m + k m * η m) (fun x => U m (x + c) - U m (x + d)) (N m)
  rw [show y m + N m + k m * η m = y m + k m * η m + N m by ring, ← e, ← intervalIntegral.integral_add ((hs _ _ _).sub (hs _ _ _)) ((hs' _ _ _).sub (hs' _ _ _))]
  exact intervalIntegral.integral_congr fun x _ => by ring
end slope

/-! ## PART 2. One sign for each type (Poincaré–Miranda) -/

/-- A continuous function that is negative at the zeros of `T ≥ 0` on a compact set is at most a multiple of `T`. -/
lemma dominate {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} (hK : IsCompact K) {g T : X → ℝ} (cg : ContinuousOn g K) (cT : ContinuousOn T K)
    (T0 : ∀ x ∈ K, 0 ≤ T x) (h : ∀ x ∈ K, T x = 0 → g x < 0) : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, g x ≤ C * T x := by
  have hS : IsCompact (K ∩ g ⁻¹' Ici 0) := hK.of_isClosed_subset (cg.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  rcases (K ∩ g ⁻¹' Ici 0).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    by_contra hc
    have : x ∈ K ∩ g ⁻¹' Ici 0 := ⟨hx, by show 0 ≤ g x; linarith⟩
    rw [he] at this; exact this
  obtain ⟨x₁, h1, m1⟩ := hS.exists_isMinOn hne (cT.mono inter_subset_left)
  obtain ⟨x₂, h2, m2⟩ := hS.exists_isMaxOn hne (cg.mono inter_subset_left)
  have p1 : 0 < T x₁ := lt_of_le_of_ne (T0 _ h1.1) fun h' => by have := h _ h1.1 h'.symm; have h3 : 0 ≤ g x₁ := h1.2; linarith
  have p2 : 0 ≤ g x₂ := h2.2
  refine ⟨g x₂ / T x₁, by positivity, fun x hx => ?_⟩
  by_cases h3 : 0 ≤ g x
  · have a1 : g x ≤ g x₂ := m2 ⟨hx, h3⟩
    have a2 : T x₁ ≤ T x := m1 ⟨hx, h3⟩
    calc g x ≤ g x₂ := a1
      _ = g x₂ / T x₁ * T x₁ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
  · have := mul_nonneg (div_nonneg p2 p1.le) (T0 x hx); linarith

/-- The alternating sum of the levels. -/
def Dl (u : Fin 4 → ℝ) : ℝ := u 0 - u 1 + u 2 - u 3

/-- The corners `1, 2, 3` have their prescribed angles relative to the corner `0`. -/
def Sol (F : ℝ → ℝ) (α β : ℝ) (c : Fin 4 → (Fin 4 → ℝ) → ℝ) (N : Fin 4 → ℝ) (u : Fin 4 → ℝ) : Prop :=
  (∀ j, u j ∈ Icc α β) ∧ ∀ j, j ≠ 0 → F (u j) = F (u 0) + N j + c j u

/-- **One sign for each type.** Without a balanced solution, solutions of one sign exist over every base point. -/
theorem signs {F : ℝ → ℝ} {α β lo hi : ℝ} (hab : α ≤ β) (cF : ContinuousOn F (Icc α β)) {c : Fin 4 → (Fin 4 → ℝ) → ℝ} {N : Fin 4 → ℝ}
    (cc : ∀ j, ContinuousOn (c j) {u | ∀ j, u j ∈ Icc α β}) (cb : ∀ j u, (∀ j, u j ∈ Icc α β) → |c j u| ≤ 2) (hI : Icc lo hi ⊆ Icc α β)
    (hN : ∀ u₀ ∈ Icc lo hi, ∀ j, j ≠ 0 → F β + 2 ≤ F u₀ + N j ∧ F u₀ + N j + 2 ≤ F α) :
    (∃ u, Sol F α β c N u ∧ Dl u = 0) ∨ (∀ u₀ ∈ Icc lo hi, ∃ u, Sol F α β c N u ∧ u 0 = u₀ ∧ 0 < Dl u) ∨ (∀ u₀ ∈ Icc lo hi, ∃ u, Sol F α β c N u ∧ u 0 = u₀ ∧ Dl u < 0) := by
  by_contra hc
  rw [not_or, not_or] at hc
  obtain ⟨nb, h1, h2⟩ := hc
  push Not at nb h1 h2
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  let W : (Fin 4 → ℝ) → Fin 4 → ℝ := fun v => ![p + v 0 * (q - p), v 1, v 2, v 3]
  have cW : Continuous W := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [W] <;> fun_prop
  let A : Fin 4 → ℝ := ![0, α, α, α]
  let B : Fin 4 → ℝ := ![1, β, β, β]
  have base : ∀ v ∈ Icc A B, p + v 0 * (q - p) ∈ Icc lo hi := fun v hv => by
    have a0 : 0 ≤ v 0 := hv.1 0
    have a1 : v 0 ≤ 1 := hv.2 0
    obtain ⟨p1, p2⟩ := hp; obtain ⟨q1, q2⟩ := hq
    constructor <;> nlinarith [mul_nonneg a0 (sub_nonneg.2 q1), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 p1), mul_nonneg a0 (sub_nonneg.2 q2), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 p2)]
  have WB : ∀ v ∈ Icc A B, ∀ j, W v j ∈ Icc α β := fun v hv j => by
    fin_cases j
    · exact hI (base v hv)
    · exact ⟨hv.1 1, hv.2 1⟩
    · exact ⟨hv.1 2, hv.2 2⟩
    · exact ⟨hv.1 3, hv.2 3⟩
  let G : Fin 4 → (Fin 4 → ℝ) → ℝ := fun j v => F (W v 0) + N j + c j (W v) - F (W v j)
  have cFj : ∀ j, ContinuousOn (fun v => F (W v j)) (Icc A B) := fun j =>
    cF.comp ((continuous_apply j).comp cW).continuousOn fun v hv => WB v hv j
  have cG : ∀ j, ContinuousOn (G j) (Icc A B) := fun j =>
    (((cFj 0).add continuousOn_const).add ((cc j).comp cW.continuousOn fun v hv => WB v hv)).sub (cFj j)
  let T : (Fin 4 → ℝ) → ℝ := fun v => |G 1 v| + |G 2 v| + |G 3 v|
  have cT : ContinuousOn T (Icc A B) := ((cG 1).abs.add (cG 2).abs).add (cG 3).abs
  have T0 : ∀ v, 0 ≤ T v := fun v => by simp only [T]; positivity
  have cD : Continuous fun v => Dl (W v) := by
    have : Continuous Dl := by unfold Dl; fun_prop
    exact this.comp cW
  have sol : ∀ v ∈ Icc A B, T v = 0 → Sol F α β c N (W v) := fun v hv h => by
    have a1 := abs_nonneg (G 1 v); have a2 := abs_nonneg (G 2 v); have a3 := abs_nonneg (G 3 v)
    simp only [T] at h
    have b1 : G 1 v = 0 := abs_eq_zero.1 (by linarith)
    have b2 : G 2 v = 0 := abs_eq_zero.1 (by linarith)
    have b3 : G 3 v = 0 := abs_eq_zero.1 (by linarith)
    refine ⟨WB v hv, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact (sub_eq_zero.1 b1).symm
    · exact (sub_eq_zero.1 b2).symm
    · exact (sub_eq_zero.1 b3).symm
  have cl : ∀ t : ℝ, IsCompact (Icc A B ∩ {v | v 0 = t}) := fun t => isCompact_Icc.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  obtain ⟨C₁, C₁0, hC₁⟩ := dominate (cl 0) (g := fun v => Dl (W v)) (T := T) cD.continuousOn (cT.mono inter_subset_left) (fun v _ => T0 v) fun v hv h => by
    have s := sol v hv.1 h
    have e : v 0 = 0 := hv.2
    refine lt_of_le_of_ne (h1 _ s ?_) (nb _ s)
    show p + v 0 * (q - p) = p
    rw [e]; ring
  obtain ⟨C₂, C₂0, hC₂⟩ := dominate (cl 1) (g := fun v => -Dl (W v)) (T := T) cD.neg.continuousOn (cT.mono inter_subset_left) (fun v _ => T0 v) fun v hv h => by
    have s := sol v hv.1 h
    have e : v 0 = 1 := hv.2
    have := lt_of_le_of_ne (h2 _ s (by show p + v 0 * (q - p) = q; rw [e]; ring)) (Ne.symm (nb _ s))
    linarith
  let H : (Fin 4 → ℝ) → Fin 4 → ℝ := fun v => ![Dl (W v) + (C₁ + C₂) * (2 * v 0 - 1) * T v, G 1 v, G 2 v, G 3 v]
  have cH : ContinuousOn H (Icc A B) := by
    refine continuousOn_pi.2 fun j => ?_
    fin_cases j
    · exact cD.continuousOn.add ((by fun_prop : Continuous fun v : Fin 4 → ℝ => (C₁ + C₂) * (2 * v 0 - 1)).continuousOn.mul cT)
    · exact cG 1
    · exact cG 2
    · exact cG 3
  have fa : ∀ v ∈ Icc A B, ∀ j, j ≠ 0 → W v j = α → G j v ≤ 0 := fun v hv j hj h => by
    have a1 := (hN _ (base v hv) j hj).2
    have a2 := (abs_le.1 (cb j _ (WB v hv))).2
    show F (p + v 0 * (q - p)) + N j + c j (W v) - F (W v j) ≤ 0
    rw [h]; linarith
  have fb : ∀ v ∈ Icc A B, ∀ j, j ≠ 0 → W v j = β → 0 ≤ G j v := fun v hv j hj h => by
    have a1 := (hN _ (base v hv) j hj).1
    have a2 := (abs_le.1 (cb j _ (WB v hv))).1
    show 0 ≤ F (p + v 0 * (q - p)) + N j + c j (W v) - F (W v j)
    rw [h]; linarith
  obtain ⟨v, hv, hz⟩ := Gap.Round42.poincareMiranda 4 A B (by intro j; fin_cases j <;> simp [A, B, hab]) H cH
    (fun v hv j h => by
      fin_cases j
      · have e : v 0 = 0 := h
        show Dl (W v) + (C₁ + C₂) * (2 * v 0 - 1) * T v ≤ 0
        have := hC₁ v ⟨hv, e⟩
        have := mul_nonneg C₂0 (T0 v)
        rw [e]; linarith
      · exact fa v hv 1 (by decide) h
      · exact fa v hv 2 (by decide) h
      · exact fa v hv 3 (by decide) h)
    (fun v hv j h => by
      fin_cases j
      · have e : v 0 = 1 := h
        show 0 ≤ Dl (W v) + (C₁ + C₂) * (2 * v 0 - 1) * T v
        have := hC₂ v ⟨hv, e⟩
        have := mul_nonneg C₁0 (T0 v)
        rw [e]; linarith
      · exact fb v hv 1 (by decide) h
      · exact fb v hv 2 (by decide) h
      · exact fb v hv 3 (by decide) h)
  have z1 : G 1 v = 0 := congrFun hz 1
  have z2 : G 2 v = 0 := congrFun hz 2
  have z3 : G 3 v = 0 := congrFun hz 3
  have z0 : Dl (W v) + (C₁ + C₂) * (2 * v 0 - 1) * T v = 0 := congrFun hz 0
  have tz : T v = 0 := by simp only [T]; rw [z1, z2, z3]; simp
  rw [tz, mul_zero, add_zero] at z0
  exact nb _ (sol v hv tz) z0

/-! ## PART 3. Long coils: the averages decide the sign, and the sign cannot be the same at two depths -/

/-- A sequence of coils in the level `u`: `F m` is nonincreasing with `|F m u + k m log u| ≤ ε m k m` on `[α, β]`. -/
structure Sq (F : ℕ → ℝ → ℝ) (k ε η : ℕ → ℝ) (α β : ℝ) : Prop where
  α0 : 0 < α
  αβ : α < β
  cont : ∀ m, ContinuousOn (F m) (Icc α β)
  mono : ∀ m, AntitoneOn (F m) (Icc α β)
  law : ∀ m, ∀ u ∈ Icc α β, |F m u + k m * Real.log u| ≤ ε m * k m
  k0 : ∀ m, 0 < k m
  η0 : ∀ m, 0 < η m
  ε1 : Tendsto ε atTop (𝓝 0)
  η1 : Tendsto η atTop (𝓝 0)
  εη : Tendsto (fun m => ε m / η m) atTop (𝓝 0)
  kη : Tendsto (fun m => 1 / (k m * η m)) atTop (𝓝 0)

section seq
variable {F : ℕ → ℝ → ℝ} {k ε η : ℕ → ℝ} {α β : ℝ}

lemma Sq.ε0 (S : Sq F k ε η α β) (m : ℕ) : 0 ≤ ε m := by
  have h := (abs_nonneg _).trans (S.law m α ⟨le_rfl, S.αβ.le⟩)
  exact nonneg_of_mul_nonneg_left h (S.k0 m)

lemma Sq.kinv (S : Sq F k ε η α β) : Tendsto (fun m => 1 / k m) atTop (𝓝 0) := by
  have := S.kη.mul S.η1
  rw [mul_zero] at this
  exact this.congr fun m => by have := (S.k0 m).ne'; have := (S.η0 m).ne'; field_simp

lemma Sq.toLaw (S : Sq F k ε η α β) {la lb : ℝ} (ha : Real.log α < la) (hb : lb < Real.log β) : Law (fun m => Ui (F m) α β) k ε η la lb where
  anti m := Ui_anti S.αβ.le
  k0 := S.k0
  η0 := S.η0
  ε1 := S.ε1
  η1 := S.η1
  εη := S.εη
  kη := S.kη
  law := by
    filter_upwards [S.ε1.eventually_lt_const (sub_pos.2 ha), S.ε1.eventually_lt_const (sub_pos.2 hb)] with m h1 h2 y hy
    refine Ui_law S.α0 S.αβ.le (S.k0 m) (S.law m) ?_ ?_ (S.ε0 m)
    · rw [← Real.log_le_iff_le_exp S.α0]; linarith [hy.1]
    · rw [← Real.le_log_iff_exp_le (S.α0.trans S.αβ)]; linarith [hy.2]

/-- The type: the corners `0, 1` are near each other, the corners `2, 3` are `n` turns away. -/
def Nt (n : ℝ) (i₁ i₂ : ℤ) : Fin 4 → ℝ := ![0, i₁, n + i₂, n]
/-- The levels of the limit square. -/
def us (l₁ l₂ t : ℝ) : Fin 4 → ℝ := ![t * l₁, t * l₁, t * l₂, t * l₂]

variable {c : Fin 4 → (Fin 4 → ℝ) → ℝ} {l₁ l₂ t : ℝ} {n : ℕ → ℝ}

/-- All solutions over the window are near the limit square, so their angles are near those of the limit square. -/
lemma Sq.near (S : Sq F k ε η α β) (cc : ∀ j, ContinuousOn (c j) {u | ∀ j, u j ∈ Icc α β}) (cb : ∀ j u, (∀ j, u j ∈ Icc α β) → |c j u| ≤ 2)
    (h2 : 0 < l₂) (h1 : l₂ < l₁) (ht : 0 < t) (ha : α < t * l₂) (hb : t * l₁ < β) (hn : Tendsto (fun m => n m / k m) atTop (𝓝 (Real.log l₁ - Real.log l₂)))
    (i₁ i₂ : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ x ∈ Icc (-(k m * Real.log (t * l₁))) (-(k m * Real.log (t * l₁)) + k m * η m), ∀ u, Sol (F m) α β c (Nt (n m) i₁ i₂) u → F m (u 0) = x →
      ∀ j, |c j u - c j (us l₁ l₂ t)| < δ := by
  have l0 : 0 < l₁ := h2.trans h1
  have hle : t * l₂ < t * l₁ := mul_lt_mul_of_pos_left h1 ht
  have usI : ∀ j, us l₁ l₂ t j ∈ Icc α β := fun j => by
    fin_cases j <;> simp [us] <;> constructor <;> linarith
  -- continuity at the limit square
  have hρ : ∃ ρ > 0, ∀ j, ∀ u, (∀ j, u j ∈ Icc α β) → dist u (us l₁ l₂ t) < ρ → |c j u - c j (us l₁ l₂ t)| < δ := by
    choose ρ h3 h4 using fun j => Metric.continuousOn_iff.1 (cc j) _ usI δ hδ
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ρ, (Finset.lt_inf'_iff _).2 fun j _ => h3 j, fun j u hu hd => ?_⟩
    exact h4 j u hu (hd.trans_le (Finset.inf'_le _ (Finset.mem_univ j)))
  obtain ⟨ρ, ρ0, hρ⟩ := hρ
  let ζ : ℕ → ℝ := fun m => ε m + η m + (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 2) * (1 / k m) + |n m / k m - (Real.log l₁ - Real.log l₂)|
  have hζ : Tendsto ζ atTop (𝓝 0) := by
    have a1 := (hn.sub_const (Real.log l₁ - Real.log l₂)).abs
    rw [sub_self, abs_zero] at a1
    have a2 := ((S.ε1.add S.η1).add (S.kinv.const_mul (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 2))).add a1
    rwa [mul_zero, add_zero, add_zero, add_zero] at a2
  have β0 : 0 < β := S.α0.trans S.αβ
  filter_upwards [hζ.eventually_lt_const one_pos, hζ.eventually_lt_const (show 0 < ρ / (4 * β) by positivity)] with m z1 z2 x hx u hu hux j
  have k0 := S.k0 m
  have ζ0 : 0 ≤ ζ m := by
    have := S.ε0 m; have := (S.η0 m).le; simp only [ζ]; positivity
  refine hρ j u hu.1 ((dist_pi_lt_iff ρ0).2 fun i => ?_)
  -- the logarithms
  have key : |Real.log (u i) - Real.log (us l₁ l₂ t i)| ≤ ζ m := by
    have e1 := abs_le.1 (S.law m _ (hu.1 i))
    have e2 : ∃ e, |e| ≤ |(i₁ : ℝ)| + |(i₂ : ℝ)| + 2 ∧ (F m (u i) = x + e ∧ Real.log (us l₁ l₂ t i) = Real.log (t * l₁) ∨
        F m (u i) = x + n m + e ∧ Real.log (us l₁ l₂ t i) = Real.log (t * l₁) - (Real.log l₁ - Real.log l₂)) := by
      have a1 := abs_nonneg (i₁ : ℝ); have a2 := abs_nonneg (i₂ : ℝ)
      have lg : Real.log (t * l₂) = Real.log (t * l₁) - (Real.log l₁ - Real.log l₂) := by
        rw [Real.log_mul ht.ne' h2.ne', Real.log_mul ht.ne' l0.ne']; ring
      fin_cases i
      · exact ⟨0, by simp; positivity, Or.inl ⟨by simpa using hux, rfl⟩⟩
      · refine ⟨i₁ + c 1 u, ?_, Or.inl ⟨?_, rfl⟩⟩
        · have := abs_add_le (i₁ : ℝ) (c 1 u); linarith [cb 1 u hu.1]
        · have := hu.2 1 (by decide)
          show F m (u 1) = _
          rw [this, hux]; simp [Nt]; ring
      · refine ⟨i₂ + c 2 u, ?_, Or.inr ⟨?_, lg⟩⟩
        · have := abs_add_le (i₂ : ℝ) (c 2 u); linarith [cb 2 u hu.1]
        · have := hu.2 2 (by decide)
          show F m (u 2) = _
          rw [this, hux]; simp [Nt]; ring
      · refine ⟨c 3 u, ?_, Or.inr ⟨?_, lg⟩⟩
        · linarith [cb 3 u hu.1]
        · have := hu.2 3 (by decide)
          show F m (u 3) = _
          rw [this, hux]; simp [Nt]
    obtain ⟨e, e3, e4⟩ := e2
    have e3' := abs_le.1 e3
    have e5 : k m * ζ m = ε m * k m + k m * η m + (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 2) + |n m - k m * (Real.log l₁ - Real.log l₂)| := by
      have : n m - k m * (Real.log l₁ - Real.log l₂) = k m * (n m / k m - (Real.log l₁ - Real.log l₂)) := by field_simp
      rw [this, abs_mul, abs_of_pos k0]; simp only [ζ]; field_simp
    have e6 := abs_le.1 (le_refl |n m - k m * (Real.log l₁ - Real.log l₂)|)
    have e7 := abs_nonneg (n m - k m * (Real.log l₁ - Real.log l₂))
    have e8 : |k m * (Real.log (u i) - Real.log (us l₁ l₂ t i))| ≤ k m * ζ m := by
      rw [e5]
      have := mul_pos k0 (S.η0 m)
      obtain ⟨x1, x2⟩ := hx
      rcases e4 with ⟨e4, e4'⟩ | ⟨e4, e4'⟩ <;> rw [e4', abs_le] <;> rw [e4] at e1 <;> constructor <;> linarith [e1.1, e1.2, e3'.1, e3'.2, e6.1, e6.2]
    rw [abs_mul, abs_of_pos k0] at e8
    exact le_of_mul_le_mul_left e8 k0
  have ui : 0 < u i := S.α0.trans_le (hu.1 i).1
  have vi : 0 < us l₁ l₂ t i := S.α0.trans_le (usI i).1
  rw [Real.dist_eq]
  have e1 : u i - us l₁ l₂ t i = us l₁ l₂ t i * (Real.exp (Real.log (u i) - Real.log (us l₁ l₂ t i)) - 1) := by
    rw [Real.exp_sub, Real.exp_log ui, Real.exp_log vi]; field_simp
  rw [e1, abs_mul, abs_of_pos vi]
  have e2 := Real.abs_exp_sub_one_le (key.trans z1.le)
  calc us l₁ l₂ t i * |Real.exp (Real.log (u i) - Real.log (us l₁ l₂ t i)) - 1| ≤ β * (2 * ζ m) :=
        mul_le_mul (usI i).2 (e2.trans (by linarith)) (abs_nonneg _) β0.le
    _ < ρ := by rw [lt_div_iff₀ (by positivity)] at z2; nlinarith

/-- The base points over the window. -/
lemma Sq.base (S : Sq F k ε η α β) {lo hi v : ℝ} (hlo : α ≤ lo) (hhi : hi ≤ β) (h1 : lo < v) (h2 : v < hi) :
    ∀ᶠ m in atTop, ∀ x ∈ Icc (-(k m * Real.log v)) (-(k m * Real.log v) + k m * η m), ∃ u₀ ∈ Icc lo hi, F m u₀ = x := by
  have lo0 : 0 < lo := S.α0.trans_le hlo
  have a1 : 0 < Real.log v - Real.log lo := sub_pos.2 (Real.log_lt_log lo0 h1)
  have a2 : 0 < Real.log hi - Real.log v := sub_pos.2 (Real.log_lt_log (lo0.trans h1) h2)
  have a3 := S.ε1.add S.η1
  rw [add_zero] at a3
  filter_upwards [a3.eventually_lt_const a1, S.ε1.eventually_lt_const a2] with m b1 b2 x hx
  have hI : Icc lo hi ⊆ Icc α β := Icc_subset_Icc hlo hhi
  have k0 := S.k0 m
  have c1 := (abs_le.1 (S.law m lo (hI ⟨le_rfl, (h1.trans h2).le⟩))).1
  have c2 := (abs_le.1 (S.law m hi (hI ⟨(h1.trans h2).le, le_rfl⟩))).2
  have d1 := mul_lt_mul_of_pos_left b1 k0
  have d2 := mul_lt_mul_of_pos_left b2 k0
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc' (h1.trans h2).le ((S.cont m).mono hI) (show x ∈ Icc (F m hi) (F m lo) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨u, hu, e⟩

/-- `S/t`: the limit of the averages of the alternating sum, without the lattice part. -/
def Pf (c : Fin 4 → (Fin 4 → ℝ) → ℝ) (l₁ l₂ t : ℝ) : ℝ := l₁ * c 1 (us l₁ l₂ t) + l₂ * (c 3 (us l₁ l₂ t) - c 2 (us l₁ l₂ t))

section sign
variable (S : Sq F k ε η α β) (cc : ∀ j, ContinuousOn (c j) {u | ∀ j, u j ∈ Icc α β}) (cb : ∀ j u, (∀ j, u j ∈ Icc α β) → |c j u| ≤ 2)
    (h2 : 0 < l₂) (h1 : l₂ < l₁) (ht : 0 < t) (ha : α < t * l₂) (hb : t * l₁ < β) (hn : Tendsto (fun m => n m / k m) atTop (𝓝 (Real.log l₁ - Real.log l₂)))
include S h2 h1 ht ha hb hn

lemma Sq.win (a b c d : ℝ) : Tendsto (fun m => 1 / η m * ∫ x in -(k m * Real.log (t * l₁))..-(k m * Real.log (t * l₁)) + k m * η m,
      (Ui (F m) α β (x + a) - Ui (F m) α β (x + b) + Ui (F m) α β (x + n m + c) - Ui (F m) α β (x + n m + d))) atTop (𝓝 ((b - a) * (t * l₁) + (d - c) * (t * l₂))) := by
  have l0 : 0 < l₁ := h2.trans h1
  have hle : t * l₂ < t * l₁ := mul_lt_mul_of_pos_left h1 ht
  have p2 : 0 < t * l₂ := mul_pos ht h2
  have p1 : 0 < t * l₁ := mul_pos ht l0
  have g1 := Real.log_lt_log S.α0 ha
  have g2 := Real.log_lt_log p2 hle
  have g3 := Real.log_lt_log p1 hb
  obtain ⟨la, q1, q2⟩ := exists_between g1
  obtain ⟨lb, q3, q4⟩ := exists_between g3
  have := (S.toLaw q1 q4).window (y := fun m => -(k m * Real.log (t * l₁))) (N := n) (w := Real.log (t * l₁)) (w' := Real.log (t * l₂)) ⟨q2.trans g2, q3⟩ ⟨q2, g2.trans q3⟩
    (tendsto_const_nhds.congr fun m => by have := (S.k0 m).ne'; field_simp; try ring)
    (by
      have h := hn.const_sub (Real.log (t * l₁))
      rw [show Real.log (t * l₁) - (Real.log l₁ - Real.log l₂) = Real.log (t * l₂) by rw [Real.log_mul ht.ne' h2.ne', Real.log_mul ht.ne' l0.ne']; ring] at h
      exact h.congr fun m => by have := (S.k0 m).ne'; field_simp; ring) a b c d
  rwa [Real.exp_log p1, Real.exp_log p2] at this

include cc cb

lemma Sq.not_pos {lo hi : ℝ} (hlo : α ≤ lo) (hhi : hi ≤ β) (g1 : lo < t * l₁) (g2 : t * l₁ < hi) (i₁ i₂ : ℤ) (neg : l₁ * i₁ - l₂ * i₂ + Pf c l₁ l₂ t < 0) :
    ∀ᶠ m in atTop, ¬ ∀ u₀ ∈ Icc lo hi, ∃ u, Sol (F m) α β c (Nt (n m) i₁ i₂) u ∧ u 0 = u₀ ∧ 0 < Dl u := by
  have l0 : 0 < l₁ := h2.trans h1
  set v := us l₁ l₂ t
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, l₁ * i₁ - l₂ * i₂ + Pf c l₁ l₂ t + δ * (l₁ + 2 * l₂) < 0 :=
    ⟨-(l₁ * i₁ - l₂ * i₂ + Pf c l₁ l₂ t) / (2 * (l₁ + 2 * l₂)), div_pos (by linarith) (by positivity), by
      have : l₁ + 2 * l₂ ≠ 0 := by positivity
      field_simp; linarith⟩
  have lim := S.win h2 h1 ht ha hb hn 0 (i₁ + c 1 v + δ) (i₂ + c 2 v - δ) (c 3 v + δ)
  have lneg : (i₁ + c 1 v + δ - 0) * (t * l₁) + (c 3 v + δ - (i₂ + c 2 v - δ)) * (t * l₂) < 0 := by
    have := mul_neg_of_pos_of_neg ht hδ
    simp only [Pf] at this
    calc _ = t * (l₁ * i₁ - l₂ * i₂ + (l₁ * c 1 v + l₂ * (c 3 v - c 2 v)) + δ * (l₁ + 2 * l₂)) := by ring
      _ < 0 := this
  filter_upwards [lim.eventually_lt_const lneg, S.near cc cb h2 h1 ht ha hb hn i₁ i₂ δ0, S.base hlo hhi g1 g2] with m e1 e2 e3 hc
  refine absurd e1 (not_lt.2 (mul_nonneg (by have := S.η0 m; positivity) ?_))
  refine intervalIntegral.integral_nonneg (by have := mul_pos (S.k0 m) (S.η0 m); linarith) fun x hx => ?_
  obtain ⟨u₀, hu₀, ex⟩ := e3 x hx
  obtain ⟨u, su, rfl, D⟩ := hc u₀ hu₀
  have nr := fun j => abs_lt.1 (e2 x hx u su ex j)
  have f1 := su.2 1 (by decide); have f2 := su.2 2 (by decide); have f3 := su.2 3 (by decide)
  rw [ex] at f1 f2 f3
  simp only [Nt, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at f1 f2 f3
  have r0 := le_Ui S.αβ.le (su.1 0) (show x + 0 ≤ F m (u 0) by rw [ex]; linarith)
  have r1 := Ui_le (S.mono m) (su.1 1) (show F m (u 1) < x + (i₁ + c 1 v + δ) by rw [f1]; linarith [(nr 1).2])
  have r2 := le_Ui S.αβ.le (su.1 2) (show x + n m + (i₂ + c 2 v - δ) ≤ F m (u 2) by rw [f2]; linarith [(nr 2).1])
  have r3 := Ui_le (S.mono m) (su.1 3) (show F m (u 3) < x + n m + (c 3 v + δ) by rw [f3]; linarith [(nr 3).2])
  unfold Dl at D; linarith

lemma Sq.not_neg {lo hi : ℝ} (hlo : α ≤ lo) (hhi : hi ≤ β) (g1 : lo < t * l₁) (g2 : t * l₁ < hi) (i₁ i₂ : ℤ) (pos : 0 < l₁ * i₁ - l₂ * i₂ + Pf c l₁ l₂ t) :
    ∀ᶠ m in atTop, ¬ ∀ u₀ ∈ Icc lo hi, ∃ u, Sol (F m) α β c (Nt (n m) i₁ i₂) u ∧ u 0 = u₀ ∧ Dl u < 0 := by
  have l0 : 0 < l₁ := h2.trans h1
  set v := us l₁ l₂ t
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, 0 < l₁ * i₁ - l₂ * i₂ + Pf c l₁ l₂ t - δ * (2 * l₁ + 2 * l₂) :=
    ⟨(l₁ * i₁ - l₂ * i₂ + Pf c l₁ l₂ t) / (2 * (2 * l₁ + 2 * l₂)), div_pos (by linarith) (by positivity), by
      have : 2 * l₁ + 2 * l₂ ≠ 0 := by positivity
      field_simp; linarith⟩
  have lim := S.win h2 h1 ht ha hb hn δ (i₁ + c 1 v - δ) (i₂ + c 2 v + δ) (c 3 v - δ)
  have lpos : 0 < (i₁ + c 1 v - δ - δ) * (t * l₁) + (c 3 v - δ - (i₂ + c 2 v + δ)) * (t * l₂) := by
    have := mul_pos ht hδ
    simp only [Pf] at this
    calc 0 < t * (l₁ * i₁ - l₂ * i₂ + (l₁ * c 1 v + l₂ * (c 3 v - c 2 v)) - δ * (2 * l₁ + 2 * l₂)) := this
      _ = _ := by ring
  filter_upwards [lim.eventually_const_lt lpos, S.near cc cb h2 h1 ht ha hb hn i₁ i₂ δ0, S.base hlo hhi g1 g2] with m e1 e2 e3 hc
  refine absurd e1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by have := S.η0 m; positivity) ?_))
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg (by have := mul_pos (S.k0 m) (S.η0 m); linarith) fun x hx => ?_
  obtain ⟨u₀, hu₀, ex⟩ := e3 x hx
  obtain ⟨u, su, rfl, D⟩ := hc u₀ hu₀
  have nr := fun j => abs_lt.1 (e2 x hx u su ex j)
  have f1 := su.2 1 (by decide); have f2 := su.2 2 (by decide); have f3 := su.2 3 (by decide)
  rw [ex] at f1 f2 f3
  simp only [Nt, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at f1 f2 f3
  have r0 := Ui_le (S.mono m) (su.1 0) (show F m (u 0) < x + δ by rw [ex]; linarith)
  have r1 := le_Ui S.αβ.le (su.1 1) (show x + (i₁ + c 1 v - δ) ≤ F m (u 1) by rw [f1]; linarith [(nr 1).1])
  have r2 := Ui_le (S.mono m) (su.1 2) (show F m (u 2) < x + n m + (i₂ + c 2 v + δ) by rw [f2]; linarith [(nr 2).2])
  have r3 := le_Ui S.αβ.le (su.1 3) (show x + n m + (c 3 v - δ) ≤ F m (u 3) by rw [f3]; linarith [(nr 3).1])
  unfold Dl at D; linarith
end sign

/-- **Long coils have a balanced solution**, if the number `Pf` is not the same at the depths `1` and `t`, for all `t ≠ 1` near `1`. -/
theorem Sq.balanced (S : Sq F k ε η α β) (cc : ∀ j, ContinuousOn (c j) {u | ∀ j, u j ∈ Icc α β}) (cb : ∀ j u, (∀ j, u j ∈ Icc α β) → |c j u| ≤ 2)
    (ha : α < l₂) (h1 : l₂ < l₁) (hb : l₁ < β) (irr : Irrational (l₁ / l₂)) (hP : ∀ᶠ t in 𝓝[≠] (1 : ℝ), Pf c l₁ l₂ t ≠ Pf c l₁ l₂ 1) :
    ∃ m, ∃ N : Fin 4 → ℤ, ∃ u, Sol (F m) α β c (fun j => N j) u ∧ Dl u = 0 := by
  have h2 : 0 < l₂ := S.α0.trans ha
  have l0 : 0 < l₁ := h2.trans h1
  have β0 : 0 < β := l0.trans hb
  have g1 := Real.log_lt_log S.α0 ha
  have g2 := Real.log_lt_log h2 h1
  have g3 := Real.log_lt_log l0 hb
  -- the base interval
  obtain ⟨h, h0, ha', hb'⟩ : ∃ h > 0, Real.log α < Real.log l₂ - h ∧ Real.log l₁ + h < Real.log β := by
    refine ⟨min (Real.log l₂ - Real.log α) (Real.log β - Real.log l₁) / 2, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 g1) (sub_pos.2 g3); linarith
    · have := min_le_left (Real.log l₂ - Real.log α) (Real.log β - Real.log l₁); linarith
    · have := min_le_right (Real.log l₂ - Real.log α) (Real.log β - Real.log l₁); linarith
  set lo := Real.exp (Real.log l₁ - h) with elo
  set hi := Real.exp (Real.log l₁ + h) with ehi
  have hlo : α ≤ lo := by rw [elo, ← Real.log_le_iff_le_exp S.α0]; linarith
  have hhi : hi ≤ β := by rw [ehi, ← Real.le_log_iff_exp_le β0]; linarith
  have b1 : lo < l₁ := by rw [elo, ← Real.lt_log_iff_exp_lt l0]; linarith
  have b2 : l₁ < hi := by rw [ehi, ← Real.log_lt_iff_lt_exp l0]; linarith
  -- the second depth
  have ev : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t ∧ α < t * l₂ ∧ t * l₁ < β ∧ lo < t * l₁ ∧ t * l₁ < hi := by
    have m1 : Tendsto (fun t : ℝ => t * l₁) (𝓝 1) (𝓝 l₁) := by
      have h : Continuous fun t : ℝ => t * l₁ := by fun_prop
      simpa using h.tendsto 1
    have m2 : Tendsto (fun t : ℝ => t * l₂) (𝓝 1) (𝓝 l₂) := by
      have h : Continuous fun t : ℝ => t * l₂ := by fun_prop
      simpa using h.tendsto 1
    filter_upwards [lt_mem_nhds one_pos, m2.eventually_const_lt ha, m1.eventually_lt_const hb, m1.eventually_const_lt b1, m1.eventually_lt_const b2] with t a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨t, hPt, t0, t1, t2, t3, t4⟩ := (hP.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  -- the numbers of turns
  let n : ℕ → ℤ := fun m => ⌊k m * (Real.log l₁ - Real.log l₂)⌋
  have hn : Tendsto (fun m => (n m : ℝ) / k m) atTop (𝓝 (Real.log l₁ - Real.log l₂)) := by
    have a1 := S.kinv.const_sub (Real.log l₁ - Real.log l₂)
    rw [sub_zero] at a1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le a1 tendsto_const_nhds (fun m => ?_) fun m => ?_
    · have k0 := S.k0 m
      show _ ≤ (n m : ℝ) / k m
      rw [le_div_iff₀ k0]
      have := Int.sub_one_lt_floor (k m * (Real.log l₁ - Real.log l₂))
      have e : (Real.log l₁ - Real.log l₂ - 1 / k m) * k m = k m * (Real.log l₁ - Real.log l₂) - 1 := by field_simp
      rw [e]; exact this.le
    · show (n m : ℝ) / k m ≤ _
      rw [div_le_iff₀ (S.k0 m), mul_comm]; exact Int.floor_le _
  -- the faces
  have faces : ∀ i₁ i₂ : ℤ, ∀ᶠ m in atTop, ∀ u₀ ∈ Icc lo hi, ∀ j, j ≠ 0 → F m β + 2 ≤ F m u₀ + Nt (n m) i₁ i₂ j ∧ F m u₀ + Nt (n m) i₁ i₂ j + 2 ≤ F m α := fun i₁ i₂ => by
    set r := Real.log l₁ - Real.log l₂ with er
    have a0 : Tendsto (fun m => 2 * ε m + (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 3) * (1 / k m)) atTop (𝓝 0) := by simpa using (S.ε1.const_mul 2).add (S.kinv.const_mul (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 3))
    filter_upwards [a0.eventually_lt_const (show 0 < Real.log β - Real.log l₁ - h by linarith), a0.eventually_lt_const (show 0 < Real.log l₂ - h - Real.log α by linarith)] with m e1 e2 u₀ hu j hj
    have k0 := S.k0 m
    have e1 := mul_lt_mul_of_pos_left e1 k0
    have e2 := mul_lt_mul_of_pos_left e2 k0
    rw [show k m * (2 * ε m + (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 3) * (1 / k m)) = 2 * (ε m * k m) + (|(i₁ : ℝ)| + |(i₂ : ℝ)| + 3) by field_simp] at e1 e2
    have u0 : 0 < u₀ := (Real.exp_pos _).trans_le hu.1
    have w1 : k m * (Real.log l₁ - h) ≤ k m * Real.log u₀ := mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le u0).2 hu.1) k0.le
    have w2 : k m * Real.log u₀ ≤ k m * (Real.log l₁ + h) := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp u0).2 hu.2) k0.le
    have q1 := abs_le.1 (S.law m α ⟨le_rfl, S.αβ.le⟩)
    have q2 := abs_le.1 (S.law m β ⟨S.αβ.le, le_rfl⟩)
    have q3 := abs_le.1 (S.law m u₀ ⟨hlo.trans hu.1, hu.2.trans hhi⟩)
    have r0 : 0 < k m * r := mul_pos k0 (sub_pos.2 g2)
    have f1 : (n m : ℝ) ≤ k m * r := Int.floor_le _
    have f2 : k m * r - 1 < n m := Int.sub_one_lt_floor _
    have s1 := neg_abs_le (i₁ : ℝ); have s2 := le_abs_self (i₁ : ℝ); have s3 := neg_abs_le (i₂ : ℝ); have s4 := le_abs_self (i₂ : ℝ)
    have s5 := abs_nonneg (i₁ : ℝ); have s6 := abs_nonneg (i₂ : ℝ)
    have hN : -(|(i₁ : ℝ)| + |(i₂ : ℝ)| + 1) ≤ Nt (n m) i₁ i₂ j ∧ Nt (n m) i₁ i₂ j ≤ k m * r + (|(i₁ : ℝ)| + |(i₂ : ℝ)|) := by
      fin_cases j
      · exact absurd rfl hj
      · simp [Nt]; constructor <;> linarith
      · simp [Nt]; constructor <;> linarith
      · simp [Nt]; constructor <;> linarith
    rw [er] at hN r0
    obtain ⟨hN1, hN2⟩ := hN
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
  -- both signs are excluded for a suitable type
  have fin : ∀ i₁ i₂ : ℤ, (∀ᶠ m in atTop, ¬ ∀ u₀ ∈ Icc lo hi, ∃ u, Sol (F m) α β c (Nt (n m) i₁ i₂) u ∧ u 0 = u₀ ∧ 0 < Dl u) →
      (∀ᶠ m in atTop, ¬ ∀ u₀ ∈ Icc lo hi, ∃ u, Sol (F m) α β c (Nt (n m) i₁ i₂) u ∧ u 0 = u₀ ∧ Dl u < 0) →
      ∃ m, ∃ N : Fin 4 → ℤ, ∃ u, Sol (F m) α β c (fun j => N j) u ∧ Dl u = 0 := fun i₁ i₂ p1 p2 => by
    obtain ⟨m, e1, e2, e3⟩ := (p1.and (p2.and (faces i₁ i₂))).exists
    rcases signs S.αβ.le (S.cont m) cc cb (Icc_subset_Icc hlo hhi) e3 with ⟨u, hu, hD⟩ | h | h
    · refine ⟨m, ![0, i₁, n m + i₂, n m], u, ?_, hD⟩
      convert hu using 1
      funext j; fin_cases j <;> simp [Nt]
    · exact absurd h e1
    · exact absurd h e2
  have dn : Dense (AddSubgroup.closure {l₁, l₂} : Set ℝ) := dense_addSubgroupClosure_pair_iff.2 irr
  have o1 : α < 1 * l₂ := by rwa [one_mul]
  have o2 : 1 * l₁ < β := by rwa [one_mul]
  have o3 : lo < 1 * l₁ := by rwa [one_mul]
  have o4 : 1 * l₁ < hi := by rwa [one_mul]
  rcases lt_or_gt_of_ne hPt with hlt | hlt
  · obtain ⟨d, hd, d1, d2⟩ := dn.exists_between (neg_lt_neg hlt)
    obtain ⟨a, b, e⟩ := AddSubgroup.mem_closure_pair.1 hd
    have e' : l₁ * (a : ℝ) - l₂ * ((-b : ℤ) : ℝ) = d := by rw [← e]; simp; ring
    exact fin a (-b) (S.not_pos cc cb h2 h1 t0 t1 t2 hn hlo hhi t3 t4 a (-b) (by rw [e']; linarith))
      (S.not_neg cc cb h2 h1 one_pos o1 o2 hn hlo hhi o3 o4 a (-b) (by rw [e']; linarith))
  · obtain ⟨d, hd, d1, d2⟩ := dn.exists_between (neg_lt_neg hlt)
    obtain ⟨a, b, e⟩ := AddSubgroup.mem_closure_pair.1 hd
    have e' : l₁ * (a : ℝ) - l₂ * ((-b : ℤ) : ℝ) = d := by rw [← e]; simp; ring
    exact fin a (-b) (S.not_pos cc cb h2 h1 one_pos o1 o2 hn hlo hhi o3 o4 a (-b) (by rw [e']; linarith))
      (S.not_neg cc cb h2 h1 t0 t1 t2 hn hlo hhi t3 t4 a (-b) (by rw [e']; linarith))
end seq

/-! ## PART 4. Squares with given levels, and the number `Pf` for a level law about `e ≠ 0` -/

/-- The levels `x = e + σu`. -/
def xx (e σ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ := fun j => e + σ * u j
/-- `ω_j`, in turns. -/
noncomputable def om (e σ : ℝ) (j : Fin 4) (u : Fin 4 → ℝ) : ℝ := arg (uu j (xx e σ u)) / (2 * Real.pi)
/-- The angle of the corner `j` of the square minus that of the corner `0`, in turns. -/
noncomputable def cg (e σ : ℝ) (j : Fin 4) (u : Fin 4 → ℝ) : ℝ := (j : ℕ) / 4 + om e σ j u - om e σ 0 u

section geo
variable {e σ α β : ℝ}

lemma om_lt {u : Fin 4 → ℝ} (h : Good (xx e σ u)) (j : Fin 4) : |om e σ j u| < 1 / 4 := by
  have := h.arg_uu j
  rw [om, abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]; linarith

lemma cg_le {u : Fin 4 → ℝ} (h : Good (xx e σ u)) (j : Fin 4) : |cg e σ j u| ≤ 2 := by
  have h1 := abs_lt.1 (om_lt h j); have h0 := abs_lt.1 (om_lt h 0)
  have j0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have j3 : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  rw [cg, abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]

lemma cg_cont {B : Set (Fin 4 → ℝ)} (hG : ∀ u ∈ B, Good (xx e σ u)) (j : Fin 4) : ContinuousOn (cg e σ j) B := by
  have cx : Continuous (xx e σ) := by unfold xx; fun_prop
  have h : ∀ j, ContinuousOn (om e σ j) B := fun j => by
    have h1 : ContinuousOn (th j) (xx e σ '' B) := continuousOn_th (by rintro _ ⟨u, hu, rfl⟩; exact hG u hu) j
    have h2 := h1.comp cx.continuousOn (mapsTo_image _ B)
    have h3 := (h2.sub (((continuous_apply 0).comp cx).continuousOn.add (continuousOn_const (c := (j : ℕ) * (Real.pi / 2))))).div_const (2 * Real.pi)
    refine h3.congr fun u _ => ?_
    simp only [om, th, Function.comp, Pi.sub_apply, Pi.add_apply]; congr 1; ring
  exact (continuousOn_const.add (h j)).sub (h 0)

/-- The point of the coil at `u`. -/
noncomputable def pt (e σ : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℂ := √(e + σ * u) * exp ((2 * Real.pi * F u : ℝ) * I)

/-- **A balanced solution is a square on the coil.** -/
lemma square_of_sol {F : ℝ → ℝ} {N : Fin 4 → ℤ} {u : Fin 4 → ℝ} (hG : Good (xx e σ u)) (hu : Sol F α β (cg e σ) (fun j => N j) u) (hD : Dl u = 0) :
    ∃ m d : ℂ, d ≠ 0 ∧ ∀ k : Fin 4, pt e σ F (u k) = m + I ^ (k : ℕ) * d := by
  set v : Fin 4 → ℝ := ![2 * Real.pi * (F (u 0) - om e σ 0 u), xx e σ u 1, xx e σ u 2, xx e σ u 3] with hv
  have gv : Good v := hG
  have eu : ∀ k, uu k v = uu k (xx e σ u) := fun k => rfl
  have eX : ∀ k, X v k = e + σ * u k := fun k => by
    fin_cases k
    · show xx e σ u 1 - xx e σ u 2 + xx e σ u 3 = e + σ * u 0
      simp only [xx]; unfold Dl at hD; linear_combination (-σ) * hD
    · rfl
    · rfl
    · rfl
  refine ⟨qq v * (√(DD v) * exp (v 0 * I)), √(DD v) * exp (v 0 * I), mul_ne_zero ?_ (exp_ne_zero _), fun k => ?_⟩
  · rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 gv.DD_pos).ne'
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, F (u k) = F (u 0) + n + cg e σ k u := by
      by_cases h : k = 0
      · exact ⟨0, by rw [h]; simp [cg]⟩
      · exact ⟨N k, hu.2 k h⟩
    rw [← dp_th gv k (-n), eX, pt, dp]
    congr 4
    rw [hn]
    have h3 : v 0 = 2 * Real.pi * (F (u 0) - om e σ 0 u) := rfl
    simp only [th, cg]; rw [h3, eu, om, om]
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring

lemma arg_eq {z : ℂ} (h : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  rw [← tan_arg, Real.arctan_tan h1.1 h1.2]

/-- `m/d = w(1 + i)` for the levels `x₀ = x₁ = e + σtl₁`, `x₂ = x₃ = e + σtl₂`. -/
noncomputable def wf (e σ l₁ l₂ t : ℝ) : ℝ := (e + σ * (t * l₁) - (e + σ * (t * l₂))) / 4 / DD (xx e σ (us l₁ l₂ t))

variable {l₁ l₂ t : ℝ}

lemma qq_eq : qq (xx e σ (us l₁ l₂ t)) = wf e σ l₁ l₂ t + wf e σ l₁ l₂ t * I := by
  have h1 : xx e σ (us l₁ l₂ t) 1 = e + σ * (t * l₁) := rfl
  have h2 : xx e σ (us l₁ l₂ t) 2 = e + σ * (t * l₂) := rfl
  have h3 : xx e σ (us l₁ l₂ t) 3 = e + σ * (t * l₂) := rfl
  rw [qq, h1, h2, h3, wf]
  congr 4; ring

/-- `Pf` as an explicit function of `w`. -/
lemma Pf_eq (h : Good (xx e σ (us l₁ l₂ t))) : 0 < 1 + wf e σ l₁ l₂ t ∧ 0 < 1 - wf e σ l₁ l₂ t ∧
    Pf (cg e σ) l₁ l₂ t = (l₁ + l₂) / 4 + (l₂ * Real.arctan (wf e σ l₁ l₂ t / (1 - wf e σ l₁ l₂ t)) - l₁ * Real.arctan (wf e σ l₁ l₂ t / (1 + wf e σ l₁ l₂ t))) / Real.pi := by
  set w := wf e σ l₁ l₂ t with hw
  have r : ∀ k, 0 < (uu k (xx e σ (us l₁ l₂ t))).re := h.re_uu
  have e0 : uu 0 (xx e σ (us l₁ l₂ t)) = ((1 + w : ℝ) : ℂ) + (w : ℝ) * I := by rw [uu, qq_eq, ← hw]; push_cast; simp; ring
  have e1 : uu 1 (xx e σ (us l₁ l₂ t)) = ((1 + w : ℝ) : ℂ) + ((-w : ℝ) : ℂ) * I := by
    rw [uu, qq_eq, ← hw]; push_cast; simp only [Fin.val_one, pow_one]; linear_combination (-w : ℂ) * I_sq
  have e2 : uu 2 (xx e σ (us l₁ l₂ t)) = ((1 - w : ℝ) : ℂ) + ((-w : ℝ) : ℂ) * I := by
    rw [uu, qq_eq, ← hw]; push_cast; simp only [Fin.val_two]; linear_combination (w + w * I : ℂ) * I_sq
  have e3 : uu 3 (xx e σ (us l₁ l₂ t)) = ((1 - w : ℝ) : ℂ) + ((w : ℝ) : ℂ) * I := by
    rw [uu, qq_eq, ← hw]; push_cast; rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; linear_combination (-(w + w * I) * I + w : ℂ) * I_sq
  have re : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).re = a := fun a b => by simp
  have im : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).im = b := fun a b => by simp
  have p1 := r 0; have p2 := r 2
  rw [e0, re] at p1; rw [e2, re] at p2
  refine ⟨p1, p2, ?_⟩
  have a0 := arg_eq (r 0); have a1 := arg_eq (r 1); have a2 := arg_eq (r 2); have a3 := arg_eq (r 3)
  rw [e0, re, im] at a0; rw [e1, re, im, neg_div, Real.arctan_neg] at a1; rw [e2, re, im, neg_div, Real.arctan_neg] at a2; rw [e3, re, im] at a3
  have := Real.pi_pos.ne'
  simp only [Pf, cg, om]
  rw [e0, e1, e2, e3, a0, a1, a2, a3]
  simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  push_cast; field_simp; ring

/-- **The level law about `e ≠ 0` is not compatible with the similarity:** `Pf` is not constant near `t = 1`. This is the only place where `e ≠ 0` is used. -/
lemma Pf_ne (he : e ≠ 0) (hσ : σ ≠ 0) (hσ2 : σ ^ 2 = 1) (hl : l₂ < l₁) (hG : ∀ᶠ t in 𝓝 (1 : ℝ), Good (xx e σ (us l₁ l₂ t))) :
    ∀ᶠ t in 𝓝[≠] (1 : ℝ), Pf (cg e σ) l₁ l₂ t ≠ Pf (cg e σ) l₁ l₂ 1 := by
  have G1 := hG.self_of_nhds
  set w := wf e σ l₁ l₂ with hw
  -- the equation of `w`
  have quad : ∀ t, Good (xx e σ (us l₁ l₂ t)) → σ * (t * (l₁ - l₂)) / 4 * (1 + 2 * w t ^ 2) = (e + σ * (t * ((l₁ + l₂) / 2))) * w t := fun t h => by
    have q := h.quad
    have D0 := h.DD_pos.ne'
    have h1 : xx e σ (us l₁ l₂ t) 1 = e + σ * (t * l₁) := rfl
    have h2 : xx e σ (us l₁ l₂ t) 2 = e + σ * (t * l₂) := rfl
    have h3 : xx e σ (us l₁ l₂ t) 3 = e + σ * (t * l₂) := rfl
    rw [h1, h2, h3] at q
    simp only [hw, wf]
    generalize DD (xx e σ (us l₁ l₂ t)) = D at q D0
    field_simp
    linear_combination (32 * σ * t * (l₁ - l₂)) * q
  -- `w` is differentiable
  have dw : DifferentiableAt ℝ w 1 := by
    have R1 := G1.RR_pos
    have D1 := G1.DD_pos
    have eR : ∀ t, RR (xx e σ (us l₁ l₂ t)) = (4 * (e + σ * (t * l₁) - (e + σ * (t * l₂)) + (e + σ * (t * l₂))) * (e + σ * (t * l₂)) - (e + σ * (t * l₁) - (e + σ * (t * l₂))) ^ 2) / 4 := fun t => rfl
    have dR : DifferentiableAt ℝ (fun t => RR (xx e σ (us l₁ l₂ t))) 1 := by simp only [eR]; fun_prop
    have eD : ∀ t, DD (xx e σ (us l₁ l₂ t)) = ((e + σ * (t * l₁) + (e + σ * (t * l₂))) / 2 + √(RR (xx e σ (us l₁ l₂ t)))) / 2 := fun t => rfl
    have dD : DifferentiableAt ℝ (fun t => DD (xx e σ (us l₁ l₂ t))) 1 := by
      simp only [eD]
      exact ((by fun_prop : DifferentiableAt ℝ (fun t : ℝ => (e + σ * (t * l₁) + (e + σ * (t * l₂))) / 2) 1).add (dR.sqrt R1.ne')).div_const 2
    exact (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => (e + σ * (t * l₁) - (e + σ * (t * l₂))) / 4) 1).div dD D1.ne'
  set w' := deriv w 1
  have hw' : HasDerivAt w w' 1 := dw.hasDerivAt
  have q1 := quad 1 G1
  -- `w ≠ 0`
  have w0 : w 1 ≠ 0 := fun h => by
    rw [h] at q1
    have : σ * (l₁ - l₂) = 0 := by linear_combination 4 * q1
    rcases mul_eq_zero.1 this with h | h
    · exact hσ h
    · linarith
  -- the derivative of the equation
  have dq : σ * (l₁ - l₂) / 4 * (1 + 2 * w 1 ^ 2) + σ * (l₁ - l₂) / 4 * (4 * w 1 * w') = σ * ((l₁ + l₂) / 2) * w 1 + (e + σ * ((l₁ + l₂) / 2)) * w' := by
    have i1 := hasDerivAt_id (1 : ℝ)
    have a1 : HasDerivAt (fun t => σ * (t * (l₁ - l₂)) / 4 * (1 + 2 * w t ^ 2)) _ 1 := (((i1.mul_const (l₁ - l₂)).const_mul σ).div_const 4).mul (((hw'.pow 2).const_mul 2).const_add 1)
    have a2 : HasDerivAt (fun t => (e + σ * (t * ((l₁ + l₂) / 2))) * w t) _ 1 := (((i1.mul_const ((l₁ + l₂) / 2)).const_mul σ).const_add e).mul hw'
    have a3 := a1.congr_of_eventuallyEq (hG.mono fun t h => (quad t h).symm)
    have := a3.unique a2
    simp at this
    linear_combination this
  have w'0 : w' ≠ 0 := fun h => by
    rw [h] at dq
    have : e * w 1 = 0 := by linear_combination dq - q1
    exact (mul_ne_zero he w0) this
  -- the derivative of `Pf`
  obtain ⟨p1, p2, P1⟩ := Pf_eq G1
  have p1' : 1 + w 1 ≠ 0 := p1.ne'
  have p2' : 1 - w 1 ≠ 0 := p2.ne'
  let K : ℝ → ℝ := fun t => (l₁ + l₂) / 4 + (l₂ * Real.arctan (w t / (1 - w t)) - l₁ * Real.arctan (w t / (1 + w t))) / Real.pi
  have s1 : 0 < (1 + w 1) ^ 2 + w 1 ^ 2 := by positivity
  have s2 : 0 < (1 - w 1) ^ 2 + w 1 ^ 2 := by positivity
  have dK : HasDerivAt K (w' * (l₂ / ((1 - w 1) ^ 2 + w 1 ^ 2) - l₁ / ((1 + w 1) ^ 2 + w 1 ^ 2)) / Real.pi) 1 := by
    have b1 := ((hw'.div (hw'.const_sub 1) p2').arctan).const_mul l₂
    have b2 := ((hw'.div (hw'.const_add 1) p1').arctan).const_mul l₁
    have b3 := ((b1.sub b2).div_const Real.pi).const_add ((l₁ + l₂) / 4)
    refine b3.congr_deriv ?_
    congr 1
    have n1 : 1 + (w 1 / (1 - w 1)) ^ 2 ≠ 0 := by positivity
    have n2 : 1 + (w 1 / (1 + w 1)) ^ 2 ≠ 0 := by positivity
    have f1 : 1 + (w 1 / (1 - w 1)) ^ 2 = ((1 - w 1) ^ 2 + w 1 ^ 2) / (1 - w 1) ^ 2 := by field_simp
    have f2 : 1 + (w 1 / (1 + w 1)) ^ 2 = ((1 + w 1) ^ 2 + w 1 ^ 2) / (1 + w 1) ^ 2 := by field_simp
    simp only [Pi.div_apply]
    rw [f1, f2]
    have := s1.ne'; have := s2.ne'
    field_simp; ring
  have dne : w' * (l₂ / ((1 - w 1) ^ 2 + w 1 ^ 2) - l₁ / ((1 + w 1) ^ 2 + w 1 ^ 2)) / Real.pi ≠ 0 := by
    refine div_ne_zero (mul_ne_zero w'0 fun h => ?_) Real.pi_pos.ne'
    rw [sub_eq_zero, div_eq_div_iff s2.ne' s1.ne'] at h
    have : e * w 1 = 0 := by
      have h' : (l₁ - l₂) * (1 + 2 * w 1 ^ 2) = 2 * w 1 * (l₁ + l₂) := by linear_combination -h
      linear_combination -q1 + σ / 4 * h'
    exact (mul_ne_zero he w0) this
  have eK : ∀ᶠ t in 𝓝 (1 : ℝ), Pf (cg e σ) l₁ l₂ t = K t := hG.mono fun t h => (Pf_eq h).2.2
  filter_upwards [dK.eventually_ne (c := K 1) dne, eK.filter_mono nhdsWithin_le_nhds] with t h1 h2
  rw [h2, eK.self_of_nhds]; exact h1
end geo

/-! ## PART 5. The theorem -/

lemma good_box {X h : ℝ} (hX : 0 < X) (hh : h ≤ X / 2) {x : Fin 4 → ℝ} (H : ∀ j, x j ∈ Icc X (X + h)) : Good x := by
  obtain ⟨a1, b1⟩ := H 1; obtain ⟨a2, b2⟩ := H 2; obtain ⟨a3, b3⟩ := H 3
  have e : X / 2 ≤ x 1 - x 2 + x 3 := by linarith
  refine ⟨by linarith, ?_⟩
  have h1 : (x 1 - x 3) ^ 2 ≤ (X / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h2 : X / 2 * X ≤ (x 1 - x 2 + x 3) * x 2 := mul_le_mul e a2 hX.le (by linarith)
  nlinarith

/-- **The theorem in the level `u = σ(x - e)`**, for a nonincreasing `F` near `-k log u`. -/
theorem core {e σ α β X h : ℝ} (he : e ≠ 0) (hσ : σ ^ 2 = 1) (hα : 0 < α) (hαβ : α < β) (hX : 0 < X) (hh : h ≤ X / 2) (hR : ∀ u ∈ Icc α β, e + σ * u ∈ Icc X (X + h)) :
    ∃ K > 0, ∃ ε₀ > 0, ∀ F : ℝ → ℝ, ContinuousOn F (Icc α β) → AntitoneOn F (Icc α β) → ∀ k ≥ K, (∀ u ∈ Icc α β, |F u + k * Real.log u| ≤ ε₀ * k) →
      ∃ m d : ℂ, d ≠ 0 ∧ ∀ j : Fin 4, ∃ u ∈ Icc α β, pt e σ F u = m + I ^ (j : ℕ) * d := by
  by_contra hc
  push Not at hc
  have p : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  choose F cF aF k hk law no using fun m : ℕ => hc ((m + 1 : ℝ) ^ 2) (by have := p m; positivity) (1 / (m + 1 : ℝ) ^ 2) (by have := p m; positivity)
  have lim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have k0 : ∀ m, 0 < k m := fun m => lt_of_lt_of_le (by have := p m; positivity) (hk m)
  have hG : ∀ u : Fin 4 → ℝ, (∀ j, u j ∈ Icc α β) → Good (xx e σ u) := fun u hu => good_box hX hh fun j => hR _ (hu j)
  have S : Sq F k (fun m => 1 / ((m : ℝ) + 1) ^ 2) (fun m => 1 / ((m : ℝ) + 1)) α β :=
    { α0 := hα, αβ := hαβ, cont := cF, mono := aF, law := law, k0 := k0
      η0 := fun m => by have := p m; positivity
      ε1 := by simpa using lim.pow 2
      η1 := lim
      εη := lim.congr fun m => by have := (p m).ne'; field_simp
      kη := by
        refine squeeze_zero (fun m => by have := p m; have := k0 m; positivity) (fun m => ?_) lim
        have := p m; have := k0 m
        refine one_div_le_one_div_of_le (p m) ?_
        rw [mul_one_div, le_div_iff₀ (p m)]
        have := hk m; nlinarith }
  have c1 : (α + β) / 2 < β := by linarith
  have c0 : 0 < (α + β) / 2 := by linarith
  obtain ⟨r, ir, r1, r2⟩ := exists_irrational_btwn (show (1 : ℝ) < β / ((α + β) / 2) by rwa [one_lt_div c0])
  set l₂ := (α + β) / 2 with hl2
  have r2' : r * l₂ < β := by rwa [lt_div_iff₀ c0] at r2
  have r1' : l₂ < r * l₂ := by nlinarith
  have near : ∀ᶠ t in 𝓝 (1 : ℝ), Good (xx e σ (us (r * l₂) l₂ t)) := by
    have m1 : Tendsto (fun t : ℝ => t * (r * l₂)) (𝓝 1) (𝓝 (r * l₂)) := by
      have h : Continuous fun t : ℝ => t * (r * l₂) := by fun_prop
      simpa using h.tendsto 1
    have m2 : Tendsto (fun t : ℝ => t * l₂) (𝓝 1) (𝓝 l₂) := by
      have h : Continuous fun t : ℝ => t * l₂ := by fun_prop
      simpa using h.tendsto 1
    filter_upwards [m1 (Icc_mem_nhds (show α < r * l₂ by linarith) r2'), m2 (Icc_mem_nhds (show α < l₂ by linarith) c1)] with t h1 h2
    refine hG _ fun j => ?_
    fin_cases j
    exacts [h1, h1, h2, h2]
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  obtain ⟨m, N, u, su, hD⟩ := S.balanced (c := cg e σ) (l₁ := r * l₂) (l₂ := l₂) (fun j => cg_cont (fun u hu => hG u hu) j) (fun j u hu => cg_le (hG u hu) j) (by linarith) r1' r2'
    (by rwa [mul_div_cancel_right₀ _ c0.ne']) (Pf_ne he hσ0 hσ r1' near)
  obtain ⟨a, d, d0, h1⟩ := square_of_sol (hG u su.1) su hD
  obtain ⟨j, hj⟩ := no m a d d0
  exact hj (u j) (su.1 j) (h1 j)

/-- The coil `√x e^{2πi f(x)}`; `x = |z|²` is the level, `f` the angle in turns. -/
noncomputable def coil (f : ℝ → ℝ) (x : ℝ) : ℂ := √x * exp ((2 * Real.pi * f x : ℝ) * I)

/-- **Theorem B of the paper.** `R = [X₁, X₂] ⊂ (0, ∞)`, `X₁ < X₂`, `e ≠ 0` real, `e ∉ R`. There are `k₀` and `ε₀ > 0`, depending on `R` and `e` only, such that for every `f` continuous and monotone (in either sense) on `R`:
if `|f(x) - b ∓ k log|x - e|| ≤ ε₀k` on `R` for some `k ≥ k₀`, some `b` and one of the two signs, the coil `√x e^{2πi f(x)}`, `x ∈ R`, contains the four vertices of a square. -/
theorem theorem2 {X₁ X₂ e : ℝ} (h0 : 0 < X₁) (h12 : X₁ < X₂) (he : e ≠ 0) (heR : e ∉ Icc X₁ X₂) :
    ∃ k₀ > 0, ∃ ε₀ > 0, ∀ f : ℝ → ℝ, ContinuousOn f (Icc X₁ X₂) → (MonotoneOn f (Icc X₁ X₂) ∨ AntitoneOn f (Icc X₁ X₂)) → ∀ k ≥ k₀, ∀ b s : ℝ, (s = 1 ∨ s = -1) →
      (∀ x ∈ Icc X₁ X₂, |f x - b - s * (k * Real.log |x - e|)| ≤ ε₀ * k) →
      ∃ z₀ ∈ coil f '' Icc X₁ X₂, ∃ z₁ ∈ coil f '' Icc X₁ X₂, ∃ z₂ ∈ coil f '' Icc X₁ X₂, ∃ z₃ ∈ coil f '' Icc X₁ X₂, Gap.ParW133.IsSq z₀ z₁ z₂ z₃ := by
  -- a short ring, and the level `u = σ(x - e)` on it
  obtain ⟨Y, y1, y2, y3⟩ : ∃ Y, X₁ < Y ∧ Y ≤ X₂ ∧ Y ≤ X₁ + X₁ / 2 := ⟨min X₂ (X₁ + X₁ / 2), lt_min h12 (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨σ, α, β, hσ, hα, hαβ, hR⟩ : ∃ σ α β : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < α ∧ α < β ∧ ∀ u ∈ Icc α β, e + σ * u ∈ Icc X₁ Y := by
    rcases lt_or_ge e X₁ with h | h
    · exact ⟨1, X₁ - e, Y - e, Or.inl rfl, by linarith, by linarith, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    · have : X₂ < e := by by_contra h'; exact heR ⟨h, not_lt.1 h'⟩
      exact ⟨-1, e - Y, e - X₁, Or.inr rfl, by linarith, by linarith, fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hR' : ∀ u ∈ Icc α β, e + σ * u ∈ Icc X₁ X₂ := fun u hu => ⟨(hR u hu).1, (hR u hu).2.trans y2⟩
  obtain ⟨K, K0, ε₁, ε10, H⟩ := core (h := X₁ / 2) he hσ2 hα hαβ h0 le_rfl fun u hu => ⟨(hR u hu).1, (hR u hu).2.trans y3⟩
  have lg := sub_pos.2 (Real.log_lt_log hα hαβ)
  refine ⟨K, K0, min ε₁ ((Real.log β - Real.log α) / 4), lt_min ε10 (by linarith), fun f cf mf k hk b s hs law => ?_⟩
  have k0 : 0 < k := lt_of_lt_of_le K0 hk
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  -- the coil in the level `u`, turned and reflected so that its angle is near `-k log u`
  let F : ℝ → ℝ := fun u => -s * (f (e + σ * u) - b)
  have lawF : ∀ u ∈ Icc α β, |F u + k * Real.log u| ≤ min ε₁ ((Real.log β - Real.log α) / 4) * k := fun u hu => by
    have h1 := law _ (hR' u hu)
    have e1 : |e + σ * u - e| = u := by
      have u0 := hα.trans_le hu.1
      rcases hσ with h | h <;> rw [h]
      · rw [show e + 1 * u - e = u by ring, abs_of_pos u0]
      · rw [show e + -1 * u - e = -u by ring, abs_neg, abs_of_pos u0]
    rw [e1] at h1
    have e2 : F u + k * Real.log u = -s * (f (e + σ * u) - b - s * (k * Real.log u)) := by simp only [F]; linear_combination (-(k * Real.log u)) * hs2
    have e3 : |-s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rwa [e2, abs_mul, e3, one_mul]
  have cF : ContinuousOn F (Icc α β) := by
    have : ContinuousOn (fun u => f (e + σ * u)) (Icc α β) := cf.comp (by fun_prop) hR'
    exact continuousOn_const.mul (this.sub continuousOn_const)
  have mF : MonotoneOn F (Icc α β) ∨ AntitoneOn F (Icc α β) := by
    rcases mf with mf | mf <;> rcases hσ with h | h <;> rcases hs with h' | h'
    all_goals first
      | (left; intro u hu v hv huv
         have := @mf _ (hR' u hu) _ (hR' v hv) (by rw [h]; linarith)
         simp only [F]; rw [h']; linarith)
      | (right; intro u hu v hv huv
         have := @mf _ (hR' u hu) _ (hR' v hv) (by rw [h]; linarith)
         simp only [F]; rw [h']; linarith)
      | (left; intro u hu v hv huv
         have := @mf _ (hR' v hv) _ (hR' u hu) (by rw [h]; linarith)
         simp only [F]; rw [h']; linarith)
      | (right; intro u hu v hv huv
         have := @mf _ (hR' v hv) _ (hR' u hu) (by rw [h]; linarith)
         simp only [F]; rw [h']; linarith)
  have aF : AntitoneOn F (Icc α β) := mF.resolve_left fun hm => by
    have a1 := hm ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ hαβ.le
    have a2 := (abs_le.1 (lawF α ⟨le_rfl, hαβ.le⟩)).1
    have a3 := (abs_le.1 (lawF β ⟨hαβ.le, le_rfl⟩)).2
    have a4 := mul_le_mul_of_nonneg_right (min_le_right ε₁ ((Real.log β - Real.log α) / 4)) k0.le
    nlinarith [mul_pos k0 lg]
  obtain ⟨m, d, d0, sq⟩ := H F cF aF k hk fun u hu => (lawF u hu).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k0.le)
  choose u hu hz using sq
  let E : ℂ := exp ((2 * Real.pi * b : ℝ) * I)
  have E0 : E ≠ 0 := exp_ne_zero _
  have mem : ∀ j, coil f (e + σ * u j) ∈ coil f '' Icc X₁ X₂ := fun j => ⟨_, hR' _ (hu j), rfl⟩
  have i1 : (1 : ℂ) - I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  have i2 : (1 : ℂ) + I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  rcases hs with h | h
  · -- `s = 1`: the coil is a reflected copy
    have hz' : ∀ j, coil f (e + σ * u j) = E * (conj m + (-I) ^ (j : ℕ) * conj d) := fun j => by
      have h1 := congrArg conj (hz j)
      rw [map_add, map_mul, map_pow, conj_I] at h1
      rw [← h1, pt, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, coil, mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [F]; rw [h]; push_cast; ring
    have d0' : conj d ≠ 0 := (map_ne_zero _).2 d0
    refine ⟨_, mem 0, _, mem 3, _, mem 2, _, mem 1, ?_, ?_, ?_⟩
    · rw [hz', hz', hz']; simp only [Fin.val_zero, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      linear_combination (E * conj d * (I + I ^ 2)) * I_sq
    · rw [hz', hz', hz', hz']; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      linear_combination (E * conj d * (-1 - I)) * I_sq
    · rw [hz', hz']; simp only [Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      refine sub_ne_zero.1 ?_
      have : E * (conj m + (-I) ^ 0 * conj d) - E * (conj m + (-I) ^ 3 * conj d) = E * conj d * (1 - I) := by linear_combination (E * conj d * I) * I_sq
      rw [this]; exact mul_ne_zero (mul_ne_zero E0 d0') i1
  · have hz' : ∀ j, coil f (e + σ * u j) = E * (m + I ^ (j : ℕ) * d) := fun j => by
      rw [← hz j, pt, coil, mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [F]; rw [h]; push_cast; ring
    refine ⟨_, mem 0, _, mem 1, _, mem 2, _, mem 3, ?_, ?_, ?_⟩
    · rw [hz', hz', hz']; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    · rw [hz', hz', hz', hz']; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      linear_combination (E * d * (I - 1)) * I_sq
    · rw [hz', hz']; simp only [Fin.val_zero, Fin.val_one]
      refine sub_ne_zero.1 ?_
      have : E * (m + I ^ 0 * d) - E * (m + I ^ 1 * d) = E * d * (1 - I) := by ring
      rw [this]; exact mul_ne_zero (mul_ne_zero E0 d0) i1

/-! ## PART 6. Checks of the statement -/

/-- **The hypotheses can be fulfilled for every `k ≥ k₀`**: the exact law `f = k log|x - e|`. So all these coils contain squares. -/
theorem log_coil {X₁ X₂ e : ℝ} (h0 : 0 < X₁) (h12 : X₁ < X₂) (he : e ≠ 0) (heR : e ∉ Icc X₁ X₂) :
    ∃ k₀ > 0, ∀ k ≥ k₀, ∃ z₀ ∈ coil (fun x => k * Real.log |x - e|) '' Icc X₁ X₂, ∃ z₁ ∈ coil (fun x => k * Real.log |x - e|) '' Icc X₁ X₂,
      ∃ z₂ ∈ coil (fun x => k * Real.log |x - e|) '' Icc X₁ X₂, ∃ z₃ ∈ coil (fun x => k * Real.log |x - e|) '' Icc X₁ X₂, Gap.ParW133.IsSq z₀ z₁ z₂ z₃ := by
  obtain ⟨k₀, k0, ε₀, ε0, H⟩ := theorem2 h0 h12 he heR
  have ne : ∀ x ∈ Icc X₁ X₂, |x - e| ≠ 0 := fun x hx h => heR (by rwa [← sub_eq_zero.1 (abs_eq_zero.1 h)])
  refine ⟨k₀, k0, fun k hk => H _ ?_ ?_ k hk 0 1 (Or.inl rfl) fun x _ => ?_⟩
  · exact continuousOn_const.mul (ContinuousOn.log (by fun_prop) ne)
  · have kp : 0 ≤ k := k0.le.trans hk
    rcases lt_or_ge e X₁ with h | h
    · left; intro x hx y hy hxy
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (ne x hx).symm) ?_) kp
      rw [abs_of_pos (by linarith [hx.1]), abs_of_pos (by linarith [hy.1])]; linarith
    · have h' : X₂ < e := by by_contra h'; exact heR ⟨h, not_lt.1 h'⟩
      right; intro x hx y hy hxy
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (ne y hy).symm) ?_) kp
      rw [abs_of_neg (by linarith [hy.2]), abs_of_neg (by linarith [hx.2])]; linarith
  · rw [show k * Real.log |x - e| - 0 - 1 * (k * Real.log |x - e|) = 0 by ring, abs_zero]
    exact mul_nonneg ε0.le (k0.le.trans hk)

/-- A constant angle gives a segment, without squares. -/
theorem no_square_const (a X₁ X₂ : ℝ) : ¬ ∃ z₀ ∈ coil (fun _ => a) '' Icc X₁ X₂, ∃ z₁ ∈ coil (fun _ => a) '' Icc X₁ X₂,
      ∃ z₂ ∈ coil (fun _ => a) '' Icc X₁ X₂, ∃ z₃ ∈ coil (fun _ => a) '' Icc X₁ X₂, Gap.ParW133.IsSq z₀ z₁ z₂ z₃ := by
  rintro ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, _, ⟨z, _, rfl⟩, _, _, h1, _, h3⟩
  simp only [coil] at h1 h3
  have h4 : ((√z - √y : ℝ) : ℂ) = I * ((√y - √x : ℝ) : ℂ) := by
    refine mul_right_cancel₀ (exp_ne_zero (((2 * Real.pi * a : ℝ) : ℂ) * I)) ?_
    push_cast at h1 ⊢; linear_combination h1
  have h5 := congrArg Complex.im h4
  simp only [ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add] at h5
  exact h3 (by rw [show √x = √y by linarith])

/-- **The hypotheses exclude constant angles** for `k ≥ k₀`, as they must. -/
theorem const_excluded {X₁ X₂ e : ℝ} (h0 : 0 < X₁) (h12 : X₁ < X₂) (he : e ≠ 0) (heR : e ∉ Icc X₁ X₂) :
    ∃ k₀ > 0, ∃ ε₀ > 0, ∀ a : ℝ, ∀ k ≥ k₀, ∀ b s : ℝ, (s = 1 ∨ s = -1) → ¬ ∀ x ∈ Icc X₁ X₂, |a - b - s * (k * Real.log |x - e|)| ≤ ε₀ * k := by
  obtain ⟨k₀, k0, ε₀, ε0, H⟩ := theorem2 h0 h12 he heR
  exact ⟨k₀, k0, ε₀, ε0, fun a k hk b s hs law => no_square_const a X₁ X₂ (H (fun _ => a) continuousOn_const (Or.inl monotoneOn_const) k hk b s hs law)⟩

/-- **For `e = 0` the proof stops**: `Pf` does not depend on the depth (the laws `k log x` belong to the logarithmic spirals about the centre, which the similarities map to themselves). -/
theorem Pf_const {σ l₁ l₂ t : ℝ} (ht : 0 < t) : Pf (cg 0 σ) l₁ l₂ t = Pf (cg 0 σ) l₁ l₂ 1 := by
  have hx : ∀ j, xx 0 σ (us l₁ l₂ t) j = t * xx 0 σ (us l₁ l₂ 1) j := fun j => by
    fin_cases j <;> simp [xx, us] <;> ring
  have hR : RR (xx 0 σ (us l₁ l₂ t)) = t ^ 2 * RR (xx 0 σ (us l₁ l₂ 1)) := by simp only [RR, hx]; ring
  have hD : DD (xx 0 σ (us l₁ l₂ t)) = t * DD (xx 0 σ (us l₁ l₂ 1)) := by
    rw [DD, hR, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, DD, hx, hx]; ring
  have hq : qq (xx 0 σ (us l₁ l₂ t)) = qq (xx 0 σ (us l₁ l₂ 1)) := by
    have f : ∀ a b c D : ℝ, (t * a - 2 * (t * b) + t * c) / 4 / (t * D) = (a - 2 * b + c) / 4 / D ∧ (t * a - t * c) / 4 / (t * D) = (a - c) / 4 / D := fun a b c D => by
      constructor
      · rw [show (t * a - 2 * (t * b) + t * c) / 4 = t * ((a - 2 * b + c) / 4) by ring, mul_div_mul_left _ _ ht.ne']
      · rw [show (t * a - t * c) / 4 = t * ((a - c) / 4) by ring, mul_div_mul_left _ _ ht.ne']
    rw [qq, qq, hD, hx, hx, hx, (f _ _ _ _).1, (f _ 0 _ _).2]
  have hc : ∀ j, cg 0 σ j (us l₁ l₂ t) = cg 0 σ j (us l₁ l₂ 1) := fun j => by simp only [cg, om, uu, hq]
  simp only [Pf, hc]

#print axioms theorem2
#print axioms log_coil
#print axioms const_excluded
#print axioms Pf_const

end Gap.ParW641
