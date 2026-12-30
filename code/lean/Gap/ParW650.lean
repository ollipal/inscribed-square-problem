import Gap.ParW647

/-!
# ParW650: the strip of a double spiral without squares does not thin out, over a line, for slopes up to `1/8`

Paper: "Folded spirals without inscribed squares", proof of Theorem 6, Step 2 for graphs over a line. Steps 3 and 4 are done here in another way than in the paper, with the constant `1/4`; for the constant `4/5` of the paper see `ParW653` and `ParW654`.

**Setting.** Three graphs over one line with slope bound `K ≤ 1/8`: `w` (in the paper `v`), below it the leg `u` next to it (`C`) and the other leg `m ≤ u` (`C₀`). For `y` let `r₁`, `r₂` be the lower right corners, on `u` and on `m`, of the squares with both upper corners on `w` and free corner over `y`
(the *short* and the *long* square). `G` is the number `𝒬` of the paper (area between leg and `w` over the square minus half a square), `S(y) = 𝒬⁻(y) - 𝒬⁺(y)`.

* **`S_law`, formula (9):** `S(y) = ∫_y^{r₁} (u - m) + ∫_{r₁}^{r₂} (η - m)`: the area of the part of the strip to the left of the curve `η`, the way of the lower right corner when the free corner stays over `y` and the square grows from the short one to the long one.
  `η` falls with slopes between `-55/48` and `-41/48` (`Locus.fall`), so it crosses the strip once.
* `S_lambda`: the same number as a double integral, `S(y) = ∫₀¹ ∫_y^{ρ(λ)} (u - m) dθ dλ`, `ρ(λ)` the lower right corner on the leg `u - λ(u - m)`.
* `S_between`: `area[y, r₁] ≤ S(y) ≤ area[y, r₂]`.
* **`S_mono`, (7):** `S` does not fall if the free corner is above `u` for squares from `u` and below `m` for squares from `m`.
* `nowhere`: the area over the short square at `y` is at most the area over the long square at any later `y'`.
* `average_le`: the *mean thickness* over the short square at `y` is at most `4` times the mean thickness over the long square at any later `y'`.
* `covering`: `area[β, γ] ≥ (1/4)·(γ - β - P)/(β - α + P)·area[α, β]`, `P = (64/63)ℓ`, `ℓ ≥ w - m` on `[a, c]`.
-/

namespace Gap.ParW650

open Set MeasureTheory
open Gap.ParW394 (Slope)
open Gap.ParW397 (Fam G moves incr mono_of_quad int_half int_crude G_bounds p_cont slope_cont)
open Gap.ParW647 (Tip sizes foot_le lam_exists exact_law)

variable {w u m p q p' q' : ℝ → ℝ} {K ℓ a c y : ℝ}

/-! ## PART 1. Squares with the free corner over `y` -/

/-- `η` is the way of the lower right corner of the squares with both upper corners on `w` and free corner over `y`. -/
structure Locus (w : ℝ → ℝ) (y : ℝ) (Q : ℝ → ℝ) : Prop where
  e : ∀ P, Q P = w (y + P - Q P) - w (y - Q P)

/-- The height of the lower right corner over `x`. -/
def eta (w : ℝ → ℝ) (y : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ := w (x - Q (x - y)) - (x - y)

lemma locus_step (h1 : K ≤ 1 / 8) (hw : Slope K w) {P P' z z' : ℝ} (e : z = w (y + P - z) - w (y - z)) (e' : z' = w (y + P' - z') - w (y - z')) : |z' - z| ≤ 1 / 6 * |P' - P| := by
  have A := hw (y + P' - z') (y + P - z)
  have B := hw (y - z') (y - z)
  rw [show y + P' - z' - (y + P - z) = (P' - P) - (z' - z) by ring] at A
  rw [show y - z' - (y - z) = -(z' - z) by ring, abs_neg] at B
  have A2 := A.trans (mul_le_mul h1 (abs_sub (P' - P) (z' - z)) (abs_nonneg _) (by norm_num))
  have B2 := B.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  have : |z' - z| ≤ 1 / 8 * (|P' - P| + |z' - z|) + 1 / 8 * |z' - z| := by
    calc |z' - z| = |(w (y + P' - z') - w (y + P - z)) - (w (y - z') - w (y - z))| := by congr 1; linarith
      _ ≤ _ := (abs_sub _ _).trans (add_le_add A2 B2)
  linarith

lemma locus_exists (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (y : ℝ) : ∃ Q, Locus w y Q := by
  have : ∀ P, ∃ z, z = w (y + P - z) - w (y - z) := fun P => by
    have hF : ContractingWith ⟨2 * K, by linarith⟩ fun z => w (y + P - z) - w (y - z) := by
      refine ⟨NNReal.coe_lt_coe.1 (by show 2 * K < 1; linarith), LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
      rw [Real.dist_eq, Real.dist_eq]
      have A := hw (y + P - z) (y + P - z')
      have B := hw (y - z) (y - z')
      rw [show y + P - z - (y + P - z') = -(z - z') by ring, abs_neg] at A
      rw [show y - z - (y - z') = -(z - z') by ring, abs_neg] at B
      show |w (y + P - z) - w (y - z) - (w (y + P - z') - w (y - z'))| ≤ 2 * K * |z - z'|
      rw [show w (y + P - z) - w (y - z) - (w (y + P - z') - w (y - z')) = (w (y + P - z) - w (y + P - z')) - (w (y - z) - w (y - z')) by ring]
      exact (abs_sub _ _).trans (by linarith)
    exact ⟨_, hF.fixedPoint_isFixedPt.symm⟩
  choose Q hQ using this
  exact ⟨Q, ⟨hQ⟩⟩

variable {Q : ℝ → ℝ}

/-- `η` falls, with slopes between `-55/48` and `-41/48`. -/
lemma Locus.fall (h1 : K ≤ 1 / 8) (hw : Slope K w) (L : Locus w y Q) {x x' : ℝ} (h : x ≤ x') : 41 / 48 * (x' - x) ≤ eta w y Q x - eta w y Q x' ∧ eta w y Q x - eta w y Q x' ≤ 55 / 48 * (x' - x) := by
  have s := locus_step h1 hw (L.e (x - y)) (L.e (x' - y))
  rw [show x' - y - (x - y) = x' - x by ring, abs_of_nonneg (sub_nonneg.2 h)] at s
  have A := hw (x - Q (x - y)) (x' - Q (x' - y))
  have t : |x - Q (x - y) - (x' - Q (x' - y))| ≤ 7 / 6 * (x' - x) := by
    have := abs_le.1 s
    rw [abs_le]; constructor <;> linarith
  have A := abs_le.1 (A.trans (mul_le_mul h1 t (abs_nonneg _) (by norm_num)))
  simp only [eta]
  constructor <;> linarith [A.1, A.2]

lemma eta_slope (h1 : K ≤ 1 / 8) (hw : Slope K w) (L : Locus w y Q) : Slope (55 / 48) (eta w y Q) := fun x x' => by
  rcases le_total x x' with h | h
  · obtain ⟨a, b⟩ := L.fall h1 hw h
    rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact b
  · obtain ⟨a, b⟩ := L.fall h1 hw h
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 h)]; exact b

/-- `∫_A^D w - (p² - q²)/2` for the square at `x`. -/
noncomputable def Psi (w : ℝ → ℝ) (y : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ := (∫ z in (y - Q (x - y))..(x - Q (x - y)), w z) - ((x - y) ^ 2 - Q (x - y) ^ 2) / 2

/-- **The area identity for a fixed foot:** `Ψ(x₂) - Ψ(x₁) = ∫_{x₁}^{x₂} η`. -/
lemma Psi_law (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (L : Locus w y Q) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) : Psi w y Q x₂ - Psi w y Q x₁ = ∫ z in x₁..x₂, eta w y Q z := by
  have se := eta_slope h1 hw L
  have ii : ∀ s t : ℝ, IntervalIntegrable (eta w y Q) volume s t := fun s t => (slope_cont (by norm_num) se).intervalIntegrable _ _
  have iw : ∀ s t : ℝ, IntervalIntegrable w volume s t := fun s t => (slope_cont h0 hw).intervalIntegrable _ _
  have est : ∀ x x', x ≤ x' → |(Psi w y Q x' - ∫ z in x₁..x', eta w y Q z) - (Psi w y Q x - ∫ z in x₁..x, eta w y Q z)| ≤ 4 * (x' - x) ^ 2 := fun x x' hx => by
    have s := locus_step h1 hw (L.e (x - y)) (L.e (x' - y))
    rw [show x' - y - (x - y) = x' - x by ring, abs_of_nonneg (sub_nonneg.2 hx)] at s
    have eq := L.e (x - y)
    rw [show y + (x - y) - Q (x - y) = x - Q (x - y) by ring] at eq
    have c1 := abs_le.1 (int_crude h0 hw (x - Q (x - y)) (x' - Q (x' - y)))
    have c2 := abs_le.1 (int_crude h0 hw (y - Q (x - y)) (y - Q (x' - y)))
    have c3 := abs_le.1 (int_crude (by norm_num) se x x')
    have j1 := intervalIntegral.integral_add_adjacent_intervals (ii x₁ x) (ii x x')
    have j2 := intervalIntegral.integral_add_adjacent_intervals (iw (y - Q (x - y)) (y - Q (x' - y))) (iw (y - Q (x' - y)) (x' - Q (x' - y)))
    have j3 := intervalIntegral.integral_add_adjacent_intervals (iw (y - Q (x - y)) (x - Q (x - y))) (iw (x - Q (x - y)) (x' - Q (x' - y)))
    simp only [Psi]
    obtain ⟨d, hd⟩ : ∃ d, d = x' - x := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = Q (x' - y) - Q (x - y) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = w (x - Q (x - y)) := ⟨_, rfl⟩
    have eA : w (y - Q (x - y)) = W - Q (x - y) := by linarith
    rw [← hz, ← hd] at s
    have s2 : z ^ 2 ≤ 1 / 36 * d ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) s 2
      rw [sq_abs] at this; linarith
    have dz : (d - z) ^ 2 ≤ 2 * d ^ 2 := by nlinarith [sq_nonneg (d + z), sq_nonneg d]
    rw [← hW, show x' - Q (x' - y) - (x - Q (x - y)) = d - z by rw [hd, hz]; ring] at c1
    rw [eA, show y - Q (x' - y) - (y - Q (x - y)) = -z by rw [hz]; ring] at c2
    rw [← hd, show eta w y Q x = W - (x - y) by rw [hW, eta]] at c3
    have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (d - z))
    have k2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (-z))
    rw [neg_sq] at k2 c2
    have x'e : x' = x + d := by rw [hd]; ring
    have Qe : Q (x' - y) = Q (x - y) + z := by rw [hz]; ring
    have dd : (x' - x) ^ 2 = d ^ 2 := by rw [hd]
    have fin : ((x' - y) ^ 2 - Q (x' - y) ^ 2) / 2 = ((x - y) ^ 2 - Q (x - y) ^ 2) / 2 + (x - y) * d + d ^ 2 / 2 - Q (x - y) * z - z ^ 2 / 2 := by rw [Qe, x'e]; ring
    rw [fin, dd, abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, sq_nonneg z, sq_nonneg d]
  have m1 := mono_of_quad (a := x₁) (b := x₂) (C := 4) (by norm_num) (fun x _ x' _ hx => (abs_le.1 (est x x' hx)).1) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  have m2 := mono_of_quad (f := fun x => -(Psi w y Q x - ∫ z in x₁..x, eta w y Q z)) (a := x₁) (b := x₂) (C := 4) (by norm_num)
    (fun x _ x' _ hx => by have := (abs_le.1 (est x x' hx)).2; linarith) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  simp only [intervalIntegral.integral_same] at m1 m2
  linarith

/-- The square of a family with free corner over `y` is on the locus. -/
lemma Locus.fam (h1 : K ≤ 1 / 8) (hw : Slope K w) (L : Locus w y Q) (F : Fam w u p q) {r : ℝ} (e : r - p r = y) : eta w y Q r = u r ∧ G w u p q r = Psi w y Q r - ∫ z in y..r, u z := by
  have e1 := F.e1 r; have e2 := F.e2 r
  have P : r - y = p r := by linarith
  have Qe : Q (r - y) = q r := by
    have := locus_step (y := y) h1 hw (z := q r) (P := r - y) (P' := r - y) (by rw [show y + (r - y) - q r = r - q r by ring, show y - q r = r - q r - p r by linarith]; exact e2) (L.e (r - y))
    rw [sub_self, abs_zero, mul_zero] at this
    linarith [abs_nonpos_iff.1 this]
  constructor
  · rw [eta, Qe, P]; linarith
  · rw [Psi, G, Qe, P, e, show r - q r - p r = y - q r by linarith]; ring

/-! ## PART 2. Formula (9) -/

/-- **Formula (9) of the paper over a line.** `r₁`, `r₂` are the lower right corners on `u` and on `m` of the squares with free corner over `y`. The difference of the two numbers `𝒬` is the area between `m` and `u` over `[y, r₁]` and between `m` and `η` over `[r₁, r₂]`. -/
theorem S_law (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (hm : Slope K m) (F : Fam w u p q) (F' : Fam w m p' q') (L : Locus w y Q) {r₁ r₂ : ℝ} (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (h : r₁ ≤ r₂) :
    G w m p' q' r₂ - G w u p q r₁ = (∫ z in y..r₁, (u z - m z)) + ∫ z in r₁..r₂, (eta w y Q z - m z) := by
  have iu : ∀ s t : ℝ, IntervalIntegrable u volume s t := fun s t => (slope_cont h0 hu).intervalIntegrable _ _
  have im : ∀ s t : ℝ, IntervalIntegrable m volume s t := fun s t => (slope_cont h0 hm).intervalIntegrable _ _
  have ie : ∀ s t : ℝ, IntervalIntegrable (eta w y Q) volume s t := fun s t => (slope_cont (by norm_num) (eta_slope h1 hw L)).intervalIntegrable _ _
  rw [(L.fam h1 hw F e₁).2, (L.fam h1 hw F' e₂).2, intervalIntegral.integral_sub (iu _ _) (im _ _), intervalIntegral.integral_sub (ie _ _) (im _ _), ← Psi_law h0 h1 hw L h, ← intervalIntegral.integral_add_adjacent_intervals (im y r₁) (im r₁ r₂)]
  ring

/-- The order of the two corners, and `m ≤ η ≤ u` between them. -/
lemma cross (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (hm : Slope K m) (F : Fam w u p q) (F' : Fam w m p' q') (L : Locus w y Q) {r₁ r₂ : ℝ} (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (o : m r₂ ≤ u r₂) :
    r₁ ≤ r₂ ∧ ∀ z ∈ Icc r₁ r₂, m z ≤ eta w y Q z ∧ eta w y Q z ≤ u z := by
  have a := (L.fam h1 hw F e₁).1
  have b := (L.fam h1 hw F' e₂).1
  have sl : ∀ {f : ℝ → ℝ}, Slope K f → ∀ s t, s ≤ t → -(1 / 8 * (t - s)) ≤ f t - f s ∧ f t - f s ≤ 1 / 8 * (t - s) := fun hf s t h => by
    have := (hf t s).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.2 h)] at this; exact abs_le.1 this
  refine ⟨?_, fun z hz => ⟨?_, ?_⟩⟩
  · by_contra hc
    have := (L.fall h1 hw (not_le.1 hc).le).1
    have := (sl hu r₂ r₁ (not_le.1 hc).le).1
    linarith [not_le.1 hc]
  · have := (L.fall h1 hw hz.2).1; have := (sl hm z r₂ hz.2).1; linarith [hz.2]
  · have := (L.fall h1 hw hz.1).1; have := (sl hu r₁ z hz.1).1; linarith [hz.1]

/-- The legs between `u` (`l = 0`) and `m` (`l = 1`). -/
def Xl (u m : ℝ → ℝ) (l z : ℝ) : ℝ := u z - l * (u z - m z)

/-- **The same number as a double integral:** `S(y) = ∫₀¹ ∫_y^{ρ(λ)} (u - m) dθ dλ`, where `ρ(λ)` is the lower right corner, on the leg `Xl λ`, of the square with free corner over `y`. -/
theorem S_lambda (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (hm : Slope K m) (F : Fam w u p q) (F' : Fam w m p' q') {r₁ r₂ : ℝ} (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (hy : y ≤ r₁) (o : ∀ z ∈ Icc y r₂, m z ≤ u z) (o₂ : m r₂ ≤ u r₂)
    {ρ : ℝ → ℝ} (hρ : ∀ l ∈ Icc (0 : ℝ) 1, ∃ P R, Fam w (Xl u m l) P R ∧ ρ l - P (ρ l) = y) :
    G w m p' q' r₂ - G w u p q r₁ = ∫ l in (0 : ℝ)..1, ∫ z in y..(ρ l), (u z - m z) := by
  obtain ⟨Q, L⟩ := locus_exists h0 h1 hw y
  have sX : ∀ l ∈ Icc (0 : ℝ) 1, Slope K (Xl u m l) := fun l hl s t => by
    have x1 := mul_le_mul_of_nonneg_left (hu s t) (sub_nonneg.2 hl.2)
    have x2 := mul_le_mul_of_nonneg_left (hm s t) hl.1
    have : Xl u m l s - Xl u m l t = (1 - l) * (u s - u t) + l * (m s - m t) := by simp only [Xl]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hl.2), abs_of_nonneg hl.1]; linarith
  have eX : ∀ l ∈ Icc (0 : ℝ) 1, eta w y Q (ρ l) = Xl u m l (ρ l) := fun l hl => by
    obtain ⟨P, R, FX, e⟩ := hρ l hl; exact (L.fam h1 hw FX e).1
  have K8 : ∀ {f : ℝ → ℝ}, Slope K f → ∀ s t, s ≤ t → -(1 / 8 * (t - s)) ≤ f t - f s ∧ f t - f s ≤ 1 / 8 * (t - s) := fun hf s t h => by
    have := (hf t s).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.2 h)] at this; exact abs_le.1 this
  -- `η` crosses each leg once
  have one : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s, eta w y Q s = Xl u m l s → ρ l = s := fun l hl s es => by
    have e := eX l hl
    rcases le_total (ρ l) s with h | h
    · have := (L.fall h1 hw h).1; have := (K8 (sX l hl) _ _ h).1; linarith
    · have := (L.fall h1 hw h).1; have := (K8 (sX l hl) _ _ h).1; linarith
  have E1 := L.fam h1 hw F e₁; have E2 := L.fam h1 hw F' e₂
  have ρ0 : ρ 0 = r₁ := one 0 ⟨le_rfl, zero_le_one⟩ r₁ (by rw [E1.1]; simp [Xl])
  have ρ1 : ρ 1 = r₂ := one 1 ⟨zero_le_one, le_rfl⟩ r₂ (by rw [E2.1]; simp [Xl])
  have h12 := (cross h1 hw hu hm F F' L e₁ e₂ o₂).1
  have ne : (Icc y r₂).Nonempty := nonempty_Icc.2 (hy.trans h12)
  have cu := slope_cont h0 hu; have cm := slope_cont h0 hm
  have ce := slope_cont (by norm_num) (eta_slope h1 hw L)
  obtain ⟨x₀, hx₀, mx⟩ := isCompact_Icc.exists_isMaxOn ne (cu.sub cm).continuousOn
  obtain ⟨M, hM⟩ : ∃ M, M = u x₀ - m x₀ := ⟨_, rfl⟩
  have hb : ∀ z ∈ Icc y r₂, u z - m z ≤ M := fun z hz => by rw [hM]; exact mx hz
  have M0 : 0 ≤ M := by rw [hM]; exact sub_nonneg.2 (o x₀ hx₀)
  -- `ρ` grows, and is Lipschitz
  have mρ' : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (0 : ℝ) 1, l ≤ k → ρ k ∈ Icc y r₂ → ρ l ≤ ρ k := fun l hl k hk h ik => by
    by_contra hc
    have hc := (not_le.1 hc).le
    have a1 := (L.fall h1 hw hc).1; have a2 := (K8 (sX l hl) _ _ hc).1
    have a3 : Xl u m k (ρ k) ≤ Xl u m l (ρ k) := by
      have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 (o _ ik)); simp only [Xl]; linarith
    have := eX l hl; have := eX k hk
    have : ρ l = ρ k := by linarith
    exact absurd this.le (by intro h'; exact (not_le.2 (lt_of_le_of_ne hc (fun h => by linarith [not_le.1 ‹¬ρ l ≤ ρ k›]))) h')
  have i2 : ρ 1 ∈ Icc y r₂ := by rw [ρ1]; exact ⟨hy.trans h12, le_rfl⟩
  have up2 : ∀ l ∈ Icc (0 : ℝ) 1, ρ l ≤ r₂ := fun l hl => by rw [← ρ1]; exact mρ' l hl 1 ⟨zero_le_one, le_rfl⟩ hl.2 i2
  have lo1 : ∀ l ∈ Icc (0 : ℝ) 1, r₁ ≤ ρ l := fun l hl => by
    by_contra hc
    have hc := (not_le.1 hc)
    have a1 := (L.fall h1 hw hc.le).1; have a2 := (K8 (sX l hl) _ _ hc.le).1
    have a3 : Xl u m l r₁ ≤ u r₁ := by
      have := mul_nonneg hl.1 (sub_nonneg.2 (o r₁ ⟨hy, h12⟩)); simp only [Xl]; linarith
    have := eX l hl; have := E1.1; linarith
  have iρ : ∀ l ∈ Icc (0 : ℝ) 1, ρ l ∈ Icc y r₂ := fun l hl => ⟨hy.trans (lo1 l hl), up2 l hl⟩
  have mρ : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (0 : ℝ) 1, l ≤ k → ρ l ≤ ρ k := fun l hl k hk h => mρ' l hl k hk h (iρ k hk)
  let J : ℝ → ℝ := fun l => ∫ z in y..(ρ l), (u z - m z)
  let S : ℝ → ℝ := fun l => Psi w y Q (ρ l) - ∫ z in y..(ρ l), Xl u m l z
  have ih : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  have iX : ∀ l, ∀ s t : ℝ, IntervalIntegrable (Xl u m l) volume s t := fun l s t => (cu.sub (continuous_const.mul (cu.sub cm))).intervalIntegrable _ _
  have ie : ∀ s t : ℝ, IntervalIntegrable (eta w y Q) volume s t := fun s t => ce.intervalIntegrable _ _
  have dJ : ∀ l k, J k - J l = ∫ z in (ρ l)..(ρ k), (u z - m z) := fun l k => intervalIntegral.integral_interval_sub_left (ih _ _) (ih _ _)
  have mJ : MonotoneOn J (Icc 0 1) := fun l hl k hk h => by
    have := dJ l k
    have := intervalIntegral.integral_nonneg (μ := volume) (mρ l hl k hk h) fun z hz => sub_nonneg.2 (o z ⟨(iρ l hl).1.trans hz.1, hz.2.trans (iρ k hk).2⟩)
    linarith
  have lJ : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (0 : ℝ) 1, l ≤ k → J k - J l ≤ 48 / 35 * M ^ 2 * (k - l) := fun l hl k hk h => by
    have hr := mρ l hl k hk h
    have b1 := intervalIntegral.integral_mono_on (μ := volume) hr (ih _ _) (intervalIntegrable_const (c := M)) fun z hz => hb z ⟨(iρ l hl).1.trans hz.1, hz.2.trans (iρ k hk).2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, ← dJ] at b1
    have a1 := (L.fall h1 hw hr).1; have a2 := (K8 (sX l hl) _ _ hr).1
    have a3 := mul_le_mul_of_nonneg_left (hb _ (iρ k hk)) (sub_nonneg.2 h)
    have a4 : Xl u m k (ρ k) = Xl u m l (ρ k) - (k - l) * (u (ρ k) - m (ρ k)) := by simp only [Xl]; ring
    have := eX l hl; have := eX k hk
    have a5 : ρ k - ρ l ≤ 48 / 35 * ((k - l) * M) := by linarith
    have a6 := mul_le_mul_of_nonneg_right a5 M0
    linarith
  have dS : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (0 : ℝ) 1, l ≤ k → (k - l) * J l ≤ S k - S l ∧ S k - S l ≤ (k - l) * J k := fun l hl k hk h => by
    have hr := mρ l hl k hk h
    have P := Psi_law h0 h1 hw L hr
    have key : ∀ j, ∀ t : ℝ, ∫ z in y..t, Xl u m j z = (∫ z in y..t, Xl u m l z) - (j - l) * ∫ z in y..t, (u z - m z) := fun j t => by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (iX l _ _) ((ih _ _).const_mul _)]
      refine intervalIntegral.integral_congr fun z _ => ?_
      simp only [Xl]; ring
    have jl := intervalIntegral.integral_interval_sub_left (iX l y (ρ k)) (iX l y (ρ l))
    have jk := intervalIntegral.integral_interval_sub_left (iX k y (ρ k)) (iX k y (ρ l))
    have cmp : ∀ z ∈ Icc (ρ l) (ρ k), Xl u m k z ≤ eta w y Q z ∧ eta w y Q z ≤ Xl u m l z := fun z hz => by
      have a1 := (L.fall h1 hw hz.1).1; have a2 := (K8 (sX l hl) _ _ hz.1).1
      have b1 := (L.fall h1 hw hz.2).1; have b2 := (K8 (sX k hk) _ _ hz.2).1
      have := eX l hl; have := eX k hk
      constructor <;> linarith [hz.1, hz.2]
    have c1 := intervalIntegral.integral_mono_on (μ := volume) hr (iX k _ _) (ie _ _) fun z hz => (cmp z hz).1
    have c2 := intervalIntegral.integral_mono_on (μ := volume) hr (ie _ _) (iX l _ _) fun z hz => (cmp z hz).2
    have k1 := key k (ρ k); have k2 := key k (ρ l)
    show (k - l) * (∫ z in y..(ρ l), (u z - m z)) ≤ (Psi w y Q (ρ k) - ∫ z in y..(ρ k), Xl u m k z) - (Psi w y Q (ρ l) - ∫ z in y..(ρ l), Xl u m l z) ∧
      (Psi w y Q (ρ k) - ∫ z in y..(ρ k), Xl u m k z) - (Psi w y Q (ρ l) - ∫ z in y..(ρ l), Xl u m l z) ≤ (k - l) * (∫ z in y..(ρ k), (u z - m z))
    constructor <;> linarith
  have iJ : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (0 : ℝ) 1, IntervalIntegrable J volume l k := fun l hl k hk => (mJ.mono (uIcc_subset_Icc hl hk)).intervalIntegrable
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have est : ∀ l ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (0 : ℝ) 1, l ≤ k → |(S k - ∫ t in (0 : ℝ)..k, J t) - (S l - ∫ t in (0 : ℝ)..l, J t)| ≤ 48 / 35 * M ^ 2 * (k - l) ^ 2 := fun l hl k hk h => by
    have a := dS l hl k hk h
    have j := intervalIntegral.integral_add_adjacent_intervals (iJ 0 z0 l hl) (iJ l hl k hk)
    have b1 := intervalIntegral.integral_mono_on (μ := volume) h (intervalIntegrable_const (c := J l)) (iJ l hl k hk) fun z hz => mJ hl ⟨hl.1.trans hz.1, hz.2.trans hk.2⟩ hz.1
    have b2 := intervalIntegral.integral_mono_on (μ := volume) h (iJ l hl k hk) (intervalIntegrable_const (c := J k)) fun z hz => mJ ⟨hl.1.trans hz.1, hz.2.trans hk.2⟩ hk hz.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
    have c := mul_le_mul_of_nonneg_left (lJ l hl k hk h) (sub_nonneg.2 h)
    rw [abs_le]; constructor <;> linarith
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have C0 : 0 ≤ 48 / 35 * M ^ 2 := by positivity
  have m1 := mono_of_quad C0 (fun l hl k hk h => (abs_le.1 (est l hl k hk h)).1) z0 o1 zero_le_one
  have m2 := mono_of_quad (f := fun k => -(S k - ∫ t in (0 : ℝ)..k, J t)) C0 (fun l hl k hk h => by have := (abs_le.1 (est l hl k hk h)).2; linarith) z0 o1 zero_le_one
  simp only [intervalIntegral.integral_same] at m1 m2
  have S0 : S 0 = G w u p q r₁ := by
    rw [E1.2]; show Psi w y Q (ρ 0) - ∫ z in y..(ρ 0), Xl u m 0 z = _
    rw [ρ0]; simp [Xl]
  have S1 : S 1 = G w m p' q' r₂ := by
    rw [E2.2]; show Psi w y Q (ρ 1) - ∫ z in y..(ρ 1), Xl u m 1 z = _
    rw [ρ1]; simp [Xl]
  rw [← S0, ← S1]
  show S 1 - S 0 = ∫ l in (0 : ℝ)..1, J l
  linarith

/-- **The two one-sided estimates:** area over the short square `≤ S(y) ≤` area over the long square, without any factor. -/
theorem S_between (h0 : 0 ≤ K) (h1 : K ≤ 1 / 8) (hw : Slope K w) (hu : Slope K u) (hm : Slope K m) (F : Fam w u p q) (F' : Fam w m p' q') {r₁ r₂ : ℝ} (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (o : m r₂ ≤ u r₂) :
    r₁ ≤ r₂ ∧ (∫ z in y..r₁, (u z - m z)) ≤ G w m p' q' r₂ - G w u p q r₁ ∧ G w m p' q' r₂ - G w u p q r₁ ≤ ∫ z in y..r₂, (u z - m z) := by
  obtain ⟨Q, L⟩ := locus_exists h0 h1 hw y
  obtain ⟨h, B⟩ := cross h1 hw hu hm F F' L e₁ e₂ o
  have cu := slope_cont h0 hu; have cm := slope_cont h0 hm; have ce := slope_cont (by norm_num) (eta_slope h1 hw L)
  have i1 : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  have i2 : ∀ s t : ℝ, IntervalIntegrable (fun z => eta w y Q z - m z) volume s t := fun s t => (ce.sub cm).intervalIntegrable _ _
  rw [S_law h0 h1 hw hu hm F F' L e₁ e₂ h, ← intervalIntegral.integral_add_adjacent_intervals (i1 y r₁) (i1 r₁ r₂)]
  have n := intervalIntegral.integral_nonneg (μ := volume) h fun z hz => sub_nonneg.2 (B z hz).1
  have k := intervalIntegral.integral_mono_on h (i2 _ _) (i1 _ _) fun z hz => sub_le_sub_right (B z hz).2 (m z)
  exact ⟨h, by linarith, by linarith⟩

/-! ## PART 3. `S` does not fall -/

/-- The free corner above the leg `u` along the way: `𝒬` does not grow. -/
lemma Q_anti (T : Tip K ℓ a c w u m p q) (I : ∀ x ∈ Icc a c, a ≤ x - p x → u (x - p x) < u x - q x) {r s : ℝ} (hr : r ∈ Icc a c) (hs : s ∈ Icc a c) (h : r ≤ s) (ha : a ≤ r - p r) : G w u p q s ≤ G w u p q r := by
  obtain ⟨lam, hl, sl⟩ := lam_exists T.h1 T.hw T.hu T.F
  have law := exact_law T.h0 T.h1 T.hw T.hu T.F hl sl h
  have hf := (foot_le T.h1 T.hw T.hu T.F).2 h
  have : ∫ y in (r - p r)..(s - p s), (u y - lam y) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hf fun y hy => ?_
    obtain ⟨x, e⟩ := Gap.ParW647.foot_surj T.h1 T.hw T.hu T.F y
    have x1 : r ≤ x := (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e]; exact hy.1)
    have x2 : x ≤ s := (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e]; exact hy.2)
    have := I x ⟨hr.1.trans x1, x2.trans hs.2⟩ (by rw [e]; exact ha.trans hy.1)
    rw [← hl x, e] at this; linarith
  linarith

/-- The free corner below the leg along the way: `𝒬` does not fall. -/
lemma Q_mono (T : Tip K ℓ a c w u m p q) (I : ∀ x ∈ Icc a c, a ≤ x - p x → u x - q x < u (x - p x)) {r s : ℝ} (hr : r ∈ Icc a c) (hs : s ∈ Icc a c) (h : r ≤ s) (ha : a ≤ r - p r) : G w u p q r ≤ G w u p q s := by
  obtain ⟨lam, hl, sl⟩ := lam_exists T.h1 T.hw T.hu T.F
  have law := exact_law T.h0 T.h1 T.hw T.hu T.F hl sl h
  have hf := (foot_le T.h1 T.hw T.hu T.F).2 h
  have : 0 ≤ ∫ y in (r - p r)..(s - p s), (u y - lam y) := by
    refine intervalIntegral.integral_nonneg hf fun y hy => ?_
    obtain ⟨x, e⟩ := Gap.ParW647.foot_surj T.h1 T.hw T.hu T.F y
    have x1 : r ≤ x := (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e]; exact hy.1)
    have x2 : x ≤ s := (foot_le T.h1 T.hw T.hu T.F).1 (by rw [e]; exact hy.2)
    have := I x ⟨hr.1.trans x1, x2.trans hs.2⟩ (by rw [e]; exact ha.trans hy.1)
    rw [← hl x, e] at this; linarith
  linarith

/-- **The setting:** two legs `m ≤ u` below the same graph `w` over `[a, c]`; the free corner is above `u` for the squares from `u` and below `m` for those from `m`. `a` need not be the tip. -/
structure Leg2 (K ℓ a c : ℝ) (w u m p q p' q' : ℝ → ℝ) : Prop where
  h0 : 0 ≤ K
  h1 : K ≤ 1 / 8
  l0 : 0 < ℓ
  hw : Slope K w
  hu : Slope K u
  hm : Slope K m
  F : Fam w u p q
  F' : Fam w m p' q'
  o : ∀ x ∈ Icc a c, m x ≤ u x
  gap : ∀ x ∈ Icc a c, u x < w x
  wide : ∀ x ∈ Icc a c, w x - m x ≤ ℓ
  I : ∀ x ∈ Icc a c, a ≤ x - p x → u (x - p x) < u x - q x
  I' : ∀ x ∈ Icc a c, a ≤ x - p' x → m x - q' x < m (x - p' x)

/-- `Tip` of ParW647 with the leg in both places: a way to use its lemmas; no tip is meant. -/
lemma Leg2.T (H : Leg2 K ℓ a c w u m p q p' q') : Tip K ℓ a c w u u p q :=
  ⟨H.h0, H.h1, H.l0, H.hw, H.hu, slope_cont H.h0 H.hu, H.F, fun x hx => ⟨by linarith [H.gap x hx], by linarith [H.wide x hx, H.o x hx]⟩, rfl, fun x hx h => ⟨(H.I x hx h).ne', (H.I x hx h).ne'⟩⟩

lemma Leg2.T' (H : Leg2 K ℓ a c w u m p q p' q') : Tip K ℓ a c w m m p' q' :=
  ⟨H.h0, H.h1, H.l0, H.hw, H.hm, slope_cont H.h0 H.hm, H.F', fun x hx => ⟨by linarith [H.gap x hx, H.o x hx], H.wide x hx⟩, rfl, fun x hx h => ⟨(H.I' x hx h).ne, (H.I' x hx h).ne⟩⟩

/-- **`S` does not fall.** `r₁`, `r₂` belong to the foot `y`, `s₁`, `s₂` to the foot `y' ≥ y`. -/
theorem S_mono (H : Leg2 K ℓ a c w u m p q p' q') {y y' r₁ r₂ s₁ s₂ : ℝ} (ha : a ≤ y) (h : y ≤ y') (i₁ : r₁ ∈ Icc a c) (i₂ : r₂ ∈ Icc a c) (j₁ : s₁ ∈ Icc a c) (j₂ : s₂ ∈ Icc a c)
    (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (f₁ : s₁ - p s₁ = y') (f₂ : s₂ - p' s₂ = y') : G w m p' q' r₂ - G w u p q r₁ ≤ G w m p' q' s₂ - G w u p q s₁ := by
  have a1 := Q_anti H.T H.I i₁ j₁ ((foot_le H.T.h1 H.T.hw H.T.hu H.T.F).1 (by rw [e₁, f₁]; exact h)) (by rw [e₁]; exact ha)
  have a2 := Q_mono H.T' H.I' i₂ j₂ ((foot_le H.T'.h1 H.T'.hw H.T'.hu H.T'.F).1 (by rw [e₂, f₂]; exact h)) (by rw [e₂]; exact ha)
  linarith

/-- **The strip fades nowhere:** its area over the short square at `y` is at most its area over the long square at any later `y'`. -/
theorem nowhere (H : Leg2 K ℓ a c w u m p q p' q') {y y' r₁ r₂ s₁ s₂ : ℝ} (ha : a ≤ y) (h : y ≤ y') (i₁ : r₁ ∈ Icc a c) (i₂ : r₂ ∈ Icc a c) (j₁ : s₁ ∈ Icc a c) (j₂ : s₂ ∈ Icc a c)
    (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (f₁ : s₁ - p s₁ = y') (f₂ : s₂ - p' s₂ = y') : (∫ z in y..r₁, (u z - m z)) ≤ ∫ z in y'..s₂, (u z - m z) :=
  (S_between H.h0 H.h1 H.hw H.hu H.hm H.F H.F' e₁ e₂ (H.o _ i₂)).2.1.trans ((S_mono H ha h i₁ i₂ j₁ j₂ e₁ e₂ f₁ f₂).trans (S_between H.h0 H.h1 H.hw H.hu H.hm H.F H.F' f₁ f₂ (H.o _ j₂)).2.2)

/-! ## PART 4. The strip fades nowhere -/

/-- The short squares do not grow by more than `4/3`. -/
lemma short_le (T : Tip K ℓ a c w u m p q) (I : ∀ x ∈ Icc a c, a ≤ x - p x → u (x - p x) < u x - q x) {r s : ℝ} (hr : r ∈ Icc a c) (hs : s ∈ Icc a c) (h : r ≤ s) (ha : a ≤ r - p r) : p s ≤ 4 / 3 * p r := by
  have g := Q_anti T I hr hs h ha
  have z := sizes T.h0 T.h1 T.hw T.F (T.hd r hr)
  have z' := sizes T.h0 T.h1 T.hw T.F (T.hd s hs)
  have b := (G_bounds T.h0 T.hw T.hu T.F z.1.le).2
  have b' := (G_bounds T.h0 T.hw T.hu T.F z'.1.le).1
  have q2 : q r ^ 2 ≤ 1 / 64 * p r ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (z.2.2.2.trans (mul_le_mul_of_nonneg_right T.h1 z.1.le)) 2
    rw [sq_abs] at this; linarith
  have k := mul_le_mul_of_nonneg_right T.h1 (sq_nonneg (p r))
  have k' := mul_le_mul_of_nonneg_right T.h1 (sq_nonneg (p s))
  refine le_of_sq_le_sq ?_ (by linarith [z.1])
  linarith [sq_nonneg (q s), sq_nonneg (p r)]

/-- **The mean thickness over the short square at `y` is at most `4` times the mean thickness over the long square at `y' ≥ y`** (written without division). -/
theorem average_le (H : Leg2 K ℓ a c w u m p q p' q') {y y' r₁ r₂ s₁ s₂ : ℝ} (ha : a ≤ y) (h : y ≤ y') (i₁ : r₁ ∈ Icc a c) (i₂ : r₂ ∈ Icc a c) (j₁ : s₁ ∈ Icc a c) (j₂ : s₂ ∈ Icc a c)
    (e₁ : r₁ - p r₁ = y) (e₂ : r₂ - p' r₂ = y) (f₁ : s₁ - p s₁ = y') (f₂ : s₂ - p' s₂ = y') :
    (s₂ - y') * (∫ z in y..r₁, (u z - m z)) ≤ 4 * (r₁ - y) * ∫ z in y'..s₂, (u z - m z) := by
  have T := H.T; have T' := H.T'
  have h0 := T.h0; have h1 := T.h1
  have mono := S_mono H ha h i₁ i₂ j₁ j₂ e₁ e₂ f₁ f₂
  obtain ⟨o1, lo1, -⟩ := S_between h0 h1 T.hw T.hu T'.hu T.F T'.F e₁ e₂ (H.o _ i₂)
  obtain ⟨o2, -, up2⟩ := S_between h0 h1 T.hw T.hu T'.hu T.F T'.F f₁ f₂ (H.o _ j₂)
  have sh := short_le T H.I i₁ j₁ ((foot_le T.h1 T.hw T.hu T.F).1 (by rw [e₁, f₁]; exact h)) (by rw [e₁]; exact ha)
  have p0 := (sizes h0 h1 T.hw T.F (T.hd r₁ i₁)).1
  have p0' := (sizes h0 h1 T.hw T.F (T.hd s₁ j₁)).1
  set A := ∫ z in y..r₁, (u z - m z) with hA
  set B := ∫ z in y'..s₂, (u z - m z) with hB
  have cu := slope_cont h0 T.hu; have cm := slope_cont h0 T'.hu
  have sb : Slope (1 / 4) fun z => u z - m z := fun s t => by
    have x := T.hu s t; have x' := T'.hu s t
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (s - t))
    rw [show u s - m s - (u t - m t) = (u s - u t) - (m s - m t) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have ib : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  have A0 : 0 ≤ A := intervalIntegral.integral_nonneg (by linarith) fun z hz => sub_nonneg.2 (H.o z ⟨ha.trans hz.1, hz.2.trans i₁.2⟩)
  have AB : A ≤ B := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = r₁ - y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s₂ - y' := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  rw [← hs, ← ht]
  rcases le_or_gt t (4 * s) with c1 | c1
  · calc t * A ≤ 4 * s * A := mul_le_mul_of_nonneg_right c1 A0
      _ ≤ 4 * s * B := mul_le_mul_of_nonneg_left AB (by linarith)
  · -- the long square is large: the strip is thick there
    obtain ⟨Q, L⟩ := locus_exists h0 h1 T.hw y
    obtain ⟨Q', L'⟩ := locus_exists h0 h1 T.hw y'
    obtain ⟨-, C1⟩ := cross h1 T.hw T.hu T'.hu T.F T'.F L e₁ e₂ (H.o _ i₂)
    have E1 := (L.fam h1 T.hw T.F e₁).1; have E2 := (L.fam h1 T.hw T'.F e₂).1
    have E3 := (L'.fam h1 T.hw T.F f₁).1; have E4 := (L'.fam h1 T.hw T'.F f₂).1
    have K8 : ∀ {f : ℝ → ℝ}, Slope K f → ∀ s t, s ≤ t → -(1 / 8 * (t - s)) ≤ f t - f s ∧ f t - f s ≤ 1 / 8 * (t - s) := fun hf s t h => by
      have := (hf t s).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      rw [abs_of_nonneg (sub_nonneg.2 h)] at this; exact abs_le.1 this
    -- lower bound for `B`
    obtain ⟨d, hd⟩ : ∃ d, d = s₂ - s₁ := ⟨_, rfl⟩
    have d1 : 2 / 3 * t ≤ d := by linarith
    have thick : 35 / 48 * d ≤ u s₁ - m s₁ := by
      have := (L'.fall h1 T.hw o2).1; have := (K8 T'.hu s₁ s₂ o2).1; linarith
    have B1 : 29 / 108 * t ^ 2 ≤ B := by
      have x1 := (abs_le.1 (int_half (by norm_num) sb o2).1).1
      have x2 : 0 ≤ ∫ z in y'..s₁, (u z - m z) := intervalIntegral.integral_nonneg (by linarith) fun z hz => sub_nonneg.2 (H.o z ⟨(ha.trans h).trans hz.1, hz.2.trans j₁.2⟩)
      have x3 := intervalIntegral.integral_add_adjacent_intervals (ib y' s₁) (ib s₁ s₂)
      rw [← hd] at x1
      have x4 := mul_le_mul_of_nonneg_right thick (show 0 ≤ d by linarith)
      have x5 := pow_le_pow_left₀ (show 0 ≤ 2 / 3 * t by linarith) d1 2
      linarith
    -- the thickness at `r₁`
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = u r₁ - m r₁ := ⟨_, rfl⟩
    have τ0 : 0 ≤ τ := by rw [hτ]; exact sub_nonneg.2 (H.o _ i₁)
    have A1 : A ≤ s * (τ + s / 8) := by
      have x1 := (abs_le.1 (int_half (by norm_num) sb (show y ≤ r₁ by linarith)).2).2
      rw [← hs, ← hτ] at x1; linarith
    have B2 : 24 / 61 * τ ^ 2 ≤ B := by
      have law := S_law h0 h1 T.hw T.hu T'.hu T.F T'.F L e₁ e₂ o1
      have sη := eta_slope h1 T.hw L
      have sh : Slope (61 / 48) fun z => eta w y Q z - m z := fun x x' => by
        have x1 := sη x x'; have x2 := T'.hu x x'
        have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - x'))
        rw [show eta w y Q x - m x - (eta w y Q x' - m x') = (eta w y Q x - eta w y Q x') - (m x - m x') by ring]
        exact (abs_sub _ _).trans (by linarith)
      have ih : ∀ s t : ℝ, IntervalIntegrable (fun z => eta w y Q z - m z) volume s t := fun s t => (slope_cont (by norm_num) sh).intervalIntegrable _ _
      have m1 : r₁ + 48 / 61 * τ ≤ r₂ := by
        have := (L.fall h1 T.hw o1).2; have := (K8 T'.hu r₁ r₂ o1).2; linarith
      have x1 := (abs_le.1 (int_half (by norm_num) sh (show r₁ ≤ r₁ + 48 / 61 * τ by linarith)).1).1
      have x2 : 0 ≤ ∫ z in (r₁ + 48 / 61 * τ)..r₂, (eta w y Q z - m z) := intervalIntegral.integral_nonneg m1 fun z hz => sub_nonneg.2 (C1 z ⟨by linarith [hz.1], hz.2⟩).1
      have x3 := intervalIntegral.integral_add_adjacent_intervals (ih r₁ (r₁ + 48 / 61 * τ)) (ih (r₁ + 48 / 61 * τ) r₂)
      rw [show r₁ + 48 / 61 * τ - r₁ = 48 / 61 * τ by ring, E1, ← hτ] at x1
      linarith
    have t0 : 0 < t := by linarith
    have fin : t * (τ + s / 8) ≤ 4 * B := by
      have y1 : t * s ≤ 1 / 4 * t ^ 2 := by nlinarith
      have y2 : t * τ ≤ 42 / 100 * t ^ 2 + 6 / 10 * τ ^ 2 := by nlinarith [sq_nonneg (t - 25 / 21 * τ), sq_nonneg τ]
      linarith
    calc t * A ≤ t * (s * (τ + s / 8)) := mul_le_mul_of_nonneg_left A1 t0.le
      _ = s * (t * (τ + s / 8)) := by ring
      _ ≤ s * (4 * B) := mul_le_mul_of_nonneg_left fin s0.le
      _ = 4 * s * B := by ring

/-! ## PART 5. The covering -/

/-- Steps from `y` to `st y`, with at least the density `ν` each: the whole interval up to one step. -/
lemma fill_ge {F st : ℝ → ℝ} {b c P ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν) (mF : MonotoneOn F (Icc b c)) (hs : ∀ y ∈ Icc b c, ε ≤ st y - y ∧ st y - y ≤ P) (hF : ∀ y ∈ Icc b c, ν * (st y - y) ≤ F (st y) - F y) (hbc : b ≤ c) :
    ν * (c - b - P) ≤ F c - F b := by
  have key : ∀ n : ℕ, ∀ y ∈ Icc b c, c - y ≤ n * ε → ν * (c - y - P) ≤ F c - F y := fun n => by
    induction n with
    | zero =>
      intro y hy h
      have e : y = c := le_antisymm hy.2 (by simp at h; linarith)
      have := hs y hy
      rw [e]; have := mul_nonneg hν (show 0 ≤ P by linarith); linarith
    | succ n ih =>
      intro y hy h
      obtain ⟨s1, s2⟩ := hs y hy
      rcases le_or_gt (st y) c with l | l
      · have := ih (st y) ⟨by linarith [hy.1], l⟩ (by push_cast at h; linarith)
        have := hF y hy; linarith
      · have := mF hy ⟨hbc, le_rfl⟩ hy.2
        have := mul_nonneg hν (show 0 ≤ P - (c - y) by linarith); linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((c - b) / ε)
  exact key n b ⟨le_rfl, hbc⟩ ((div_le_iff₀ hε).1 hn)

lemma fill_le {F st : ℝ → ℝ} {a b P ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ) (mF : MonotoneOn F (Icc a (b + P))) (hs : ∀ y ∈ Icc a b, ε ≤ st y - y ∧ st y - y ≤ P) (hF : ∀ y ∈ Icc a b, F (st y) - F y ≤ μ * (st y - y)) (hab : a ≤ b) :
    F b - F a ≤ μ * (b - a + P) := by
  have key : ∀ n : ℕ, ∀ y ∈ Icc a b, b - y ≤ n * ε → F b - F y ≤ μ * (b - y + P) := fun n => by
    induction n with
    | zero =>
      intro y hy h
      have e : y = b := le_antisymm hy.2 (by simp at h; linarith)
      have := hs y hy
      rw [e]; have := mul_nonneg hμ (show 0 ≤ P by linarith); linarith
    | succ n ih =>
      intro y hy h
      obtain ⟨s1, s2⟩ := hs y hy
      have k := hF y hy
      rcases le_or_gt (st y) b with l | l
      · have := ih (st y) ⟨by linarith [hy.1], l⟩ (by push_cast at h; linarith)
        linarith
      · have := mF ⟨hab, by linarith⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ l.le
        have := mul_nonneg hμ (show 0 ≤ (b - y) + (P - (st y - y)) by linarith [hy.2]); linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / ε)
  exact key n a ⟨le_rfl, hab⟩ ((div_le_iff₀ hε).1 hn)

/-- The strip `[x, y]`: area between the legs. -/
noncomputable def area (u m : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ z in x..y, (u z - m z)

/-- **The covering.** `area[β, γ] ≥ (1/4)·(γ - β - P)/(β - α + P)·area[α, β]` with `P = (64/63)ℓ`, for all `a ≤ α ≤ β ≤ γ ≤ c - P`. -/
theorem covering (H : Leg2 K ℓ a c w u m p q p' q') {α β γ : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγ : γ + 64 / 63 * ℓ ≤ c) :
    (γ - β - 64 / 63 * ℓ) / (4 * (β - α + 64 / 63 * ℓ)) * area u m α β ≤ area u m β γ := by
  have T := H.T; have T' := H.T'
  have h0 := T.h0; have h1 := T.h1; have l0 := T.l0
  obtain ⟨P, hP⟩ : ∃ P, P = 64 / 63 * ℓ := ⟨_, rfl⟩
  rw [← hP] at hγ ⊢
  have P0 : 0 < P := by rw [hP]; linarith
  have cu := slope_cont h0 T.hu; have cm := slope_cont h0 T'.hu
  have ib : ∀ s t : ℝ, IntervalIntegrable (fun z => u z - m z) volume s t := fun s t => (cu.sub cm).intervalIntegrable _ _
  have r1 : ∀ y, ∃ r, y ∈ Icc a γ → r ∈ Icc a c ∧ r - p r = y := fun y => by
    by_cases hy : y ∈ Icc a γ
    · obtain ⟨r, hr, e⟩ := T.place hy.1 (by linarith [hy.2]); exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  have r2 : ∀ y, ∃ r, y ∈ Icc a γ → r ∈ Icc a c ∧ r - p' r = y := fun y => by
    by_cases hy : y ∈ Icc a γ
    · obtain ⟨r, hr, e⟩ := T'.place hy.1 (by linarith [hy.2]); exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose R hR using r1
  choose R' hR' using r2
  have ac : a ≤ c := by linarith
  -- a lower bound for the short squares
  obtain ⟨x₀, hx₀, mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ac) (p_cont h1 T.hw T.hu T.F).continuousOn
  have ε0 := (sizes h0 h1 T.hw T.F (T.hd x₀ hx₀)).1
  have stp : ∀ y ∈ Icc a γ, p x₀ ≤ R y - y ∧ R y - y ≤ P ∧ R y ≤ R' y ∧ R' y - y ≤ P := fun y hy => by
    obtain ⟨i, e⟩ := hR y hy; obtain ⟨i', e'⟩ := hR' y hy
    have m1 : p x₀ ≤ p (R y) := mn i
    have z := sizes h0 h1 T.hw T.F (T.hd _ i); have z' := sizes h0 h1 T'.hw T'.F (T'.hd _ i')
    exact ⟨by linarith, by linarith [z.2.2.1], (S_between h0 h1 T.hw T.hu T'.hu T.F T'.F e e' (H.o _ i')).1, by linarith [z'.2.2.1]⟩
  let F : ℝ → ℝ := fun y => ∫ z in α..y, (u z - m z)
  have dF : ∀ s t, F t - F s = ∫ z in s..t, (u z - m z) := fun s t => intervalIntegral.integral_interval_sub_left (ib _ _) (ib _ _)
  have mF : MonotoneOn F (Icc a c) := fun s hs t ht h => by
    have := dF s t
    have := intervalIntegral.integral_nonneg (μ := volume) h fun z hz => sub_nonneg.2 (H.o z ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩)
    linarith
  -- the largest mean thickness over a short square in `[α, β]`
  let X : Set ℝ := (fun y => (F (R y) - F y) / (R y - y)) '' Icc α β
  have bX : BddAbove X := by
    refine ⟨ℓ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have iy : y ∈ Icc a γ := ⟨hα.trans hy.1, hy.2.trans hβγ⟩
    have s := stp y iy
    show (F (R y) - F y) / (R y - y) ≤ ℓ
    rw [div_le_iff₀ (by linarith), dF]
    have := intervalIntegral.integral_mono_on (show y ≤ R y by linarith) (ib _ _) (intervalIntegrable_const (c := ℓ)) fun z hz => by
      have iz : z ∈ Icc a c := ⟨iy.1.trans hz.1, hz.2.trans (hR y iy).1.2⟩
      have := T.hd z iz; have := T'.hd z iz; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = sSup X := ⟨_, rfl⟩
  have nonn : ∀ y ∈ Icc α β, 0 ≤ (F (R y) - F y) / (R y - y) := fun y hy => by
    have iy : y ∈ Icc a γ := ⟨hα.trans hy.1, hy.2.trans hβγ⟩
    have s := stp y iy
    exact div_nonneg (sub_nonneg.2 (mF ⟨iy.1, by linarith [iy.2]⟩ (hR y iy).1 (by linarith))) (by linarith)
  have μ0 : 0 ≤ μ := by rw [hμ]; exact (nonn α ⟨le_rfl, hαβ⟩).trans (le_csSup bX (mem_image_of_mem _ ⟨le_rfl, hαβ⟩))
  have up := fill_le (F := F) (st := R) (P := P) (μ := μ) ε0 μ0 (mF.mono (Icc_subset_Icc hα (by linarith))) (fun y hy => ⟨(stp y ⟨hα.trans hy.1, hy.2.trans hβγ⟩).1, (stp y ⟨hα.trans hy.1, hy.2.trans hβγ⟩).2.1⟩)
    (fun y hy => by
      have s := stp y ⟨hα.trans hy.1, hy.2.trans hβγ⟩
      have : (F (R y) - F y) / (R y - y) ≤ μ := by rw [hμ]; exact le_csSup bX (mem_image_of_mem _ hy)
      rwa [div_le_iff₀ (by linarith)] at this) hαβ
  have dn := fill_ge (F := F) (st := R') (P := P) (ν := μ / 4) ε0 (by linarith) (mF.mono (Icc_subset_Icc (hα.trans hαβ) (by linarith))) (fun y hy => by
      have s := stp y ⟨(hα.trans hαβ).trans hy.1, hy.2⟩; exact ⟨by linarith, s.2.2.2⟩)
    (fun y' hy' => by
      have iy' : y' ∈ Icc a γ := ⟨(hα.trans hαβ).trans hy'.1, hy'.2⟩
      have s' := stp y' iy'
      have pos : 0 < R' y' - y' := by linarith
      have : μ ≤ 4 * (F (R' y') - F y') / (R' y' - y') := by
        rw [hμ]
        refine csSup_le ((nonempty_Icc.2 hαβ).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have iy : y ∈ Icc a γ := ⟨hα.trans hy.1, hy.2.trans hβγ⟩
        have s := stp y iy
        have av := average_le H iy.1 (hy.2.trans hy'.1) (hR y iy).1 (hR' y iy).1 (hR y' iy').1 (hR' y' iy').1 (hR y iy).2 (hR' y iy).2 (hR y' iy').2 (hR' y' iy').2
        rw [← dF, ← dF] at av
        show (F (R y) - F y) / (R y - y) ≤ _
        rw [div_le_div_iff₀ (by linarith) pos]; linarith
      rw [le_div_iff₀ pos] at this; linarith) hβγ
  have q0 : 0 < β - α + P := by linarith
  have e1 : area u m α β = F β - F α := (dF α β).symm
  have e2 : area u m β γ = F γ - F β := (dF β γ).symm
  rw [e1, e2, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  rcases le_or_gt (γ - β - P) 0 with n | n
  · have a1 := mF ⟨hα, by linarith⟩ ⟨hα.trans hαβ, by linarith⟩ hαβ
    have a2 := mF ⟨hα.trans hαβ, by linarith⟩ ⟨by linarith, by linarith⟩ hβγ
    have x1 := mul_nonneg (neg_nonneg.2 n) (sub_nonneg.2 a1)
    have x2 := mul_nonneg (sub_nonneg.2 a2) (show 0 ≤ 4 * (β - α + P) by linarith)
    linarith
  · have x1 := mul_le_mul_of_nonneg_left up n.le
    have x2 := mul_le_mul_of_nonneg_right dn (show 0 ≤ 4 * (β - α + P) by linarith)
    linarith

end Gap.ParW650
