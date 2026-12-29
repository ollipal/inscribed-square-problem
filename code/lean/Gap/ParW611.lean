import Gap.ParW610

/-!
# ParW611: mixed signs: the zero sets are lines

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639). Compare Lemmas 7.2 and 7.3.

**In plain words.** `g j x = F_j(x + w) - F_j(x)` for one fixed `w`. The property (★) ties the three signs together: if `x₀ = ½(x₁ + x₃)`, then `g₁(x₁) ≥ 0`, `g₃(x₃) ≥ 0`, `g₀(x₀) ≤ 0` never happens with two of them `≠ 0`, nor the same with all signs reversed. If `g₀` and `g₁` take both signs near `0`, then `g₀ ≥ 0` on one side of a line and `g₀ ≤ 0` on the other.

* `Star g₀ g₁ g₃ R`: (★) for `|x₁|, |x₃| < R`.
* **`lemma5`**: with `R = 2η`: mixed on `|x| < δ`, `18δ ≤ R`; conclusion on `|x| < R/4 = η/2`.

**The proof.** Pairs of zeros at small distance are enough (`small_steps`); their directions converge, and one glides along the limit direction.
**Used:** `g₀, g₁, g₃` continuous; none of them is `0` on an open subset of the disc (for all three). Nothing else on the labels.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW611

open Set Filter Topology Metric Complex
open Gap.ParW610
open scoped RealInnerProductSpace

/-- The sign pattern that is excluded: all `≥ 0`, at least two `> 0`. -/
def Bad (p q r : ℝ) : Prop := 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ (0 < p ∧ 0 < q ∨ 0 < p ∧ 0 < r ∨ 0 < q ∧ 0 < r)

/-- (★) for one translation. -/
def Star (g₀ g₁ g₃ : ℂ → ℝ) (R : ℝ) : Prop := ∀ x y : ℂ, ‖x‖ < R → ‖y‖ < R →
  ¬ Bad (g₁ x) (g₃ y) (-g₀ ((1 / 2 : ℝ) • (x + y))) ∧ ¬ Bad (-g₁ x) (-g₃ y) (g₀ ((1 / 2 : ℝ) • (x + y)))

/-- `g` vanishes on no open subset of the disc. -/
def NoZ (g : ℂ → ℝ) (R : ℝ) : Prop := ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ ball 0 R → ∃ x ∈ V, g x ≠ 0

/-- The open set where `g ≥ 0` nearby. -/
def P (g : ℂ → ℝ) : Set ℂ := interior {x | 0 ≤ g x}

lemma oP (g : ℂ → ℝ) : IsOpen (P g) := isOpen_interior
lemma P_nonneg {g : ℂ → ℝ} {x : ℂ} (h : x ∈ P g) : 0 ≤ g x := interior_subset (s := {x | 0 ≤ g x}) h
lemma P_of_pos {g : ℂ → ℝ} (hg : Continuous g) {x : ℂ} (h : 0 < g x) : x ∈ P g :=
  mem_interior.2 ⟨{x | 0 < g x}, fun x (h : 0 < g x) => (h.le : 0 ≤ g x), isOpen_lt continuous_const hg, h⟩

lemma ng {g : ℂ → ℝ} {x : ℂ} (h : g x = 0) : (-g) x = 0 := by rw [Pi.neg_apply, h, neg_zero]

lemma NoZ.neg {g : ℂ → ℝ} {R : ℝ} (h : NoZ g R) : NoZ (-g) R := fun V a b c => by
  obtain ⟨x, h1, h2⟩ := h V a b c; exact ⟨x, h1, by simpa using h2⟩

lemma Star.neg {g₀ g₁ g₃ : ℂ → ℝ} {R : ℝ} (h : Star g₀ g₁ g₃ R) : Star (-g₀) (-g₁) (-g₃) R := fun x y hx hy => by
  have := h x y hx hy
  exact ⟨by simpa using this.2, by simpa using this.1⟩

lemma dis {g : ℂ → ℝ} {R : ℝ} (h : NoZ g R) {x : ℂ} (hx : ‖x‖ < R) (h1 : x ∈ P g) (h2 : x ∈ P (-g)) : False := by
  obtain ⟨y, hy, hy'⟩ := h (P g ∩ P (-g) ∩ ball 0 R) (((oP _).inter (oP _)).inter isOpen_ball) ⟨x, ⟨h1, h2⟩, by simpa using hx⟩ inter_subset_right
  have a := P_nonneg hy.1.1
  have b := P_nonneg hy.1.2
  simp at b
  exact hy' (le_antisymm b a)

/-- **Transfer.** If `f > 0` at `y` forces `g ≥ 0` at `φ y`, then `φ` carries `P f` into `P g`. -/
lemma tr {f g : ℂ → ℝ} (_hf : Continuous f) (hg : Continuous g) {R : ℝ} (hZ : NoZ f R) {φ ψ : ℂ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (e : ∀ x, φ (ψ x) = x) (e' : ∀ x, ψ (φ x) = x) {W : Set ℂ} (oW : IsOpen W) (WR : W ⊆ ball 0 R) (H : ∀ y ∈ W, 0 < f y → 0 ≤ g (φ y))
    {y : ℂ} (yW : y ∈ W) (hy : y ∈ P f) : φ y ∈ P g := by
  have key : ∀ z ∈ W ∩ P f, 0 ≤ g (φ z) := fun z hz => by
    by_contra! hc
    obtain ⟨x, hx, hx'⟩ := hZ (W ∩ P f ∩ {z | g (φ z) < 0}) ((oW.inter (oP f)).inter (isOpen_lt (hg.comp hφ) continuous_const)) ⟨z, hz, hc⟩
      fun x hx => WR hx.1.1
    have := H x hx.1.1 (lt_of_le_of_ne (P_nonneg hx.1.2) hx'.symm)
    have h2 : g (φ x) < 0 := hx.2
    linarith
  refine mem_interior.2 ⟨ψ ⁻¹' (W ∩ P f), fun x hx => ?_, (oW.inter (oP f)).preimage hψ, ?_⟩
  · have := key _ hx; rwa [e] at this
  · rw [mem_preimage, e']; exact ⟨yW, hy⟩

section
variable {g₀ g₁ g₃ : ℂ → ℝ} {R : ℝ}

lemma half (x y : ℂ) : (1 / 2 : ℝ) • (x + y) = (x + y) / 2 := by rw [real_smul]; push_cast; ring

/-- At a zero of `g₀`: reflection carries `A₃` into `N₁`. -/
lemma r31 (c1 : Continuous g₁) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z3 : NoZ g₃ R) {z y : ℂ} (hz : g₀ z = 0) (hy : ‖y‖ < R)
    (hy' : ‖2 * z - y‖ < R) (h : y ∈ P g₃) : 2 * z - y ∈ P (-g₁) := by
  refine tr c3 c1.neg z3 (φ := fun y => 2 * z - y) (ψ := fun y => 2 * z - y) (by fun_prop) (by fun_prop) (by simp) (by simp)
    (W := ball 0 R ∩ {y | ‖2 * z - y‖ < R}) (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left (fun y hy h => ?_)
    ⟨by simpa using hy, hy'⟩ h
  have := (S (2 * z - y) y hy.2 (by simpa using hy.1)).1
  rw [half, show (2 * z - y + y) / 2 = z by ring, hz] at this
  by_contra! hc
  have hc' : 0 < g₁ (2 * z - y) := by simpa using hc
  exact this ⟨hc'.le, h.le, by simp, .inl ⟨hc', h⟩⟩

/-- At a zero of `g₀`: reflection carries `A₁` into `N₃`. -/
lemma r13 (c1 : Continuous g₁) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z1 : NoZ g₁ R) {z y : ℂ} (hz : g₀ z = 0) (hy : ‖y‖ < R)
    (hy' : ‖2 * z - y‖ < R) (h : y ∈ P g₁) : 2 * z - y ∈ P (-g₃) := by
  refine tr c1 c3.neg z1 (φ := fun y => 2 * z - y) (ψ := fun y => 2 * z - y) (by fun_prop) (by fun_prop) (by simp) (by simp)
    (W := ball 0 R ∩ {y | ‖2 * z - y‖ < R}) (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left (fun y hy h => ?_)
    ⟨by simpa using hy, hy'⟩ h
  have := (S y (2 * z - y) (by simpa using hy.1) hy.2).1
  rw [half, show (y + (2 * z - y)) / 2 = z by ring, hz] at this
  by_contra! hc
  have hc' : 0 < g₃ (2 * z - y) := by simpa using hc
  exact this ⟨h.le, hc'.le, by simp, .inl ⟨h, hc'⟩⟩

/-- At a zero of `g₁`: `A₃` goes to `A₀`. -/
lemma r30 (c0 : Continuous g₀) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z3 : NoZ g₃ R) {z y : ℂ} (hz : g₁ z = 0) (zR : ‖z‖ < R) (hy : ‖y‖ < R)
    (h : y ∈ P g₃) : (z + y) / 2 ∈ P g₀ := by
  refine tr c3 c0 z3 (φ := fun y => (z + y) / 2) (ψ := fun y => 2 * y - z) (by fun_prop) (by fun_prop) (fun x => by ring) (fun x => by ring)
    (W := ball 0 R) isOpen_ball subset_rfl (fun y hy h => ?_) (by simpa using hy) h
  have := (S z y zR (by simpa using hy)).1
  rw [half, hz] at this
  by_contra! hc
  exact this ⟨le_rfl, h.le, by linarith, .inr (.inr ⟨h, by linarith⟩)⟩

/-- At a zero of `g₁`: `A₀` goes to `A₃`. -/
lemma r03 (c0 : Continuous g₀) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z0 : NoZ g₀ R) {z y : ℂ} (hz : g₁ z = 0) (zR : ‖z‖ < R) (hy : ‖y‖ < R)
    (hy' : ‖2 * y - z‖ < R) (h : y ∈ P g₀) : 2 * y - z ∈ P g₃ := by
  refine tr c0 c3 z0 (φ := fun y => 2 * y - z) (ψ := fun y => (z + y) / 2) (by fun_prop) (by fun_prop) (fun x => by ring) (fun x => by ring)
    (W := ball 0 R ∩ {y | ‖2 * y - z‖ < R}) (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left (fun y hy h => ?_)
    ⟨by simpa using hy, hy'⟩ h
  have := (S z (2 * y - z) zR hy.2).2
  rw [half, hz, show (z + (2 * y - z)) / 2 = y by ring] at this
  by_contra! hc
  exact this ⟨by simp, by linarith, h.le, .inr (.inr ⟨by linarith, h⟩)⟩

end

section
variable {g₀ g₁ g₃ : ℂ → ℝ} {R δ : ℝ}

/-- `A₃` is invariant under `2(z' - z)`, `z, z'` zeros of `g₀`. -/
lemma per (c1 : Continuous g₁) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z1 : NoZ g₁ R) (z3 : NoZ g₃ R) {z z' : ℂ} (hz : g₀ z = 0) (hz' : g₀ z' = 0)
    (zd : ‖z‖ < δ) {y : ℂ} (hy : ‖y‖ < R - 2 * δ) (hy' : ‖y + 2 * (z' - z)‖ < R) (h : y ∈ P g₃) : y + 2 * (z' - z) ∈ P g₃ := by
  have d0 := norm_nonneg z
  have n1 : ‖2 * z - y‖ < R := by
    have := norm_sub_le (2 * z) y
    rw [norm_mul] at this; norm_num at this; linarith
  have h1 := r31 c1 c3 S z3 hz (by linarith) n1 h
  have h2 := r13 c1.neg c3.neg S.neg z1.neg (z := z') (y := 2 * z - y) (ng hz') n1 (by convert hy' using 2; ring) h1
  rw [neg_neg] at h2
  convert h2 using 1; ring

/-- `A₃` is invariant along the limit direction. -/
lemma inv3 (c1 : Continuous g₁) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z1 : NoZ g₁ R) (z3 : NoZ g₃ R) {z z' : ℕ → ℂ}
    (hz : ∀ k, ‖z k‖ < δ ∧ g₀ (z k) = 0 ∧ g₀ (z' k) = 0 ∧ z k ≠ z' k) (hl : Tendsto (fun k => z' k - z k) atTop (𝓝 0)) {h : ℂ}
    (hd : Tendsto (fun k => (‖2 * (z' k - z k)‖⁻¹ : ℝ) • (2 * (z' k - z k))) atTop (𝓝 h)) {x : ℂ} {τ : ℝ} (t0 : 0 ≤ τ)
    (hx : ‖x‖ < R - 2 * δ) (hy : ‖x + τ • h‖ < R - 2 * δ) (xA : x ∈ P g₃) : x + τ • h ∈ P g₃ := by
  have d0 : 0 < δ := (norm_nonneg _).trans_lt (hz 0).1
  refine glide_set (U := ball 0 (R - 2 * δ)) (v := fun k => 2 * (z' k - z k)) isOpen_ball (convex_ball _ _)
    (fun k => mul_ne_zero two_ne_zero (sub_ne_zero.2 (hz k).2.2.2.symm)) (by simpa using hl.const_mul 2) hd t0 (by simpa using hx) (by simpa using hy)
    (oP _) (Eventually.of_forall fun k y hy hy' yA => ?_) xA
  exact per c1 c3 S z1 z3 (hz k).2.1 (hz k).2.2.1 (hz k).1 (by simpa using hy) (by have : ‖y + 2 * (z' k - z k)‖ < R - 2 * δ := by simpa using hy'
                                                                                   linarith) yA

/-- `A₁` is invariant along the limit direction. -/
lemma inv1 (c1 : Continuous g₁) (c3 : Continuous g₃) (S : Star g₀ g₁ g₃ R) (z1 : NoZ g₁ R) (z3 : NoZ g₃ R) {z z' : ℕ → ℂ}
    (hz : ∀ k, ‖z k‖ < δ ∧ g₀ (z k) = 0 ∧ g₀ (z' k) = 0 ∧ z k ≠ z' k) (hl : Tendsto (fun k => z' k - z k) atTop (𝓝 0)) {h : ℂ}
    (hd : Tendsto (fun k => (‖2 * (z' k - z k)‖⁻¹ : ℝ) • (2 * (z' k - z k))) atTop (𝓝 h)) {x : ℂ} {τ : ℝ} (t0 : 0 ≤ τ)
    (hx : ‖x‖ < R - 4 * δ) (hy : ‖x - τ • h‖ < R - 4 * δ) (xA : x ∈ P g₁) : x - τ • h ∈ P g₁ := by
  have d0 : 0 < δ := (norm_nonneg _).trans_lt (hz 0).1
  have b : ∀ y : ℂ, ‖y‖ < R - 4 * δ → ‖2 * z 0 - y‖ < R - 2 * δ := fun y hy => by
    have := norm_sub_le (2 * z 0) y
    rw [norm_mul] at this; norm_num at this; linarith [(hz 0).1]
  have h1 := r13 c1 c3 S z1 (hz 0).2.1 (by linarith) (by linarith [b x hx]) xA
  have e : 2 * z 0 - x + τ • h = 2 * z 0 - (x - τ • h) := by abel
  have h2 := inv3 (g₀ := -g₀) c1.neg c3.neg S.neg z1.neg z3.neg (fun k => ⟨(hz k).1, ng (hz k).2.1, ng (hz k).2.2.1, (hz k).2.2.2⟩) hl hd t0
    (b x hx) (e ▸ b _ hy) h1
  rw [e] at h2
  have h3 := r31 c1.neg c3.neg S.neg z3.neg (z := z 0) (ng (hz 0).2.1) (by linarith [b _ hy]) (by rw [sub_sub_cancel]; linarith) h2
  rwa [neg_neg, sub_sub_cancel] at h3

/-- The last step: `A₁`, `N₁` half discs ⟹ `A₀`, `N₀` half discs. -/
lemma fin (c0 : Continuous g₀) (c1 : Continuous g₁) (c3 : Continuous g₃) (dR : 18 * δ ≤ R) (S : Star g₀ g₁ g₃ R) (z1 : NoZ g₁ R) (z3 : NoZ g₃ R)
    {n z : ℂ} (hn : ‖n‖ = 1) (zd : ‖z‖ < δ) (hz : g₀ z = 0) {u : ℝ} (ud : |u| ≤ δ) (hu : g₁ (u • n) = 0)
    (Ha : ∀ x, ‖x‖ < R - 6 * δ → u < ⟪x, n⟫ → x ∈ P g₁) (Hb : ∀ x, ‖x‖ < R - 6 * δ → ⟪x, n⟫ < u → x ∈ P (-g₁)) :
    ∀ x, ‖x‖ < R / 4 → (⟪z, n⟫ ≤ ⟪x, n⟫ → 0 ≤ g₀ x) ∧ (⟪x, n⟫ ≤ ⟪z, n⟫ → g₀ x ≤ 0) := by
  have d0 := (norm_nonneg z).trans_lt zd
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have nu : ‖u • n‖ = |u| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have n2 : ∀ y : ℂ, ‖(2 : ℂ) * y‖ = 2 * ‖y‖ := fun y => by rw [norm_mul]; norm_num
  have st : ∀ x : ℂ, ‖x‖ < R / 4 → (⟪z, n⟫ < ⟪x, n⟫ → 0 ≤ g₀ x) ∧ (⟪x, n⟫ < ⟪z, n⟫ → g₀ x ≤ 0) := fun x hx => by
    have b1 : ‖u • n + 2 * (z - x)‖ < R - 6 * δ := by
      have := norm_add_le (u • n) (2 * (z - x))
      rw [n2, nu] at this
      linarith [norm_sub_le z x]
    have b2 : ‖2 * z - (u • n + 2 * (z - x))‖ < R := by
      have := norm_sub_le (2 * z) (u • n + 2 * (z - x))
      rw [n2] at this; linarith
    have lev : ⟪u • n + 2 * (z - x), n⟫ = u + 2 * (⟪z, n⟫ - ⟪x, n⟫) := by
      have : (2 : ℂ) * (z - x) = (2 : ℝ) • (z - x) := by rw [real_smul]; norm_num
      rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, hnn, mul_one]
    have e : (u • n + (2 * z - (u • n + 2 * (z - x)))) / 2 = x := by ring
    constructor
    · intro h
      have h1 := Hb _ b1 (by rw [lev]; linarith)
      have h2 := r13 c1.neg c3.neg S.neg z1.neg (z := z) (ng hz) (by linarith) b2 h1
      rw [neg_neg] at h2
      have h3 := r30 c0 c3 S z3 hu (by rw [nu]; linarith) b2 h2
      rw [e] at h3
      exact P_nonneg h3
    · intro h
      have h1 := Ha _ b1 (by rw [lev]; linarith)
      have h2 := r13 c1 c3 S z1 hz (by linarith) b2 h1
      have h3 := r30 c0.neg c3.neg S.neg z3.neg (z := u • n) (ng hu) (by rw [nu]; linarith) b2 h2
      rw [e] at h3
      simpa using P_nonneg h3
  -- the line itself, by continuity
  have lim : ∀ x : ℂ, ∀ σ : ℝ, Tendsto (fun s : ℝ => x + (s * σ) • n) (𝓝[>] 0) (𝓝 x) := fun x σ => by
    have : Continuous fun s : ℝ => x + (s * σ) • n := by fun_prop
    exact (this.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have lv : ∀ (x : ℂ) (s : ℝ), ⟪x + s • n, n⟫ = ⟪x, n⟫ + s := fun x s => by rw [inner_add_left, real_inner_smul_left, hnn, mul_one]
  intro x hx
  have nb : ∀ σ : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ‖x + (s * σ) • n‖ < R / 4 := fun σ => (lim x σ).norm.eventually (gt_mem_nhds hx)
  constructor
  · intro h
    refine ge_of_tendsto ((c0.tendsto x).comp (lim x 1)) ?_
    filter_upwards [nb 1, self_mem_nhdsWithin] with s h1 h2
    exact (st _ h1).1 (by rw [lv]; have : 0 < s := h2; linarith)
  · intro h
    refine le_of_tendsto ((c0.tendsto x).comp (lim x (-1))) ?_
    filter_upwards [nb (-1), self_mem_nhdsWithin] with s h1 h2
    exact (st _ h1).2 (by rw [lv]; have : 0 < s := h2; linarith)

end

/-- **Mixed signs**: `g₀ ≥ 0` on one side of a line and `g₀ ≤ 0` on the other. -/
theorem lemma5 {g₀ g₁ g₃ : ℂ → ℝ} {R δ : ℝ} (c0 : Continuous g₀) (c1 : Continuous g₁) (c3 : Continuous g₃) (dR : 18 * δ ≤ R) (S : Star g₀ g₁ g₃ R)
    (z0 : NoZ g₀ R) (z1 : NoZ g₁ R) (z3 : NoZ g₃ R) {p₀ q₀ p₁ q₁ : ℂ} (hp₀ : ‖p₀‖ < δ) (hq₀ : ‖q₀‖ < δ) (gp₀ : 0 < g₀ p₀) (gq₀ : g₀ q₀ < 0)
    (hp₁ : ‖p₁‖ < δ) (hq₁ : ‖q₁‖ < δ) (gp₁ : 0 < g₁ p₁) (gq₁ : g₁ q₁ < 0) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ∃ u : ℝ, ∀ x, ‖x‖ < R / 4 → (u ≤ ⟪x, n⟫ → 0 ≤ g₀ x) ∧ (⟪x, n⟫ ≤ u → g₀ x ≤ 0) := by
  have d0 : 0 < δ := (norm_nonneg _).trans_lt hp₀
  obtain ⟨w, w', hw, wl⟩ := small_steps c0 hp₀ hq₀ gp₀ gq₀
  obtain ⟨h, h1, φ, φm, hφ⟩ := dir_sub (v := fun k => 2 * (w k - w' k)) fun k => mul_ne_zero two_ne_zero (sub_ne_zero.2 (hw k).2.2.2.2)
  have wl' : Tendsto (fun k => w (φ k) - w' (φ k)) atTop (𝓝 0) := wl.comp φm.tendsto_atTop
  have hφ' : Tendsto (fun k => (‖2 * (w' (φ k) - w (φ k))‖⁻¹ : ℝ) • (2 * (w' (φ k) - w (φ k)))) atTop (𝓝 (-h)) := by
    refine hφ.neg.congr fun k => ?_
    rw [← smul_neg]
    have : 2 * (w' (φ k) - w (φ k)) = -(2 * (w (φ k) - w' (φ k))) := by ring
    rw [this, norm_neg]
  have H1 := fun k => (⟨(hw (φ k)).2.1, (hw (φ k)).2.2.2.1, (hw (φ k)).2.2.1, (hw (φ k)).2.2.2.2.symm⟩ :
    ‖w' (φ k)‖ < δ ∧ g₀ (w' (φ k)) = 0 ∧ g₀ (w (φ k)) = 0 ∧ w' (φ k) ≠ w (φ k))
  have H2 := fun k => (⟨(hw (φ k)).1, (hw (φ k)).2.2.1, (hw (φ k)).2.2.2.1, (hw (φ k)).2.2.2.2⟩ :
    ‖w (φ k)‖ < δ ∧ g₀ (w (φ k)) = 0 ∧ g₀ (w' (φ k)) = 0 ∧ w (φ k) ≠ w' (φ k))
  have wl2 : Tendsto (fun k => w' (φ k) - w (φ k)) atTop (𝓝 0) := by simpa using wl'.neg
  -- invariance of `A₁`, `N₁` along `h`, both ways
  have I1 : ∀ (x : ℂ) (τ : ℝ), ‖x‖ < R - 4 * δ → ‖x + τ • h‖ < R - 4 * δ → x ∈ P g₁ → x + τ • h ∈ P g₁ := fun x τ hx hy xA => by
    rcases le_total 0 τ with t | t
    · have e : x - τ • -h = x + τ • h := by rw [smul_neg, sub_neg_eq_add]
      have := inv1 c1 c3 S z1 z3 H2 wl2 hφ' t hx (e ▸ hy) xA
      rwa [e] at this
    · have e : x - (-τ) • h = x + τ • h := by rw [neg_smul, sub_neg_eq_add]
      have := inv1 c1 c3 S z1 z3 H1 wl' hφ (neg_nonneg.2 t) hx (e ▸ hy) xA
      rwa [e] at this
  have I2 : ∀ (x : ℂ) (τ : ℝ), ‖x‖ < R - 4 * δ → ‖x + τ • h‖ < R - 4 * δ → x ∈ P (-g₁) → x + τ • h ∈ P (-g₁) := fun x τ hx hy xA => by
    rcases le_total 0 τ with t | t
    · have e : x - τ • -h = x + τ • h := by rw [smul_neg, sub_neg_eq_add]
      have := inv1 (g₀ := -g₀) c1.neg c3.neg S.neg z1.neg z3.neg (fun k => ⟨(H2 k).1, ng (H2 k).2.1, ng (H2 k).2.2.1, (H2 k).2.2.2⟩) wl2 hφ' t hx (e ▸ hy) xA
      rwa [e] at this
    · have e : x - (-τ) • h = x + τ • h := by rw [neg_smul, sub_neg_eq_add]
      have := inv1 (g₀ := -g₀) c1.neg c3.neg S.neg z1.neg z3.neg (fun k => ⟨(H1 k).1, ng (H1 k).2.1, ng (H1 k).2.2.1, (H1 k).2.2.2⟩) wl' hφ (neg_nonneg.2 t) hx (e ▸ hy) xA
      rwa [e] at this
  -- coordinates
  let n : ℂ := I * h
  have hn : ‖n‖ = 1 := by simp [n, h1]
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have dec : ∀ x : ℂ, x = ⟪x, n⟫ • n + ⟪x, h⟫ • h := fun x => by
    have hh : h.re * h.re + h.im * h.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, h1]; norm_num
    apply Complex.ext
    · simp [n, Complex.inner]; linear_combination (-x.re) * hh
    · simp [n, Complex.inner]; linear_combination (-x.im) * hh
  have dec' : ∀ x : ℂ, ⟪x, n⟫ • n + ⟪x, h⟫ • h = x := fun x => (dec x).symm
  have dec2 : ∀ x : ℂ, x + (-⟪x, h⟫) • h = ⟪x, n⟫ • n := fun x => by nth_rw 1 [dec x]; rw [neg_smul]; abel
  have nn : ∀ s : ℝ, ‖s • n‖ = |s| := fun s => by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have cs : ∀ x : ℂ, |⟪x, n⟫| ≤ ‖x‖ := fun x => by simpa [hn] using abs_real_inner_le_norm x n
  let a : Set ℝ := {s | s • n ∈ P g₁}
  let b : Set ℝ := {s | s • n ∈ P (-g₁)}
  have cl : Continuous fun s : ℝ => s • n := by fun_prop
  have D : ∀ {s : ℝ}, |s| < R → s ∈ a → s ∈ b → False := fun hs h1 h2 => dis z1 (by rw [nn]; exact hs) h1 h2
  let J : Set ℝ := Ioo (-(R - 6 * δ)) (R - 6 * δ)
  have mJ : ∀ {s : ℝ}, s ∈ J ↔ |s| < R - 6 * δ := fun {s} => by rw [abs_lt]; rfl
  have zero : ∀ s : ℝ, s ∉ a → s ∉ b → g₁ (s • n) = 0 := fun s ha hb => by
    refine le_antisymm (not_lt.1 fun h => ha (P_of_pos c1 h)) (not_lt.1 fun h => hb (P_of_pos c1.neg (by simpa using h)))
  set z := w (φ 0) with hzdef
  have zd : ‖z‖ < δ := (H2 0).1
  have hz : g₀ z = 0 := (H2 0).2.1
  have n2 : ∀ y : ℂ, ‖(2 : ℂ) * y‖ = 2 * ‖y‖ := fun y => by rw [norm_mul]; norm_num
  have key : ∀ {G₀ G₁ G₃ : ℂ → ℝ}, Continuous G₀ → Continuous G₁ → Continuous G₃ → Star G₀ G₁ G₃ R → NoZ G₀ R → NoZ G₁ R → NoZ G₃ R → G₀ z = 0 →
      ∀ r s t : ℝ, |r| < R - 6 * δ → |s| < R - 6 * δ → |r + t| < R - 6 * δ → |s + t| < R - 6 * δ → |t| < δ → G₁ (r • n) = 0 → G₁ (s • n) = 0 →
        (r + t) • n ∈ P G₁ → (s + t) • n ∈ P G₁ := by
    intro G₀ G₁ G₃ C0 C1 C3 S Z0 Z1 Z3 hz r s t hr hs hrt hst ht gr gs h
    have b1 : ∀ l : ℝ, |l| < R - 6 * δ → ‖2 * z - l • n‖ < R := fun l hl => by
      have := norm_sub_le (2 * z) (l • n); rw [n2, nn] at this; linarith
    have k1 := r13 C1 C3 S Z1 hz (by rw [nn]; linarith) (b1 _ hrt) h
    have k2 := r30 C0.neg C3.neg S.neg Z3.neg (z := r • n) (ng gr) (by rw [nn]; linarith) (b1 _ hrt) k1
    have e1 : (r • n + (2 * z - (r + t) • n)) / 2 = z - (t / 2) • n := by
      simp only [real_smul]; push_cast; ring
    rw [e1] at k2
    have e2 : 2 * (z - (t / 2) • n) - s • n = 2 * z - (s + t) • n := by simp only [real_smul]; push_cast; ring
    have k3 := r03 C0.neg C3.neg S.neg Z0.neg (z := s • n) (ng gs) (by rw [nn]; linarith) (by
      have := norm_sub_le z ((t / 2) • n); rw [nn, abs_div, abs_two] at this; linarith) (by rw [e2]; exact b1 _ hst) k2
    rw [e2] at k3
    have k4 := r31 C1.neg C3.neg S.neg Z3.neg (z := z) (ng hz) (b1 _ hst) (by rw [sub_sub_cancel, nn]; linarith) k3
    rwa [neg_neg, sub_sub_cancel] at k4
  have pat : ∀ r ∈ J, ∀ s ∈ J, r ∉ a → r ∉ b → s ∉ a → s ∉ b → ∀ᶠ t in 𝓝 (0 : ℝ), (r + t ∈ a → s + t ∈ a) ∧ (r + t ∈ b → s + t ∈ b) := by
    intro r hr s hs ra rb sa sb
    have ev : ∀ l ∈ J, ∀ᶠ t in 𝓝 (0 : ℝ), l + t ∈ J := fun l hl => ((continuous_const_add l).tendsto' 0 l (by simp)).eventually (isOpen_Ioo.mem_nhds hl)
    filter_upwards [ev r hr, ev s hs, (continuous_abs.tendsto' (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds d0)] with t h1 h2 h3
    refine ⟨key c0 c1 c3 S z0 z1 z3 hz r s t (mJ.1 hr) (mJ.1 hs) (mJ.1 h1) (mJ.1 h2) h3 (zero r ra rb) (zero s sa sb),
      key c0.neg c1.neg c3.neg S.neg z0.neg z1.neg z3.neg (ng hz) r s t (mJ.1 hr) (mJ.1 hs) (mJ.1 h1) (mJ.1 h2) h3
        (ng (zero r ra rb)) (ng (zero s sa sb))⟩
  have lp : |⟪p₁, n⟫| < δ := (cs _).trans_lt hp₁
  have lq : |⟪q₁, n⟫| < δ := (cs _).trans_lt hq₁
  have pa : ⟪p₁, n⟫ ∈ a := by
    have := I1 p₁ (-⟪p₁, h⟫) (by linarith) (by rw [dec2, nn]; linarith) (P_of_pos c1 gp₁)
    rwa [dec2] at this
  have qb : ⟪q₁, n⟫ ∈ b := by
    have := I2 q₁ (-⟪q₁, h⟫) (by linarith) (by rw [dec2, nn]; linarith) (P_of_pos c1.neg (by simpa using gq₁))
    rwa [dec2] at this
  -- `a`, `b` cut down to `J` are disjoint
  obtain ⟨u, uJ, ua, ub, hu⟩ := one_jump (I := J) (a := a ∩ J) (b := b ∩ J) ordConnected_Ioo (((oP _).preimage cl).inter isOpen_Ioo)
    (((oP _).preimage cl).inter isOpen_Ioo) (disjoint_left.2 fun s h1 h2 => D (by linarith [mJ.1 h1.2]) h1.1 h2.1)
    (fun r hr s hs h1 h2 h3 h4 => by
      filter_upwards [pat r hr s hs (fun h => h1 ⟨h, hr⟩) (fun h => h2 ⟨h, hr⟩) (fun h => h3 ⟨h, hs⟩) (fun h => h4 ⟨h, hs⟩),
        ((continuous_const_add s).tendsto' 0 s (by simp)).eventually (isOpen_Ioo.mem_nhds hs)] with t ht ht'
      exact ⟨fun h => ⟨ht.1 h.1, ht'⟩, fun h => ⟨ht.2 h.1, ht'⟩⟩)
    (mJ.2 (by linarith)) (mJ.2 (by linarith)) ⟨pa, mJ.2 (by linarith)⟩ ⟨qb, mJ.2 (by linarith)⟩
  have gu := zero u (fun h => ua ⟨h, uJ⟩) (fun h => ub ⟨h, uJ⟩)
  have Jp := mJ.2 (show |⟪p₁, n⟫| < R - 6 * δ by linarith)
  have Jq := mJ.2 (show |⟪q₁, n⟫| < R - 6 * δ by linarith)
  have back : ∀ {g : ℂ → ℝ}, (∀ (x : ℂ) (τ : ℝ), ‖x‖ < R - 4 * δ → ‖x + τ • h‖ < R - 4 * δ → x ∈ P g → x + τ • h ∈ P g) → ∀ x : ℂ, ‖x‖ < R - 6 * δ →
      ⟪x, n⟫ • n ∈ P g → x ∈ P g := fun {g} Hg x hx hx' => by
    have := Hg (⟪x, n⟫ • n) ⟪x, h⟫ (by rw [nn]; linarith [cs x]) (by rw [dec' x]; linarith) hx'
    rwa [dec' x] at this
  have xJ : ∀ x : ℂ, ‖x‖ < R - 6 * δ → ⟪x, n⟫ ∈ J := fun x hx => mJ.2 ((cs x).trans_lt hx)
  have lp' := abs_lt.1 lp
  have lq' := abs_lt.1 lq
  rcases hu with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have ud : |u| ≤ δ := by
      refine abs_le.2 ⟨?_, ?_⟩
      · by_contra! hc; exact D (by linarith) (hr _ Jq (by linarith)).1 qb
      · by_contra! hc; exact D (by linarith) pa (hl _ Jp (by linarith)).1
    exact ⟨n, hn, ⟪z, n⟫, fin c0 c1 c3 dR S z1 z3 hn zd hz ud gu (fun x hx h => back I1 x hx (hr _ (xJ x hx) h).1)
      fun x hx h => back I2 x hx (hl _ (xJ x hx) h).1⟩
  · have ud : |u| ≤ δ := by
      refine abs_le.2 ⟨?_, ?_⟩
      · by_contra! hc; exact D (by linarith) pa (hr _ Jp (by linarith)).1
      · by_contra! hc; exact D (by linarith) (hl _ Jq (by linarith)).1 qb
    have F := fin c0.neg c1.neg c3.neg dR S.neg z1.neg z3.neg hn zd (ng hz) ud (ng gu) (fun x hx h => back I2 x hx (hr _ (xJ x hx) h).1)
      (fun x hx h => by rw [neg_neg]; exact back I1 x hx (hl _ (xJ x hx) h).1)
    refine ⟨-n, by simpa using hn, -⟪z, n⟫, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simpa using (F x hx).2 (by rw [inner_neg_right] at h; linarith)
    · simpa using (F x hx).1 (by rw [inner_neg_right] at h; linarith)

#print axioms lemma5

end Gap.ParW611
