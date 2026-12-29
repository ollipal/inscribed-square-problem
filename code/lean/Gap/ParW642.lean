import Gap.ParW641
import Gap.ParW472

/-!
# ParW642: limit profiles of strands without squares are affine or logarithmic

Paper: "Limit shapes of spirals without inscribed squares", the list of limits in Theorem A (`corollary1`) and Proposition 7 (`profile`, `profile_coil`).

**Credit.** The list "affine or exponential" for limit profiles of winding strands without squares is due to zzstoatzz (*The phase-degree method*, 9 October 2026; decreasing profiles) and V. Jandhyala (*Inscribed rectangles at the quadratic
variation threshold and on distorted spirals*, Lemmas 14.1, 14.2, 13 and 16 December 2026; any continuous profile, all rectangles). The proof here is a different one. It uses `ParW472.theoremW4_interval`, Theorem 3.1 of the paper "Homothets and
translates of a Hölder curve without stable squares": a continuous function on an open interval without essential steep square is affine or `μ log|x - q| + c`.

**`profile_coil`** (`profile` in a level coordinate `y`, `|z|² = p + ςy`). `D ⊂ (0, ∞)` an open interval, `f_n` continuous on `D`, `M_n → ∞`, `(f_n - b_n)/M_n → G` locally uniformly on `D`. If infinitely many coils `√x e^{2πi f_n(x)}`, `x ∈ D`, contain
no square, then `G` is constant or affine, or `G = A log|x - e| + B` with `e ∉ D`. The interval `D` need not be short (`glue` puts the local laws together), and that `G` is continuous is not assumed (it follows). `n` runs along any
filter, so also along ultrafilters.

**The proof.** `square_of_ess`: an essential steep square of `G` is a cell of degree one for the four numbers `η - G(ξ_j)`, `ξ₀ - ξ₁ + ξ₂ - ξ₃ = 0`. Dividing the four angle equations of a square on the strand `f_n` by `M_n` gives the same system up to `O(1/M_n) + sup|F_n - G|`; the
integers are free, so the cell gives a solution (`tcell_near`), and that is a square (`AS.of_angles`). So `G` has no essential steep square on short intervals; the theorem on such functions gives the law there; `glue`: `1/G'` is locally affine or `G' = 0`, so one law holds on `D`.

**`corollary1`.** If moreover the `f_n` are monotone on `[X₁, X₂]`, then `G` is affine or `A log x + B` on `(X₁, X₂)`: a logarithm about `e ≠ 0` contradicts `ParW641.theorem2`. The ring may have any ratio. That the limit exists, which Theorem A of the
paper contains, is a hypothesis here.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
open scoped ComplexConjugate

namespace Gap.ParW642
open Gap.ParW303 Gap.ParW641 Gap.ParW470

/-! ## PART 1. Squares on graph strands, in a level coordinate `y`, `|z|² = p + ςy` -/

/-- The strand of `g` over `S` contains the four vertices of a square; the level is `p + ςy`, the angle `g y` turns. -/
def AS (p ς : ℝ) (g : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ m d : ℂ, d ≠ 0 ∧ ∀ k : Fin 4, ∃ y ∈ S, pt p ς g y = m + I ^ (k : ℕ) * d

/-- The coil `√x e^{2πi f(x)}`, `x ∈ S`, contains the four vertices of a square. -/
def HasSq (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ z₀ ∈ coil f '' S, ∃ z₁ ∈ coil f '' S, ∃ z₂ ∈ coil f '' S, ∃ z₃ ∈ coil f '' S, Gap.ParW133.IsSq z₀ z₁ z₂ z₃

variable {p ς : ℝ} {g f : ℝ → ℝ} {S R : Set ℝ}

lemma AS.mono (h : AS p ς g S) (hS : S ⊆ R) : AS p ς g R := by
  obtain ⟨m, d, d0, h⟩ := h
  exact ⟨m, d, d0, fun k => by obtain ⟨y, hy, e⟩ := h k; exact ⟨y, hS hy, e⟩⟩

lemma HasSq.mono (h : HasSq f S) (hS : S ⊆ R) : HasSq f R := by
  have s := image_mono (f := coil f) hS
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := h
  exact ⟨a, s ha, b, s hb, c, s hc, d, s hd, h⟩

/-- From the strand to the coil. -/
lemma AS.coil (h : AS p ς g S) (H : ∀ y ∈ S, p + ς * y ∈ R ∧ f (p + ς * y) = g y) : HasSq f R := by
  obtain ⟨m, d, d0, h⟩ := h
  have h' : ∀ k : Fin 4, m + I ^ (k : ℕ) * d ∈ Gap.ParW641.coil f '' R := fun k => by
    obtain ⟨y, hy, e⟩ := h k
    exact ⟨p + ς * y, (H y hy).1, by rw [← e, pt, Gap.ParW641.coil, (H y hy).2]⟩
  have i1 : (1 : ℂ) - I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  refine ⟨_, h' 0, _, h' 1, _, h' 2, _, h' 3, ?_, ?_, ?_⟩
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]; linear_combination (d * (I - 1)) * I_sq
  · simp only [Fin.val_zero, Fin.val_one]
    refine sub_ne_zero.1 ?_
    rw [show m + I ^ 0 * d - (m + I ^ 1 * d) = d * (1 - I) by ring]; exact mul_ne_zero d0 i1

/-- From the coil to the strand. -/
lemma HasSq.strand (h : HasSq f R) (H : ∀ x ∈ R, ∃ y ∈ S, p + ς * y = x ∧ f x = g y) : AS p ς g S := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, h1, h2, h3⟩ := h
  have i1 : I - (1 : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
  have key : ∀ x ∈ R, ∃ y ∈ S, pt p ς g y = Gap.ParW641.coil f x := fun x hx => by
    obtain ⟨y, hy, e1, e2⟩ := H x hx
    exact ⟨y, hy, by rw [pt, Gap.ParW641.coil, e1, e2]⟩
  set D := (Gap.ParW641.coil f b - Gap.ParW641.coil f a) / (I - 1) with hD
  have eD : Gap.ParW641.coil f b - Gap.ParW641.coil f a = (I - 1) * D := by rw [hD]; field_simp
  refine ⟨Gap.ParW641.coil f a - D, D, div_ne_zero (sub_ne_zero.2 (Ne.symm h3)) i1, fun k => ?_⟩
  fin_cases k
  · obtain ⟨y, hy, e⟩ := key a ha; exact ⟨y, hy, by rw [e]; simp⟩
  · obtain ⟨y, hy, e⟩ := key b hb; exact ⟨y, hy, by rw [e]; simp only [Fin.mk_one, Fin.val_one]; linear_combination eD⟩
  · obtain ⟨y, hy, e⟩ := key c hc; exact ⟨y, hy, by rw [e]; simp only [Fin.reduceFinMk, Fin.val_two]; linear_combination h1 + (1 + I) * eD⟩
  · obtain ⟨y, hy, e⟩ := key d hd
    refine ⟨y, hy, ?_⟩
    rw [e]; simp only [Fin.reduceFinMk, show ((3 : Fin 4) : ℕ) = 3 from rfl]; linear_combination h2 + h1 + I * eD + (D - I * D) * I_sq

lemma hasSq_iff : HasSq f S ↔ AS 0 1 f S :=
  ⟨fun h => h.strand fun x hx => ⟨x, hx, by ring, rfl⟩, fun h => h.coil fun y hy => by rw [zero_add, one_mul]; exact ⟨hy, rfl⟩⟩

/-- Reflection of the plane. -/
lemma AS.neg (h : AS p ς (fun y => -g y) S) : AS p ς g S := by
  obtain ⟨m, d, d0, h⟩ := h
  have key : ∀ y, pt p ς g y = conj (pt p ς (fun y => -g y) y) := fun y => by
    rw [pt, pt, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
    congr 2; push_cast; ring
  have q : ∀ j k : Fin 4, conj (I ^ (j : ℕ)) = I ^ (k : ℕ) → ∃ y ∈ S, pt p ς g y = conj m + I ^ (k : ℕ) * conj d := fun j k e => by
    obtain ⟨y, hy, e'⟩ := h j
    exact ⟨y, hy, by rw [key, e', map_add, map_mul, e]⟩
  refine ⟨conj m, conj d, (map_ne_zero _).2 d0, fun k => ?_⟩
  fin_cases k
  · exact q 0 0 (by simp)
  · exact q 3 1 (by rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; simp [I_pow_three])
  · exact q 2 2 (by simp)
  · exact q 1 3 (by rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; simp [I_pow_three])

/-- **Four strand points with the angles of a square.** -/
lemma AS.of_angles {y : Fin 4 → ℝ} (hy : ∀ k, y k ∈ S) (flag : y 0 = y 1 - y 2 + y 3) (hG : Good (xx p ς y)) {ψ : ℝ} {N : Fin 4 → ℤ}
    (h : ∀ k, g (y k) = ψ + (k : ℕ) / 4 + om p ς k y + N k) : AS p ς g S := by
  obtain ⟨m, d, d0, e⟩ := square_of_sol (F := g) (α := ⨅ k, y k) (β := ⨆ k, y k) (e := p) (σ := ς) (u := y) (N := fun k => N k - N 0) hG
    ⟨fun j => ⟨ciInf_le (finite_range y).bddBelow j, le_ciSup (finite_range y).bddAbove j⟩, fun j _ => by rw [h j, h 0, cg]; push_cast; simp; ring⟩
    (by unfold Dl; rw [flag]; ring)
  exact ⟨m, d, d0, fun k => ⟨y k, hy k, e k⟩⟩

lemma om_cont {B : Set (Fin 4 → ℝ)} (hG : ∀ u ∈ B, Good (xx p ς u)) (j : Fin 4) : ContinuousOn (om p ς j) B := by
  have cx : Continuous (xx p ς) := by unfold xx; fun_prop
  have h1 : ContinuousOn (th j) (xx p ς '' B) := continuousOn_th (by rintro _ ⟨u, hu, rfl⟩; exact hG u hu) j
  have h2 := h1.comp cx.continuousOn (mapsTo_image _ B)
  have h3 := (h2.sub (((continuous_apply 0).comp cx).continuousOn.add (continuousOn_const (c := (j : ℕ) * (Real.pi / 2))))).div_const (2 * Real.pi)
  refine h3.congr fun u _ => ?_
  simp only [om, th, Function.comp, Pi.sub_apply, Pi.add_apply]; congr 1; ring

/-- The angle of a corner without its free part, at most one turn. -/
lemma ang_le {u : Fin 4 → ℝ} (h : Good (xx p ς u)) (j : Fin 4) : |((j : ℕ) : ℝ) / 4 + om p ς j u| ≤ 1 := by
  have h1 := abs_lt.1 (om_lt h j)
  have j0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have j3 : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-! ## PART 2. An essential steep square of the profile gives squares on the strands -/

/-- A cell is stable under uniformly small changes. -/
theorem tcell_near {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {v : Fin n → ℝ} (h : TCell F v) :
    ∃ ε > 0, ∀ F' : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn F' (Q n) → (∀ x ∈ Q n, ∀ i, |F' x i - F x i| ≤ ε) → TCell F' v := by
  obtain ⟨m, m0, hm⟩ := h.margin
  have n0 : (0 : ℝ) < n + 1 := by positivity
  have e1 : m / (2 * ((n : ℝ) + 1)) ≤ m / 2 := by gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e2 : (n : ℝ) * (m / (2 * (n + 1))) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) m0.le]
  refine ⟨m / (2 * (n + 1)), by positivity, fun F' cF hF => ?_⟩
  have sml : ∀ x ∈ Q n, ∀ i, (∀ j < i, F' x j = v j) → sm F v i x < m := fun x hx i e => by
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (m / (2 * (n + 1))) fun j hj => ?_) (lt_of_le_of_lt ?_ e2)
    · rw [← e j (Finset.mem_Iio.1 hj), abs_sub_comm]; exact hF x hx j
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  refine ⟨cF, fun i x hx e e0 => ?_, fun i x hx e e0 => ?_⟩
  · have a := (hm i x hx).1 e0
    have b := (le_max_iff.1 a).resolve_left (not_le.2 (sml x hx i e))
    have := (abs_le.1 (hF x hx i)).2; linarith
  · have a := (hm i x hx).2 e0
    have b := (le_max_iff.1 a).resolve_left (not_le.2 (sml x hx i e))
    have := (abs_le.1 (hF x hx i)).1; linarith

variable {ι : Type*} {l : Filter ι} {D : Set ℝ} {G : ℝ → ℝ} {gn : ι → ℝ → ℝ} {M b : ι → ℝ}

/-- **An essential steep square of the limit profile gives a square on almost all strands.** -/
theorem square_of_ess {X : ℝ} (hX : 0 < X) (lev : ∀ y ∈ D, p + ς * y ∈ Icc X (X + X / 2)) (cg : ∀ n, ContinuousOn (gn n) D) (hM : Tendsto M l atTop)
    (hG : TendstoLocallyUniformlyOn (fun n y => (gn n y - b n) / M n) G l D) (E : Ess G D) : ∀ᶠ n in l, AS p ς (gn n) D := by
  obtain ⟨h, A, v, ch, -, dA, hh, T⟩ := E
  obtain ⟨ε, ε0, near⟩ := tcell_near T
  obtain ⟨x₀, hx₀, ex₀⟩ := tcell_zero T
  set w := Psi G (h x₀) with hw
  -- the abscissae and the corners
  let c : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => ![h x 1 - h x 2 + h x 3, h x 1, h x 2, h x 3]
  have hi := fun i => (continuous_apply i).comp_continuousOn ch
  have cc : ContinuousOn c (Q 4) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact ((hi 1).sub (hi 2)).add (hi 3)
    · exact hi 1
    · exact hi 2
    · exact hi 3
  have cD : ∀ x ∈ Q 4, ∀ k, c x k ∈ D := fun x hx k => by
    obtain ⟨a, b, c, d, -⟩ := hh x hx
    fin_cases k
    exacts [d, a, b, c]
  have gd : ∀ x ∈ Q 4, Good (xx p ς (c x)) := fun x hx => good_box hX le_rfl fun j => lev _ (cD x hx j)
  let π : Fin 4 → Fin 4 := ![1, 2, 3, 0]
  have eP : ∀ P : ℝ → ℝ, ∀ x j, Psi P (h x) j = h x 0 - P (c x (π j)) := fun P x j => by fin_cases j <;> rfl
  -- uniform convergence on the compact set of all abscissae
  let K := ⋃ k, (fun x => c x k) '' Q 4
  have hK : IsCompact K := isCompact_iUnion fun k => (isCompact_Icc : IsCompact (Q 4)).image_of_continuousOn ((continuous_apply k).comp_continuousOn cc)
  have KD : K ⊆ D := iUnion_subset fun k => by rintro _ ⟨x, hx, rfl⟩; exact cD x hx k
  have un := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hG.mono KD)
  let B := ∑ i, ∑ j, |A i j|
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : ∀ (u : Fin 4 → ℝ) (r : ℝ), (∀ j, |u j| ≤ r) → ∀ i, |A.mulVec u i| ≤ B * r := fun u r hu i => by
    have r0 : 0 ≤ r := (abs_nonneg _).trans (hu 0)
    calc |A.mulVec u i| = |∑ j, A i j * u j| := rfl
      _ ≤ ∑ j, |A i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A i j| * r := Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
      _ = (∑ j, |A i j|) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ B * r := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)) r0
  set r := ε / (B + 1) with hr
  have r0 : 0 < r := by positivity
  have Br : B * r ≤ ε := by rw [hr, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 un (r / 2) (by linarith), hM.eventually_gt_atTop 0, hM.eventually_gt_atTop (4 / r)] with n u1 M0 M1
  have e3 : 2 / M n ≤ r / 2 := by
    rw [div_lt_iff₀ r0] at M1
    rw [div_le_iff₀ M0]; linarith
  -- the exact system
  let e : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x j => ((π j : ℕ) : ℝ) / 4 + om p ς (π j) (c x) + Int.fract (M n * w j)
  have he : ∀ x ∈ Q 4, ∀ j, |e x j| ≤ 2 := fun x hx j => by
    have a1 := abs_le.1 (ang_le (gd x hx) (π j)); have a2 := Int.fract_nonneg (M n * w j); have a3 := (Int.fract_lt_one (M n * w j)).le
    rw [abs_le]; constructor <;> simp only [e] <;> linarith [a1.1, a1.2]
  let Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x j => h x 0 - (gn n (c x (π j)) - b n) / M n + e x j / M n
  have cΨ : ContinuousOn Ψ (Q 4) := continuousOn_pi.2 fun j => by
    have a1 : ContinuousOn (fun x => gn n (c x (π j))) (Q 4) := (cg n).comp ((continuous_apply (π j)).comp_continuousOn cc) fun x hx => cD x hx _
    have a2 : ContinuousOn (fun x => om p ς (π j) (c x)) (Q 4) := (om_cont (B := c '' Q 4) (by rintro _ ⟨x, hx, rfl⟩; exact gd x hx) (π j)).comp cc (mapsTo_image _ _)
    exact ((hi 0).sub ((a1.sub continuousOn_const).div_const _)).add (((continuousOn_const.add a2).add continuousOn_const).div_const _)
  have T' := near (fun x => A.mulVec (Ψ x)) (continuousOn_pi.2 fun i => by
      have : (fun x => A.mulVec (Ψ x) i) = fun x => ∑ j, A i j * Ψ x j := rfl
      rw [this]
      exact continuousOn_finset_sum _ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn cΨ)) fun x hx i => by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    refine (hB _ r (fun j => ?_) i).trans Br
    have a1 := u1 (c x (π j)) (mem_iUnion.2 ⟨π j, x, hx, rfl⟩)
    rw [Real.dist_eq] at a1
    have a2 : |e x j / M n| ≤ r / 2 := by
      rw [abs_div, abs_of_pos M0]; exact (div_le_div_of_nonneg_right (he x hx j) M0.le).trans e3
    rw [Pi.sub_apply, eP]
    calc _ = |(G (c x (π j)) - (gn n (c x (π j)) - b n) / M n) + e x j / M n| := by congr 1; simp only [Ψ]; ring
      _ ≤ r := by have := abs_add_le (G (c x (π j)) - (gn n (c x (π j)) - b n) / M n) (e x j / M n); linarith
  obtain ⟨x, hx, ex⟩ := tcell_zero T'
  have inj : Ψ x = w := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 dA)) (ex.trans ex₀.symm)
  have sol : ∀ j, gn n (c x (π j)) = b n + M n * h x 0 + ((π j : ℕ) : ℝ) / 4 + om p ς (π j) (c x) + ((-⌊M n * w j⌋ : ℤ) : ℝ) := fun j => by
    have a1 := congrFun inj j
    simp only [Ψ, e] at a1
    have a2 := Int.self_sub_floor (M n * w j)
    rw [← a2] at a1
    field_simp at a1
    push_cast; linarith
  refine AS.of_angles (y := c x) (ψ := b n + M n * h x 0) (N := ![-⌊M n * w 3⌋, -⌊M n * w 0⌋, -⌊M n * w 1⌋, -⌊M n * w 2⌋]) (cD x hx) rfl (gd x hx) fun k => ?_
  fin_cases k
  exacts [sol 3, sol 0, sol 1, sol 2]

/-! ## PART 3. From local laws to one law on the whole interval -/

/-- Constant or affine, or a logarithm about a point outside. -/
def LawOn (G : ℝ → ℝ) (D : Set ℝ) : Prop := (∃ m c, ∀ y ∈ D, G y = m * y + c) ∨ ∃ μ q c, q ∉ D ∧ ∀ y ∈ D, G y = μ * Real.log |y - q| + c

lemma const_of_deriv (oD : IsOpen D) (oc : D.OrdConnected) {H : ℝ → ℝ} (h : ∀ y ∈ D, HasDerivAt H 0 y) : ∃ c, ∀ y ∈ D, H y = c := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, h0⟩
  · exact ⟨0, fun y hy => absurd hy (notMem_empty y)⟩
  · exact ⟨H y₀, fun y hy => oD.is_const_of_deriv_eq_zero oc.isPreconnected (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).deriv) hy h0⟩

/-- **A law that holds near every point holds on the whole interval.** (`1/G'` is locally affine, or `G' = 0`.) -/
theorem glue (oD : IsOpen D) (oc : D.OrdConnected) (h : ∀ y ∈ D, ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ D ∧ LawOn G U) : LawOn G D := by
  have loc : ∀ y ∈ D, (∀ᶠ z in 𝓝 y, HasDerivAt G 0 z) ∨ ∃ α β : ℝ, ∀ᶠ z in 𝓝 y, α * z + β ≠ 0 ∧ HasDerivAt G (α * z + β)⁻¹ z := fun y hy => by
    obtain ⟨U, oU, yU, -, ⟨m, c, L⟩ | ⟨μ, q, c, hq, L⟩⟩ := h y hy
    · have dv : ∀ z ∈ U, HasDerivAt G m z := fun z hz => by
        have : HasDerivAt (fun y => m * y + c) m z := by simpa using ((hasDerivAt_id z).const_mul m).add_const c
        exact this.congr_of_eventuallyEq (eventually_of_mem (oU.mem_nhds hz) L)
      by_cases m0 : m = 0
      · left; filter_upwards [oU.mem_nhds yU] with z hz; rw [← m0]; exact dv z hz
      · right; refine ⟨0, m⁻¹, ?_⟩
        filter_upwards [oU.mem_nhds yU] with z hz
        rw [zero_mul, zero_add, inv_inv]; exact ⟨inv_ne_zero m0, dv z hz⟩
    · have dv : ∀ z ∈ U, HasDerivAt G (μ * (z - q)⁻¹) z := fun z hz => by
        have zq : z - q ≠ 0 := fun h => hq (by rwa [← sub_eq_zero.1 h])
        have a1 := ((((hasDerivAt_id z).sub_const q).log zq).const_mul μ).add_const c
        simp only [one_div, id] at a1
        refine a1.congr_of_eventuallyEq (eventually_of_mem (oU.mem_nhds hz) fun y hy => ?_)
        rw [L y hy, Real.log_abs]
      by_cases m0 : μ = 0
      · left; filter_upwards [oU.mem_nhds yU] with z hz; have := dv z hz; rwa [m0, zero_mul] at this
      · right; refine ⟨μ⁻¹, -(μ⁻¹ * q), ?_⟩
        filter_upwards [oU.mem_nhds yU] with z hz
        have zq : z - q ≠ 0 := fun h => hq (by rwa [← sub_eq_zero.1 h])
        have e : μ⁻¹ * z + -(μ⁻¹ * q) = μ⁻¹ * (z - q) := by ring
        rw [e, mul_inv, inv_inv]; exact ⟨mul_ne_zero (inv_ne_zero m0) zq, dv z hz⟩
  have split : D ⊆ {y | ∀ᶠ z in 𝓝 y, HasDerivAt G 0 z} ∨ D ⊆ {y | ∃ α β : ℝ, ∀ᶠ z in 𝓝 y, α * z + β ≠ 0 ∧ HasDerivAt G (α * z + β)⁻¹ z} := by
    refine isPreconnected_iff_subset_of_disjoint.1 oc.isPreconnected _ _ isOpen_setOf_eventually_nhds ?_ (fun y hy => loc y hy) ?_
    · simp only [setOf_exists]
      exact isOpen_iUnion fun α => isOpen_iUnion fun β => isOpen_setOf_eventually_nhds
    · rw [eq_empty_iff_forall_notMem]
      rintro y ⟨-, h1, α, β, h2⟩
      have a1 := h2.self_of_nhds
      exact inv_ne_zero a1.1 ((mem_setOf.1 h1).self_of_nhds.unique a1.2).symm
  rcases split with s | s
  · obtain ⟨c, hc⟩ := const_of_deriv oD oc fun y hy => (mem_setOf.1 (s hy)).self_of_nhds
    exact Or.inl ⟨0, c, fun y hy => by rw [hc y hy]; ring⟩
  -- `R = 1/G'` is affine
  let R : ℝ → ℝ := fun z => (deriv G z)⁻¹
  have hR : ∀ y ∈ D, ∃ α β : ℝ, ∀ᶠ z in 𝓝 y, R z = α * z + β ∧ α * z + β ≠ 0 ∧ HasDerivAt G (α * z + β)⁻¹ z := fun y hy => by
    obtain ⟨α, β, h⟩ := s hy
    exact ⟨α, β, h.mono fun z hz => ⟨by show (deriv G z)⁻¹ = _; rw [hz.2.deriv, inv_inv], hz⟩⟩
  have dR : ∀ y ∈ D, ∃ α : ℝ, ∀ᶠ z in 𝓝 y, HasDerivAt R α z := fun y hy => by
    obtain ⟨α, β, h⟩ := hR y hy
    refine ⟨α, h.eventually_nhds.mono fun z hz => ?_⟩
    have : HasDerivAt (fun y => α * y + β) α z := by simpa using ((hasDerivAt_id z).const_mul α).add_const β
    exact this.congr_of_eventuallyEq (hz.mono fun w hw => hw.1)
  obtain ⟨α, hα⟩ := const_of_deriv oD oc (H := deriv R) fun y hy => by
    obtain ⟨α, h⟩ := dR y hy
    exact (hasDerivAt_const y α).congr_of_eventuallyEq (h.mono fun z hz => hz.deriv)
  obtain ⟨β, hβ⟩ := const_of_deriv oD oc (H := fun y => R y - α * y) fun y hy => by
    obtain ⟨α', h⟩ := dR y hy
    have a1 := h.self_of_nhds
    have a2 : α' = α := by rw [← hα y hy, a1.deriv]
    have a3 := a1.sub ((hasDerivAt_id y).const_mul α)
    rw [mul_one, a2, sub_self] at a3; exact a3
  have dG : ∀ y ∈ D, α * y + β ≠ 0 ∧ HasDerivAt G (α * y + β)⁻¹ y := fun y hy => by
    obtain ⟨α', β', h⟩ := hR y hy
    have a1 := h.self_of_nhds
    have a2 := hβ y hy
    have e : α' * y + β' = α * y + β := by rw [← a1.1]; linarith
    rw [← e]; exact a1.2
  by_cases a0 : α = 0
  · obtain ⟨c, hc⟩ := const_of_deriv oD oc (H := fun y => G y - β⁻¹ * y) fun y hy => by
      have a1 := (dG y hy).2.sub ((hasDerivAt_id y).const_mul β⁻¹)
      rw [a0, zero_mul, zero_add, mul_one, sub_self] at a1; exact a1
    exact Or.inl ⟨β⁻¹, c, fun y hy => by have := hc y hy; linarith⟩
  · have hq : -(β / α) ∉ D := fun h => (dG _ h).1 (by field_simp; ring)
    obtain ⟨c, hc⟩ := const_of_deriv oD oc (H := fun y => G y - α⁻¹ * Real.log (y - -(β / α))) fun y hy => by
      have zq : y - -(β / α) ≠ 0 := fun h => hq (by rwa [← sub_eq_zero.1 h])
      have a1 := (dG y hy).2.sub ((((hasDerivAt_id y).sub_const (-(β / α))).log zq).const_mul α⁻¹)
      refine a1.congr_deriv ?_
      have e : α * y + β = α * (y - -(β / α)) := by field_simp; ring
      simp only [id]; rw [e, mul_inv, one_div, sub_self]
    exact Or.inr ⟨α⁻¹, -(β / α), c, hq, fun y hy => by have := hc y hy; rw [Real.log_abs]; linarith⟩

/-! ## PART 4. The limit profiles of strands without squares -/

/-- **The list of limit profiles** (zzstoatzz, Jandhyala). Graph strands `g_n` over an open interval `D` of positive levels `p + ςy`; `(g_n - b_n)/M_n → G` locally uniformly on `D`, `M_n → ∞`. If infinitely many of them contain no square, `G` is constant or affine,
or `G = μ log|y - q| + c` with `q ∉ D`. Continuity of `G` is not a hypothesis: it follows. -/
theorem profile [NeBot l] (oD : IsOpen D) (oc : D.OrdConnected) (lev : ∀ y ∈ D, 0 < p + ς * y) (cg : ∀ n, ContinuousOn (gn n) D) (hM : Tendsto M l atTop)
    (hG : TendstoLocallyUniformlyOn (fun n y => (gn n y - b n) / M n) G l D) (no : ∃ᶠ n in l, ¬ AS p ς (gn n) D) : LawOn G D := by
  have cG : ContinuousOn G D := hG.continuousOn (Eventually.of_forall fun n => ((cg n).sub continuousOn_const).div_const _).frequently
  refine glue oD oc fun y hy => ?_
  -- a short interval
  have cl : ContinuousAt (fun z => p + ς * z) y := by fun_prop
  set X := 4 / 5 * (p + ς * y) with hX
  have X0 : 0 < X := by have := lev y hy; positivity
  have nb : ∀ᶠ z in 𝓝 y, z ∈ D ∧ p + ς * z ∈ Icc X (X + X / 2) :=
    (eventually_of_mem (oD.mem_nhds hy) fun z h => h).and (cl (Icc_mem_nhds (by show X < p + ς * y; have := lev y hy; linarith) (by show p + ς * y < _; have := lev y hy; linarith)))
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff_ball.1 nb
  rw [Real.ball_eq_Ioo] at hρ
  have sub : Ioo (y - ρ) (y + ρ) ⊆ D := fun z hz => (hρ z hz).1
  refine ⟨Ioo (y - ρ) (y + ρ), isOpen_Ioo, ⟨by linarith, by linarith⟩, sub, ?_⟩
  refine (Gap.ParW472.theoremW4_interval (cG.mono sub) isOpen_Ioo ordConnected_Ioo).1 fun E => ?_
  have := square_of_ess X0 (fun z hz => (hρ z hz).2) (fun n => (cg n).mono sub) hM (hG.mono sub) E
  obtain ⟨n, h1, h2⟩ := (no.and_eventually this).exists
  exact h1 (h2.mono sub)

/-- The same for coils `√x e^{2πi f_n(x)}`. -/
theorem profile_coil [NeBot l] {fn : ι → ℝ → ℝ} (oD : IsOpen D) (oc : D.OrdConnected) (lev : ∀ x ∈ D, 0 < x) (cf : ∀ n, ContinuousOn (fn n) D) (hM : Tendsto M l atTop)
    (hG : TendstoLocallyUniformlyOn (fun n x => (fn n x - b n) / M n) G l D) (no : ∃ᶠ n in l, ¬ HasSq (fn n) D) :
    (∃ m c, ∀ x ∈ D, G x = m * x + c) ∨ ∃ A e B, e ∉ D ∧ ∀ x ∈ D, G x = A * Real.log |x - e| + B :=
  profile (p := 0) (ς := 1) oD oc (fun x hx => by rw [zero_add, one_mul]; exact lev x hx) cf hM hG (no.mono fun n h => by rwa [← hasSq_iff])

/-! ## PART 5. Monotone strands -/

/-- **Theorem A of the paper, if the limit exists.** `f_n` continuous and monotone (in either sense) on `[X₁, X₂] ⊂ (0, ∞)`, `(f_n - b_n)/M_n → G` locally uniformly on `(X₁, X₂)`, `M_n → ∞`, infinitely many coils without square. Then `G` is affine, or `G = A log x + B`. -/
theorem corollary1 [NeBot l] {fn : ι → ℝ → ℝ} {X₁ X₂ : ℝ} (h0 : 0 < X₁) (cf : ∀ n, ContinuousOn (fn n) (Icc X₁ X₂)) (mf : ∀ n, MonotoneOn (fn n) (Icc X₁ X₂) ∨ AntitoneOn (fn n) (Icc X₁ X₂))
    (hM : Tendsto M l atTop) (hG : TendstoLocallyUniformlyOn (fun n x => (fn n x - b n) / M n) G l (Ioo X₁ X₂)) (no : ∃ᶠ n in l, ¬ HasSq (fn n) (Icc X₁ X₂)) :
    (∃ m c, ∀ x ∈ Ioo X₁ X₂, G x = m * x + c) ∨ ∃ A B, ∀ x ∈ Ioo X₁ X₂, G x = A * Real.log x + B := by
  have sub : Ioo X₁ X₂ ⊆ Icc X₁ X₂ := Ioo_subset_Icc_self
  rcases profile_coil isOpen_Ioo ordConnected_Ioo (fun x hx => h0.trans hx.1) (fun n => (cf n).mono sub) hM hG (no.mono fun n h h' => h (h'.mono sub)) with h | ⟨A, e, B, he, L⟩
  · exact Or.inl h
  by_cases e0 : e = 0
  · exact Or.inr ⟨A, B, fun x hx => by rw [L x hx, e0, sub_zero, Real.log_abs]⟩
  by_cases A0 : A = 0
  · exact Or.inl ⟨0, B, fun x hx => by rw [L x hx, A0]; ring⟩
  rcases le_or_gt X₂ X₁ with h | h12
  · exact Or.inl ⟨0, 0, fun x hx => absurd (hx.1.trans hx.2) (not_lt.2 h)⟩
  -- a logarithm about `e ≠ 0`: `ParW641.theorem2` on the middle third
  exfalso
  obtain ⟨Y₁, y1, y1'⟩ := exists_between h12
  obtain ⟨Y₂, y2, y2'⟩ := exists_between y1'
  have s1 : Icc Y₁ Y₂ ⊆ Ioo X₁ X₂ := fun x hx => ⟨y1.trans_le hx.1, hx.2.trans_lt y2'⟩
  obtain ⟨k₀, -, ε₀, ε00, H⟩ := theorem2 (h0.trans y1) y2 e0 fun h => he (s1 h)
  have Ap := abs_pos.2 A0
  have un := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1 (hG.mono s1)
  obtain ⟨n, hn, u1, M0, M1⟩ := (no.and_eventually ((Metric.tendstoUniformlyOn_iff.1 un (ε₀ * |A|) (by positivity)).and ((hM.eventually_gt_atTop 0).and (hM.eventually_ge_atTop (k₀ / |A|))))).exists
  refine hn (HasSq.mono ?_ (s1.trans sub))
  refine H (fn n) ((cf n).mono (s1.trans sub)) ((mf n).imp (fun h => h.mono (s1.trans sub)) fun h => h.mono (s1.trans sub)) (|A| * M n) ?_ (b n + M n * B) (SignType.sign A : ℝ) ?_ fun x hx => ?_
  · rw [div_le_iff₀ Ap] at M1; linarith
  · rcases lt_or_gt_of_ne A0 with h | h
    · right; simp [sign_neg h]
    · left; simp [sign_pos h]
  · have a1 := u1 x hx
    rw [Real.dist_eq, L x (s1 hx)] at a1
    have e1 : (SignType.sign A : ℝ) * |A| = A := sign_mul_abs A
    have e2 : fn n x - (b n + M n * B) - (SignType.sign A : ℝ) * (|A| * M n * Real.log |x - e|) = -(M n * (A * Real.log |x - e| + B - (fn n x - b n) / M n)) := by
      have : M n * ((fn n x - b n) / M n) = fn n x - b n := by field_simp
      linear_combination (-(M n * Real.log |x - e|)) * e1 - this
    rw [e2, abs_neg, abs_mul, abs_of_pos M0]
    calc _ ≤ M n * (ε₀ * |A|) := mul_le_mul_of_nonneg_left a1.le M0.le
      _ = _ := by ring

#print axioms profile
#print axioms profile_coil
#print axioms corollary1

end Gap.ParW642
