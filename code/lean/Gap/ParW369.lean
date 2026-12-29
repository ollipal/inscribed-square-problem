import Gap.ParW367
import Gap.ParW368

/-!
# ParW369: the signs of quadruples, for runs of slope `≤ 1/8`

Paper: "Folded arcs in thin strips contain small squares", Theorem 3 with `κ = 1` for branches with Lipschitz constant `1/8` (Remark 4).

**Words.** A *run* is a branch of the paper: a part of the arc that is the graph of a function over the window. A *cap* is a turn: it joins two runs
beyond one end of the window. Squares have the corners `A, B, C, D`, counter-clockwise. The strip is `h < y < h + H`.

* `Up`, `Dn`: squares with `A`, `C` on or below and `B`, `D` on or above their graphs, and the reverse. `Pos t`, `Neg t`: there is such a square with its centre over `t`.
  `sign`, `one_sign`: for four graphs without a common square over an interval, `Pos` holds over the whole interval and `Neg` nowhere, or the reverse. This is the sign of Definition 8 for these runs.
* `pos_rot`, `neg_rot`: rule (1). `pos_flip`, `pos_flop`: the two reflections (Lemma 9).
* `area_pos`, `area_neg`: rule (2) with `κ = 1`.
* `cap_one`: rule (3a). `cap_two`: rule (3b). `cap_three`, `cap_three_cap`: rule (3c), for a run that passes the cap and for another cap.
  The caps are only continuous; nothing else is assumed about them. The window has length at least `4H`, `5H`, `8H`, `8H`.

**Proof.** The paper counts the ends of curves of near-squares. Here this is replaced by `one_end` and `ends_box`: the zeros of two continuous functions of three variables in a box form two disjoint
closed sets; the first one cannot meet the boundary in exactly one point that is regular. It follows from the theorem of Poincaré and Miranda. No degree and no general position is used.
-/

namespace Gap.ParW369

open Set Filter Topology MeasureTheory
open Complex (I)
open ParW366 (pt Lp)

/-! ## A replacement for the degree: one regular end is impossible -/

section Ends

/-- **A collar.** `Φ` has no zero on the cube `‖y‖ ≤ 1`, and on its boundary `Φ y` and `g y` never point in opposite directions. Then `g` extends to the cube without zeros. -/
lemma collar {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ g : (Fin n → ℝ) → V} (cΦ : ContinuousOn Φ (Metric.closedBall 0 1)) (cg : ContinuousOn g (Metric.sphere 0 1))
    (h0 : ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) 1, Φ y ≠ 0) (h : ∀ y ∈ Metric.sphere (0 : Fin n → ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • Φ y + t • g y ≠ 0) :
    ∃ Ψ : (Fin n → ℝ) → V, ContinuousOn Ψ (Metric.closedBall 0 1) ∧ (∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) 1, Ψ y ≠ 0) ∧ ∀ y ∈ Metric.sphere (0 : Fin n → ℝ) 1, Ψ y = g y := by
  classical
  let u : (Fin n → ℝ) → V := fun y => Φ ((2 : ℝ) • y)
  let v : (Fin n → ℝ) → V := fun y => (1 - (2 * ‖y‖ - 1)) • Φ (‖y‖⁻¹ • y) + (2 * ‖y‖ - 1) • g (‖y‖⁻¹ • y)
  let P : Set (Fin n → ℝ) := Metric.closedBall 0 (1 / 2)
  let R : Set (Fin n → ℝ) := {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1}
  have sph : ∀ y ∈ R, ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun y hy => by
    have : 0 < ‖y‖ := by linarith [hy.1]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']
  have agree : ∀ y ∈ P, y ∈ R → u y = v y := fun y h1 h2 => by
    have e : ‖y‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 h1) h2.1
    simp only [u, v, e]; norm_num
  have cu : ContinuousOn u P := cΦ.comp (by fun_prop) fun y hy => by
    have := mem_closedBall_zero_iff.1 hy
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]; linarith
  have cn : ContinuousOn (fun y : Fin n → ℝ => ‖y‖⁻¹ • y) R := (continuous_norm.continuousOn.inv₀ fun y hy => by linarith [hy.1]).smul continuousOn_id
  have cv : ContinuousOn v R := by
    have a := cΦ.comp cn fun y hy => Metric.sphere_subset_closedBall (sph y hy)
    have b := cg.comp cn sph
    exact ((by fun_prop : Continuous fun y : Fin n → ℝ => 1 - (2 * ‖y‖ - 1)).continuousOn.smul a).add ((by fun_prop : Continuous fun y : Fin n → ℝ => 2 * ‖y‖ - 1).continuousOn.smul b)
  let Ψ : (Fin n → ℝ) → V := fun y => if y ∈ P then u y else v y
  have eP : EqOn Ψ u P := fun y hy => by simp only [Ψ, hy, ite_true]
  have eR : EqOn Ψ v R := fun y hy => by
    by_cases k : y ∈ P
    · rw [eP k, agree y k hy]
    · simp only [Ψ, k, ite_false]
  have cR : IsClosed R := (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have cov : ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) 1, y ∈ P ∨ y ∈ R := fun y hy => by
    rcases le_total ‖y‖ (1 / 2) with k | k
    · exact Or.inl (mem_closedBall_zero_iff.2 k)
    · exact Or.inr ⟨k, mem_closedBall_zero_iff.1 hy⟩
  refine ⟨Ψ, ((cu.congr eP).union_of_isClosed (cv.congr eR) Metric.isClosed_closedBall cR).mono fun y hy => cov y hy, fun y hy => ?_, fun y hy => ?_⟩
  · rcases cov y hy with k | k
    · rw [eP k]
      refine h0 _ ?_
      have := mem_closedBall_zero_iff.1 k
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]; linarith
    · rw [eR k]
      exact h _ (sph y k) _ ⟨by linarith [k.1], by linarith [k.2]⟩
  · have e := mem_sphere_zero_iff_norm.1 hy
    rw [eR ⟨by rw [e]; norm_num, e.le⟩]
    simp only [v, e]; norm_num

lemma cube_eq : Metric.closedBall (0 : Fin 3 → ℝ) 1 = Icc (-1) 1 := by
  ext y
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by rw [Real.norm_eq_abs, abs_le]; rfl

lemma face_sphere {y : Fin 3 → ℝ} (hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1) {i : Fin 3} (hi : |y i| = 1) : y ∈ Metric.sphere (0 : Fin 3 → ℝ) 1 :=
  mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hy) (by rw [← hi, ← Real.norm_eq_abs]; exact norm_le_pi_norm y i))

/-- **One regular end is impossible.** `F = (F₁, F₂)` is continuous on the cube `Q = [-1, 1]³`; its zeros form two disjoint closed sets `Z₁`, `Z₂`. `Z₁` meets the boundary of `Q` in one point `ζ` only, inside the face `y₃ = 1`, and near `ζ` on this face `F₁(y₁ - ζ₁) ≤ 0` and `F₂(y₂ - ζ₂) ≤ 0` only at `ζ`. This is a contradiction. *(In words: a curve of zeros does not stop inside.)* The proof uses only the theorem of Poincaré and Miranda; no degree. -/
theorem one_end {F : (Fin 3 → ℝ) → Fin 2 → ℝ} {Z₁ Z₂ : Set (Fin 3 → ℝ)} {ζ : Fin 3 → ℝ} {r : ℝ} (cF : ContinuousOn F (Metric.closedBall 0 1)) (k₁ : IsClosed Z₁) (k₂ : IsClosed Z₂) (dis : Disjoint Z₁ Z₂)
    (hZ : ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1, F y = 0 → y ∈ Z₁ ∨ y ∈ Z₂) (mζ : ζ ∈ Z₁) (ζ0 : |ζ 0| < 1) (ζ1 : |ζ 1| < 1) (ζ2 : ζ 2 = 1)
    (only : ∀ y ∈ Metric.sphere (0 : Fin 3 → ℝ) 1, y ∈ Z₁ → F y = 0 → y = ζ) (r0 : 0 < r)
    (reg : ∀ y ∈ Metric.sphere (0 : Fin 3 → ℝ) 1, y 2 = 1 → ‖y - ζ‖ < r → F y 0 * (y 0 - ζ 0) ≤ 0 → F y 1 * (y 1 - ζ 1) ≤ 0 → y = ζ) : False := by
  -- a function that is `1` on `Z₁` and `-1` on `Z₂`
  obtain ⟨w₀, w1, w2, -⟩ := exists_continuous_zero_one_of_isClosed k₂ k₁ dis.symm
  let w : (Fin 3 → ℝ) → ℝ := fun y => 2 * w₀ y - 1
  have cw : Continuous w := by fun_prop
  have w1' : ∀ y ∈ Z₂, w y = -1 := fun y hy => by have := w1 hy; simp only [w, this]; simp
  have w2' : ∀ y ∈ Z₁, w y = 1 := fun y hy => by have := w2 hy; simp only [w, this]; simp; norm_num
  -- a small ball around `ζ` that meets the boundary in the upper face only
  obtain ⟨q, q0, qr, qa, qb, qc⟩ : ∃ q > 0, q ≤ r ∧ q ≤ 1 - |ζ 0| ∧ q ≤ 1 - |ζ 1| ∧ q ≤ 1 :=
    ⟨min (min r 1) (min (1 - |ζ 0|) (1 - |ζ 1|)), by simp only [gt_iff_lt, lt_min_iff]; exact ⟨⟨r0, one_pos⟩, by linarith, by linarith⟩, (min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  have comp : ∀ y : Fin 3 → ℝ, ∀ i, |y i - ζ i| ≤ ‖y - ζ‖ := fun y i => by have := norm_le_pi_norm (y - ζ) i; rwa [Real.norm_eq_abs] at this
  have top : ∀ y ∈ Metric.sphere (0 : Fin 3 → ℝ) 1, ‖y - ζ‖ < q → y 2 = 1 := fun y hy hq => by
    have n := mem_sphere_zero_iff_norm.1 hy
    by_contra k
    have a : ∀ i, |y i| < 1 := fun i => by
      have c := (comp y i).trans_lt hq
      have c' := abs_sub_abs_le_abs_sub (y i) (ζ i)
      fin_cases i
      · simp only [Fin.zero_eta] at c c' ⊢; linarith
      · simp only [Fin.mk_one] at c c' ⊢; linarith
      · simp only [Fin.reduceFinMk] at c c' ⊢
        have := (norm_le_pi_norm y 2).trans_eq n
        rw [Real.norm_eq_abs] at this
        refine lt_of_le_of_ne this fun e => ?_
        rcases (abs_eq zero_le_one).1 e with e | e
        · exact k e
        · rw [e, ζ2] at c; norm_num at c; linarith
    have := (pi_norm_lt_iff (x := y) one_pos).2 fun i => by rw [Real.norm_eq_abs]; exact a i
    linarith
  let w' : (Fin 3 → ℝ) → ℝ := fun y => 1 - 2 * min 1 (‖y - ζ‖ / q)
  have cw' : Continuous w' := by fun_prop
  have far : ∀ y, q ≤ ‖y - ζ‖ → w' y = -1 := fun y hy => by simp only [w']; rw [min_eq_left (by rwa [le_div_iff₀ q0, one_mul])]; norm_num
  have atζ : w' ζ = 1 := by simp [w']
  let L : (Fin 3 → ℝ) → Fin 2 → ℝ := fun y => ![y 0 - ζ 0, y 1 - ζ 1]
  have cL : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [L] <;> fun_prop
  have L0 : ∀ y, L y = 0 → y 0 = ζ 0 ∧ y 1 = ζ 1 := fun y e => by
    have a : y 0 - ζ 0 = 0 := congrFun e 0
    have b : y 1 - ζ 1 = 0 := congrFun e 1
    exact ⟨by linarith, by linarith⟩
  have L1 : ∀ y, y 2 = 1 → L y = 0 → y = ζ := fun y h e => by
    funext i; fin_cases i
    · exact (L0 y e).1
    · exact (L0 y e).2
    · show y 2 = ζ 2; rw [h, ζ2]
  -- first change: `(F, w)` to `(F, w')`
  obtain ⟨Φ₁, c₁, n₁, g₁⟩ := collar (Φ := fun y => (F y, w y)) (g := fun y => (F y, w' y)) (cF.prodMk cw.continuousOn) ((cF.mono Metric.sphere_subset_closedBall).prodMk cw'.continuousOn)
    (fun y hy e => by
      have a : F y = 0 := congrArg Prod.fst e
      have b : w y = 0 := congrArg Prod.snd e
      rcases hZ y hy a with k | k
      · rw [w2' y k] at b; norm_num at b
      · rw [w1' y k] at b; norm_num at b)
    (fun y hy t ht e => by
      have a : (1 - t) • F y + t • F y = 0 := congrArg Prod.fst e
      have b : (1 - t) * w y + t * w' y = 0 := congrArg Prod.snd e
      rw [← add_smul, sub_add_cancel, one_smul] at a
      rcases hZ y (Metric.sphere_subset_closedBall hy) a with k | k
      · rw [only y hy k a, atζ, w2' ζ mζ] at b; linarith
      · have : q ≤ ‖y - ζ‖ := by
          by_contra! c
          have := reg y hy (top y hy c) (c.trans_le qr) (by simp [a]) (by simp [a])
          exact disjoint_left.1 dis mζ (this ▸ k)
        rw [w1' y k, far y this] at b; linarith)
  -- second change: `(F, w')` to `(L, w')`
  obtain ⟨Φ₂, c₂, n₂, g₂⟩ := collar (g := fun y => (L y, w' y)) c₁ (cL.prodMk cw').continuousOn n₁ (fun y hy t ht e => by
      rw [g₁ y hy] at e
      have a : (1 - t) • F y + t • L y = 0 := congrArg Prod.fst e
      have b : (1 - t) * w' y + t * w' y = 0 := congrArg Prod.snd e
      have b' : w' y = 0 := by linarith
      have c : ‖y - ζ‖ < q := by by_contra! c; rw [far y c] at b'; norm_num at b'
      have T := top y hy c
      have ne : y ≠ ζ := fun e => by rw [e, atζ] at b'; norm_num at b'
      have a0 : (1 - t) * F y 0 + t * (y 0 - ζ 0) = 0 := congrFun a 0
      have a1 : (1 - t) * F y 1 + t * (y 1 - ζ 1) = 0 := congrFun a 1
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h] at a; simp only [sub_self, zero_smul, one_smul, zero_add] at a
        exact ne (L1 y T a)
      · have p : 0 < 1 - t := by linarith
        refine ne (reg y hy T (c.trans_le qr) ?_ ?_)
        · by_contra! k
          have e := congrArg (fun z => z * (y 0 - ζ 0)) a0
          simp only [zero_mul] at e
          nlinarith [mul_pos p k, mul_nonneg ht.1 (sq_nonneg (y 0 - ζ 0))]
        · by_contra! k
          have e := congrArg (fun z => z * (y 1 - ζ 1)) a1
          simp only [zero_mul] at e
          nlinarith [mul_pos p k, mul_nonneg ht.1 (sq_nonneg (y 1 - ζ 1))])
  -- third change: `(L, w')` to `(L, y₃)`
  obtain ⟨Φ₃, c₃, n₃, g₃⟩ := collar (g := fun y => (L y, y 2)) c₂ (cL.prodMk (continuous_apply 2)).continuousOn n₂ (fun y hy t ht e => by
      rw [g₂ y hy] at e
      have a : (1 - t) • L y + t • L y = 0 := congrArg Prod.fst e
      have b : (1 - t) * w' y + t * y 2 = 0 := congrArg Prod.snd e
      rw [← add_smul, sub_add_cancel, one_smul] at a
      by_cases c : ‖y - ζ‖ < q
      · have T := top y hy c
        rw [L1 y T a, atζ, ζ2] at b; linarith
      · rw [far y (not_lt.1 c)] at b
        have : y 2 ≠ 1 := fun T => c (by rw [L1 y T a]; simpa using q0)
        have n := mem_sphere_zero_iff_norm.1 hy
        have z := L0 y a
        have m2 := (norm_le_pi_norm y 2).trans_eq n
        rw [Real.norm_eq_abs, abs_le] at m2
        by_cases k : |y 2| = 1
        · rcases (abs_eq zero_le_one).1 k with k | k
          · exact this k
          · rw [k] at b; linarith
        · have := (pi_norm_lt_iff (x := y) one_pos).2 fun i => by
            rw [Real.norm_eq_abs]
            fin_cases i
            · show |y 0| < 1; rw [z.1]; exact ζ0
            · show |y 1| < 1; rw [z.2]; exact ζ1
            · exact lt_of_le_of_ne (abs_le.2 m2) k
          linarith)
  -- Poincaré and Miranda
  have cq := cube_eq
  have bd := fun (y : Fin 3 → ℝ) (hy : y ∈ Icc (-1 : Fin 3 → ℝ) 1) (i : Fin 3) (hi : |y i| = 1) => g₃ y (face_sphere (by rw [cq]; exact hy) hi)
  obtain ⟨y, hy, e⟩ := Gap.Miranda.poincareMiranda 3 (-1) 1 (by intro i; simp) (fun y => ![(Φ₃ y).1 0, (Φ₃ y).1 1, (Φ₃ y).2]) (by
      rw [← cq]
      refine continuousOn_pi.2 fun i => ?_
      have a := continuousOn_pi.1 (continuous_fst.comp_continuousOn c₃)
      fin_cases i
      · exact a 0
      · exact a 1
      · exact continuous_snd.comp_continuousOn c₃)
    (fun y hy i hi => by
      have hi' : y i = -1 := hi
      have b := bd y hy i (by rw [hi']; norm_num)
      fin_cases i
      · show (Φ₃ y).1 0 ≤ 0
        rw [b]; show y 0 - ζ 0 ≤ 0
        have : y 0 = -1 := hi'
        rw [this]; linarith [(abs_lt.1 ζ0).1]
      · show (Φ₃ y).1 1 ≤ 0
        rw [b]; show y 1 - ζ 1 ≤ 0
        have : y 1 = -1 := hi'
        rw [this]; linarith [(abs_lt.1 ζ1).1]
      · show (Φ₃ y).2 ≤ 0
        rw [b]; show y 2 ≤ 0
        have : y 2 = -1 := hi'
        linarith)
    (fun y hy i hi => by
      have hi' : y i = 1 := hi
      have b := bd y hy i (by rw [hi']; norm_num)
      fin_cases i
      · show 0 ≤ (Φ₃ y).1 0
        rw [b]; show 0 ≤ y 0 - ζ 0
        have : y 0 = 1 := hi'
        rw [this]; linarith [(abs_lt.1 ζ0).2]
      · show 0 ≤ (Φ₃ y).1 1
        rw [b]; show 0 ≤ y 1 - ζ 1
        have : y 1 = 1 := hi'
        rw [this]; linarith [(abs_lt.1 ζ1).2]
      · show 0 ≤ (Φ₃ y).2
        rw [b]; show 0 ≤ y 2
        have : y 2 = 1 := hi'
        linarith)
  have a0 : (Φ₃ y).1 0 = 0 := congrFun e 0
  have a1 : (Φ₃ y).1 1 = 0 := congrFun e 1
  have a2 : (Φ₃ y).2 = 0 := congrFun e 2
  refine n₃ y (by rw [cq]; exact hy) (Prod.ext (funext fun i => ?_) a2)
  fin_cases i
  · exact a0
  · exact a1

/-- **One regular end is impossible,** for a box and two functions `F₁`, `F₂` of `(x, y, s)`. The zeros of `(F₁, F₂)` form two disjoint closed sets `Z₁`, `Z₂`; `Z₁` meets the boundary of the box in one point `(x₀, y₀, b₂)` only, `a₀ < x₀ < b₀`, `a₁ < y₀ < b₁`; near this point, for `s = b₂`, `F₁(x - x₀) ≤ 0` and `F₂(y - y₀) ≤ 0` only at the point. This is a contradiction. -/
theorem ends_box {F₁ F₂ : ℝ × ℝ × ℝ → ℝ} {a₀ b₀ a₁ b₁ a₂ b₂ x y r : ℝ} (h₂ : a₂ < b₂) (c₁ : Continuous F₁) (c₂ : Continuous F₂) {Z₁ Z₂ : Set (ℝ × ℝ × ℝ)} (k₁ : IsClosed Z₁) (k₂ : IsClosed Z₂) (dis : Disjoint Z₁ Z₂)
    (hZ : ∀ z ∈ Icc a₀ b₀ ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂, F₁ z = 0 → F₂ z = 0 → z ∈ Z₁ ∨ z ∈ Z₂) (hx : x ∈ Ioo a₀ b₀) (hy : y ∈ Ioo a₁ b₁) (mζ : (x, y, b₂) ∈ Z₁)
    (only : ∀ z ∈ Icc a₀ b₀ ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂, z ∈ Z₁ → F₁ z = 0 → F₂ z = 0 → (z.1 = a₀ ∨ z.1 = b₀) ∨ (z.2.1 = a₁ ∨ z.2.1 = b₁) ∨ (z.2.2 = a₂ ∨ z.2.2 = b₂) → z = (x, y, b₂)) (r0 : 0 < r)
    (reg : ∀ x' ∈ Icc a₀ b₀, ∀ y' ∈ Icc a₁ b₁, |x' - x| < r → |y' - y| < r → F₁ (x', y', b₂) * (x' - x) ≤ 0 → F₂ (x', y', b₂) * (y' - y) ≤ 0 → x' = x ∧ y' = y) : False := by
  have p₀ : 0 < (b₀ - a₀) / 2 := by linarith [hx.1, hx.2]
  have p₁ : 0 < (b₁ - a₁) / 2 := by linarith [hy.1, hy.2]
  have p₂ : 0 < (b₂ - a₂) / 2 := by linarith
  let m : (Fin 3 → ℝ) → ℝ × ℝ × ℝ := fun y => ((a₀ + b₀) / 2 + y 0 * ((b₀ - a₀) / 2), (a₁ + b₁) / 2 + y 1 * ((b₁ - a₁) / 2), (a₂ + b₂) / 2 + y 2 * ((b₂ - a₂) / 2))
  have cm : Continuous m := by fun_prop
  have crd : ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1, ∀ i, -1 ≤ y i ∧ y i ≤ 1 := fun y hy i => abs_le.1 (by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 hy))
  have mB : ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1, m y ∈ Icc a₀ b₀ ×ˢ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun y hy => by
    have q0 := crd y hy 0; have q1 := crd y hy 1; have q2 := crd y hy 2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [m] <;> nlinarith
  let ζ : Fin 3 → ℝ := ![(x - (a₀ + b₀) / 2) / ((b₀ - a₀) / 2), (y - (a₁ + b₁) / 2) / ((b₁ - a₁) / 2), 1]
  have z0 : ζ 0 * ((b₀ - a₀) / 2) = x - (a₀ + b₀) / 2 := div_mul_cancel₀ _ p₀.ne'
  have z1 : ζ 1 * ((b₁ - a₁) / 2) = y - (a₁ + b₁) / 2 := div_mul_cancel₀ _ p₁.ne'
  have z2 : ζ 2 = 1 := rfl
  have mz : m ζ = (x, y, b₂) := by
    simp only [m, z0, z1, z2]; ext <;> simp only <;> ring
  have inj : ∀ y, m y = m ζ → y = ζ := fun y e => by
    simp only [m, Prod.mk.injEq, add_right_inj] at e
    funext i; fin_cases i
    · exact mul_right_cancel₀ p₀.ne' e.1
    · exact mul_right_cancel₀ p₁.ne' e.2.1
    · exact mul_right_cancel₀ p₂.ne' e.2.2
  refine one_end (F := fun y => ![F₁ (m y), F₂ (m y)]) (Z₁ := m ⁻¹' Z₁) (Z₂ := m ⁻¹' Z₂) (ζ := ζ) (r := min (r / ((b₀ - a₀) / 2)) (r / ((b₁ - a₁) / 2))) ?_ (k₁.preimage cm) (k₂.preimage cm) (dis.preimage m) ?_ ?_ ?_ ?_ z2 ?_ (lt_min (div_pos r0 p₀) (div_pos r0 p₁)) ?_
  · refine (continuous_pi fun i => ?_).continuousOn
    fin_cases i
    · exact c₁.comp cm
    · exact c₂.comp cm
  · exact fun y hy e => hZ _ (mB y hy) (congrFun e 0) (congrFun e 1)
  · show m ζ ∈ Z₁; rw [mz]; exact mζ
  · show |(x - (a₀ + b₀) / 2) / ((b₀ - a₀) / 2)| < 1
    rw [abs_div, abs_of_pos p₀, div_lt_one p₀, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  · show |(y - (a₁ + b₁) / 2) / ((b₁ - a₁) / 2)| < 1
    rw [abs_div, abs_of_pos p₁, div_lt_one p₁, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  · intro y hy hyZ e
    have hy' := Metric.sphere_subset_closedBall hy
    refine inj y ((only _ (mB y hy') hyZ (congrFun e 0) (congrFun e 1) ?_).trans mz.symm)
    -- some coordinate is `±1`
    have ex : ∃ i, |y i| = 1 := by
      by_contra! k
      have := (pi_norm_lt_iff (x := y) one_pos).2 fun i => by
        rw [Real.norm_eq_abs]; exact lt_of_le_of_ne (abs_le.2 (crd y hy' i)) (k i)
      linarith [mem_sphere_zero_iff_norm.1 hy]
    obtain ⟨i, hi⟩ := ex
    have hi := (abs_eq zero_le_one).1 hi
    fin_cases i
    · refine Or.inl (hi.symm.imp (fun k => ?_) fun k => ?_) <;> have k : y 0 = _ := k <;> simp only [m, k] <;> ring
    · refine Or.inr (Or.inl (hi.symm.imp (fun k => ?_) fun k => ?_)) <;> have k : y 1 = _ := k <;> simp only [m, k] <;> ring
    · refine Or.inr (Or.inr (hi.symm.imp (fun k => ?_) fun k => ?_)) <;> have k : y 2 = _ := k <;> simp only [m, k] <;> ring
  · intro w hy y2 hr f0 f1
    have hy' := mB w (Metric.sphere_subset_closedBall hy)
    have e2 : m w = ((m w).1, (m w).2.1, b₂) := by ext <;> simp only [m, y2]; ring
    have d0 : (m w).1 - x = (w 0 - ζ 0) * ((b₀ - a₀) / 2) := by simp only [m]; linarith
    have d1 : (m w).2.1 - y = (w 1 - ζ 1) * ((b₁ - a₁) / 2) := by simp only [m]; linarith [z1]
    have n := fun i => norm_le_pi_norm (w - ζ) i
    simp only [Real.norm_eq_abs, Pi.sub_apply] at n
    have := reg _ hy'.1 _ hy'.2.1 (by
        rw [d0, abs_mul, abs_of_pos p₀, ← lt_div_iff₀ p₀]; exact (n 0).trans_lt (hr.trans_le (min_le_left _ _)))
      (by rw [d1, abs_mul, abs_of_pos p₁, ← lt_div_iff₀ p₁]; exact (n 1).trans_lt (hr.trans_le (min_le_right _ _)))
      (by
        rw [← e2, d0]; have f0 : F₁ (m w) * (w 0 - ζ 0) ≤ 0 := f0
        nlinarith)
      (by
        rw [← e2, d1]; have f1 : F₂ (m w) * (w 1 - ζ 1) ≤ 0 := f1
        nlinarith)
    exact inj w (by rw [mz, e2, this.1, this.2])

end Ends

/-! ## The sign of a quadruple of graphs of slope `≤ 1/8` -/

section Sign

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {t t' y u v h H x₁ x₂ : ℝ} {J : Set ℝ}

/-- The square with centre `(t, y)` and corners `A = (t + u, y + v)`, `B = (t - v, y + u)`, `C = (t - u, y - v)`, `D = (t + v, y - u)`, counterclockwise. `Up`: `A` and `C` are on or below the graphs of `f₁`, `f₃`; `B` and `D` are on or above the graphs of `f₂`, `f₄`. -/
def Up (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t y u v : ℝ) : Prop := y + v ≤ f₁ (t + u) ∧ f₂ (t - v) ≤ y + u ∧ y - v ≤ f₃ (t - u) ∧ f₄ (t + v) ≤ y - u
/-- The same with all four inequalities reversed. -/
def Dn (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t y u v : ℝ) : Prop := f₁ (t + u) ≤ y + v ∧ y + u ≤ f₂ (t - v) ∧ f₃ (t - u) ≤ y - v ∧ y - u ≤ f₄ (t + v)
/-- All four corners on their graphs (`u = v = 0` is allowed). -/
def On (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t y u v : ℝ) : Prop := f₁ (t + u) = y + v ∧ f₂ (t - v) = y + u ∧ f₃ (t - u) = y - v ∧ f₄ (t + v) = y - u

/-- `s(q) = +` at the place `t` (the place of a square is its centre). -/
def Pos (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t : ℝ) : Prop := ∃ y u v, Up f₁ f₂ f₃ f₄ t y u v
/-- `s(q) = -` at the place `t`. -/
def Neg (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t : ℝ) : Prop := ∃ y u v, Dn f₁ f₂ f₃ f₄ t y u v
/-- No square with its corners on the four graphs and its centre over `J`. -/
def Free (f₁ f₂ f₃ f₄ : ℝ → ℝ) (J : Set ℝ) : Prop := ∀ t ∈ J, ∀ y u v, ¬ On f₁ f₂ f₃ f₄ t y u v

/-- **Rule (1), first half:** the names move on by one and the sign changes. True by definition. -/
theorem pos_rot : Pos f₂ f₃ f₄ f₁ t ↔ Neg f₁ f₂ f₃ f₄ t := by
  constructor
  · rintro ⟨y, u, v, a, b, c, d⟩
    exact ⟨y, v, -u, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using d, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using a, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using b, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using c⟩
  · rintro ⟨y, u, v, a, b, c, d⟩
    exact ⟨y, -v, u, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using b, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using c, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using d, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using a⟩
theorem neg_rot : Neg f₂ f₃ f₄ f₁ t ↔ Pos f₁ f₂ f₃ f₄ t := by
  constructor
  · rintro ⟨y, u, v, a, b, c, d⟩
    exact ⟨y, v, -u, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using d, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using a, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using b, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using c⟩
  · rintro ⟨y, u, v, a, b, c, d⟩
    exact ⟨y, -v, u, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using b, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using c, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using d, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using a⟩
lemma free_rot (N : Free f₁ f₂ f₃ f₄ J) : Free f₂ f₃ f₄ f₁ J := fun t ht y u v ⟨a, b, c, d⟩ =>
  N t ht y v (-u) ⟨by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using d, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using a, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using b, by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using c⟩

/-- Reflection in a horizontal line: the corners are named `A, D, C, B`, the sign changes. -/
theorem pos_flip : Pos (fun x => -f₁ x) (fun x => -f₄ x) (fun x => -f₃ x) (fun x => -f₂ x) t ↔ Neg f₁ f₂ f₃ f₄ t := by
  constructor <;> rintro ⟨y, u, v, a, b, c, d⟩ <;> refine ⟨-y, u, -v, ?_, ?_, ?_, ?_⟩ <;> simp only [sub_neg_eq_add, ← sub_eq_add_neg] at * <;> linarith
/-- Reflection in a vertical line: the corners are named `A, D, C, B`, the sign stays. -/
theorem pos_flop : Pos (fun x => f₁ (-x)) (fun x => f₄ (-x)) (fun x => f₃ (-x)) (fun x => f₂ (-x)) t ↔ Pos f₁ f₂ f₃ f₄ (-t) := by
  have e1 : ∀ t u : ℝ, -t + -u = -(t + u) := fun t u => by ring
  have e2 : ∀ t u : ℝ, -t - -u = -(t - u) := fun t u => by ring
  have e3 : ∀ t u : ℝ, -(t + -u) = -t + u := fun t u => by ring
  have e4 : ∀ t u : ℝ, -(t - -u) = -t - u := fun t u => by ring
  constructor
  · rintro ⟨y, u, v, a, b, c, d⟩
    refine ⟨y, -u, v, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact a
    · rw [show -t - v = -(t + v) by ring]; linarith
    · rw [e2]; exact c
    · rw [show -t + v = -(t - v) by ring]; linarith
  · rintro ⟨y, u, v, a, b, c, d⟩
    refine ⟨y, -u, v, ?_, ?_, ?_, ?_⟩
    · show _ ≤ f₁ (-(t + -u)); rw [e3]; exact a
    · show f₄ (-(t - v)) ≤ _; rw [show -(t - v) = -t + v by ring]; linarith
    · show _ ≤ f₃ (-(t - -u)); rw [e4]; exact c
    · show f₂ (-(t + v)) ≤ _; rw [show -(t + v) = -t - v by ring]; linarith

/-- The sum of the four defects; the height of the centre cancels. -/
def Ee (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ := f₁ (t + z.1) - f₂ (t - z.2) + f₃ (t - z.1) - f₄ (t + z.2)

/-- The equation for `(u, v)` when the defect is distributed with the weights `p`; `w₁ = p₂ - p₄`, `w₂ = p₁ - p₃`. -/
noncomputable def KK (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((f₂ (p.1 - z.2) - f₄ (p.1 + z.2) + p.2.1 * Ee f₁ f₂ f₃ f₄ p.1 z) / 2, (f₁ (p.1 + z.1) - f₃ (p.1 - z.1) - p.2.2 * Ee f₁ f₂ f₃ f₄ p.1 z) / 2)

variable (l₁ : Lp f₁) (l₂ : Lp f₂) (l₃ : Lp f₃) (l₄ : Lp f₄)
include l₁ l₂ l₃ l₄

lemma Ee_lip {z z' : ℝ × ℝ} {d e : ℝ} (ht : |t - t'| ≤ e) (h1 : |z.1 - z'.1| ≤ d) (h2 : |z.2 - z'.2| ≤ d) : |Ee f₁ f₂ f₃ f₄ t z - Ee f₁ f₂ f₃ f₄ t' z'| ≤ (e + d) / 2 := by
  have a := abs_le.1 (l₁ (t + z.1) (t' + z'.1)); have b := abs_le.1 (l₂ (t - z.2) (t' - z'.2)); have c := abs_le.1 (l₃ (t - z.1) (t' - z'.1)); have k := abs_le.1 (l₄ (t + z.2) (t' + z'.2))
  have q1 : |t + z.1 - (t' + z'.1)| ≤ e + d := by rw [show t + z.1 - (t' + z'.1) = (t - t') + (z.1 - z'.1) by ring]; exact (abs_add_le _ _).trans (add_le_add ht h1)
  have q2 : |t - z.2 - (t' - z'.2)| ≤ e + d := by rw [show t - z.2 - (t' - z'.2) = (t - t') - (z.2 - z'.2) by ring]; exact (abs_sub _ _).trans (add_le_add ht h2)
  have q3 : |t - z.1 - (t' - z'.1)| ≤ e + d := by rw [show t - z.1 - (t' - z'.1) = (t - t') - (z.1 - z'.1) by ring]; exact (abs_sub _ _).trans (add_le_add ht h1)
  have q4 : |t + z.2 - (t' + z'.2)| ≤ e + d := by rw [show t + z.2 - (t' + z'.2) = (t - t') + (z.2 - z'.2) by ring]; exact (abs_add_le _ _).trans (add_le_add ht h2)
  simp only [Ee]
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, k.1, k.2]

lemma KK_lip {z z' : ℝ × ℝ} {w₁ w₂ d e : ℝ} (hw₁ : |w₁| ≤ 1) (hw₂ : |w₂| ≤ 1) (ht : |t - t'| ≤ e) (h1 : |z.1 - z'.1| ≤ d) (h2 : |z.2 - z'.2| ≤ d) :
    |(KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z).1 - (KK f₁ f₂ f₃ f₄ (t', w₁, w₂) z').1| ≤ 3 / 8 * (e + d) ∧ |(KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z).2 - (KK f₁ f₂ f₃ f₄ (t', w₁, w₂) z').2| ≤ 3 / 8 * (e + d) := by
  have a := abs_le.1 (l₁ (t + z.1) (t' + z'.1)); have b := abs_le.1 (l₂ (t - z.2) (t' - z'.2)); have c := abs_le.1 (l₃ (t - z.1) (t' - z'.1)); have k := abs_le.1 (l₄ (t + z.2) (t' + z'.2))
  have q1 : |t + z.1 - (t' + z'.1)| ≤ e + d := by rw [show t + z.1 - (t' + z'.1) = (t - t') + (z.1 - z'.1) by ring]; exact (abs_add_le _ _).trans (add_le_add ht h1)
  have q2 : |t - z.2 - (t' - z'.2)| ≤ e + d := by rw [show t - z.2 - (t' - z'.2) = (t - t') - (z.2 - z'.2) by ring]; exact (abs_sub _ _).trans (add_le_add ht h2)
  have q3 : |t - z.1 - (t' - z'.1)| ≤ e + d := by rw [show t - z.1 - (t' - z'.1) = (t - t') - (z.1 - z'.1) by ring]; exact (abs_sub _ _).trans (add_le_add ht h1)
  have q4 : |t + z.2 - (t' + z'.2)| ≤ e + d := by rw [show t + z.2 - (t' + z'.2) = (t - t') + (z.2 - z'.2) by ring]; exact (abs_add_le _ _).trans (add_le_add ht h2)
  have E := Ee_lip l₁ l₂ l₃ l₄ ht h1 h2
  have m : ∀ w : ℝ, |w| ≤ 1 → |w * (Ee f₁ f₂ f₃ f₄ t z - Ee f₁ f₂ f₃ f₄ t' z')| ≤ (e + d) / 2 := fun w hw => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans E
  have m1 := abs_le.1 (m w₁ hw₁); have m2 := abs_le.1 (m w₂ hw₂)
  simp only [KK]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, k.1, k.2, m1.1, m1.2, m2.1, m2.2]

/-- The square with given weights and given centre: existence. -/
lemma fix_exists {w₁ w₂ : ℝ} (hw₁ : |w₁| ≤ 1) (hw₂ : |w₂| ≤ 1) (t : ℝ) : ∃ z, KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z = z := by
  have c : ContractingWith (3 / 8) (KK f₁ f₂ f₃ f₄ (t, w₁, w₂)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    have := KK_lip l₁ l₂ l₃ l₄ (t := t) (t' := t) (e := 0) (z := z) (z' := z') (d := dist z z') hw₁ hw₂ (by simp) (by rw [← Real.dist_eq]; exact le_max_left _ _) (by rw [← Real.dist_eq]; exact le_max_right _ _)
    rw [Prod.dist_eq (x := KK _ _ _ _ _ z), Real.dist_eq, Real.dist_eq]
    push_cast
    rw [zero_add] at this
    exact max_le this.1 this.2
  exact ⟨_, c.fixedPoint_isFixedPt⟩

/-- Its dependence on the centre. -/
lemma fix_lip {w₁ w₂ : ℝ} (hw₁ : |w₁| ≤ 1) (hw₂ : |w₂| ≤ 1) {z z' : ℝ × ℝ} (hz : KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z = z) (hz' : KK f₁ f₂ f₃ f₄ (t', w₁, w₂) z' = z') : |z.1 - z'.1| ≤ 3 / 5 * |t - t'| ∧ |z.2 - z'.2| ≤ 3 / 5 * |t - t'| := by
  have := KK_lip l₁ l₂ l₃ l₄ (t := t) (t' := t') hw₁ hw₂ le_rfl (le_max_left |z.1 - z'.1| |z.2 - z'.2|) (le_max_right |z.1 - z'.1| |z.2 - z'.2|)
  rw [hz, hz'] at this
  have m := max_le this.1 this.2
  constructor
  · linarith [le_max_left |z.1 - z'.1| |z.2 - z'.2|]
  · linarith [le_max_right |z.1 - z'.1| |z.2 - z'.2|]

omit l₁ l₂ l₃ l₄ in
/-- An `Up` square solves the equation for its weights. -/
lemma up_weights (U : Up f₁ f₂ f₃ f₄ t y u v) (E0 : 0 < Ee f₁ f₂ f₃ f₄ t (u, v)) : ∃ w₁ w₂, |w₁| ≤ 1 ∧ |w₂| ≤ 1 ∧ KK f₁ f₂ f₃ f₄ (t, w₁, w₂) (u, v) = (u, v) := by
  obtain ⟨a, b, c, d⟩ := U
  have e : Ee f₁ f₂ f₃ f₄ t (u, v) = (f₁ (t + u) - y - v) - (f₂ (t - v) - y - u) + (f₃ (t - u) - y + v) - (f₄ (t + v) - y + u) := by simp only [Ee]; ring
  refine ⟨((f₄ (t + v) - y + u) - (f₂ (t - v) - y - u)) / Ee f₁ f₂ f₃ f₄ t (u, v), ((f₁ (t + u) - y - v) - (f₃ (t - u) - y + v)) / Ee f₁ f₂ f₃ f₄ t (u, v), ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos E0, div_le_one E0, abs_le]; constructor <;> linarith
  · rw [abs_div, abs_of_pos E0, div_le_one E0, abs_le]; constructor <;> linarith
  · simp only [KK, div_mul_cancel₀ _ E0.ne']
    ext <;> simp only <;> ring
omit l₁ l₂ l₃ l₄ in
lemma dn_weights (U : Dn f₁ f₂ f₃ f₄ t y u v) (E0 : Ee f₁ f₂ f₃ f₄ t (u, v) < 0) : ∃ w₁ w₂, |w₁| ≤ 1 ∧ |w₂| ≤ 1 ∧ KK f₁ f₂ f₃ f₄ (t, w₁, w₂) (u, v) = (u, v) := by
  obtain ⟨a, b, c, d⟩ := U
  have e : Ee f₁ f₂ f₃ f₄ t (u, v) = (f₁ (t + u) - y - v) - (f₂ (t - v) - y - u) + (f₃ (t - u) - y + v) - (f₄ (t + v) - y + u) := by simp only [Ee]; ring
  have E1 : 0 < |Ee f₁ f₂ f₃ f₄ t (u, v)| := abs_pos.2 E0.ne
  refine ⟨((f₄ (t + v) - y + u) - (f₂ (t - v) - y - u)) / Ee f₁ f₂ f₃ f₄ t (u, v), ((f₁ (t + u) - y - v) - (f₃ (t - u) - y + v)) / Ee f₁ f₂ f₃ f₄ t (u, v), ?_, ?_, ?_⟩
  · rw [abs_div, div_le_one E1, abs_of_neg E0, abs_le]; constructor <;> linarith
  · rw [abs_div, div_le_one E1, abs_of_neg E0, abs_le]; constructor <;> linarith
  · simp only [KK, div_mul_cancel₀ _ E0.ne]
    ext <;> simp only <;> ring

omit l₁ l₂ l₃ l₄ in
/-- If the defect of a weighted square is zero, all corners are on their graphs. -/
lemma fix_on {w₁ w₂ : ℝ} {z : ℝ × ℝ} (hz : KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z = z) (e : Ee f₁ f₂ f₃ f₄ t z = 0) : ∃ y, On f₁ f₂ f₃ f₄ t y z.1 z.2 := by
  have a := congrArg Prod.fst hz; have b := congrArg Prod.snd hz
  simp only [KK, e, mul_zero, add_zero, sub_zero] at a b
  simp only [Ee] at e
  refine ⟨(f₁ (t + z.1) + f₃ (t - z.1)) / 2, ?_, ?_, ?_, ?_⟩ <;> linarith

omit l₁ l₂ l₃ l₄ in
/-- The weights `(½, 0, ½, 0)` for a defect `> 0`: an `Up` square. -/
lemma fix_up {z : ℝ × ℝ} (hz : KK f₁ f₂ f₃ f₄ (t, 0, 0) z = z) (e : 0 ≤ Ee f₁ f₂ f₃ f₄ t z) : Pos f₁ f₂ f₃ f₄ t := by
  have a := congrArg Prod.fst hz; have b := congrArg Prod.snd hz
  simp only [KK, zero_mul, add_zero, sub_zero] at a b
  simp only [Ee] at e
  exact ⟨(f₂ (t - z.2) + f₄ (t + z.2)) / 2, z.1, z.2, by linarith, by linarith, by linarith, by linarith⟩
omit l₁ l₂ l₃ l₄ in
lemma fix_dn {z : ℝ × ℝ} (hz : KK f₁ f₂ f₃ f₄ (t, 0, 0) z = z) (e : Ee f₁ f₂ f₃ f₄ t z ≤ 0) : Neg f₁ f₂ f₃ f₄ t := by
  have a := congrArg Prod.fst hz; have b := congrArg Prod.snd hz
  simp only [KK, zero_mul, add_zero, sub_zero] at a b
  simp only [Ee] at e
  exact ⟨(f₂ (t - z.2) + f₄ (t + z.2)) / 2, z.1, z.2, by linarith, by linarith, by linarith, by linarith⟩

/-- **The defect has one sign over the whole window, for all weights.** -/
theorem one_sign (hJ : J.OrdConnected) (N : Free f₁ f₂ f₃ f₄ J) : (∀ t ∈ J, ∀ w₁ w₂ z, |w₁| ≤ 1 → |w₂| ≤ 1 → KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z = z → 0 < Ee f₁ f₂ f₃ f₄ t z) ∨ ∀ t ∈ J, ∀ w₁ w₂ z, |w₁| ≤ 1 → |w₂| ≤ 1 → KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z = z → Ee f₁ f₂ f₃ f₄ t z < 0 := by
  classical
  have c₁ := l₁.continuous; have c₂ := l₂.continuous; have c₃ := l₃.continuous; have c₄ := l₄.continuous
  -- the set of the weighted squares is the image of a connected set under a continuous map
  let T : Set (ℝ × ℝ × ℝ) := J ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1
  have cT : IsPreconnected T := (isPreconnected_iff_ordConnected.2 hJ).prod (isPreconnected_Icc.prod isPreconnected_Icc)
  have ex : ∀ p : ℝ × ℝ × ℝ, ∃ z, p ∈ T → KK f₁ f₂ f₃ f₄ p z = z := fun p => by
    by_cases hp : p ∈ T
    · obtain ⟨z, hz⟩ := fix_exists l₁ l₂ l₃ l₄ (abs_le.2 hp.2.1) (abs_le.2 hp.2.2) p.1
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ζ hζ using ex
  have kK : ∀ z, Continuous fun p => KK f₁ f₂ f₃ f₄ p z := fun z => by unfold KK Ee; fun_prop
  have cζ : ContinuousOn ζ T := fun p hp => by
    have lim : Tendsto (fun p' => 8 / 5 * dist (KK f₁ f₂ f₃ f₄ p' (ζ p)) (KK f₁ f₂ f₃ f₄ p (ζ p))) (𝓝[T] p) (𝓝 0) := by
      have := (((kK (ζ p)).dist (continuous_const (y := KK f₁ f₂ f₃ f₄ p (ζ p)))).const_mul (8 / 5)).tendsto p
      simp only [dist_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (eventually_nhdsWithin_of_forall fun p' hp' => ?_) lim
    have := KK_lip l₁ l₂ l₃ l₄ (t := p'.1) (t' := p'.1) (e := 0) (z := ζ p') (z' := ζ p) (d := dist (ζ p') (ζ p)) (abs_le.2 hp'.2.1) (abs_le.2 hp'.2.2) (by simp) (by rw [← Real.dist_eq]; exact le_max_left _ _) (by rw [← Real.dist_eq]; exact le_max_right _ _)
    have k : dist (KK f₁ f₂ f₃ f₄ p' (ζ p')) (KK f₁ f₂ f₃ f₄ p' (ζ p)) ≤ 3 / 8 * dist (ζ p') (ζ p) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; rw [zero_add] at this; exact max_le this.1 this.2
    rw [hζ p' hp'] at k
    have tr := dist_triangle (ζ p') (KK f₁ f₂ f₃ f₄ p' (ζ p)) (ζ p)
    nth_rewrite 4 [← hζ p hp] at tr
    linarith
  have cE : ContinuousOn (fun p => Ee f₁ f₂ f₃ f₄ p.1 (ζ p)) T := by
    have : Continuous fun q : ℝ × ℝ × ℝ => Ee f₁ f₂ f₃ f₄ q.1 q.2 := by unfold Ee; fun_prop
    exact this.comp_continuousOn (continuousOn_fst.prodMk cζ)
  have ne : ∀ p ∈ T, Ee f₁ f₂ f₃ f₄ p.1 (ζ p) ≠ 0 := fun p hp e => by
    obtain ⟨y, hy⟩ := fix_on (hζ p hp) e
    exact N p.1 hp.1 _ _ _ hy
  have uniq : ∀ t ∈ J, ∀ w₁ w₂ z, |w₁| ≤ 1 → |w₂| ≤ 1 → KK f₁ f₂ f₃ f₄ (t, w₁, w₂) z = z → (t, w₁, w₂) ∈ T ∧ z = ζ (t, w₁, w₂) := fun t ht w₁ w₂ z h1 h2 hz => by
    have m : (t, w₁, w₂) ∈ T := ⟨ht, abs_le.1 h1, abs_le.1 h2⟩
    have := fix_lip l₁ l₂ l₃ l₄ h1 h2 hz (hζ _ m)
    simp only [sub_self, abs_zero, mul_zero] at this
    exact ⟨m, Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 this.1)) (sub_eq_zero.1 (abs_nonpos_iff.1 this.2))⟩
  by_cases k : ∃ p ∈ T, Ee f₁ f₂ f₃ f₄ p.1 (ζ p) < 0
  · right
    obtain ⟨p, hp, ep⟩ := k
    intro t ht w₁ w₂ z h1 h2 hz
    obtain ⟨m, rfl⟩ := uniq t ht w₁ w₂ z h1 h2 hz
    by_contra! c
    obtain ⟨q, hq, eq⟩ := cT.intermediate_value hp m cE ⟨ep.le, c⟩
    exact ne q hq eq
  · left
    push Not at k
    intro t ht w₁ w₂ z h1 h2 hz
    obtain ⟨m, rfl⟩ := uniq t ht w₁ w₂ z h1 h2 hz
    exact lt_of_le_of_ne (k _ m) (ne _ m).symm

/-- **The sign.** Four graphs of slope `≤ 1/8` without a joint square whose centre is over the interval `J`. Either there is an `Up` square over every place of `J` and no `Dn` square over any, or the other way round. So `s(q)` exists, it does not depend on the place, and **every choice of the free corner gives the same sign** (a near-square with any corner free is an `Up` or a `Dn` square). -/
theorem sign (hJ : J.OrdConnected) (N : Free f₁ f₂ f₃ f₄ J) : ((∀ t ∈ J, Pos f₁ f₂ f₃ f₄ t) ∧ ∀ t ∈ J, ¬ Neg f₁ f₂ f₃ f₄ t) ∨ ((∀ t ∈ J, Neg f₁ f₂ f₃ f₄ t) ∧ ∀ t ∈ J, ¬ Pos f₁ f₂ f₃ f₄ t) := by
  have z0 : |(0 : ℝ)| ≤ 1 := by simp
  have on : ∀ {t y u v}, Ee f₁ f₂ f₃ f₄ t (u, v) = (f₁ (t + u) - y - v) - (f₂ (t - v) - y - u) + (f₃ (t - u) - y + v) - (f₄ (t + v) - y + u) := fun {t y u v} => by simp only [Ee]; ring
  rcases one_sign l₁ l₂ l₃ l₄ hJ N with k | k
  · left
    refine ⟨fun t ht => ?_, fun t ht ⟨y, u, v, D⟩ => ?_⟩
    · obtain ⟨z, hz⟩ := fix_exists l₁ l₂ l₃ l₄ z0 z0 t
      exact fix_up hz (k t ht 0 0 z z0 z0 hz).le
    · have e := on (t := t) (y := y) (u := u) (v := v)
      obtain ⟨a, b, c, d⟩ := D
      rcases lt_or_ge (Ee f₁ f₂ f₃ f₄ t (u, v)) 0 with q | q
      · obtain ⟨w₁, w₂, h1, h2, hz⟩ := dn_weights ⟨a, b, c, d⟩ q
        exact lt_asymm q (k t ht w₁ w₂ _ h1 h2 hz)
      · exact N t ht y u v ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right
    refine ⟨fun t ht => ?_, fun t ht ⟨y, u, v, D⟩ => ?_⟩
    · obtain ⟨z, hz⟩ := fix_exists l₁ l₂ l₃ l₄ z0 z0 t
      exact fix_dn hz (k t ht 0 0 z z0 z0 hz).le
    · have e := on (t := t) (y := y) (u := u) (v := v)
      obtain ⟨a, b, c, d⟩ := D
      rcases lt_or_ge 0 (Ee f₁ f₂ f₃ f₄ t (u, v)) with q | q
      · obtain ⟨w₁, w₂, h1, h2, hz⟩ := up_weights ⟨a, b, c, d⟩ q
        exact lt_asymm q (k t ht w₁ w₂ _ h1 h2 hz)
      · exact N t ht y u v ⟨by linarith, by linarith, by linarith, by linarith⟩

end Sign

/-! ## Rule (2): the sign and the alternating area, `κ = 1` -/

section Area

open ParW368 (Pr P4 Al Dx Da Db P4_line path_level bar_level)

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ} {t t' h H x₁ x₂ : ℝ} {J : Set ℝ}

lemma mono_of_steps {G : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → G s - C * (t - s) ^ 2 ≤ G t) : G a ≤ G b := by
  have st : ∀ n : ℕ, 0 < n → G a - C * (b - a) ^ 2 / n ≤ G b := fun n hn => by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have k : ∀ i : ℕ, i ≤ n → G a - i * (C * ((b - a) / n) ^ 2) ≤ G (a + i * ((b - a) / n)) := fun i => by
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have d0 : 0 ≤ (b - a) / n := div_nonneg (by linarith) n0.le
        have mem : ∀ j : ℕ, j ≤ n → a + j * ((b - a) / n) ∈ Icc a b := fun j hj => by
          have : (j : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) d0
          rw [mul_div_cancel₀ _ n0.ne'] at this
          exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) d0], by linarith⟩
        have := h _ (mem i (by omega)) _ (mem (i + 1) hi) (by push_cast; linarith)
        have e := ih (by omega)
        push_cast at this ⊢
        rw [show a + (i + 1) * ((b - a) / n) - (a + i * ((b - a) / n)) = (b - a) / n by ring] at this
        linarith
    have := k n le_rfl
    rw [mul_div_cancel₀ _ n0.ne', add_sub_cancel] at this
    calc G a - C * (b - a) ^ 2 / n = G a - n * (C * ((b - a) / n) ^ 2) := by field_simp
      _ ≤ G b := this
  have lim : Tendsto (fun n : ℕ => G a - C * (b - a) ^ 2 / n) atTop (𝓝 (G a - 0)) := tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at lim
  exact le_of_tendsto lim (eventually_atTop.2 ⟨1, fun n hn => st n hn⟩)

/-- The coordinates `(x_A, a, b)` of Proposition 22, from the centre and the half diagonal. -/
def cc (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ := (t + z.1, -z.2 - z.1, z.1 - z.2)

lemma cc_near {z : ℝ × ℝ} (hz : KK f₁ f₂ f₃ f₄ (t, 0, 1) z = z) : Da f₂ f₃ (cc t z) = 0 ∧ Db f₃ f₄ (cc t z) = 0 ∧ Dx f₁ f₂ f₃ f₄ (cc t z) = Ee f₁ f₂ f₃ f₄ t z := by
  have a := congrArg Prod.fst hz; have b := congrArg Prod.snd hz
  simp only [KK, zero_mul, add_zero, one_mul, Ee] at a b
  simp only [Da, Db, Dx, cc, Ee]
  rw [show t + z.1 + (-z.2 - z.1) = t - z.2 by ring, show t - z.2 - (z.1 - z.2) = t - z.1 by ring, show t + z.1 - (z.1 - z.2) = t + z.2 by ring]
  exact ⟨by linarith, by linarith, by ring⟩

variable (l₁ : Lp f₁) (l₂ : Lp f₂) (l₃ : Lp f₃) (l₄ : Lp f₄)
include l₁ l₂ l₃ l₄

lemma step_alg {x a b x' a' b' s d : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (d0 : 0 ≤ d) (n1 : f₃ (x + a - b) - f₂ (x + a) - a = 0) (n2 : f₄ (x - b) - f₃ (x + a - b) + b = 0) (n3 : 0 ≤ f₁ x - f₂ (x + a) + f₃ (x + a - b) - f₄ (x - b))
    (dx : 2 / 5 * d ≤ x' - x ∧ x' - x ≤ 8 / 5 * d) (da : |a' - a| ≤ 6 / 5 * d) (db : |b' - b| ≤ 6 / 5 * d) :
    -(8 * d ^ 2) ≤ Dx f₁ f₂ f₃ f₄ (x + s * (x' - x), a + s * (a' - a), b + s * (b' - b)) * (x' - x) + Da f₂ f₃ (x + s * (x' - x), a + s * (a' - a), b + s * (b' - b)) * (a' - a) + Db f₃ f₄ (x + s * (x' - x), a + s * (a' - a), b + s * (b' - b)) * (b' - b) := by
  have sm : ∀ {r c : ℝ}, |r| ≤ c → -c ≤ s * r ∧ s * r ≤ c := fun {r c} hr => abs_le.1 (by
    rw [abs_mul, abs_of_pos hs.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans hr)
  have sx := sm (abs_le.2 ⟨by linarith [dx.1], dx.2⟩ : |x' - x| ≤ 8 / 5 * d)
  have sa := sm da; have sb := sm db
  simp only [Da, Db, Dx]
  set X := x + s * (x' - x)
  set A := a + s * (a' - a)
  set B := b + s * (b' - b)
  have w1 := abs_le.1 (l₁ X x); have w2 := abs_le.1 (l₂ (X + A) (x + a)); have w3 := abs_le.1 (l₃ (X + A - B) (x + a - b)); have w4 := abs_le.1 (l₄ (X - B) (x - b))
  have v1 : |X - x| ≤ 8 / 5 * d := by rw [abs_le]; constructor <;> linarith [sx.1, sx.2]
  have v2 : |X + A - (x + a)| ≤ 14 / 5 * d := by rw [abs_le]; constructor <;> linarith [sx.1, sx.2, sa.1, sa.2]
  have v3 : |X + A - B - (x + a - b)| ≤ 4 * d := by rw [abs_le]; constructor <;> linarith [sx.1, sx.2, sa.1, sa.2, sb.1, sb.2]
  have v4 : |X - B - (x - b)| ≤ 14 / 5 * d := by rw [abs_le]; constructor <;> linarith [sx.1, sx.2, sb.1, sb.2]
  have ka : |f₃ (X + A - B) - f₂ (X + A) - A| ≤ 41 / 20 * d := by rw [abs_le]; constructor <;> linarith [sa.1, sa.2]
  have kb : |f₄ (X - B) - f₃ (X + A - B) + B| ≤ 41 / 20 * d := by rw [abs_le]; constructor <;> linarith [sb.1, sb.2]
  have kx : -(7 / 5 * d) ≤ f₁ X - f₂ (X + A) + f₃ (X + A - B) - f₄ (X - B) := by linarith
  have m1 := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul ka da (abs_nonneg _) (by positivity)))
  have m2 := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul kb db (abs_nonneg _) (by positivity)))
  have m3 : -(7 / 5 * d) * (x' - x) ≤ (f₁ X - f₂ (X + A) + f₃ (X + A - B) - f₄ (X - B)) * (x' - x) := mul_le_mul_of_nonneg_right kx (by linarith [dx.1])
  have m4 : d * (x' - x) ≤ d * (8 / 5 * d) := mul_le_mul_of_nonneg_left dx.2 d0
  generalize f₁ X - f₂ (X + A) + f₃ (X + A - B) - f₄ (X - B) = K1 at *
  generalize f₃ (X + A - B) - f₂ (X + A) - A = K2 at *
  generalize f₄ (X - B) - f₃ (X + A - B) + B = K3 at *
  nlinarith only [sq_nonneg d, m1.1, m2.1, m3, m4]

/-- One small step along the near-squares. -/
lemma level_step {z z' : ℝ × ℝ} (hz : KK f₁ f₂ f₃ f₄ (t, 0, 1) z = z) (hz' : KK f₁ f₂ f₃ f₄ (t', 0, 1) z' = z') (tt : t ≤ t') (E0 : 0 ≤ Ee f₁ f₂ f₃ f₄ t z) :
    P4 f₁ f₂ f₃ f₄ (cc t z) - 8 * (t' - t) ^ 2 ≤ P4 f₁ f₂ f₃ f₄ (cc t' z') := by
  obtain ⟨n1, n2, n3⟩ := cc_near hz
  obtain ⟨q1, q2⟩ := fix_lip l₁ l₂ l₃ l₄ (by simp) (by simp) hz' hz
  rw [abs_of_nonneg (by linarith : 0 ≤ t' - t)] at q1 q2
  have q1 := abs_le.1 q1; have q2 := abs_le.1 q2
  set d := t' - t with hd
  have d0 : 0 ≤ d := by linarith
  have L := P4_line l₁.continuous l₂.continuous l₃.continuous l₄.continuous (cc t z) (cc t' z' - cc t z)
  obtain ⟨s, hs, es⟩ := exists_hasDerivAt_eq_slope _ _ one_pos (fun s _ => (L s).continuousAt.continuousWithinAt) (fun s _ => L s)
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one] at es
  rcases hc : cc t z with ⟨x, a, b⟩
  rcases hc' : cc t' z' with ⟨x', a', b'⟩
  rw [hc] at n1 n2 n3 es; rw [hc'] at es
  simp only [cc, Prod.mk.injEq] at hc hc'
  obtain ⟨c1, c2, c3⟩ := hc; obtain ⟨c1', c2', c3'⟩ := hc'
  have dx : 2 / 5 * d ≤ x' - x ∧ x' - x ≤ 8 / 5 * d := by constructor <;> linarith [q1.1, q1.2]
  have da : |a' - a| ≤ 6 / 5 * d := by rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have db : |b' - b| ≤ 6 / 5 * d := by rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have := step_alg l₁ l₂ l₃ l₄ hs d0 n1 n2 (by rw [← n3] at E0; exact E0) dx da db
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at es
  rw [es] at this; linarith

omit l₁ in
/-- The level of a near-square is `𝒜(x_A)` up to `½H²`. -/
lemma level_near (c₁ : Continuous f₁) (r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H) (r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H) (r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H) {x a b : ℝ} (ha : Da f₂ f₃ (x, a, b) = 0) (hb : Db f₃ f₄ (x, a, b) = 0) :
    Al f₁ f₂ f₃ f₄ x - H ^ 2 / 2 ≤ P4 f₁ f₂ f₃ f₄ (x, a, b) ∧ P4 f₁ f₂ f₃ f₄ (x, a, b) ≤ Al f₁ f₂ f₃ f₄ x + H ^ 2 / 2 := by
  have c₂ := l₂.continuous; have c₃ := l₃.continuous; have c₄ := l₄.continuous
  simp only [Da, Db] at ha hb
  constructor
  · refine (bar_level c₂ c₃ c₄ r₂ r₃ r₄ x b).trans ?_
    have L := P4_line c₁ c₂ c₃ c₄ (x, a, b) (0, -a, 0)
    obtain ⟨s, hs, es⟩ := exists_hasDerivAt_eq_slope _ _ one_pos (fun s _ => (L s).continuousAt.continuousWithinAt) (fun s _ => L s)
    simp only [Da, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add, one_mul, zero_mul, sub_zero, div_one, add_neg_cancel] at es
    have w2 := abs_le.1 (l₂ (x + (a + s * -a)) (x + a)); have w3 := abs_le.1 (l₃ (x + (a + s * -a) - b) (x + a - b))
    rw [show x + (a + s * -a) - (x + a) = -(s * a) by ring, abs_neg, abs_mul, abs_of_pos hs.1] at w2
    rw [show x + (a + s * -a) - b - (x + a - b) = -(s * a) by ring, abs_neg, abs_mul, abs_of_pos hs.1] at w3
    have p := mul_nonneg hs.1.le (abs_nonneg a)
    rcases abs_cases a with k | k <;> rw [k.1] at w2 w3 p
    · nlinarith [mul_nonneg k.2 (by linarith [w2.1, w3.2] : 0 ≤ f₃ (x + (a + s * -a) - b) - f₂ (x + (a + s * -a)) - (a + s * -a))]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ -a) (by nlinarith [w2.2, w3.1] : 0 ≤ -(f₃ (x + (a + s * -a) - b) - f₂ (x + (a + s * -a)) - (a + s * -a)))]
  · refine le_trans ?_ (path_level (f₁ := f₁) c₂ c₃ c₄ r₂ r₃ r₄ x a).2
    have L := P4_line c₁ c₂ c₃ c₄ (x, a, b) (0, 0, -b)
    obtain ⟨s, hs, es⟩ := exists_hasDerivAt_eq_slope _ _ one_pos (fun s _ => (L s).continuousAt.continuousWithinAt) (fun s _ => L s)
    simp only [Db, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add, one_mul, zero_mul, sub_zero, div_one, add_neg_cancel] at es
    have w4 := abs_le.1 (l₄ (x - (b + s * -b)) (x - b)); have w3 := abs_le.1 (l₃ (x + a - (b + s * -b)) (x + a - b))
    rw [show x - (b + s * -b) - (x - b) = s * b by ring, abs_mul, abs_of_pos hs.1] at w4
    rw [show x + a - (b + s * -b) - (x + a - b) = s * b by ring, abs_mul, abs_of_pos hs.1] at w3
    have p := mul_nonneg hs.1.le (abs_nonneg b)
    rcases abs_cases b with k | k <;> rw [k.1] at w4 w3 p
    · nlinarith [mul_nonneg k.2 (by linarith [w4.1, w3.2] : 0 ≤ -(f₄ (x - (b + s * -b)) - f₃ (x + a - (b + s * -b)) + (b + s * -b)))]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ -b) (by nlinarith [w4.2, w3.1] : 0 ≤ f₄ (x - (b + s * -b)) - f₃ (x + a - (b + s * -b)) + (b + s * -b))]

/-- **Rule (2), `s = +`, with `κ = 1`.** The values of the four graphs lie in an interval of length `H`. If the sign is `+` at one place of `J`, the alternating area over a window that keeps the distance `½H` from the ends of `J` is at least `-H²`. -/
theorem area_pos (hJ : J.OrdConnected) (N : Free f₁ f₂ f₃ f₄ J) (r₁ : ∀ x, h ≤ f₁ x ∧ f₁ x ≤ h + H) (r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H) (r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H) (r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H)
    (hP : ∃ t ∈ J, Pos f₁ f₂ f₃ f₄ t) (hx : x₁ ≤ x₂) (h1 : x₁ - H / 2 ∈ J) (h2 : x₂ + H / 2 ∈ J) : -H ^ 2 ≤ ∫ x in x₁..x₂, (f₁ x - f₂ x + f₃ x - f₄ x) := by
  have H0 : 0 ≤ H := by linarith [(r₁ 0).1, (r₁ 0).2]
  have pos : ∀ t ∈ J, ∀ z, KK f₁ f₂ f₃ f₄ (t, 0, 1) z = z → 0 < Ee f₁ f₂ f₃ f₄ t z := by
    rcases one_sign l₁ l₂ l₃ l₄ hJ N with k | k
    · exact fun t ht z hz => k t ht 0 1 z (by simp) (by simp) hz
    · exfalso
      obtain ⟨t, ht, y, u, v, U⟩ := hP
      have e : Ee f₁ f₂ f₃ f₄ t (u, v) = (f₁ (t + u) - y - v) - (f₂ (t - v) - y - u) + (f₃ (t - u) - y + v) - (f₄ (t + v) - y + u) := by simp only [Ee]; ring
      obtain ⟨a, b, c, d⟩ := U
      rcases lt_or_ge 0 (Ee f₁ f₂ f₃ f₄ t (u, v)) with q | q
      · obtain ⟨w₁, w₂, h1, h2, hz⟩ := up_weights ⟨a, b, c, d⟩ q
        exact lt_asymm q (k t ht w₁ w₂ _ h1 h2 hz)
      · exact N t ht y u v ⟨by linarith, by linarith, by linarith, by linarith⟩
  choose ζ hζ using fun t => fix_exists l₁ l₂ l₃ l₄ (w₁ := 0) (w₂ := 1) (by simp) (by simp) t
  have cu : Continuous fun t => t + (ζ t).1 := by
    have : LipschitzWith (3 / 5) fun t => (ζ t).1 := LipschitzWith.of_dist_le_mul fun t t' => by
      rw [Real.dist_eq, Real.dist_eq]; push_cast; exact (fix_lip l₁ l₂ l₃ l₄ (by simp) (by simp) (hζ t) (hζ t')).1
    exact continuous_id.add this.continuous
  have bu : ∀ t, -(H / 2) ≤ (ζ t).1 ∧ (ζ t).1 ≤ H / 2 := fun t => by
    have a := congrArg Prod.fst (hζ t)
    simp only [KK, zero_mul, add_zero] at a
    have := r₂ (t - (ζ t).2); have := r₄ (t + (ζ t).2)
    constructor <;> linarith
  -- the near-squares with `A` over `x₁` and over `x₂`
  have at' : ∀ x, ∃ t ∈ Icc (x - H / 2) (x + H / 2), t + (ζ t).1 = x := fun x => by
    have := intermediate_value_Icc (by linarith : x - H / 2 ≤ x + H / 2) cu.continuousOn
    exact this ⟨by linarith [(bu (x - H / 2)).2], by linarith [(bu (x + H / 2)).1]⟩
  obtain ⟨t₁, m1, e1⟩ := at' x₁
  obtain ⟨t₂, m2, e2⟩ := at' x₂
  have t12 : t₁ ≤ t₂ := by
    by_contra! c
    have := abs_le.1 (fix_lip l₁ l₂ l₃ l₄ (by simp) (by simp) (hζ t₁) (hζ t₂)).1
    rw [abs_of_pos (by linarith : 0 < t₁ - t₂)] at this
    linarith [this.1]
  have mono := mono_of_steps (G := fun t => P4 f₁ f₂ f₃ f₄ (cc t (ζ t))) (C := 8) t12 (fun s hs t _ st => level_step l₁ l₂ l₃ l₄ (hζ s) (hζ t) st (pos s (hJ.out h1 h2 ⟨by linarith [hs.1, m1.1], by linarith [hs.2, m2.2]⟩) _ (hζ s)).le)
  have n1 := level_near l₂ l₃ l₄ l₁.continuous r₂ r₃ r₄ (cc_near (hζ t₁)).1 (cc_near (hζ t₁)).2.1
  have n2 := level_near l₂ l₃ l₄ l₁.continuous r₂ r₃ r₄ (cc_near (hζ t₂)).1 (cc_near (hζ t₂)).2.1
  rw [e1] at n1; rw [e2] at n2
  have I : ∀ {k : ℝ → ℝ}, Lp k → ∀ a b, IntervalIntegrable k volume a b := fun lk a b => lk.continuous.intervalIntegrable a b
  have d : ∀ {k : ℝ → ℝ}, Lp k → Pr k x₂ - Pr k x₁ = ∫ t in x₁..x₂, k t := fun lk => intervalIntegral.integral_interval_sub_left (I lk _ _) (I lk _ _)
  rw [intervalIntegral.integral_sub (((I l₁ _ _).sub (I l₂ _ _)).add (I l₃ _ _)) (I l₄ _ _), intervalIntegral.integral_add ((I l₁ _ _).sub (I l₂ _ _)) (I l₃ _ _), intervalIntegral.integral_sub (I l₁ _ _) (I l₂ _ _), ← d l₁, ← d l₂, ← d l₃, ← d l₄]
  simp only [cc, e1, e2] at mono
  simp only [Al] at n1 n2
  linarith [n1.1, n2.2]

/-- **Rule (2), `s = -`.** -/
theorem area_neg (hJ : J.OrdConnected) (N : Free f₁ f₂ f₃ f₄ J) (r₁ : ∀ x, h ≤ f₁ x ∧ f₁ x ≤ h + H) (r₂ : ∀ x, h ≤ f₂ x ∧ f₂ x ≤ h + H) (r₃ : ∀ x, h ≤ f₃ x ∧ f₃ x ≤ h + H) (r₄ : ∀ x, h ≤ f₄ x ∧ f₄ x ≤ h + H)
    (hP : ∃ t ∈ J, Neg f₁ f₂ f₃ f₄ t) (hx : x₁ ≤ x₂) (h1 : x₁ - H / 2 ∈ J) (h2 : x₂ + H / 2 ∈ J) : ∫ x in x₁..x₂, (f₁ x - f₂ x + f₃ x - f₄ x) ≤ H ^ 2 := by
  obtain ⟨t, ht, k⟩ := hP
  have := area_pos l₂ l₃ l₄ l₁ hJ (free_rot N) r₂ r₃ r₄ r₁ ⟨t, ht, pos_rot.2 k⟩ hx h1 h2
  rw [show (∫ x in x₁..x₂, (f₂ x - f₃ x + f₄ x - f₁ x)) = -∫ x in x₁..x₂, (f₁ x - f₂ x + f₃ x - f₄ x) by rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring] at this
  linarith

end Area

/-! ## Runs, caps without any regularity, charts -/

section Charts

open ParW367 (PS NoSq side_fun branch_left cap_inside cap_outside)
open ParW366 (DArc)

variable {S A G : Set ℂ} {L R H h X ρ : ℝ} {p q f r r' f₁ f₂ f₃ f₄ : ℝ → ℝ}

/-- **A right cap with its two runs,** as a set: an arc that runs on the graph of `f` from `x = L` to `x = R`, then in `x ≥ R`, then back on the graph of `g`. Nothing is asked about the part in `x ≥ R` but continuity (`ParW367.RC` asks for turns `< 135°` there and for an injective arc). -/
def RCw (A : Set ℂ) (L R : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ (γ : ℝ → ℂ) (a₁ a₂ b₁ b₂ : ℝ), DArc γ L R f g a₁ a₁ a₂ b₁ b₂ ∧ γ '' Icc a₁ b₂ = A

/-- The inside (`> 0`) and the outside (`< 0`) of a cap; the proof is the one of `ParW367.RC.sides`. -/
theorem RCw.sides (h : RCw G L R r r') (o : ∀ x, r' x < r x) : ∃ s : ℂ → ℝ, ContinuousOn s {c | L < c.re} ∧ (∀ c ∈ {c : ℂ | L < c.re}, s c = 0 ↔ c ∈ G) ∧
    (∀ c : ℂ, L < c.re → c.re < R → r' c.re < c.im → c.im < r c.re → 0 < s c) ∧ ∀ c : ℂ, L < c.re → c.re < R → (c.im < r' c.re ∨ r c.re < c.im) → s c < 0 := by
  obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := h
  have o2 := D.o2; have o3 := D.o3; have o4 := D.o4
  have dom : ∀ c : ℂ, L < c.re → γ a₁ - c ∈ {w : ℂ | w.re < 0} ∧ γ b₂ - c ∈ {w : ℂ | w.re < 0} := fun c hc =>
    ⟨by simp only [mem_ofPred_eq, Complex.sub_re, D.l1]; linarith, by simp only [mem_ofPred_eq, Complex.sub_re, D.l4]; linarith⟩
  obtain ⟨s, cs, s0, s1, s2⟩ := side_fun (δ := γ) (g₀ := a₁) (g₁ := b₂) D.cont (by linarith) branch_left branch_left
  have on : ∀ c : ℂ, c.re < R → ∀ t ∈ Icc a₁ b₂, (γ t).re = c.re → (t ≤ a₂ ∧ (γ t).im = r c.re) ∨ (b₁ ≤ t ∧ (γ t).im = r' c.re) := fun c hc t ht e => by
    rcases le_total t a₂ with c1 | c1
    · exact Or.inl ⟨c1, by rw [D.gU t ⟨ht.1, c1⟩, e]⟩
    · rcases le_total t b₁ with c2 | c2
      · linarith [D.cap t ⟨c1, c2⟩]
      · exact Or.inr ⟨c2, by rw [D.gM t ⟨c2, ht.2⟩, e]⟩
  have z : ∀ c : ℂ, L < c.re → c.re < R → c.im ≠ r c.re → c.im ≠ r' c.re → s c ≠ 0 := fun c h1 h2 h3 h4 e => by
    obtain ⟨t, ht, et⟩ := (s0 c (dom c h1).1 (dom c h1).2).1 e
    rcases on c h2 t ht (by rw [et]) with k | k
    · exact h3 (by rw [← k.2, et])
    · exact h4 (by rw [← k.2, et])
  refine ⟨s, cs.mono fun c hc => dom c hc, fun c hc => by rw [s0 c (dom c hc).1 (dom c hc).2, ← im]; rfl, fun c h1 h2 h3 h4 => ?_, fun c h1 h2 h3 => ?_⟩
  · obtain ⟨k, k0, hk⟩ := cap_inside (δ := γ) (g₀ := a₁) (g₁ := b₂) (c := c) D.cont (by rw [D.l1]; exact h1) (by rw [D.l4]; exact h1) (r := a₂) ⟨o2.le, by linarith⟩ (by rw [D.l2]; exact h2)
      (Or.inl ⟨fun t ht e => by
        rcases on c h2 t ⟨ht.1, by linarith [ht.2]⟩ e with k | k
        · rw [k.2]; exact h4
        · exact absurd (D.mU.monotoneOn (a := t) (b := a₂) ht ⟨o2.le, le_rfl⟩ ht.2) (by
            have : t = a₂ := le_antisymm ht.2 (o3.trans k.1)
            rw [this, D.l2] at e; linarith),
        fun t ht e => by
        rcases on c h2 t ⟨by linarith [ht.1], ht.2⟩ e with k | k
        · have : t = a₂ := le_antisymm k.1 ht.1
          rw [this, D.l2] at e; linarith
        · rw [k.2]; exact h3⟩)
    exact lt_of_le_of_ne (s2 c k k0 hk) (z c h1 h2 h4.ne h3.ne').symm
  · refine lt_of_le_of_ne (s1 c (cap_outside D.cont (by linarith) (by rw [D.l1]; exact h1) (by rw [D.l4]; exact h1) ?_)) (z c h1 h2 ?_ ?_)
    · rcases h3 with k | k
      · refine Or.inl fun t ht e => ?_
        rcases on c h2 t ht e with j | j <;> rw [j.2]
        · linarith [o c.re]
        · exact k
      · refine Or.inr fun t ht e => ?_
        rcases on c h2 t ht e with j | j <;> rw [j.2]
        · exact k
        · linarith [o c.re]
    · rcases h3 with k | k <;> intro e <;> linarith [o c.re]
    · rcases h3 with k | k <;> intro e <;> linarith [o c.re]

/-- **A run:** a graph of slope `≤ 1/8` with values in the strip, over `(L, R)` a part of `S`. (Outside `[L, R]` the function is continued in any way, for example by constants; `ParW366.ext`.) -/
structure Rn (S : Set ℂ) (L R H h : ℝ) (f : ℝ → ℝ) : Prop where
  lp : Lp f
  rg : ∀ x, h < f x ∧ f x < h + H
  mem : ∀ x ∈ Ioo L R, pt f x ∈ S

/-- The arc of a cap, with `x` as parameter on both runs: `pt p s` for `s ≤ ρ`, `pt q (2ρ + 1 - s)` for `s ≥ ρ + 1`, over `x ≥ ρ` in between. -/
lemma RCw.chart (h : RCw A L R p q) (cp : Continuous p) (cq : Continuous q) (hρ : ρ ∈ Ioo L R) : ∃ φ : ℝ → ℂ, Continuous φ ∧ (∀ s ≤ ρ, φ s = pt p s) ∧ (∀ s, ρ + 1 ≤ s → φ s = pt q (2 * ρ + 1 - s)) ∧
    (∀ s ∈ Icc ρ (ρ + 1), ρ ≤ (φ s).re) ∧ ∀ s ∈ Icc L (2 * ρ + 1 - L), φ s ∈ A := by
  obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := h
  have o2 := D.o2; have o3 := D.o3; have o4 := D.o4
  have re := Complex.continuous_re.comp D.cont
  have exU : ∀ x ∈ Icc L R, ∃ s ∈ Icc a₁ a₂, γ s = pt p x := fun x hx => D.exU hx
  have exM : ∀ x ∈ Icc L R, ∃ s ∈ Icc b₁ b₂, γ s = pt q x := fun x hx => by
    have := intermediate_value_Icc' D.o4.le re.continuousOn
    simp only [Function.comp, D.l3, D.l4] at this
    obtain ⟨s, hs, e⟩ := this hx
    exact ⟨s, hs, Complex.ext e (by rw [D.gM s hs]; exact congrArg q e)⟩
  obtain ⟨c₁, m1, e1⟩ := exU ρ ⟨hρ.1.le, hρ.2.le⟩
  obtain ⟨c₂, m2, e2⟩ := exM ρ ⟨hρ.1.le, hρ.2.le⟩
  let k : ℝ → ℂ := fun s => γ (c₁ + (s - ρ) * (c₂ - c₁))
  have ck : Continuous k := D.cont.comp (by fun_prop)
  have cP : ∀ {f : ℝ → ℝ}, Continuous f → Continuous (pt f) := fun {f} cf => by
    have : pt f = fun x : ℝ => (x : ℂ) + (f x : ℂ) * I := funext fun x => by apply Complex.ext <;> simp [ParW366.pt]
    rw [this]; fun_prop
  let φ : ℝ → ℂ := fun s => if s ≤ ρ then pt p s else if s ≤ ρ + 1 then k s else pt q (2 * ρ + 1 - s)
  have k0 : k ρ = pt p ρ := by simp only [k]; rw [← e1]; congr 1; ring
  have k1 : k (ρ + 1) = pt q ρ := by simp only [k]; rw [← e2]; congr 1; ring
  have low : ∀ s ≤ ρ, φ s = pt p s := fun s hs => by simp only [φ, hs, ite_true]
  have mid : ∀ s ∈ Icc ρ (ρ + 1), φ s = k s := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with e | e
    · rw [low s e.ge, ← e, k0]
    · simp only [φ, not_le.2 e, hs.2, ite_true, ite_false]
  have up : ∀ s, ρ + 1 ≤ s → φ s = pt q (2 * ρ + 1 - s) := fun s hs => by
    rcases eq_or_lt_of_le hs with e | e
    · rw [mid s ⟨by linarith, e.ge⟩, ← e, k1]; congr 1; ring
    · simp only [φ, not_le.2 e, not_le.2 (by linarith : ρ < s), ite_false]
  have par : ∀ s ∈ Icc ρ (ρ + 1), c₁ + (s - ρ) * (c₂ - c₁) ∈ Icc c₁ c₂ := fun s hs => by
    have : 0 ≤ c₂ - c₁ := by linarith [m1.2, m2.1]
    constructor <;> nlinarith [hs.1, hs.2, mul_nonneg (by linarith [hs.1] : 0 ≤ s - ρ) this, mul_nonneg (by linarith [hs.2] : 0 ≤ 1 - (s - ρ)) this]
  refine ⟨φ, ?_, low, up, fun s hs => ?_, fun s hs => ?_⟩
  · refine Continuous.if_le (cP cp) (Continuous.if_le ck ((cP cq).comp (by fun_prop)) continuous_id continuous_const fun s e => ?_) continuous_id continuous_const fun s e => ?_
    · rw [e, k1]; congr 1; ring
    · rw [e]; simp only [ite_true, le_add_iff_nonneg_right, zero_le_one, k0]
  · rw [mid s hs]
    have m := par s hs
    simp only [k]
    set l := c₁ + (s - ρ) * (c₂ - c₁)
    rcases le_total l a₂ with c | c
    · have := D.mU.monotoneOn (a := c₁) (b := l) m1 ⟨m1.1.trans m.1, c⟩ m.1
      simp only [e1] at this; exact this
    · rcases le_total l b₁ with c' | c'
      · exact hρ.2.le.trans (D.cap l ⟨c, c'⟩)
      · have := D.mM.antitoneOn (a := l) (b := c₂) ⟨c', m.2.trans m2.2⟩ m2 m.2
        simp only [e2] at this; exact this
  · rw [← im]
    rcases le_total s ρ with c | c
    · rw [low s c]
      obtain ⟨t, ht, e⟩ := exU s ⟨hs.1, by linarith [hρ.2]⟩
      exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, e⟩
    · rcases le_total s (ρ + 1) with c' | c'
      · rw [mid s ⟨c, c'⟩]
        have m := par s ⟨c, c'⟩
        exact ⟨_, ⟨m1.1.trans m.1, m.2.trans m2.2⟩, rfl⟩
      · rw [up s c']
        obtain ⟨t, ht, e⟩ := exM (2 * ρ + 1 - s) ⟨by linarith [hs.2], by linarith [hρ.2]⟩
        exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, e⟩

/-- A strand that passes, with `x` as parameter on its run: `pt r s` for `s ≤ ρ`, then over `x ≥ ρ` to a point over `x ≥ X`. -/
lemma PS_chart (h : PS G L R X r) (cr : Continuous r) (hρ : ρ ∈ Ioo L R) (ρX : ρ ≤ X) : ∃ β : ℝ → ℂ, Continuous β ∧ (∀ s ≤ ρ, β s = pt r s) ∧ (∀ s, ρ ≤ s → ρ ≤ (β s).re) ∧ X ≤ (β (ρ + 1)).re ∧ ∀ s ∈ Ioc L (ρ + 1), β s ∈ G := by
  obtain ⟨δ, g₀, g₁, cδ, o, e0, e1, k, im⟩ := h
  have re := Complex.continuous_re.comp cδ
  -- the last time over `x = ρ`
  have cT : IsCompact {t | t ∈ Icc g₀ g₁ ∧ (δ t).re ≤ ρ} := isCompact_Icc.inter_right (isClosed_le re continuous_const)
  obtain ⟨c, ⟨hc, hc'⟩, mx⟩ := cT.exists_isMaxOn ⟨g₀, ⟨le_rfl, o⟩, e0.trans hρ.1.le⟩ continuousOn_id
  have mx : ∀ t ∈ Icc g₀ g₁, (δ t).re ≤ ρ → t ≤ c := fun t ht h => mx ⟨ht, h⟩
  have ec : (δ c).re = ρ := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hc.2 re.continuousOn ⟨hc', ρX.trans e1⟩
    have := mx t ⟨hc.1.trans ht.1, ht.2⟩ (le_of_eq e)
    rw [le_antisymm ht.1 this]; exact e
  have pc : δ c = pt r ρ := Complex.ext ec (by rw [k c hc (by rw [ec]; exact hρ.1) (by rw [ec]; exact hρ.2), ec]; rfl)
  let w : ℝ → ℂ := fun s => δ (c + min 1 (s - ρ) * (g₁ - c))
  have cw : Continuous w := cδ.comp (by fun_prop)
  have cP : Continuous (pt r) := by
    have : pt r = fun x : ℝ => (x : ℂ) + (r x : ℂ) * I := funext fun x => by apply Complex.ext <;> simp [ParW366.pt]
    rw [this]; fun_prop
  have w0 : w ρ = pt r ρ := by simp only [w]; rw [← pc]; congr 1; simp
  let β : ℝ → ℂ := fun s => if s ≤ ρ then pt r s else w s
  have low : ∀ s ≤ ρ, β s = pt r s := fun s hs => by simp only [β, hs, ite_true]
  have up : ∀ s, ρ ≤ s → β s = w s := fun s hs => by
    rcases eq_or_lt_of_le hs with e | e
    · rw [low s e.ge, ← e, w0]
    · simp only [β, not_le.2 e, ite_false]
  have par : ∀ s, ρ ≤ s → c + min 1 (s - ρ) * (g₁ - c) ∈ Icc c g₁ := fun s hs => by
    have a : 0 ≤ g₁ - c := by linarith [hc.2]
    have b : 0 ≤ min 1 (s - ρ) := le_min zero_le_one (by linarith)
    have b' : min 1 (s - ρ) ≤ 1 := min_le_left _ _
    exact ⟨by linarith [mul_nonneg b a], by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - min 1 (s - ρ)) a]⟩
  refine ⟨β, Continuous.if_le cP cw continuous_id continuous_const fun s e => by rw [e, w0], low, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · rw [up s hs]
    have m := par s hs
    by_contra! q
    have := mx _ ⟨hc.1.trans m.1, m.2⟩ q.le
    have e := le_antisymm m.1 this
    simp only [w] at q; rw [← e, ec] at q; exact lt_irrefl _ q
  · rw [up _ (by linarith)]; simp only [w]
    rw [add_sub_cancel_left, min_self, one_mul, add_sub_cancel]; exact e1
  · rw [← im]
    rcases le_total s ρ with a | a
    · rw [low s a]
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc o re.continuousOn ⟨(e0.trans hs.1.le : (Complex.re ∘ δ) g₀ ≤ s), (a.trans (ρX.trans e1) : s ≤ (Complex.re ∘ δ) g₁)⟩
      have e : (δ t).re = s := e
      exact ⟨t, ht, Complex.ext e (by rw [k t ht (by rw [e]; exact hs.1) (by rw [e]; linarith [hρ.2]), e]; rfl)⟩
    · rw [up s a]; have m := par s a
      exact ⟨_, ⟨hc.1.trans m.1, m.2⟩, rfl⟩

/-! ### Squares in the strip -/

/-- `D - A = i(B - A)` in coordinates, with `C = B + D - A`. -/
lemma joint_of {A B D : ℂ} (h1 : (D.im - A.im) - (B.re - A.re) = 0) (h2 : (D.re - A.re) + (B.im - A.im) = 0) : ParW368.Joint A B (B + D - A) D := by
  constructor <;> apply Complex.ext <;> simp <;> linarith

/-- A joint square in a square-free part of the strip is a point. -/
lemma joint_point (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) {A B C D : ℂ} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S) (J : ParW368.Joint A B C D) : A = B := by
  by_contra ne
  refine N A hA B hB C hC D hD ⟨ne, J.1, J.2⟩ ?_
  have a := st A hA; have b := st B hB; have c := st C hC; have d := st D hD
  have i1 := congrArg Complex.im J.1; have r1 := congrArg Complex.re J.1; have i2 := congrArg Complex.im J.2
  simp at i1 r1 i2
  have H0 : 0 < H := by linarith
  rw [Complex.norm_def, Real.sqrt_lt' H0, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have e1 : (D.re - A.re) = -(B.im - A.im) := by linarith
  have q1 : (C.im - A.im) ^ 2 < H ^ 2 := by rw [sq_lt_sq, abs_of_pos H0, abs_lt]; constructor <;> linarith
  have q2 : (B.im - D.im) ^ 2 < H ^ 2 := by rw [sq_lt_sq, abs_of_pos H0, abs_lt]; constructor <;> linarith
  rw [show C.im - A.im = (D.im - A.im) + (B.im - A.im) by linarith] at q1
  rw [e1]; nlinarith

/-- The place `t`, the height `y` and the half diagonal `(u, v)` of a square. -/
lemma up_of {A B C D : ℂ} (J : ParW368.Joint A B C D) (a : A.im ≤ f₁ A.re) (b : f₂ B.re ≤ B.im) (c : C.im ≤ f₃ C.re) (d : f₄ D.re ≤ D.im) : Pos f₁ f₂ f₃ f₄ ((A.re + C.re) / 2) := by
  have i1 := congrArg Complex.im J.1; have r1 := congrArg Complex.re J.1; have i2 := congrArg Complex.im J.2; have r2 := congrArg Complex.re J.2
  simp at i1 r1 i2 r2
  refine ⟨(A.im + C.im) / 2, (A.re - C.re) / 2, (A.im - C.im) / 2, ?_, ?_, ?_, ?_⟩
  · rw [show (A.re + C.re) / 2 + (A.re - C.re) / 2 = A.re by ring]; linarith
  · rw [show (A.re + C.re) / 2 - (A.im - C.im) / 2 = B.re by linarith]; linarith
  · rw [show (A.re + C.re) / 2 - (A.re - C.re) / 2 = C.re by ring]; linarith
  · rw [show (A.re + C.re) / 2 + (A.im - C.im) / 2 = D.re by linarith]; linarith
lemma dn_of {A B C D : ℂ} (J : ParW368.Joint A B C D) (a : f₁ A.re ≤ A.im) (b : B.im ≤ f₂ B.re) (c : f₃ C.re ≤ C.im) (d : D.im ≤ f₄ D.re) : Neg f₁ f₂ f₃ f₄ ((A.re + C.re) / 2) := by
  have i1 := congrArg Complex.im J.1; have r1 := congrArg Complex.re J.1; have i2 := congrArg Complex.im J.2; have r2 := congrArg Complex.re J.2
  simp at i1 r1 i2 r2
  refine ⟨(A.im + C.im) / 2, (A.re - C.re) / 2, (A.im - C.im) / 2, ?_, ?_, ?_, ?_⟩
  · rw [show (A.re + C.re) / 2 + (A.re - C.re) / 2 = A.re by ring]; linarith
  · rw [show (A.re + C.re) / 2 - (A.im - C.im) / 2 = B.re by linarith]; linarith
  · rw [show (A.re + C.re) / 2 - (A.re - C.re) / 2 = C.re by ring]; linarith
  · rw [show (A.re + C.re) / 2 + (A.im - C.im) / 2 = D.re by linarith]; linarith

/-- **Four runs in a square-free set, not all four through one point, have no joint square** with its centre over `[L + H, R - H]`. -/
theorem free_of (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (r₁ : Rn S L R H h f₁) (r₂ : Rn S L R H h f₂) (r₃ : Rn S L R H h f₃) (r₄ : Rn S L R H h f₄)
    (ne : ∀ x ∈ Ioo L R, ¬ (f₁ x = f₂ x ∧ f₂ x = f₃ x ∧ f₃ x = f₄ x)) : Free f₁ f₂ f₃ f₄ (Icc (L + H) (R - H)) := fun t ht y u v ⟨a, b, c, d⟩ => by
  have g1 := r₁.rg (t + u); have g2 := r₂.rg (t - v); have g3 := r₃.rg (t - u); have g4 := r₄.rg (t + v)
  have hu : |u| < H := by rw [abs_lt]; constructor <;> linarith
  have hv : |v| < H := by rw [abs_lt]; constructor <;> linarith
  have hu := abs_lt.1 hu; have hv := abs_lt.1 hv
  have m : ∀ s, -H < s → s < H → t + s ∈ Ioo L R := fun s h1 h2 => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e := joint_point st N (r₁.mem _ (m u hu.1 hu.2)) (r₂.mem (t - v) (by rw [sub_eq_add_neg]; exact m _ (by linarith) (by linarith))) (r₃.mem (t - u) (by rw [sub_eq_add_neg]; exact m _ (by linarith) (by linarith))) (r₄.mem _ (m v hv.1 hv.2))
    (by constructor <;> apply Complex.ext <;> simp [ParW366.pt, a, b, c, d] <;> ring)
  have e1 : t + u = t - v := congrArg Complex.re e
  have e2 : f₁ (t + u) = f₂ (t - v) := congrArg Complex.im e
  rw [a, b] at e2
  have u0 : u = 0 := by linarith
  have v0 : v = 0 := by linarith
  subst u0 v0
  simp only [add_zero, sub_zero] at a b c d
  exact ne t (by simpa using m 0 (by linarith) (by linarith)) ⟨by linarith, by linarith, by linarith⟩

/-- The two runs belong to the arc of the cap. -/
lemma RCw.on (h : RCw A L R p q) {x : ℝ} (hx : x ∈ Ioo L R) : pt p x ∈ A ∧ pt q x ∈ A := by
  obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := h
  have o2 := D.o2; have o3 := D.o3; have o4 := D.o4
  rw [← im]
  constructor
  · obtain ⟨s, hs, e⟩ := D.exU (Ioo_subset_Icc_self hx)
    exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, e⟩
  · have := intermediate_value_Icc' D.o4.le (Complex.continuous_re.comp D.cont).continuousOn
    simp only [Function.comp, D.l3, D.l4] at this
    obtain ⟨s, hs, e⟩ := this (Ioo_subset_Icc_self hx)
    exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, Complex.ext e (by rw [D.gM s hs]; exact congrArg q e)⟩
lemma PS_on (h : PS G L R X r) {x : ℝ} (hx : x ∈ Ioo L R) (hX : x ≤ X) : pt r x ∈ G := by
  obtain ⟨δ, g₀, g₁, cδ, o, e0, e1, k, im⟩ := h
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc o (Complex.continuous_re.comp cδ).continuousOn ⟨(e0.trans hx.1.le : (Complex.re ∘ δ) g₀ ≤ x), (hX.trans e1 : x ≤ (Complex.re ∘ δ) g₁)⟩
  have e : (δ t).re = x := e
  rw [← im]
  exact ⟨t, ht, Complex.ext e (by rw [k t ht (by rw [e]; exact hx.1) (by rw [e]; exact hx.2), e]; rfl)⟩
/-- The cap and a strand that passes it are disjoint: so are their graphs. -/
lemma run_ne (h : RCw A L R p q) (P : PS G L R X r) (dis : Disjoint A G) (hX : ∀ z ∈ A, z.re ≤ X) {x : ℝ} (hx : x ∈ Ioo L R) : p x ≠ r x ∧ q x ≠ r x := by
  have a := h.on hx
  have g := PS_on P hx (hX _ a.1)
  constructor <;> intro e
  · exact disjoint_left.1 dis a.1 (by rw [ParW366.pt, e]; exact g)
  · exact disjoint_left.1 dis a.2 (by rw [ParW366.pt, e]; exact g)

end Charts

/-! ## Rule (3a): one corner on a cap -/

section CapOne

open ParW367 (PS NoSq)

variable {S A G G₂ G₃ G₄ : Set ℂ} {L R H h X ρ x₀ : ℝ} {a b d p q f₁ f₂ f₃ f₄ : ℝ → ℝ} {σ : ℂ → ℝ}

lemma free_low {J : Set ℝ} (n : ∀ t ∈ J, ¬ Neg f₁ f₂ f₃ f₄ t) {A B C D : ℂ} (j : ParW368.Joint A B C D) (hA : A.im = f₁ A.re) (hB : B.im = f₂ B.re) (hD : D.im = f₄ D.re) (hJ : (A.re + C.re) / 2 ∈ J) : C.im < f₃ C.re := by
  by_contra! c
  exact n _ hJ (dn_of j hA.ge hB.le c hD.le)
lemma free_high {J : Set ℝ} (n : ∀ t ∈ J, ¬ Pos f₁ f₂ f₃ f₄ t) {A B C D : ℂ} (j : ParW368.Joint A B C D) (hA : A.im = f₁ A.re) (hB : B.im = f₂ B.re) (hD : D.im = f₄ D.re) (hJ : (A.re + C.re) / 2 ∈ J) : f₃ C.re < C.im := by
  by_contra! c
  exact n _ hJ (up_of j hA.le hB.ge c hD.ge)

/-- The near-square with a given corner `A` and `B`, `D` on two runs. -/
lemma fixA_exists (rb : Rn S L R H h b) (rd : Rn S L R H h d) {A : ℂ} (hA : h < A.im ∧ A.im < h + H) : ∃ x y, x - A.re - (d y - A.im) = 0 ∧ y - A.re + (b x - A.im) = 0 := by
  have cb := rb.lp.continuous; have cd := rd.lp.continuous
  have c : Continuous fun x => x - A.re - (d (A.re - (b x - A.im)) - A.im) := by fun_prop
  have g := fun x => rd.rg (A.re - (b x - A.im))
  have := intermediate_value_Icc (by linarith : A.re - H ≤ A.re + H) c.continuousOn
  obtain ⟨x, -, e⟩ := this (show (0 : ℝ) ∈ _ from ⟨by have := g (A.re - H); linarith, by have := g (A.re + H); linarith⟩)
  exact ⟨x, _, e, by ring⟩

lemma reg_A (lb : Lp b) (ld : Lp d) {A : ℂ} {x y x' y' : ℝ} (e1 : x - A.re - (d y - A.im) = 0) (e2 : y - A.re + (b x - A.im) = 0)
    (h1 : (x' - A.re - (d y' - A.im)) * (x' - x) ≤ 0) (h2 : (y' - A.re + (b x' - A.im)) * (y' - y) ≤ 0) : x' = x ∧ y' = y := by
  have u := ld y' y; have v := lb x' x
  rw [show x' - A.re - (d y' - A.im) = (x' - x) - (d y' - d y) by linarith] at h1
  rw [show y' - A.re + (b x' - A.im) = (y' - y) + (b x' - b x) by linarith] at h2
  have u' : (d y' - d y) * (x' - x) ≤ |y' - y| / 8 * |x' - x| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right u (abs_nonneg _))
  have v' : -((b x' - b x) * (y' - y)) ≤ |x' - x| / 8 * |y' - y| := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right v (abs_nonneg _))
  have s1 := sq_abs (x' - x); have s2 := sq_abs (y' - y)
  have k : |x' - x| ^ 2 + |y' - y| ^ 2 ≤ 0 := by nlinarith [sq_nonneg (|x' - x| - |y' - y|)]
  have z1 : |x' - x| = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg |y' - y|]) (sq_nonneg _))
  have z2 : |y' - y| = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg |x' - x|]) (sq_nonneg _))
  exact ⟨by linarith [abs_eq_zero.1 z1], by linarith [abs_eq_zero.1 z2]⟩

/-- `A` runs round the cap, `B` and `D` on two strands that go on beyond it by `H`. The side of `C` is the same at both ends. -/
lemma one_core (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) {φ β δ : ℝ → ℂ} (cφ : Continuous φ) (cβ : Continuous β) (cδ : Continuous δ) (e1 : φ 1 = pt a x₀) (e0 : φ (-1) = pt b x₀)
    (mφ : ∀ s ∈ Icc (-1 : ℝ) 1, φ s ∈ S ∧ x₀ ≤ (φ s).re ∧ (φ s).re + H ≤ X) (hL : L < x₀ - H) (hρ : x₀ + H ≤ ρ)
    (r₂ : Rn S L R H h f₂) (r₄ : Rn S L R H h f₄) (β1 : ∀ s ≤ ρ, β s = pt f₂ s) (δ1 : ∀ s ≤ ρ, δ s = pt f₄ s) (β2 : ∀ s, ρ ≤ s → ρ ≤ (β s).re) (δ2 : ∀ s, ρ ≤ s → ρ ≤ (δ s).re)
    (β3 : X ≤ (β (ρ + 1)).re) (δ3 : X ≤ (δ (ρ + 1)).re) (β4 : ∀ s ∈ Ioc L (ρ + 1), β s ∈ S) (δ4 : ∀ s ∈ Ioc L (ρ + 1), δ s ∈ S)
    (cσ : ContinuousOn σ {c | L < c.re ∧ c.re < X}) (ne : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ B ∈ S, ∀ D ∈ S, ParW368.Joint (φ s) B (B + D - φ s) D → L < (B + D - φ s).re → (B + D - φ s).re < X → σ (B + D - φ s) ≠ 0)
    (ps : ∀ x y, ParW368.Joint (pt a x₀) (pt f₂ x) (pt f₂ x + pt f₄ y - pt a x₀) (pt f₄ y) → 0 < σ (pt f₂ x + pt f₄ y - pt a x₀))
    (ng : ∀ x y, ParW368.Joint (pt b x₀) (pt f₂ x) (pt f₂ x + pt f₄ y - pt b x₀) (pt f₄ y) → σ (pt f₂ x + pt f₄ y - pt b x₀) < 0) : False := by
  let F₁ : ℝ × ℝ × ℝ → ℝ := fun z => (β z.1).re - (φ z.2.2).re - ((δ z.2.1).im - (φ z.2.2).im)
  let F₂ : ℝ × ℝ × ℝ → ℝ := fun z => (δ z.2.1).re - (φ z.2.2).re + ((β z.1).im - (φ z.2.2).im)
  let C : ℝ × ℝ × ℝ → ℂ := fun z => β z.1 + δ z.2.1 - φ z.2.2
  have c₁ : Continuous F₁ := by fun_prop
  have c₂ : Continuous F₂ := by fun_prop
  have cC : Continuous C := by fun_prop
  let Bx : Set (ℝ × ℝ × ℝ) := Icc (x₀ - H) (ρ + 1) ×ˢ Icc (x₀ - H) (ρ + 1) ×ˢ Icc (-1) 1
  let Z : Set (ℝ × ℝ × ℝ) := Bx ∩ {z | F₁ z = 0 ∧ F₂ z = 0}
  have kZ : IsClosed Z := (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter ((isClosed_eq c₁ continuous_const).inter (isClosed_eq c₂ continuous_const))
  -- what is known at a zero
  have info : ∀ z ∈ Z, β z.1 ∈ S ∧ δ z.2.1 ∈ S ∧ ParW368.Joint (φ z.2.2) (β z.1) (C z) (δ z.2.1) ∧ |(β z.1).re - (φ z.2.2).re| < H ∧ |(δ z.2.1).re - (φ z.2.2).re| < H ∧ L < (C z).re ∧ (C z).re < X := fun z hz => by
    obtain ⟨⟨hx, hy, hs⟩, h1, h2⟩ := hz
    have m := mφ _ hs
    have mB := β4 z.1 ⟨by linarith [hx.1], hx.2⟩
    have mD := δ4 z.2.1 ⟨by linarith [hy.1], hy.2⟩
    have sA := st _ m.1; have sB := st _ mB; have sD := st _ mD
    simp only [F₁, F₂] at h1 h2
    refine ⟨mB, mD, joint_of (by linarith) (by linarith), by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith, ?_, ?_⟩ <;> simp only [C, Complex.sub_re, Complex.add_re] <;> linarith
  have cS : ContinuousOn (fun z => σ (C z)) Z := cσ.comp cC.continuousOn fun z hz => (info z hz).2.2.2.2.2
  have k₁ : IsClosed (Z ∩ (fun z => σ (C z)) ⁻¹' Ici 0) := cS.preimage_isClosed_of_isClosed kZ isClosed_Ici
  have k₂ : IsClosed (Z ∩ (fun z => σ (C z)) ⁻¹' Iic 0) := cS.preimage_isClosed_of_isClosed kZ isClosed_Iic
  have low : ∀ {s : ℝ}, s ∈ Icc (x₀ - H) (ρ + 1) → (β s).re < ρ → β s = pt f₂ s := fun {s} hs h => β1 s (by by_contra! c; linarith [β2 s c.le])
  have low' : ∀ {s : ℝ}, s ∈ Icc (x₀ - H) (ρ + 1) → (δ s).re < ρ → δ s = pt f₄ s := fun {s} hs h => δ1 s (by by_contra! c; linarith [δ2 s c.le])
  have one : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have sA := st _ (mφ 1 one).1
  rw [e1] at sA
  obtain ⟨x, y, E1, E2⟩ := fixA_exists r₂ r₄ sA
  simp only [ParW366.pt_re, ParW366.pt_im] at E1 E2 sA
  have g2 := r₂.rg x; have g4 := r₄.rg y
  have hx : x ∈ Ioo (x₀ - H) (ρ + 1) := ⟨by linarith, by linarith⟩
  have hy : y ∈ Ioo (x₀ - H) (ρ + 1) := ⟨by linarith, by linarith⟩
  have bx := β1 x (by linarith); have dy := δ1 y (by linarith)
  have zZ : ((x, y, 1) : ℝ × ℝ × ℝ) ∈ Z := by
    refine ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy, one⟩, ?_, ?_⟩
    · simp only [F₁, bx, dy, e1]; exact E1
    · simp only [F₂, bx, dy, e1]; exact E2
  refine ends_box (F₁ := F₁) (F₂ := F₂) (a₂ := -1) (b₂ := 1) (r := min (ρ - x) (ρ - y)) (by norm_num) c₁ c₂ k₁ k₂ ?_ ?_ hx hy ⟨zZ, ?_⟩ ?_ (lt_min (by linarith) (by linarith)) ?_
  · refine disjoint_left.2 fun z hz hz' => ?_
    have i := info z hz.1
    exact ne _ hz.1.1.2.2 _ i.1 _ i.2.1 i.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2 (le_antisymm hz'.2 hz.2)
  · exact fun z hz h1 h2 => (le_total 0 (σ (C z))).imp (fun k => ⟨⟨hz, h1, h2⟩, k⟩) fun k => ⟨⟨hz, h1, h2⟩, k⟩
  · have j := (info _ zZ).2.2.1
    simp only [C, bx, dy, e1] at j
    simp only [mem_preimage, C, bx, dy, e1]
    exact (ps x y j).le
  · rintro ⟨x', y', s⟩ hz ⟨hZ, hσ⟩ h1 h2 bd
    have i := info _ hZ
    simp only at i bd
    obtain ⟨mx, my, ms⟩ := hz
    simp only at mx my ms
    have m := mφ s ms
    have q1 := abs_lt.1 i.2.2.2.1; have q2 := abs_lt.1 i.2.2.2.2.1
    rcases bd with (k | k) | (k | k) | (k | k)
    · exfalso; rw [k, β1 _ (by linarith)] at q1; simp only [ParW366.pt_re] at q1; linarith [q1.1]
    · exfalso; rw [k] at q1; linarith [q1.2]
    · exfalso; rw [k, δ1 _ (by linarith)] at q2; simp only [ParW366.pt_re] at q2; linarith [q2.1]
    · exfalso; rw [k] at q2; linarith [q2.2]
    · exfalso
      subst k
      rw [e0] at q1 q2; simp only [ParW366.pt_re] at q1 q2
      have b' := low mx (by linarith [q1.2]); have d' := low' my (by linarith [q2.2])
      have j := i.2.2.1
      simp only [C, b', d', e0] at j
      have := ng x' y' j
      simp only [mem_preimage, C, b', d', e0, mem_Ici] at hσ
      linarith
    · subst k
      rw [e1] at q1 q2; simp only [ParW366.pt_re] at q1 q2
      have b' := low mx (by linarith [q1.2]); have d' := low' my (by linarith [q2.2])
      simp only [F₁, F₂, b', d', e1, ParW366.pt_re, ParW366.pt_im] at h1 h2
      have := reg_A (A := pt a x₀) r₂.lp r₄.lp (x' := x') (y' := y') E1 E2 (by simp only [ParW366.pt_re, ParW366.pt_im]; rw [h1, zero_mul]) (by simp only [ParW366.pt_re, ParW366.pt_im]; rw [h2, zero_mul])
      rw [this.1, this.2]
  · intro x' mx y' my rx ry h1 h2
    have rx := (abs_lt.1 (rx.trans_le (min_le_left _ _))).2; have ry := (abs_lt.1 (ry.trans_le (min_le_right _ _))).2
    simp only [F₁, F₂, β1 x' (by linarith), δ1 y' (by linarith), e1] at h1 h2
    exact reg_A (A := pt a x₀) r₂.lp r₄.lp E1 E2 h1 h2

/-- Two signs over the window are equal if they are not opposite. -/
lemma pos_iff_of {f₁' f₂' f₃' f₄' : ℝ → ℝ} {J : Set ℝ} (s : ((∀ t ∈ J, Pos f₁ f₂ f₃ f₄ t) ∧ ∀ t ∈ J, ¬ Neg f₁ f₂ f₃ f₄ t) ∨ ((∀ t ∈ J, Neg f₁ f₂ f₃ f₄ t) ∧ ∀ t ∈ J, ¬ Pos f₁ f₂ f₃ f₄ t))
    (s' : ((∀ t ∈ J, Pos f₁' f₂' f₃' f₄' t) ∧ ∀ t ∈ J, ¬ Neg f₁' f₂' f₃' f₄' t) ∨ ((∀ t ∈ J, Neg f₁' f₂' f₃' f₄' t) ∧ ∀ t ∈ J, ¬ Pos f₁' f₂' f₃' f₄' t))
    (n : (∀ t ∈ J, ¬ Neg f₁ f₂ f₃ f₄ t) → (∀ t ∈ J, ¬ Pos f₁' f₂' f₃' f₄' t) → False) (n' : (∀ t ∈ J, ¬ Pos f₁ f₂ f₃ f₄ t) → (∀ t ∈ J, ¬ Neg f₁' f₂' f₃' f₄' t) → False) : ∀ t ∈ J, (Pos f₁ f₂ f₃ f₄ t ↔ Pos f₁' f₂' f₃' f₄' t) := fun t ht => by
  rcases s with s | s <;> rcases s' with s' | s'
  · exact iff_of_true (s.1 t ht) (s'.1 t ht)
  · exact (n s.2 s'.2).elim
  · exact (n' s.2 s'.2).elim
  · exact iff_of_false (s.2 t ht) (s'.2 t ht)

/-- **Rule (3a).** `A` is a right cap `c` with its upper and lower run `p`, `q` (nothing but continuity is asked about `c`). The runs `f₂`, `f₃`, `f₄` go on beyond `c` by `H` in the strip. No square of side `< H` has its corners on the union `S`, which lies in the strip. Then `s(p, f₂, f₃, f₄) = s(q, f₂, f₃, f₄)`, over every place in `[L + H, R - H]`. The three strands `G₂`, `G₃`, `G₄` need not be different. -/
theorem cap_one (H0 : 0 < H) (LR : 4 * H ≤ R - L) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (K : RCw A L R p q) (As : A ⊆ S) (rp : Rn S L R H h p) (rq : Rn S L R H h q)
    (r₂ : Rn S L R H h f₂) (r₃ : Rn S L R H h f₃) (r₄ : Rn S L R H h f₄) (P₂ : PS G₂ L R X f₂) (P₃ : PS G₃ L R X f₃) (P₄ : PS G₄ L R X f₄) (s₂ : G₂ ⊆ S) (s₃ : G₃ ⊆ S) (s₄ : G₄ ⊆ S)
    (dis : Disjoint A G₃) (hX : ∀ z ∈ A, z.re + H ≤ X) : ∀ t ∈ Icc (L + H) (R - H), (Pos p f₂ f₃ f₄ t ↔ Pos q f₂ f₃ f₄ t) := by
  -- the place `x₀` in the middle, `ρ = x₀ + H`
  set x₀ := (L + R) / 2 with hx₀
  have hρ : x₀ + H ∈ Ioo L R := ⟨by linarith, by linarith⟩
  obtain ⟨φ, cφ, φ1, φ2, φ3, φ4⟩ := K.chart rp.lp.continuous rq.lp.continuous hρ
  have ρA : x₀ + H + H ≤ X := by
    have := hX _ (φ4 (x₀ + H) ⟨hρ.1.le, by linarith⟩); rw [φ1 _ le_rfl] at this; exact this
  obtain ⟨β, cβ, β1, β2, β3, β4⟩ := PS_chart P₂ r₂.lp.continuous hρ (by linarith)
  obtain ⟨δ, cδ, δ1, δ2, δ3, δ4⟩ := PS_chart P₄ r₄.lp.continuous hρ (by linarith)
  obtain ⟨σ, cσ, σ0, σ1, σ2⟩ := P₃.sides
  have np : ∀ x ∈ Ioo L R, p x ≠ f₃ x ∧ q x ≠ f₃ x := fun x hx => run_ne K P₃ dis (fun z hz => by linarith [hX z hz]) hx
  have Fp := free_of st N rp r₂ r₃ r₄ fun x hx e => (np x hx).1 (e.1.trans e.2.1)
  have Fq := free_of st N rq r₂ r₃ r₄ fun x hx e => (np x hx).2 (e.1.trans e.2.1)
  -- the path round the cap
  let ψ : ℝ → ℂ := fun s => φ (x₀ + (1 - s) * (2 * (x₀ + H) + 1 - 2 * x₀) / 2)
  have cψ : Continuous ψ := cφ.comp (by fun_prop)
  have ψ1 : ψ 1 = pt p x₀ := by simp only [ψ]; rw [sub_self, zero_mul, zero_div, add_zero, φ1 _ (by linarith)]
  have ψ0 : ψ (-1) = pt q x₀ := by simp only [ψ]; rw [φ2 _ (by linarith)]; congr 1; ring
  have mψ : ∀ s ∈ Icc (-1 : ℝ) 1, ψ s ∈ A ∧ x₀ ≤ (ψ s).re := fun s hs => by
    simp only [ψ]
    have k0 : 0 ≤ (1 - s) * (2 * (x₀ + H) + 1 - 2 * x₀) / 2 := div_nonneg (mul_nonneg (by linarith [hs.2]) (by linarith)) two_pos.le
    have k1 : (1 - s) * (2 * (x₀ + H) + 1 - 2 * x₀) / 2 ≤ 2 * (x₀ + H) + 1 - 2 * x₀ := by nlinarith [hs.1, mul_nonneg (by linarith [hs.1] : 0 ≤ 1 + s) (by linarith : 0 ≤ 2 * (x₀ + H) + 1 - 2 * x₀)]
    have k0' : x₀ ≤ x₀ + (1 - s) * (2 * (x₀ + H) + 1 - 2 * x₀) / 2 := by linarith
    have k1' : x₀ + (1 - s) * (2 * (x₀ + H) + 1 - 2 * x₀) / 2 ≤ 2 * (x₀ + H) + 1 - x₀ := by linarith
    generalize x₀ + (1 - s) * (2 * (x₀ + H) + 1 - 2 * x₀) / 2 = l at k0' k1' ⊢
    refine ⟨φ4 l ⟨by linarith, by linarith⟩, ?_⟩
    rcases le_total l (x₀ + H) with c | c
    · rw [φ1 l c]; show x₀ ≤ l; linarith
    · rcases le_total l (x₀ + H + 1) with c' | c'
      · linarith [φ3 l ⟨c, c'⟩]
      · rw [φ2 l c']; show x₀ ≤ 2 * (x₀ + H) + 1 - l; linarith
  have ne : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ B ∈ S, ∀ D ∈ S, ParW368.Joint (ψ s) B (B + D - ψ s) D → L < (B + D - ψ s).re → (B + D - ψ s).re < X → σ (B + D - ψ s) ≠ 0 := fun s hs B hB D hD j h1 h2 e => by
    have m := (mψ s hs).1
    have g := (σ0 _ ⟨h1, h2⟩).1 e
    have e' := joint_point st N (As m) hB (s₃ g) hD j
    have j1 := j.1
    rw [← e', sub_self, mul_zero, sub_eq_zero] at j1
    rw [← e', j1, add_sub_cancel_right] at g
    exact disjoint_left.1 dis m g
  -- the place of a near-square with its corner `A` over `x₀`, and the side of `C`
  have pl : ∀ {a : ℝ → ℝ} (_ : Rn S L R H h a) x y, ParW368.Joint (pt a x₀) (pt f₂ x) (pt f₂ x + pt f₄ y - pt a x₀) (pt f₄ y) → ((pt a x₀).re + (pt f₂ x + pt f₄ y - pt a x₀).re) / 2 ∈ Icc (L + H) (R - H) ∧ L < (pt f₂ x + pt f₄ y - pt a x₀).re ∧ (pt f₂ x + pt f₄ y - pt a x₀).re < R := fun {a} ra x y j => by
    have i1 := congrArg Complex.im j.1; have r1 := congrArg Complex.re j.1
    simp at i1 r1
    have g2 := r₂.rg x; have g4 := r₄.rg y; have ga := ra.rg x₀
    simp only [Complex.sub_re, Complex.add_re, ParW366.pt_re]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have RX : ∀ {c : ℝ}, c < x₀ + H → c < X := fun h => by linarith
  have pl' : ∀ {a : ℝ → ℝ} (_ : Rn S L R H h a) x y, ParW368.Joint (pt a x₀) (pt f₂ x) (pt f₂ x + pt f₄ y - pt a x₀) (pt f₄ y) → (pt f₂ x + pt f₄ y - pt a x₀).re < X := fun {a} ra x y j => by
    have i1 := congrArg Complex.im j.1; have r1 := congrArg Complex.re j.1
    simp at i1 r1
    have g2 := r₂.rg x; have g4 := r₄.rg y; have ga := ra.rg x₀
    simp only [Complex.sub_re, Complex.add_re, ParW366.pt_re]; linarith
  have oc : (Icc (L + H) (R - H)).OrdConnected := ordConnected_Icc
  have mφ : ∀ s ∈ Icc (-1 : ℝ) 1, ψ s ∈ S ∧ x₀ ≤ (ψ s).re ∧ (ψ s).re + H ≤ X := fun s hs => ⟨As (mψ s hs).1, (mψ s hs).2, hX _ (mψ s hs).1⟩
  refine pos_iff_of (sign rp.lp r₂.lp r₃.lp r₄.lp oc Fp) (sign rq.lp r₂.lp r₃.lp r₄.lp oc Fq) (fun n n' => ?_) fun n n' => ?_
  · refine one_core (σ := fun c => -σ c) st cψ cβ cδ ψ1 ψ0 mφ (by linarith) le_rfl r₂ r₄ β1 δ1 β2 δ2 β3 δ3 (fun s hs => s₂ (β4 s hs)) (fun s hs => s₄ (δ4 s hs)) cσ.neg (fun s hs B hB D hD j h1 h2 => neg_ne_zero.2 (ne s hs B hB D hD j h1 h2)) (fun x y j => ?_) fun x y j => ?_
    · have k := pl rp x y j
      exact neg_pos.2 (σ1 _ k.2.1 k.2.2 (pl' rp x y j) (free_low n j rfl rfl rfl k.1))
    · have k := pl rq x y j
      exact neg_lt_zero.2 (σ2 _ k.2.1 k.2.2 (pl' rq x y j) (free_high n' j rfl rfl rfl k.1))
  · refine one_core (σ := σ) st cψ cβ cδ ψ1 ψ0 mφ (by linarith) le_rfl r₂ r₄ β1 δ1 β2 δ2 β3 δ3 (fun s hs => s₂ (β4 s hs)) (fun s hs => s₄ (δ4 s hs)) cσ ne (fun x y j => ?_) fun x y j => ?_
    · have k := pl rp x y j
      exact σ2 _ k.2.1 k.2.2 (pl' rp x y j) (free_high n j rfl rfl rfl k.1)
    · have k := pl rq x y j
      exact σ1 _ k.2.1 k.2.2 (pl' rq x y j) (free_low n' j rfl rfl rfl k.1)

end CapOne

/-! ## Rule (3b): two neighbouring corners on a cap -/

section CapTwo

open ParW367 (PS NoSq)

variable {S A G G₂ G₃ : Set ℂ} {L R H h X ρ x₀ : ℝ} {d p q f g : ℝ → ℝ} {σ : ℂ → ℝ}

/-- The near-square with a given corner `B` and `A`, `D` on two runs. -/
lemma fixB_exists (rp : Rn S L R H h p) (rd : Rn S L R H h d) (B : ℂ) : ∃ x ∈ Ioo (B.re - H) (B.re + H), ∃ y, d y - p x - (B.re - x) = 0 ∧ y - x + (B.im - p x) = 0 := by
  have cp := rp.lp.continuous; have cd := rd.lp.continuous
  have c : Continuous fun x => d (x - (B.im - p x)) - p x - (B.re - x) := by fun_prop
  have k := fun x => rd.rg (x - (B.im - p x))
  have k' := fun x => rp.rg x
  have H0 : 0 ≤ H := by linarith [k' 0]
  have := intermediate_value_Icc (by linarith : B.re - H ≤ B.re + H) c.continuousOn
  obtain ⟨x, -, e⟩ := this (show (0 : ℝ) ∈ _ from ⟨by have := k (B.re - H); have := k' (B.re - H); linarith, by have := k (B.re + H); have := k' (B.re + H); linarith⟩)
  have e : d (x - (B.im - p x)) - p x - (B.re - x) = 0 := e
  exact ⟨x, ⟨by linarith [k x, k' x], by linarith [k x, k' x]⟩, _, e, by ring⟩

lemma reg_B (lp : Lp p) (ld : Lp d) {B : ℂ} {x y x' y' : ℝ} (e1 : d y - p x - (B.re - x) = 0) (e2 : y - x + (B.im - p x) = 0)
    (h1 : (d y' - p x' - (B.re - x')) * (x' - x) ≤ 0) (h2 : (y' - x' + (B.im - p x')) * (y' - y) ≤ 0) : x' = x ∧ y' = y := by
  have u := ld y' y; have v := lp x' x
  rw [show d y' - p x' - (B.re - x') = (x' - x) + (d y' - d y) - (p x' - p x) by linarith] at h1
  rw [show y' - x' + (B.im - p x') = (y' - y) - (x' - x) - (p x' - p x) by linarith] at h2
  have m : ∀ {r s c : ℝ}, |r| ≤ c → r * s ≤ c * |s| ∧ -(r * s) ≤ c * |s| := fun {r s c} hr => by
    have := mul_le_mul_of_nonneg_right hr (abs_nonneg s)
    rw [← abs_mul] at this
    exact ⟨(le_abs_self _).trans this, (neg_le_abs _).trans this⟩
  have m1 := (m (s := x' - x) u).2
  have m2 := (m (s := x' - x) v).1
  have m3 := (m (s := y' - y) v).1
  have m4 := (m (r := x' - x) (s := y' - y) le_rfl).1
  have s1 := sq_abs (x' - x); have s2 := sq_abs (y' - y)
  have k : |x' - x| ^ 2 + |y' - y| ^ 2 ≤ 0 := by nlinarith [sq_nonneg (|x' - x| - |y' - y|)]
  have z1 : |x' - x| = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg |y' - y|]) (sq_nonneg _))
  have z2 : |y' - y| = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg |x' - x|]) (sq_nonneg _))
  exact ⟨by linarith [abs_eq_zero.1 z1], by linarith [abs_eq_zero.1 z2]⟩

/-- `ends_box` for `A = φ x`, `D = φ y`, `B = ω s`, with the regular end at `B = ω b₂`, `A` on the graph of `p`, `D` on the graph of `d` (with the parameter `c + εy`, `ε = ±1`). -/
lemma two_core (lp : Lp p) (ld : Lp d) {φ ω : ℝ → ℂ} (cφ : Continuous φ) (cω : Continuous ω) {a₀ b₀ a₂ b₂ ε c x y r : ℝ} (h2 : a₂ < b₂) (hε : ε = 1 ∨ ε = -1) (r0 : 0 < r) (hA : ∀ s, |s - x| < r → φ s = pt p s) (hD : ∀ s, |s - y| < r → φ s = pt d (c + ε * s))
    (E1 : d (c + ε * y) - p x - ((ω b₂).re - x) = 0) (E2 : (c + ε * y) - x + ((ω b₂).im - p x) = 0) {Z₁ Z₂ : Set (ℝ × ℝ × ℝ)} (k₁ : IsClosed Z₁) (k₂ : IsClosed Z₂) (dis : Disjoint Z₁ Z₂)
    (hZ : ∀ z ∈ Icc a₀ b₀ ×ˢ Icc a₀ b₀ ×ˢ Icc a₂ b₂, (φ z.2.1).im - (φ z.1).im - ((ω z.2.2).re - (φ z.1).re) = 0 → (φ z.2.1).re - (φ z.1).re + ((ω z.2.2).im - (φ z.1).im) = 0 → z ∈ Z₁ ∨ z ∈ Z₂)
    (hx : x ∈ Ioo a₀ b₀) (hy : y ∈ Ioo a₀ b₀) (mζ : (x, y, b₂) ∈ Z₁)
    (only : ∀ z ∈ Icc a₀ b₀ ×ˢ Icc a₀ b₀ ×ˢ Icc a₂ b₂, z ∈ Z₁ → (φ z.2.1).im - (φ z.1).im - ((ω z.2.2).re - (φ z.1).re) = 0 → (φ z.2.1).re - (φ z.1).re + ((ω z.2.2).im - (φ z.1).im) = 0 →
      (z.1 = a₀ ∨ z.1 = b₀) ∨ (z.2.1 = a₀ ∨ z.2.1 = b₀) ∨ (z.2.2 = a₂ ∨ z.2.2 = b₂) → z = (x, y, b₂)) : False := by
  have ε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have ε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  refine ends_box (F₁ := fun z => (φ z.2.1).im - (φ z.1).im - ((ω z.2.2).re - (φ z.1).re)) (F₂ := fun z => ε * ((φ z.2.1).re - (φ z.1).re + ((ω z.2.2).im - (φ z.1).im))) h2 (by fun_prop) (by fun_prop) k₁ k₂ dis
    (fun z hz h1 h2 => hZ z hz h1 ((mul_eq_zero.1 h2).resolve_left ε0)) hx hy mζ (fun z hz m h1 h2 => only z hz m h1 ((mul_eq_zero.1 h2).resolve_left ε0)) r0 ?_
  intro x' _ y' _ rx ry h1 h2
  simp only [hA x' rx, hD y' ry, ParW366.pt_re, ParW366.pt_im] at h1 h2
  have := reg_B lp ld E1 E2 h1 (y' := c + ε * y') (by rw [show c + ε * y' - (c + ε * y) = ε * (y' - y) by ring]; nlinarith)
  exact ⟨this.1, mul_left_cancel₀ ε0 (by linarith [this.2])⟩

/-- `A` before `D` on the cap, `B` on a strand below it that goes on beyond it by `H`. The side of `C` cannot be `σ > 0` when `D` is on the first run and `σ < 0` when `D` is on the second one. -/
lemma two_side (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) {φ β : ℝ → ℂ} (cφ : Continuous φ) (cβ : Continuous β) (φ1 : ∀ s ≤ ρ, φ s = pt p s) (φ2 : ∀ s, ρ + 1 ≤ s → φ s = pt q (2 * ρ + 1 - s)) (φ3 : ∀ s ∈ Icc ρ (ρ + 1), ρ ≤ (φ s).re)
    (hL : L < x₀ - 2 * H) (hρ : x₀ + 2 * H ≤ ρ) (φ4 : ∀ s ∈ Icc (x₀ - 2 * H) (2 * ρ + 1 - (x₀ - 2 * H)), φ s ∈ S ∧ (φ s).re + H ≤ X)
    (rp : Rn S L R H h p) (rq : Rn S L R H h q) (rf : Rn S L R H h f) (o : ∀ x ∈ Ioo L R, q x < p x) (o' : ∀ x ∈ Ioo L R, f x < q x) (ρR : ρ < R)
    (β1 : ∀ s ≤ ρ, β s = pt f s) (β2 : ∀ s, ρ ≤ s → ρ ≤ (β s).re) (β3 : X ≤ (β (ρ + 1)).re) (β4 : ∀ s ∈ Ioc L (ρ + 1), β s ∈ S)
    (wall : ∀ s ∈ Icc (x₀ - 2 * H) (2 * ρ + 1 - (x₀ - 2 * H)), ∀ s' ∈ Ioc L (ρ + 1), φ s ≠ β s')
    (cσ : ContinuousOn σ {c | L < c.re ∧ c.re < X})
    (ne : ∀ s ∈ Icc (x₀ - 2 * H) (2 * ρ + 1 - (x₀ - 2 * H)), ∀ s' ∈ Icc (x₀ - 2 * H) (2 * ρ + 1 - (x₀ - 2 * H)), ∀ t ∈ Ioc L (ρ + 1), ParW368.Joint (φ s) (β t) (β t + φ s' - φ s) (φ s') → L < (β t + φ s' - φ s).re → (β t + φ s' - φ s).re < X → σ (β t + φ s' - φ s) ≠ 0)
    (ps : ∀ x y, ParW368.Joint (pt p x) (pt f x₀) (pt f x₀ + pt p y - pt p x) (pt p y) → 0 < σ (pt f x₀ + pt p y - pt p x))
    (ng : ∀ x y, ParW368.Joint (pt p x) (pt f x₀) (pt f x₀ + pt q y - pt p x) (pt q y) → σ (pt f x₀ + pt q y - pt p x) < 0) : False := by
  have H0 : 0 < H := by linarith [rp.rg 0]
  let a₀ := x₀ - 2 * H
  let b₀ := 2 * ρ + 1 - (x₀ - 2 * H)
  let Bx : Set (ℝ × ℝ × ℝ) := Icc a₀ b₀ ×ˢ Icc a₀ b₀ ×ˢ Icc (-(ρ + 1)) (-x₀)
  let ω : ℝ → ℂ := fun s => β (-s)
  have cω : Continuous ω := cβ.comp continuous_neg
  let F₁ : ℝ × ℝ × ℝ → ℝ := fun z => (φ z.2.1).im - (φ z.1).im - ((ω z.2.2).re - (φ z.1).re)
  let F₂ : ℝ × ℝ × ℝ → ℝ := fun z => (φ z.2.1).re - (φ z.1).re + ((ω z.2.2).im - (φ z.1).im)
  let C : ℝ × ℝ × ℝ → ℂ := fun z => ω z.2.2 + φ z.2.1 - φ z.1
  have c₁ : Continuous F₁ := by fun_prop
  have c₂ : Continuous F₂ := by fun_prop
  have cC : Continuous C := by fun_prop
  let Z : Set (ℝ × ℝ × ℝ) := Bx ∩ {z | F₁ z = 0 ∧ F₂ z = 0}
  have kZ : IsClosed Z := (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter ((isClosed_eq c₁ continuous_const).inter (isClosed_eq c₂ continuous_const))
  have pm : ∀ {s}, s ∈ Icc (-(ρ + 1)) (-x₀) → -s ∈ Ioc L (ρ + 1) := fun {s} hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have Br : ∀ {s}, s ∈ Icc (-(ρ + 1)) (-x₀) → x₀ ≤ (ω s).re := fun {s} hs => by
    rcases le_total (-s) ρ with c | c
    · simp only [ω, β1 _ c, ParW366.pt_re]; linarith [hs.2]
    · linarith [β2 _ c]
  have info : ∀ z ∈ Z, ParW368.Joint (φ z.1) (ω z.2.2) (C z) (φ z.2.1) ∧ |(ω z.2.2).re - (φ z.1).re| < H ∧ |(φ z.2.1).re - (φ z.1).re| < H ∧ (ω z.2.2).re - 2 * H < (φ z.2.1).re ∧ (φ z.2.1).re < (ω z.2.2).re + 2 * H ∧ L < (C z).re ∧ (C z).re < X := fun z hz => by
    obtain ⟨⟨hx, hy, hs⟩, h1, h2⟩ := hz
    have mA := φ4 _ hx; have mD := φ4 _ hy; have mB := β4 _ (pm hs); have b := Br hs
    have sA := st _ mA.1; have sB := st _ mB; have sD := st _ mD.1
    simp only [F₁, F₂] at h1 h2
    refine ⟨joint_of (by linarith) (by linarith), by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith, by linarith, by linarith, ?_, ?_⟩ <;> simp only [C, Complex.sub_re, Complex.add_re] <;> linarith [mA.2]
  have cS : ContinuousOn (fun z => σ (C z)) Z := cσ.comp cC.continuousOn fun z hz => (info z hz).2.2.2.2.2
  have k₁ : IsClosed (Z ∩ (fun z => σ (C z)) ⁻¹' Ici 0) := cS.preimage_isClosed_of_isClosed kZ isClosed_Ici
  have k₂ : IsClosed (Z ∩ (fun z => σ (C z)) ⁻¹' Iic 0) := cS.preimage_isClosed_of_isClosed kZ isClosed_Iic
  have o₁ : IsClosed {z : ℝ × ℝ × ℝ | z.1 ≤ z.2.1} := isClosed_le continuous_fst (continuous_fst.comp continuous_snd)
  have o₂ : IsClosed {z : ℝ × ℝ × ℝ | z.2.1 ≤ z.1} := isClosed_le (continuous_fst.comp continuous_snd) continuous_fst
  have cls : ∀ s, (φ s).re < ρ → (s < ρ ∧ φ s = pt p s) ∨ (ρ + 1 < s ∧ φ s = pt q (2 * ρ + 1 - s)) := fun s h => by
    rcases lt_or_ge s ρ with c | c
    · exact Or.inl ⟨c, φ1 s c.le⟩
    · rcases lt_or_ge (ρ + 1) s with c' | c'
      · exact Or.inr ⟨c', φ2 s c'.le⟩
      · linarith [φ3 s ⟨c, c'⟩]
  have top : ω (-x₀) = pt f x₀ := by simp only [ω]; rw [neg_neg, β1 x₀ (by linarith)]
  have x₀m : x₀ ∈ Ioo L R := ⟨by linarith, by linarith⟩
  have f1 := o' x₀ x₀m; have f2 := o x₀ x₀m
  obtain ⟨x, hx, y, E1, E2⟩ := fixB_exists rp rp (pt f x₀)
  simp only [ParW366.pt_re, ParW366.pt_im] at hx E1 E2
  have gp := rp.rg x; have gf := rf.rg x₀
  have hy : y ∈ Ioo (x₀ - 2 * H) (x₀ + 2 * H) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx' : x ∈ Ioo a₀ b₀ := ⟨by simp only [a₀]; linarith [hx.1], by simp only [b₀]; linarith [hx.2]⟩
  have hy' : y ∈ Ioo a₀ b₀ := ⟨hy.1, by simp only [b₀]; linarith [hy.2]⟩
  have xy : x ≤ y := by
    by_contra! c
    have a := abs_le.1 (rp.lp x x₀); have b := abs_le.1 (rp.lp y x)
    rw [abs_of_neg (by linarith : y - x < 0)] at b
    rcases abs_cases (x - x₀) with k | k <;> rw [k.1] at a <;> linarith [a.1, b.1, b.2]
  have px := φ1 x (by linarith [hx.2]); have py := φ1 y (by linarith [hy.2])
  have mt : -x₀ ∈ Icc (-(ρ + 1)) (-x₀) := ⟨by linarith, le_rfl⟩
  have zZ : ((x, y, -x₀) : ℝ × ℝ × ℝ) ∈ Z := ⟨⟨Ioo_subset_Icc_self hx', Ioo_subset_Icc_self hy', mt⟩, by simp only [F₁, px, py, top]; exact E1, by simp only [F₂, px, py, top]; exact E2⟩
  refine two_core (p := p) (d := p) (φ := φ) (ω := ω) (a₀ := a₀) (b₀ := b₀) (a₂ := -(ρ + 1)) (b₂ := -x₀) (ε := 1) (c := 0) (x := x) (y := y) (r := min (ρ - x) (ρ - y)) rp.lp rp.lp cφ cω (by linarith) (Or.inl rfl) (lt_min (by linarith [hx.2]) (by linarith [hy.2]))
    (fun s hs => φ1 s (by linarith [(abs_lt.1 (hs.trans_le (min_le_left _ _))).2])) (fun s hs => by rw [zero_add, one_mul]; exact φ1 s (by linarith [(abs_lt.1 (hs.trans_le (min_le_right _ _))).2]))
    (by rw [zero_add, one_mul, top]; exact E1) (by rw [zero_add, one_mul, top]; exact E2) (Z₁ := (Z ∩ (fun z => σ (C z)) ⁻¹' Ici 0) ∩ {z | z.1 ≤ z.2.1}) (Z₂ := (Z ∩ (fun z => σ (C z)) ⁻¹' Iic 0) ∪ (Z ∩ {z | z.2.1 ≤ z.1})) (k₁.inter o₁) (k₂.union (kZ.inter o₂)) ?_ ?_ hx' hy' ⟨⟨zZ, ?_⟩, xy⟩ ?_
  · refine disjoint_left.2 fun z hz hz' => ?_
    have i := info z hz.1.1
    have b := hz.1.1.1
    rcases hz' with k | k
    · exact ne _ b.1 _ b.2.1 _ (pm b.2.2) i.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2 (le_antisymm k.2 hz.1.2)
    · have e : z.1 = z.2.1 := le_antisymm hz.2 k.2
      have j := i.1.1
      rw [← e, sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at j
      exact wall _ b.1 _ (pm b.2.2) (j.resolve_left Complex.I_ne_zero).symm
  · intro z hz h1 h2
    have m : z ∈ Z := ⟨hz, h1, h2⟩
    rcases le_total (σ (C z)) 0 with k | k
    · exact Or.inr (Or.inl ⟨m, k⟩)
    · rcases le_total z.1 z.2.1 with k' | k'
      · exact Or.inl ⟨⟨m, k⟩, k'⟩
      · exact Or.inr (Or.inr ⟨m, k'⟩)
  · have j := (info _ zZ).1
    simp only [C, px, py, top] at j
    simp only [mem_preimage, C, px, py, top]
    exact (ps x y j).le
  · rintro ⟨x', y', s⟩ hz ⟨⟨hZ, hσ⟩, ord⟩ h1 h2 bd
    have i := info _ hZ
    obtain ⟨mx, my, ms⟩ := hz
    have ord : x' ≤ y' := ord
    simp only at i bd mx my ms
    have b := Br ms
    have q1 := abs_lt.1 i.2.1; have q3 := i.2.2.2.1; have q4 := i.2.2.2.2.1
    have ea : φ a₀ = pt p (x₀ - 2 * H) := φ1 _ (by simp only [a₀]; linarith)
    have eb : φ b₀ = pt q (x₀ - 2 * H) := by rw [φ2 _ (by simp only [b₀]; linarith)]; congr 1; simp only [b₀]; ring
    rcases bd with (k | k) | (k | k) | (k | k)
    · exfalso; rw [k, ea] at q1; simp only [ParW366.pt_re] at q1; linarith [q1.2]
    · exfalso; rw [k, eb] at q1; simp only [ParW366.pt_re] at q1; linarith [q1.2]
    · exfalso; rw [k, ea] at q3; simp only [ParW366.pt_re] at q3; linarith
    · exfalso; rw [k, eb] at q3; simp only [ParW366.pt_re] at q3; linarith
    · exfalso
      have : ω s = β (ρ + 1) := by simp only [ω, k, neg_neg]
      rw [this] at q1; linarith [q1.2, (φ4 x' mx).2]
    · subst k
      rw [top] at q1 q3 q4 h1 h2; simp only [ParW366.pt_re, ParW366.pt_im] at q1 q3 q4 h1 h2
      have j := i.1
      simp only [C, top] at j
      simp only [mem_preimage, C, top, mem_Ici] at hσ
      rcases cls x' (by linarith [q1.1]) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases cls y' (by linarith) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2] at h1 h2 j hσ <;> simp only [ParW366.pt_re, ParW366.pt_im] at h1 h2
      · have := reg_B (B := pt f x₀) rp.lp rp.lp (x' := x') (y' := y') E1 E2 (by simp only [ParW366.pt_re]; rw [h1, zero_mul]) (by simp only [ParW366.pt_im]; rw [h2, zero_mul])
        rw [this.1, this.2]
      · exact absurd hσ (not_le.2 (ng _ _ j))
      · linarith
      · exfalso
        have a := abs_le.1 (rq.lp (2 * ρ + 1 - x') x₀); have b := abs_le.1 (rq.lp (2 * ρ + 1 - y') (2 * ρ + 1 - x'))
        rw [abs_of_nonpos (by linarith : 2 * ρ + 1 - y' - (2 * ρ + 1 - x') ≤ 0)] at b
        rcases abs_cases (2 * ρ + 1 - x' - x₀) with k | k <;> rw [k.1] at a <;> linarith [a.1, a.2, b.1, b.2]

/-- **Rule (3b).** `A` is a right cap with upper run `p` and lower run `q`; `f` is a run below `q`; `f` and `g` go on beyond the cap by `H` in the strip. Then `s(p, f, g, p) = s(p, f, g, q)`. -/
theorem cap_two (H0 : 0 < H) (LR : 5 * H ≤ R - L) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (K : RCw A L R p q) (As : A ⊆ S) (rp : Rn S L R H h p) (rq : Rn S L R H h q) (rf : Rn S L R H h f) (rg : Rn S L R H h g)
    (o : ∀ x ∈ Ioo L R, q x < p x) (o' : ∀ x ∈ Ioo L R, f x < q x) (P₂ : PS G₂ L R X f) (P₃ : PS G₃ L R X g) (s₂ : G₂ ⊆ S) (s₃ : G₃ ⊆ S) (dis : Disjoint A G₂) (hX : ∀ z ∈ A, z.re + H ≤ X) :
    ∀ t ∈ Icc (L + H) (R - H), (Pos p f g p t ↔ Pos p f g q t) := by
  set x₀ := (L + R) / 2 with hx₀
  have hρ : x₀ + 2 * H ∈ Ioo L R := ⟨by linarith, by linarith⟩
  obtain ⟨φ, cφ, φ1, φ2, φ3, φ4⟩ := K.chart rp.lp.continuous rq.lp.continuous hρ
  have ρA : x₀ + 2 * H + H ≤ X := by
    have := hX _ (φ4 (x₀ + 2 * H) ⟨hρ.1.le, by linarith⟩); rw [φ1 _ le_rfl] at this; exact this
  obtain ⟨β, cβ, β1, β2, β3, β4⟩ := PS_chart P₂ rf.lp.continuous hρ (by linarith)
  obtain ⟨σ, cσ, σ0, σ1, σ2⟩ := P₃.sides
  have np : ∀ x ∈ Ioo L R, p x ≠ f x := fun x hx => (run_ne K P₂ dis (fun z hz => by linarith [hX z hz]) hx).1
  have Fp := free_of st N rp rf rg rp fun x hx e => np x hx e.1
  have Fq := free_of st N rp rf rg rq fun x hx e => np x hx e.1
  have sub : ∀ {s}, s ∈ Icc (x₀ - 2 * H) (2 * (x₀ + 2 * H) + 1 - (x₀ - 2 * H)) → s ∈ Icc L (2 * (x₀ + 2 * H) + 1 - L) := fun {s} hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have wall : ∀ s ∈ Icc (x₀ - 2 * H) (2 * (x₀ + 2 * H) + 1 - (x₀ - 2 * H)), ∀ s' ∈ Ioc L (x₀ + 2 * H + 1), φ s ≠ β s' := fun s hs s' hs' e => disjoint_left.1 dis (φ4 s (sub hs)) (e ▸ β4 s' hs')
  have ne : ∀ s ∈ Icc (x₀ - 2 * H) (2 * (x₀ + 2 * H) + 1 - (x₀ - 2 * H)), ∀ s' ∈ Icc (x₀ - 2 * H) (2 * (x₀ + 2 * H) + 1 - (x₀ - 2 * H)), ∀ t ∈ Ioc L (x₀ + 2 * H + 1), ParW368.Joint (φ s) (β t) (β t + φ s' - φ s) (φ s') → L < (β t + φ s' - φ s).re → (β t + φ s' - φ s).re < X → σ (β t + φ s' - φ s) ≠ 0 := fun s hs s' hs' t ht j h1 h2 e =>
    wall s hs t ht (joint_point st N (As (φ4 s (sub hs))) (s₂ (β4 t ht)) (s₃ ((σ0 _ ⟨h1, h2⟩).1 e)) (As (φ4 s' (sub hs'))) j)
  have pl : ∀ {d : ℝ → ℝ} (_ : Rn S L R H h d) x y, ParW368.Joint (pt p x) (pt f x₀) (pt f x₀ + pt d y - pt p x) (pt d y) → ((pt p x).re + (pt f x₀ + pt d y - pt p x).re) / 2 ∈ Icc (L + H) (R - H) ∧ L < (pt f x₀ + pt d y - pt p x).re ∧ (pt f x₀ + pt d y - pt p x).re < R ∧ (pt f x₀ + pt d y - pt p x).re < X := fun {d} rd x y j => by
    have i1 := congrArg Complex.im j.1; have r1 := congrArg Complex.re j.1
    simp at i1 r1
    have g2 := rf.rg x₀; have g4 := rd.rg y; have ga := rp.rg x
    simp only [Complex.sub_re, Complex.add_re, ParW366.pt_re]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  have oc : (Icc (L + H) (R - H)).OrdConnected := ordConnected_Icc
  have φS : ∀ s ∈ Icc (x₀ - 2 * H) (2 * (x₀ + 2 * H) + 1 - (x₀ - 2 * H)), φ s ∈ S ∧ (φ s).re + H ≤ X := fun s hs => ⟨As (φ4 s (sub hs)), hX _ (φ4 s (sub hs))⟩
  refine pos_iff_of (sign rp.lp rf.lp rg.lp rp.lp oc Fp) (sign rp.lp rf.lp rg.lp rq.lp oc Fq) (fun n n' => ?_) fun n n' => ?_
  · refine two_side (σ := fun c => -σ c) st cφ cβ φ1 φ2 φ3 (by linarith) le_rfl φS rp rq rf o o' hρ.2 β1 β2 β3 (fun s hs => s₂ (β4 s hs)) wall cσ.neg (fun s hs s' hs' t ht j h1 h2 => neg_ne_zero.2 (ne s hs s' hs' t ht j h1 h2)) (fun x y j => ?_) fun x y j => ?_
    · have k := pl rp x y j
      exact neg_pos.2 (σ1 _ k.2.1 k.2.2.1 k.2.2.2 (free_low n j rfl rfl rfl k.1))
    · have k := pl rq x y j
      exact neg_lt_zero.2 (σ2 _ k.2.1 k.2.2.1 k.2.2.2 (free_high n' j rfl rfl rfl k.1))
  · refine two_side (σ := σ) st cφ cβ φ1 φ2 φ3 (by linarith) le_rfl φS rp rq rf o o' hρ.2 β1 β2 β3 (fun s hs => s₂ (β4 s hs)) wall cσ ne (fun x y j => ?_) fun x y j => ?_
    · have k := pl rp x y j
      exact σ2 _ k.2.1 k.2.2.1 k.2.2.2 (free_high n j rfl rfl rfl k.1)
    · have k := pl rq x y j
      exact σ1 _ k.2.1 k.2.2.1 k.2.2.2 (free_low n' j rfl rfl rfl k.1)

end CapTwo

/-! ## Rule (3c): three corners on a cap -/

section CapThree

open ParW367 (PS NoSq)

variable {S A G G₃ W : Set ℂ} {L R H h X ρ x₀ : ℝ} {d d' p q g g' : ℝ → ℝ} {σ : ℂ → ℝ}

/-- `A`, `D`, `B` in this order on the cap, `B` from the place `x₀` on the lower run back to the upper run. `σ` tells the sides of a set that `C` cannot meet; `σ < 0` on the cap. It is impossible that `σ > 0` at the near-square with `D` on one of the two runs and `σ < 0` at the one with `D` on the other run. **No regularity of the cap is needed:** where three corners come together, `C` is near the cap, so `σ < 0` there. -/
lemma three_core (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) {φ : ℝ → ℂ} (cφ : Continuous φ) (φ1 : ∀ s ≤ ρ, φ s = pt p s) (φ2 : ∀ s, ρ + 1 ≤ s → φ s = pt q (2 * ρ + 1 - s)) (φ3 : ∀ s ∈ Icc ρ (ρ + 1), ρ ≤ (φ s).re)
    (hL : L ≤ x₀ - 7 / 2 * H) (hρ : x₀ + 2 * H ≤ ρ) (ρR : ρ < R) (φ4 : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), φ s ∈ S)
    (rp : Rn S L R H h p) (rq : Rn S L R H h q) (o : ∀ x ∈ Ioo L R, q x < p x) {ε c : ℝ} (hd : (d = p ∧ d' = q ∧ ε = 1 ∧ c = 0) ∨ (d = q ∧ d' = p ∧ ε = -1 ∧ c = 2 * ρ + 1))
    (cσ : ContinuousOn σ W) (hW : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ∀ c : ℂ, x₀ - 7 / 2 * H < c.re → c.re < (φ s).re + H / 2 → c ∈ W) (fs : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), σ (φ s) < 0)
    (ne : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ∀ s' ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ∀ t ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ParW368.Joint (φ s) (φ t) (φ t + φ s' - φ s) (φ s') → φ t + φ s' - φ s ∈ W → σ (φ t + φ s' - φ s) ≠ 0)
    (ps : ∀ x y, ParW368.Joint (pt p x) (pt q x₀) (pt q x₀ + pt d y - pt p x) (pt d y) → 0 < σ (pt q x₀ + pt d y - pt p x))
    (ng : ∀ x y, ParW368.Joint (pt p x) (pt q x₀) (pt q x₀ + pt d' y - pt p x) (pt d' y) → σ (pt q x₀ + pt d' y - pt p x) < 0) : False := by
  have H0 : 0 < H := by linarith [rp.rg 0]
  have rd : Rn S L R H h d := by rcases hd with k | k <;> rw [k.1] <;> assumption
  let a₀ := x₀ - 3 * H
  let b₀ := 2 * ρ + 1 - x₀
  let Bx : Set (ℝ × ℝ × ℝ) := Icc a₀ b₀ ×ˢ Icc a₀ b₀ ×ˢ Icc a₀ b₀
  let F₁ : ℝ × ℝ × ℝ → ℝ := fun z => (φ z.2.1).im - (φ z.1).im - ((φ z.2.2).re - (φ z.1).re)
  let F₂ : ℝ × ℝ × ℝ → ℝ := fun z => (φ z.2.1).re - (φ z.1).re + ((φ z.2.2).im - (φ z.1).im)
  let C : ℝ × ℝ × ℝ → ℂ := fun z => φ z.2.2 + φ z.2.1 - φ z.1
  have c₁ : Continuous F₁ := by fun_prop
  have c₂ : Continuous F₂ := by fun_prop
  have cC : Continuous C := by fun_prop
  let Z : Set (ℝ × ℝ × ℝ) := Bx ∩ {z | F₁ z = 0 ∧ F₂ z = 0}
  have kZ : IsClosed Z := (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).inter ((isClosed_eq c₁ continuous_const).inter (isClosed_eq c₂ continuous_const))
  have Br : ∀ s ∈ Icc a₀ b₀, x₀ - 3 * H ≤ (φ s).re := fun s hs => by
    rcases le_total s ρ with c | c
    · rw [φ1 _ c]; exact hs.1
    · rcases le_total s (ρ + 1) with c' | c'
      · linarith [φ3 _ ⟨c, c'⟩]
      · rw [φ2 _ c']; simp only [ParW366.pt_re]; have := hs.2; simp only [b₀] at this; linarith
  have info : ∀ z ∈ Z, ParW368.Joint (φ z.1) (φ z.2.2) (C z) (φ z.2.1) ∧ |(φ z.2.2).re - (φ z.1).re| < H ∧ |(φ z.2.1).re - (φ z.1).re| < H ∧ C z ∈ W := fun z hz => by
    obtain ⟨⟨hx, hy, hs⟩, h1, h2⟩ := hz
    have sA := st _ (φ4 _ hx); have sD := st _ (φ4 _ hy); have sB := st _ (φ4 _ hs)
    have bD := Br _ hy; have bB := Br _ hs
    simp only [F₁, F₂] at h1 h2
    refine ⟨joint_of (by linarith) (by linarith), by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith, ?_⟩
    have l : x₀ - 7 / 2 * H < (C z).re := by simp only [C, Complex.sub_re, Complex.add_re]; linarith
    rcases le_total (φ z.2.1).re (φ z.2.2).re with k | k
    · exact hW _ hs _ l (by simp only [C, Complex.sub_re, Complex.add_re]; linarith)
    · exact hW _ hy _ l (by simp only [C, Complex.sub_re, Complex.add_re]; linarith)
  -- no collapse where `σ ≥ 0`
  have col : ∀ z ∈ Z, 0 ≤ σ (C z) → φ z.1 = φ z.2.1 ∨ φ z.2.1 = φ z.2.2 → False := fun z hz hσ k => by
    obtain ⟨⟨hx, hy, hs⟩, h1, h2⟩ := hz
    simp only [F₁, F₂] at h1 h2
    have e : φ z.2.2 = φ z.1 ∧ φ z.2.1 = φ z.1 := by
      rcases k with k | k
      · rw [← k] at h1 h2; exact ⟨Complex.ext (by linarith) (by linarith), k.symm⟩
      · rw [k] at h1 h2
        have : φ z.2.2 = φ z.1 := Complex.ext (by linarith) (by linarith)
        exact ⟨this, k.trans this⟩
    simp only [C, e.1, e.2, add_sub_cancel_right] at hσ
    linarith [fs _ hx]
  have cS : ContinuousOn (fun z => σ (C z)) Z := cσ.comp cC.continuousOn fun z hz => (info z hz).2.2.2
  have k₁ : IsClosed (Z ∩ (fun z => σ (C z)) ⁻¹' Ici 0) := cS.preimage_isClosed_of_isClosed kZ isClosed_Ici
  have k₂ : IsClosed (Z ∩ (fun z => σ (C z)) ⁻¹' Iic 0) := cS.preimage_isClosed_of_isClosed kZ isClosed_Iic
  have t1 : Continuous fun z : ℝ × ℝ × ℝ => z.2.1 := by fun_prop
  have t2 : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 := by fun_prop
  have o₁ : IsClosed {z : ℝ × ℝ × ℝ | z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2} := (isClosed_le continuous_fst t1).inter (isClosed_le t1 t2)
  have o₂ : IsClosed {z : ℝ × ℝ × ℝ | z.2.1 ≤ z.1 ∨ z.2.2 ≤ z.2.1} := (isClosed_le t1 continuous_fst).union (isClosed_le t2 t1)
  have cls : ∀ s, (φ s).re < ρ → (s < ρ ∧ φ s = pt p s) ∨ (ρ + 1 < s ∧ φ s = pt q (2 * ρ + 1 - s)) := fun s h => by
    rcases lt_or_ge s ρ with c | c
    · exact Or.inl ⟨c, φ1 s c.le⟩
    · rcases lt_or_ge (ρ + 1) s with c' | c'
      · exact Or.inr ⟨c', φ2 s c'.le⟩
      · linarith [φ3 s ⟨c, c'⟩]
  have top : φ b₀ = pt q x₀ := by rw [φ2 b₀ (by simp only [b₀]; linarith)]; congr 1; simp only [b₀]; ring
  have f2 := o x₀ ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, y, E1, E2⟩ := fixB_exists rp rd (pt q x₀)
  simp only [ParW366.pt_re, ParW366.pt_im] at hx E1 E2
  have gp := rp.rg x; have gf := rq.rg x₀
  have hy : y ∈ Ioo (x₀ - 2 * H) (x₀ + 2 * H) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx' : x ∈ Ioo a₀ b₀ := ⟨by simp only [a₀]; linarith [hx.1], by simp only [b₀]; linarith [hx.2]⟩
  -- the parameter of `D`
  have hε : ε = 1 ∨ ε = -1 := hd.imp (fun k => k.2.2.1) fun k => k.2.2.1
  obtain ⟨w, ew, hw, xw, wD⟩ : ∃ w, c + ε * w = y ∧ w ∈ Ioo a₀ b₀ ∧ x ≤ w ∧ ∀ s, |s - w| < ρ - y → φ s = pt d (c + ε * s) := by
    rcases hd with ⟨k1, -, k3, k4⟩ | ⟨k1, -, k3, k4⟩ <;> subst k3 k4 <;> rw [k1] at E1 ⊢
    · refine ⟨y, by ring, ⟨by simp only [a₀]; linarith [hy.1], by simp only [b₀]; linarith [hy.2]⟩, ?_, fun s hs => ?_⟩
      · by_contra! c
        have a := abs_le.1 (rp.lp x x₀); have b := abs_le.1 (rp.lp y x)
        rw [abs_of_neg (by linarith : y - x < 0)] at b
        rcases abs_cases (x - x₀) with k | k <;> rw [k.1] at a <;> linarith [a.1, b.1, b.2]
      · rw [zero_add, one_mul]; exact φ1 s (by linarith [(abs_lt.1 hs).2])
    · have yp : x₀ < y := by
        have a := abs_le.1 (rp.lp x x₀); have b := abs_le.1 (rp.lp y x)
        have oy := o y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rcases abs_cases (x - x₀) with k | k <;> rcases abs_cases (y - x) with k' | k' <;> rw [k.1] at a <;> rw [k'.1] at b <;> linarith [a.1, a.2, b.1, b.2]
      refine ⟨2 * ρ + 1 - y, by ring, ⟨by simp only [a₀]; linarith [hy.2], by simp only [b₀]; linarith⟩, by linarith [hx.2, hy.2], fun s hs => ?_⟩
      rw [φ2 s (by linarith [(abs_lt.1 hs).1])]; congr 1; ring
  have px := φ1 x (by linarith [hx.2])
  have pw := wD w (by rw [sub_self, abs_zero]; linarith [hy.2])
  rw [ew] at pw
  have mt : b₀ ∈ Icc a₀ b₀ := ⟨by simp only [a₀, b₀]; linarith, le_rfl⟩
  have zZ : ((x, w, b₀) : ℝ × ℝ × ℝ) ∈ Z := ⟨⟨Ioo_subset_Icc_self hx', Ioo_subset_Icc_self hw, mt⟩, by simp only [F₁, px, pw, top]; exact E1, by simp only [F₂, px, pw, top]; exact E2⟩
  refine two_core (p := p) (d := d) (φ := φ) (ω := φ) (a₀ := a₀) (b₀ := b₀) (a₂ := a₀) (b₂ := b₀) (ε := ε) (c := c) (x := x) (y := w) (r := min (ρ - x) (ρ - y)) rp.lp rd.lp cφ cφ (by simp only [a₀, b₀]; linarith) hε (lt_min (by linarith [hx.2]) (by linarith [hy.2]))
    (fun s hs => φ1 s (by linarith [(abs_lt.1 (hs.trans_le (min_le_left _ _))).2])) (fun s hs => wD s (hs.trans_le (min_le_right _ _)))
    (by rw [ew, top]; exact E1) (by rw [ew, top]; exact E2) (Z₁ := (Z ∩ (fun z => σ (C z)) ⁻¹' Ici 0) ∩ {z | z.1 ≤ z.2.1 ∧ z.2.1 ≤ z.2.2}) (Z₂ := (Z ∩ (fun z => σ (C z)) ⁻¹' Iic 0) ∪ (Z ∩ {z | z.2.1 ≤ z.1 ∨ z.2.2 ≤ z.2.1})) (k₁.inter o₁) (k₂.union (kZ.inter o₂)) ?_ ?_ hx' hw ⟨⟨zZ, ?_⟩, xw, hw.2.le⟩ ?_
  · refine disjoint_left.2 fun z hz hz' => ?_
    have i := info z hz.1.1
    have b := hz.1.1.1
    rcases hz' with k | ⟨-, k | k⟩
    · exact ne _ b.1 _ b.2.1 _ b.2.2 i.1 i.2.2.2 (le_antisymm k.2 hz.1.2)
    · exact col z hz.1.1 hz.1.2 (Or.inl (by rw [le_antisymm hz.2.1 k]))
    · exact col z hz.1.1 hz.1.2 (Or.inr (by rw [le_antisymm hz.2.2 k]))
  · intro z hz h1 h2
    have m : z ∈ Z := ⟨hz, h1, h2⟩
    rcases le_total (σ (C z)) 0 with k | k
    · exact Or.inr (Or.inl ⟨m, k⟩)
    · rcases le_total z.1 z.2.1 with k' | k'
      · rcases le_total z.2.1 z.2.2 with k'' | k''
        · exact Or.inl ⟨⟨m, k⟩, k', k''⟩
        · exact Or.inr (Or.inr ⟨m, Or.inr k''⟩)
      · exact Or.inr (Or.inr ⟨m, Or.inl k'⟩)
  · have j := (info _ zZ).1
    simp only [C, px, pw, top] at j
    simp only [mem_preimage, C, px, pw, top]
    exact (ps x y j).le
  · rintro ⟨x', y', s⟩ hz ⟨⟨hZ, hσ⟩, ord, ord'⟩ h1 h2 bd
    have i := info _ hZ
    have kc := col _ hZ hσ
    obtain ⟨mx, my, ms⟩ := hz
    simp only at i bd mx my ms kc ord ord'
    have q1 := abs_lt.1 i.2.1; have q2 := abs_lt.1 i.2.2.1
    have ms2 := ms.2; have mb : b₀ = 2 * ρ + 1 - x₀ := rfl
    rcases bd with (k | k) | (k | k) | (k | k)
    · exfalso
      have ea : φ x' = pt p x' := φ1 _ (by rw [k]; simp only [a₀]; linarith)
      have xa : x' = x₀ - 3 * H := k
      rw [ea] at q1 q2; simp only [ParW366.pt_re] at q1 q2
      have es : s < ρ ∧ φ s = pt p s := by
        rcases cls s (by linarith [q1.2]) with a | ⟨a1, a2⟩
        · exact a
        · exfalso; rw [a2] at q1; simp only [ParW366.pt_re] at q1; linarith [q1.2]
      have ed := φ1 y' (by linarith)
      simp only [ea, es.2, ed, ParW366.pt_re, ParW366.pt_im] at h1 h2
      have a := abs_le.1 (rp.lp y' x'); have b := abs_le.1 (rp.lp s x')
      rw [abs_of_nonneg (by linarith)] at a b
      exact kc (Or.inl (by rw [show x' = y' by linarith [a.1, a.2, b.1, b.2]]))
    · exact (kc (Or.inl (by rw [show x' = y' by linarith]))).elim
    · exact (kc (Or.inl (by rw [show x' = y' by linarith [mx.1]]))).elim
    · exact (kc (Or.inr (by rw [show y' = s by linarith]))).elim
    · exact (kc (Or.inl (by rw [show x' = y' by linarith [mx.1]]))).elim
    · subst k
      rw [top] at q1 h1 h2; simp only [ParW366.pt_re, ParW366.pt_im] at q1 h1 h2
      have sA := st _ (φ4 _ mx)
      have j := i.1
      simp only [C, top] at j
      simp only [mem_preimage, C, top, mem_Ici] at hσ
      rcases cls x' (by linarith [q1.1]) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases cls y' (by linarith [q1.1, q2.2]) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2] at h1 h2 j hσ <;> simp only [ParW366.pt_re, ParW366.pt_im] at h1 h2
      · -- `D` on the upper run
        rcases hd with ⟨k1, -, k3, k4⟩ | ⟨-, k2, -, -⟩
        · subst k1 k3 k4
          have := reg_B (B := pt q x₀) rp.lp rp.lp (x' := x') (y' := y') E1 E2 (by simp only [ParW366.pt_re]; rw [h1, zero_mul]) (by simp only [ParW366.pt_im]; rw [h2, zero_mul])
          rw [this.1, this.2, show y = w by linarith]
        · rw [k2] at ng; exact absurd hσ (not_le.2 (ng _ _ j))
      · rcases hd with ⟨-, k2, -, -⟩ | ⟨k1, -, k3, k4⟩
        · rw [k2] at ng; exact absurd hσ (not_le.2 (ng _ _ j))
        · subst k1 k3 k4
          have := reg_B (B := pt d x₀) rp.lp rq.lp (x' := x') (y' := 2 * ρ + 1 - y') E1 E2 (by simp only [ParW366.pt_re]; rw [h1, zero_mul]) (by simp only [ParW366.pt_im]; rw [h2, zero_mul])
          rw [this.1, show y' = w by linarith [this.2]]
      · linarith
      · exfalso
        have a := abs_le.1 (rq.lp x₀ (2 * ρ + 1 - x')); have b := abs_le.1 (rq.lp (2 * ρ + 1 - y') (2 * ρ + 1 - x'))
        rw [abs_of_nonpos (by linarith)] at a b
        exact kc (Or.inl (by rw [show x' = y' by linarith [a.1, a.2, b.1, b.2]]))

/-- **Rule (3c), first form.** `σ` tells the sides of a set `G` that is disjoint from the cap `A`. `C₁` (with `D` on the upper run) and `C₂` (with `D` on the lower run) are the fourth corners of the near-squares with `B = (x₀, q x₀)` and `A` on the upper run. They are on the same side of `G`. -/
theorem three_same (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (K : RCw A L R p q) (As : A ⊆ S) (Gs : G ⊆ S) (dis : Disjoint A G) (rp : Rn S L R H h p) (rq : Rn S L R H h q) (o : ∀ x ∈ Ioo L R, q x < p x)
    (hL : L ≤ x₀ - 7 / 2 * H) (hρ : x₀ + 2 * H < R) (cσ : ContinuousOn σ W) (hW : ∀ z ∈ A, ∀ c : ℂ, L < c.re → c.re < z.re + H / 2 → c ∈ W) (s0 : ∀ c ∈ W, σ c = 0 ↔ c ∈ G) {x y x' y' : ℝ}
    (j : ParW368.Joint (pt p x) (pt q x₀) (pt q x₀ + pt p y - pt p x) (pt p y)) (j' : ParW368.Joint (pt p x') (pt q x₀) (pt q x₀ + pt q y' - pt p x') (pt q y')) :
    0 < σ (pt q x₀ + pt p y - pt p x) * σ (pt q x₀ + pt q y' - pt p x') := by
  have H0 : 0 < H := by linarith [rp.rg 0]
  have hρ' : x₀ + 2 * H ∈ Ioo L R := ⟨by linarith, hρ⟩
  obtain ⟨φ, cφ, φ1, φ2, φ3, φ4⟩ := K.chart rp.lp.continuous rq.lp.continuous hρ'
  set ρ := x₀ + 2 * H with eρ
  have sub : ∀ {s}, s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀) → s ∈ Icc L (2 * ρ + 1 - L) := fun {s} hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have Br : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), x₀ - 3 * H ≤ (φ s).re := fun s hs => by
    rcases le_total s ρ with c | c
    · rw [φ1 _ c]; exact hs.1
    · rcases le_total s (ρ + 1) with c' | c'
      · linarith [φ3 _ ⟨c, c'⟩]
      · rw [φ2 _ c']; simp only [ParW366.pt_re]; linarith [hs.2]
  have φW : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), φ s ∈ W ∧ σ (φ s) ≠ 0 := fun s hs => by
    have a := φ4 s (sub hs)
    have w := hW _ a (φ s) (by linarith [Br s hs]) (by linarith)
    exact ⟨w, fun e => disjoint_left.1 dis a ((s0 _ w).1 e)⟩
  have ne : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ∀ s' ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ∀ t ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ParW368.Joint (φ s) (φ t) (φ t + φ s' - φ s) (φ s') → φ t + φ s' - φ s ∈ W → σ (φ t + φ s' - φ s) ≠ 0 := fun s hs s' hs' t ht j hw e => by
    have g := (s0 _ hw).1 e
    have e' := joint_point st N (As (φ4 s (sub hs))) (As (φ4 t (sub ht))) (Gs g) (As (φ4 s' (sub hs'))) j
    have j1 := j.1
    rw [← e', sub_self, mul_zero, sub_eq_zero] at j1
    rw [← e', j1, add_sub_cancel_right] at g
    exact disjoint_left.1 dis (φ4 s (sub hs)) g
  -- uniqueness of the two near-squares
  have uq : ∀ {d : ℝ → ℝ} (_ : Lp d) {x y x' y' : ℝ}, ParW368.Joint (pt p x) (pt q x₀) (pt q x₀ + pt d y - pt p x) (pt d y) → ParW368.Joint (pt p x') (pt q x₀) (pt q x₀ + pt d y' - pt p x') (pt d y') → x' = x ∧ y' = y := fun {d} ld x y x' y' j j' => by
    have i1 := congrArg Complex.im j.1; have r1 := congrArg Complex.re j.1
    have i2 := congrArg Complex.im j'.1; have r2 := congrArg Complex.re j'.1
    simp at i1 r1 i2 r2
    exact reg_B (B := pt q x₀) rp.lp ld (by simp only [ParW366.pt_re]; linarith) (by simp only [ParW366.pt_im]; linarith)
      (by simp only [ParW366.pt_re]; rw [show d y' - p x' - (x₀ - x') = 0 by linarith, zero_mul]) (by simp only [ParW366.pt_im]; rw [show y' - x' + (q x₀ - p x') = 0 by linarith, zero_mul])
  have hW' : ∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), ∀ c : ℂ, x₀ - 7 / 2 * H < c.re → c.re < (φ s).re + H / 2 → c ∈ W := fun s hs c h1 h2 => hW _ (φ4 s (sub hs)) c (by linarith) h2
  have core : ∀ τ : ℂ → ℝ, ContinuousOn τ W → (∀ c, τ c = 0 → σ c = 0) → (∀ s ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀), τ (φ s) < 0) → 0 ≤ τ (pt q x₀ + pt p y - pt p x) * τ (pt q x₀ + pt q y' - pt p x') := fun τ cτ τ0 fs => by
    by_contra! neg
    rcases mul_neg_iff.1 neg with ⟨a, b⟩ | ⟨a, b⟩
    · exact three_core (σ := τ) (d := p) (d' := q) (ε := 1) (c := 0) st cφ φ1 φ2 φ3 hL le_rfl hρ (fun s hs => As (φ4 s (sub hs))) rp rq o (Or.inl ⟨rfl, rfl, rfl, rfl⟩) cτ hW' fs (fun s hs s' hs' t ht j hw e => ne s hs s' hs' t ht j hw (τ0 _ e))
        (fun u v k => by obtain ⟨rfl, rfl⟩ := uq rp.lp j k; exact a) (fun u v k => by obtain ⟨rfl, rfl⟩ := uq rq.lp j' k; exact b)
    · exact three_core (σ := τ) (d := q) (d' := p) (ε := -1) (c := 2 * ρ + 1) st cφ φ1 φ2 φ3 hL le_rfl hρ (fun s hs => As (φ4 s (sub hs))) rp rq o (Or.inr ⟨rfl, rfl, rfl, rfl⟩) cτ hW' fs (fun s hs s' hs' t ht j hw e => ne s hs s' hs' t ht j hw (τ0 _ e))
        (fun u v k => by obtain ⟨rfl, rfl⟩ := uq rq.lp j' k; exact b) (fun u v k => by obtain ⟨rfl, rfl⟩ := uq rp.lp j k; exact a)
  -- the two corners are not on `G`
  have nz : ∀ {d : ℝ → ℝ} (_ : Rn S L R H h d) (_ : ∀ x ∈ Ioo L R, pt d x ∈ A) {x y : ℝ}, ParW368.Joint (pt p x) (pt q x₀) (pt q x₀ + pt d y - pt p x) (pt d y) → σ (pt q x₀ + pt d y - pt p x) ≠ 0 := fun {d} rd dA x y j e => by
    have i1 := congrArg Complex.im j.1; have r1 := congrArg Complex.re j.1
    simp at i1 r1
    have g1 := rp.rg x; have g2 := rq.rg x₀; have g3 := rd.rg y
    have mx : x ∈ Ioo L R := ⟨by linarith, by linarith⟩
    have my : y ∈ Ioo L R := ⟨by linarith, by linarith⟩
    have m0 : x₀ ∈ Ioo L R := ⟨by linarith, by linarith⟩
    have a1 := (K.on mx).1; have a2 := (K.on m0).2; have a3 := dA y my
    have w : pt q x₀ + pt d y - pt p x ∈ W := by
      rcases le_total y x₀ with k | k
      · exact hW _ a2 _ (by simp; linarith) (by simp; linarith)
      · exact hW _ a3 _ (by simp; linarith) (by simp; linarith)
    have g := (s0 _ w).1 e
    have e' := joint_point st N (As a1) (As a2) (Gs g) (As a3) j
    have j1 := j.1
    rw [← e', sub_self, mul_zero, sub_eq_zero] at j1
    rw [← e', j1, add_sub_cancel_right] at g
    exact disjoint_left.1 dis a1 g
  have n1 := nz rp (fun x hx => (K.on hx).1) j
  have n2 := nz rq (fun x hx => (K.on hx).2) j'
  refine lt_of_le_of_ne ?_ (mul_ne_zero n1 n2).symm
  -- `σ` has one sign on the cap
  have cc : ContinuousOn (fun s => σ (φ s)) (Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀)) := cσ.comp cφ.continuousOn fun s hs => (φW s hs).1
  have ab : x₀ ∈ Icc (x₀ - 3 * H) (2 * ρ + 1 - x₀) := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (φW x₀ ab).2 with k | k
  · refine core σ cσ (fun _ e => e) fun s hs => ?_
    by_contra! c
    obtain ⟨t, ht, e⟩ := (isPreconnected_Icc (a := x₀ - 3 * H) (b := 2 * ρ + 1 - x₀)).intermediate_value ab hs cc ⟨k.le, c⟩
    exact (φW t ht).2 e
  · have := core (fun c => -σ c) cσ.neg (fun _ e => neg_eq_zero.1 e) fun s hs => by
      by_contra! c
      obtain ⟨t, ht, e⟩ := (isPreconnected_Icc (a := x₀ - 3 * H) (b := 2 * ρ + 1 - x₀)).intermediate_value hs ab cc ⟨by linarith, k.le⟩
      exact (φW t ht).2 e
    simpa using this

/-- The sign of a quadruple, read off one near-square. -/
lemma pos_iff_low {f₁ f₂ f₃ f₄ : ℝ → ℝ} {J : Set ℝ} (s : ((∀ t ∈ J, Pos f₁ f₂ f₃ f₄ t) ∧ ∀ t ∈ J, ¬ Neg f₁ f₂ f₃ f₄ t) ∨ ((∀ t ∈ J, Neg f₁ f₂ f₃ f₄ t) ∧ ∀ t ∈ J, ¬ Pos f₁ f₂ f₃ f₄ t))
    {A B C D : ℂ} (j : ParW368.Joint A B C D) (hA : A.im = f₁ A.re) (hB : B.im = f₂ B.re) (hD : D.im = f₄ D.re) (hJ : (A.re + C.re) / 2 ∈ J) {t : ℝ} (ht : t ∈ J) : (Pos f₁ f₂ f₃ f₄ t ↔ C.im < f₃ C.re) ∧ (¬ Pos f₁ f₂ f₃ f₄ t ↔ f₃ C.re < C.im) := by
  rcases s with s | s
  · have l := free_low s.2 j hA hB hD hJ
    exact ⟨iff_of_true (s.1 t ht) l, iff_of_false (not_not.2 (s.1 t ht)) l.not_gt⟩
  · have l := free_high s.2 j hA hB hD hJ
    exact ⟨iff_of_false (s.2 t ht) l.not_gt, iff_of_true (s.2 t ht) l⟩

/-- The two near-squares over the middle of the window, and where their fourth corners are. -/
lemma three_data (LR : 8 * H ≤ R - L) (rp : Rn S L R H h p) (rd : Rn S L R H h d) (rq : Rn S L R H h q) : ∃ x y, ParW368.Joint (pt p x) (pt q ((L + R) / 2)) (pt q ((L + R) / 2) + pt d y - pt p x) (pt d y) ∧
    ((pt p x).re + (pt q ((L + R) / 2) + pt d y - pt p x).re) / 2 ∈ Icc (L + H) (R - H) ∧ L < (pt q ((L + R) / 2) + pt d y - pt p x).re ∧ (pt q ((L + R) / 2) + pt d y - pt p x).re < R ∧ (pt q ((L + R) / 2) + pt d y - pt p x).re < (L + R) / 2 + H := by
  obtain ⟨x, hx, y, E1, E2⟩ := fixB_exists rp rd (pt q ((L + R) / 2))
  simp only [ParW366.pt_re, ParW366.pt_im] at hx E1 E2
  have g1 := rp.rg x; have g2 := rq.rg ((L + R) / 2); have g3 := rd.rg y
  refine ⟨x, y, joint_of (by simp only [ParW366.pt_re, ParW366.pt_im]; exact E1) (by simp only [ParW366.pt_re, ParW366.pt_im]; exact E2), ?_⟩
  simp only [Complex.sub_re, Complex.add_re, ParW366.pt_re]
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2], by linarith [hx.2]⟩

/-- **Rule (3c), a strand that passes.** `A` is a right cap with upper run `p` and lower run `q`; the run `g` (above `p` or below `q`) goes on beyond the cap by `H/2`. Then `s(p, q, g, p) = s(p, q, g, q)`. -/
theorem cap_three (LR : 8 * H ≤ R - L) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (K : RCw A L R p q) (As : A ⊆ S) (rp : Rn S L R H h p) (rq : Rn S L R H h q) (rg : Rn S L R H h g) (o : ∀ x ∈ Ioo L R, q x < p x)
    (P₃ : PS G₃ L R X g) (s₃ : G₃ ⊆ S) (dis : Disjoint A G₃) (hX : ∀ z ∈ A, z.re + H / 2 ≤ X) : ∀ t ∈ Icc (L + H) (R - H), (Pos p q g p t ↔ Pos p q g q t) := fun t ht => by
  have H0 : 0 < H := by linarith [rp.rg 0]
  obtain ⟨σ, cσ, σ0, σ1, σ2⟩ := P₃.sides
  have np : ∀ x ∈ Ioo L R, p x ≠ q x := fun x hx => (o x hx).ne'
  have oc : (Icc (L + H) (R - H)).OrdConnected := ordConnected_Icc
  have s1 := sign rp.lp rq.lp rg.lp rp.lp oc (free_of st N rp rq rg rp fun x hx e => np x hx e.1)
  have s2 := sign rp.lp rq.lp rg.lp rq.lp oc (free_of st N rp rq rg rq fun x hx e => np x hx e.1)
  obtain ⟨x, y, j, a1, a2, a3, a4⟩ := three_data LR rp rp rq
  obtain ⟨x', y', j', b1, b2, b3, b4⟩ := three_data LR rp rq rq
  -- `X` is beyond `R - H`
  have XR : ∀ {c : ℝ}, c < (L + R) / 2 + H → c < X := fun {c} hc => by
    have := hX _ (K.on (x := (L + R) / 2 + H) ⟨by linarith, by linarith⟩).1
    simp only [ParW366.pt_re] at this; linarith
  have key := three_same (W := {c | L < c.re ∧ c.re < X}) st N K As s₃ dis rp rq o (by linarith) (by linarith) cσ (fun z hz c h1 h2 => ⟨h1, h2.trans_le (hX z hz)⟩) σ0 j j'
  rw [(pos_iff_low s1 j rfl rfl rfl a1 ht).1, (pos_iff_low s2 j' rfl rfl rfl b1 ht).1]
  constructor
  · intro k
    have k := σ1 _ a2 a3 (XR a4) k
    by_contra c
    have c := (pos_iff_low s2 j' rfl rfl rfl b1 ht).2.1 (fun e => c ((pos_iff_low s2 j' rfl rfl rfl b1 ht).1.1 e))
    exact lt_asymm key (mul_neg_of_neg_of_pos k (σ2 _ b2 b3 (XR b4) c))
  · intro k
    have k := σ1 _ b2 b3 (XR b4) k
    by_contra c
    have c := (pos_iff_low s1 j rfl rfl rfl a1 ht).2.1 (fun e => c ((pos_iff_low s1 j rfl rfl rfl a1 ht).1.1 e))
    exact lt_asymm key (mul_neg_of_pos_of_neg (σ2 _ a2 a3 (XR a4) c) k)

/-- **Rule (3c), another cap (the product rule).** `G` is another right cap with upper run `g` and lower run `g'`, disjoint from `A`; nothing is asked about which of the two caps reaches further. Then `s(p, q, g, p)·s(p, q, g', p) = s(p, q, g, q)·s(p, q, g', q)`. -/
theorem cap_three_cap (LR : 8 * H ≤ R - L) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (K : RCw A L R p q) (As : A ⊆ S) (rp : Rn S L R H h p) (rq : Rn S L R H h q) (rg : Rn S L R H h g) (rg' : Rn S L R H h g') (o : ∀ x ∈ Ioo L R, q x < p x)
    (K' : RCw G L R g g') (Gs : G ⊆ S) (o' : ∀ x, g' x < g x) (dis : Disjoint A G) : ∀ t ∈ Icc (L + H) (R - H), ((Pos p q g p t ↔ Pos p q g' p t) ↔ (Pos p q g q t ↔ Pos p q g' q t)) := fun t ht => by
  have H0 : 0 < H := by linarith [rp.rg 0]
  obtain ⟨σ, cσ, σ0, σ1, σ2⟩ := K'.sides o'
  have np : ∀ x ∈ Ioo L R, p x ≠ q x := fun x hx => (o x hx).ne'
  have oc : (Icc (L + H) (R - H)).OrdConnected := ordConnected_Icc
  have s1 := sign rp.lp rq.lp rg.lp rp.lp oc (free_of st N rp rq rg rp fun x hx e => np x hx e.1)
  have s2 := sign rp.lp rq.lp rg.lp rq.lp oc (free_of st N rp rq rg rq fun x hx e => np x hx e.1)
  have s1' := sign rp.lp rq.lp rg'.lp rp.lp oc (free_of st N rp rq rg' rp fun x hx e => np x hx e.1)
  have s2' := sign rp.lp rq.lp rg'.lp rq.lp oc (free_of st N rp rq rg' rq fun x hx e => np x hx e.1)
  obtain ⟨x, y, j, a1, a2, a3, a4⟩ := three_data LR rp rp rq
  obtain ⟨x', y', j', b1, b2, b3, b4⟩ := three_data LR rp rq rq
  have key := three_same (W := {c | L < c.re}) st N K As Gs dis rp rq o (by linarith) (by linarith) cσ (fun z hz c h1 h2 => h1) σ0 j j'
  have p1 := pos_iff_low s1 j rfl rfl rfl a1 ht; have p1' := pos_iff_low s1' j rfl rfl rfl a1 ht
  have p2 := pos_iff_low s2 j' rfl rfl rfl b1 ht; have p2' := pos_iff_low s2' j' rfl rfl rfl b1 ht
  have i1 := σ1 _ a2 a3; have u1 := σ2 _ a2 a3; have i2 := σ1 _ b2 b3; have u2 := σ2 _ b2 b3
  have m1 := o' (pt q ((L + R) / 2) + pt p y - pt p x).re; have m2 := o' (pt q ((L + R) / 2) + pt q y' - pt p x').re
  generalize (pt q ((L + R) / 2) + pt p y - pt p x) = C₁ at *
  generalize (pt q ((L + R) / 2) + pt q y' - pt p x') = C₂ at *
  -- the sign of `σ` and the two signs of a near-square
  have w1 : (Pos p q g p t ↔ Pos p q g' p t) ↔ σ C₁ < 0 := by
    by_cases a : Pos p q g p t <;> by_cases b : Pos p q g' p t
    · exact iff_of_true (iff_of_true a b) (u1 (Or.inl (p1'.1.1 b)))
    · exact iff_of_false (fun k => b (k.1 a)) (i1 (p1'.2.1 b) (p1.1.1 a)).not_gt
    · linarith [p1.2.1 a, p1'.1.1 b]
    · exact iff_of_true (iff_of_false a b) (u1 (Or.inr (p1.2.1 a)))
  have w2 : (Pos p q g q t ↔ Pos p q g' q t) ↔ σ C₂ < 0 := by
    by_cases a : Pos p q g q t <;> by_cases b : Pos p q g' q t
    · exact iff_of_true (iff_of_true a b) (u2 (Or.inl (p2'.1.1 b)))
    · exact iff_of_false (fun k => b (k.1 a)) (i2 (p2'.2.1 b) (p2.1.1 a)).not_gt
    · linarith [p2.2.1 a, p2'.1.1 b]
    · exact iff_of_true (iff_of_false a b) (u2 (Or.inr (p2.2.1 a)))
  rw [w1, w2]
  rcases mul_pos_iff.1 key with k | k
  · exact iff_of_false k.1.not_gt k.2.not_gt
  · exact iff_of_true k.1 k.2

end CapThree

end Gap.ParW369
