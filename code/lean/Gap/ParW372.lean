import Gap.ParW370
import Gap.ParW371

/-!
# ParW372: three runs and two U-shaped arcs, for runs that are only continuous

Paper: "Folded arcs in thin strips contain small squares", Theorem A and Corollaries 19 and 20, with `κ = 6`.

**Words.** A *run* is a branch of the paper: a part of the arc that is the graph of a function over the window. A *cap* is a turn: it joins two runs
beyond one end of the window. Squares have the corners `A, B, C, D`, counter-clockwise. The strip is `h < y < h + H`.

`S` is a set in the strip without a square of side `< H` (`NoSq`). A run (`Rr`) is a continuous function whose graph over `(L, R)` is part of `S`.

* `rough_three` (Corollary 19, which contains Theorem A): runs `U`, `M`, `V`; a cap joins `U` and `M` on the right, another one `M` and `V` on the left. One of the two regions has area `≤ 6H²`.
* `rough_linked` (Corollary 20): two linked U-shaped arcs.

The window keeps the distance `5H` from the ends of the runs, and the outer runs go on by `H` beyond the caps.

**Proof.** `Cp.three`, `Cp.linked`: what one cap gives, by moving the corner `B` along a path; `ParW371` supplies the area rule. Removable zeros replace the parity of the number of near-squares.
-/

namespace Gap.ParW372

open Set Filter Topology MeasureTheory
open Complex (I)
open ParW371

/-! ## Three corners of which two run along a cap -/

section Bend

open ParW366 (pt pt_re pt_im DArc)
open ParW367 (PS NoSq)
open ParW368 (Da Db Dx Joint)
open ParW369 (RCw)

variable {S A G W : Set ℂ} {L R H h X ρ t N R' x₀ x₁ : ℝ} {p q b g f : ℝ → ℝ} {φ : ℝ → ℂ} {σ : ℂ → ℝ}

/-- A run without any regularity: a continuous graph in the strip; over `(L, R)` it is part of `S`. -/
structure Rr (S : Set ℂ) (L R H h : ℝ) (f : ℝ → ℝ) : Prop where
  c : Continuous f
  rg : ∀ x, h < f x ∧ f x < h + H
  mem : ∀ x ∈ Ioo L R, pt f x ∈ S

/-- A cap with its two runs `p`, `q` as one curve `φ` with parameter in `ℝ` (`ParW369.RCw.chart`). -/
structure Ch (A : Set ℂ) (L R H h ρ : ℝ) (p q : ℝ → ℝ) (φ : ℝ → ℂ) : Prop where
  hρ : ρ ∈ Ioo L R
  c : Continuous φ
  e₁ : ∀ s ≤ ρ, φ s = pt p s
  e₂ : ∀ s, ρ + 1 ≤ s → φ s = pt q (2 * ρ + 1 - s)
  e₃ : ∀ s ∈ Icc ρ (ρ + 1), ρ ≤ (φ s).re
  mem : ∀ s ∈ Icc L (2 * ρ + 1 - L), φ s ∈ A
  st : ∀ s, h < (φ s).im ∧ (φ s).im < h + H

/-- The equation of a square with `A = φ(α)`, `D = φ(δ)` and `B` given (`C` is free). -/
noncomputable def bE (φ : ℝ → ℂ) (B : ℂ) (y : ℝ × ℝ) : ℂ := φ y.2 - φ y.1 - I * (B - φ y.1)
/-- The free corner. -/
noncomputable def bC (φ : ℝ → ℂ) (B : ℂ) (y : ℝ × ℝ) : ℂ := B + φ y.2 - φ y.1

/-- The run `p` (`i = true`) or `q`, and the place on it as a function of the parameter (an involution). -/
def rn (p q : ℝ → ℝ) (i : Bool) : ℝ → ℝ := if i then p else q
def kp (ρ : ℝ) (i : Bool) (x : ℝ) : ℝ := if i then x else 2 * ρ + 1 - x
lemma kp_kp (i : Bool) (x : ℝ) : kp ρ i (kp ρ i x) = x := by cases i <;> simp [kp]
lemma kp_cont (i : Bool) : Continuous (kp ρ i) := by
  cases i
  · show Continuous fun x : ℝ => 2 * ρ + 1 - x; fun_prop
  · exact continuous_id

/-- From `(a, b)` (with `B` over `t`: `A` over `t - a`, `D` over `t - a - b`) to the parameters. -/
def ps (ρ t : ℝ) (i j : Bool) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun y := (kp ρ i (t - y.1), kp ρ j (t - y.1 - y.2))
  invFun z := (t - kp ρ i z.1, kp ρ i z.1 - kp ρ j z.2)
  left_inv y := by simp only [kp_kp]; exact Prod.ext (by simp) (by simp)
  right_inv z := by simp only [sub_sub_cancel, kp_kp]
  continuous_toFun := by have := kp_cont (ρ := ρ) i; have := kp_cont (ρ := ρ) j; fun_prop
  continuous_invFun := by have := kp_cont (ρ := ρ) i; have := kp_cont (ρ := ρ) j; fun_prop

lemma Ch.run (Φ : Ch A L R H h ρ p q φ) (i : Bool) {x : ℝ} (hx : x ≤ ρ) : φ (kp ρ i x) = pt (rn p q i) x := by
  cases i
  · simp only [kp, rn, Bool.false_eq_true, ite_false]; rw [Φ.e₂ _ (by linarith)]; congr 1; ring
  · simp only [kp, rn, ite_true]; exact Φ.e₁ x hx

/-- A parameter whose point is to the left of `ρ` is on a run. -/
lemma Ch.inv (Φ : Ch A L R H h ρ p q φ) {s : ℝ} (hs : (φ s).re < ρ) : ∃ i, (s ≤ ρ ↔ i = true) ∧ s = kp ρ i (φ s).re := by
  rcases le_or_gt s ρ with k | k
  · exact ⟨true, by simp [k], by rw [Φ.e₁ s k]; simp [kp]⟩
  · have k1 : ρ + 1 ≤ s := by by_contra! q; exact absurd (Φ.e₃ s ⟨k.le, q.le⟩) (not_le.2 hs)
    exact ⟨false, by simp [k], by rw [Φ.e₂ s k1]; simp [kp]⟩

lemma bE_re {B : ℂ} {y : ℝ × ℝ} (e : bE φ B y = 0) : (φ y.2).re - (φ y.1).re = -(B.im - (φ y.1).im) ∧ (φ y.2).im - (φ y.1).im = B.re - (φ y.1).re := by
  have a := congrArg Complex.re e; have b := congrArg Complex.im e
  simp [bE] at a b
  constructor <;> linarith

/-- On two runs the equation is that of a quadruple of graphs, with `C` free and `B` over `t`. -/
lemma Ch.eqG (Φ : Ch A L R H h ρ p q φ) (i j : Bool) {y : ℝ × ℝ} (h1 : t - y.1 ≤ ρ) (h2 : t - y.1 - y.2 ≤ ρ) :
    bE φ (pt b t) (ps ρ t i j y) = I * EqG (rn p q i) b g (rn p q j) t 1 0 1 1 y ∧ bC φ (pt b t) (ps ρ t i j y) = ⟨t - y.2, g (t - y.2) - DG (rn p q i) b g (rn p q j) t 1 0 y⟩ := by
  have e1 : φ (ps ρ t i j y).1 = pt (rn p q i) (t - y.1) := Φ.run i h1
  have e2 : φ (ps ρ t i j y).2 = pt (rn p q j) (t - y.1 - y.2) := Φ.run j h2
  constructor
  · rw [bE, e1, e2, EqG, I_mul_mk]
    apply Complex.ext <;> simp [Da, Db, Dx] <;> ring_nf
  · rw [bC, e1, e2]
    apply Complex.ext <;> simp [DG, Dx] <;> ring_nf

/-- The zeros with `C` below `G`. -/
def Tot (φ : ℝ → ℂ) (σ : ℂ → ℝ) (B : ℂ) : Set (ℝ × ℝ) := {y | bE φ B y = 0 ∧ σ (bC φ B y) ≤ 0}
/-- Those with `A` on the run `i` and `D` on the run `j`. -/
def Tij (φ : ℝ → ℂ) (σ : ℂ → ℝ) (B : ℂ) (ρ : ℝ) (i j : Bool) : Set (ℝ × ℝ) := {y | y ∈ Tot φ σ B ∧ (y.1 ≤ ρ ↔ i = true) ∧ (y.2 ≤ ρ ↔ j = true)}
/-- The same set in the coordinates `(a, b)`. -/
def Kg (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) := {y | EqG f₁ f₂ f₃ f₄ t 1 0 1 1 y = 0 ∧ 0 ≤ 1 * DG f₁ f₂ f₃ f₄ t 1 0 y}

lemma EqG_cont {f₁ f₂ f₃ f₄ : ℝ → ℝ} (F : Four f₁ f₂ f₃ f₄ H h) {μ ν l k : ℝ} : Continuous (EqG f₁ f₂ f₃ f₄ t μ ν l k) ∧ Continuous (DG f₁ f₂ f₃ f₄ t μ ν) := by
  have c1 := F.c₁; have c2 := F.c₂; have c3 := F.c₃; have c4 := F.c₄
  exact ⟨Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by simp only [Da, Dx]; fun_prop) (by simp only [Db, Dx]; fun_prop)), by unfold DG Dx; fun_prop⟩

/-- **One pair of runs.** The two descriptions of the set agree, and so does removability. -/
theorem Ch.rect (Φ : Ch A L R H h ρ p q φ) (i j : Bool) (F : Four (rn p q i) b g (rn p q j) H h) (hR : 2 * H < R') (tρ : t + 2 * R' ≤ ρ) (hb : h < b t ∧ b t < h + H)
    (sg : ∀ x y, |x - t| ≤ H → (σ ⟨x, y⟩ ≤ 0 ↔ y ≤ g x)) :
    IsClosed (Tij φ σ (pt b t) ρ i j) ∧ (∀ C : Set (ℝ × ℝ), ps ρ t i j '' Metric.closedBall 0 R' ⊆ C → RemG (rn p q i) b g (rn p q j) t 1 0 1 1 1 R' → Rem (bE φ (pt b t)) (Tij φ σ (pt b t) ρ i j) C)
      ∧ (∀ C : Set (ℝ × ℝ), Bornology.IsBounded C → Rem (bE φ (pt b t)) (Tij φ σ (pt b t) ρ i j) C → RemG (rn p q i) b g (rn p q j) t 1 0 1 1 1 R') ∧ Tij φ σ (pt b t) ρ i j ⊆ ps ρ t i j '' Metric.closedBall 0 R' := by
  have H0 := F.H0
  have R0 : 0 < R' := by linarith
  set ψ := ps ρ t i j with hψ
  obtain ⟨cE, cD⟩ := EqG_cont (t := t) (μ := 1) (ν := 0) (l := 1) (k := 1) F
  have cb : Continuous (bE φ (pt b t)) := by have := Φ.c; unfold bE; fun_prop
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have near : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) R', t - y.1 ≤ ρ ∧ t - y.1 - y.2 ≤ ρ := fun y hy => by
    obtain ⟨a, b⟩ := mem_cb hy
    have := abs_le.1 a; have := abs_le.1 b
    constructor <;> linarith
  have Ksm : ∀ y ∈ Kg (rn p q i) b g (rn p q j) t, |y.1| ≤ H ∧ |y.2| ≤ H := fun y hy => EqG_small F o1 o1 hy.1
  have Kball : ∀ y ∈ Kg (rn p q i) b g (rn p q j) t, y ∈ Metric.ball (0 : ℝ × ℝ) R' := fun y hy => by
    rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt ((Ksm y hy).1.trans_lt (by linarith)) ((Ksm y hy).2.trans_lt (by linarith))
  have sets : ψ ⁻¹' Tij φ σ (pt b t) ρ i j = Kg (rn p q i) b g (rn p q j) t := by
    ext y
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨r1, r2⟩ := bE_re h1
      have s1 := Φ.st (ψ y).1; have s2 := Φ.st (ψ y).2
      simp only [pt_im, pt_re] at r1 r2
      obtain ⟨i', a1, a2⟩ := Φ.inv (s := (ψ y).1) (by linarith)
      obtain ⟨j', b1, b2⟩ := Φ.inv (s := (ψ y).2) (by linarith)
      have ei : i' = i := by have := a1.symm.trans h3; cases i <;> cases i' <;> simp_all
      have ej : j' = j := by have := b1.symm.trans h4; cases j <;> cases j' <;> simp_all
      subst ei ej
      have a3 : t - y.1 = (φ (ψ y).1).re := by
        have := congrArg (kp ρ i') a2; rw [kp_kp] at this; rw [← this]; exact (kp_kp i' _).symm
      have b3 : t - y.1 - y.2 = (φ (ψ y).2).re := by
        have := congrArg (kp ρ j') b2; rw [kp_kp] at this; rw [← this]; exact (kp_kp j' _).symm
      obtain ⟨q1, q2⟩ := Φ.eqG (b := b) (g := g) (t := t) i' j' (y := y) (by linarith) (by linarith)
      rw [q1] at h1
      have h1' := (mul_mem_K Complex.I_ne_zero).1 h1
      rw [q2, sg _ _ (by rw [show t - y.2 - t = -y.2 by ring, abs_neg]; exact (EqG_small F o1 o1 h1').2)] at h2
      exact ⟨h1', by linarith⟩
    · intro hy
      obtain ⟨n1, n2⟩ := near y (Metric.ball_subset_closedBall (Kball y hy))
      obtain ⟨q1, q2⟩ := Φ.eqG (b := b) (g := g) (t := t) i j (y := y) n1 n2
      refine ⟨⟨by rw [q1, hy.1, mul_zero], ?_⟩, ?_, ?_⟩
      · rw [q2, sg _ _ (by rw [show t - y.2 - t = -y.2 by ring, abs_neg]; exact (Ksm y hy).2)]; linarith [hy.2]
      · show kp ρ i (t - y.1) ≤ ρ ↔ _
        cases i
        · simp only [kp, Bool.false_eq_true, ite_false, iff_false, not_le]; linarith
        · simp only [kp, ite_true, iff_true]; exact n1
      · show kp ρ j (t - y.1 - y.2) ≤ ρ ↔ _
        cases j
        · simp only [kp, Bool.false_eq_true, ite_false, iff_false, not_le]; linarith
        · simp only [kp, ite_true, iff_true]; exact n2
  have sets' : ψ.symm ⁻¹' Kg (rn p q i) b g (rn p q j) t = Tij φ σ (pt b t) ρ i j := by rw [← sets, ← preimage_comp]; simp
  have cK : IsClosed (Kg (rn p q i) b g (rn p q j) t) := (isClosed_eq cE continuous_const).inter (isClosed_le continuous_const (continuous_const.mul cD))
  have cT : IsClosed (Tij φ σ (pt b t) ρ i j) := by rw [← sets']; exact cK.preimage ψ.symm.continuous
  refine ⟨cT, fun C hC r => ?_, fun C hC r => ?_, ?_⟩
  · have r1 : Rem (fun y => I * EqG (rn p q i) b g (rn p q j) t 1 0 1 1 y) (Kg (rn p q i) b g (rn p q j) t) (Metric.closedBall 0 R') := Rem.smul r Complex.I_ne_zero
    have r2 := r1.comp ψ.symm
    rw [sets'] at r2
    refine (r2.congr cb cT ?_ fun z hz => ?_).mono ?_
    · rw [← sets', ← ψ.symm.preimage_interior]
      exact preimage_mono fun y hy => Metric.ball_subset_interior_closedBall (Kball y hy)
    · obtain ⟨n1, n2⟩ := near _ hz
      have := (Φ.eqG (b := b) (g := g) (t := t) i j n1 n2).1
      rw [← hψ, Homeomorph.apply_symm_apply] at this
      exact this
    · rw [← ψ.image_eq_preimage_symm]; exact hC
  · have r1 := (r.comp ψ).smul (c := -I) (by simp)
    rw [sets] at r1
    have cb' : Continuous fun y => -I * (bE φ (pt b t) ∘ ψ) y := continuous_const.mul (cb.comp ψ.continuous)
    have r2 := r1.shrink (z₀ := 0) cb' R0 (by
      rw [show ψ ⁻¹' C = ψ.symm '' C by rw [ψ.symm.image_eq_preimage_symm]; rfl]
      exact (hC.isCompact_closure.image ψ.symm.continuous).isBounded.subset (image_mono subset_closure)) Kball
    refine r2.congr cE cK (fun y hy => Metric.ball_subset_interior_closedBall (Kball y hy)) fun y hy => ?_
    obtain ⟨n1, n2⟩ := near y hy
    have := (Φ.eqG (b := b) (g := g) (t := t) i j n1 n2).1
    simp only [Function.comp]
    rw [← hψ] at this
    rw [this, ← mul_assoc]; simp
  · rw [← sets', ψ.image_eq_preimage_symm]
    exact preimage_mono fun y hy => Metric.ball_subset_closedBall (Kball y hy)

end Bend

section CapCount

open ParW366 (pt pt_re pt_im DArc)
open ParW367 (PS NoSq)
open ParW368 (Da Db Dx Joint crit_joint)
open ParW369 (RCw joint_point PS_chart PS_on)

variable {S A G G₂ : Set ℂ} {L R H h X ρ t N x₀ x₁ : ℝ} {p q b g f : ℝ → ℝ} {φ : ℝ → ℂ} {σ : ℂ → ℝ}

/-- **The setting for one cap:** a set `S` in the strip without squares of side `< H`; a right cap `A` with the runs `p`, `q`; a strand `G` with the run `g`, disjoint from the cap, that goes on by `H` beyond it. The runs are continuous graphs over `(L, R)`; the window `[x₀, x₁]` keeps `5H` from the ends. -/
structure Cp (S A G : Set ℂ) (L R H h X x₀ x₁ : ℝ) (p q g : ℝ → ℝ) : Prop where
  H0 : 0 < H
  st : ∀ z ∈ S, h < z.im ∧ z.im < h + H
  N : NoSq S H
  K : RCw A L R p q
  As : A ⊆ S
  rp : Rr S L R H h p
  rq : Rr S L R H h q
  rg : Rr S L R H h g
  P : PS G L R X g
  Gs : G ⊆ S
  dis : Disjoint A G
  hX : ∀ z ∈ A, z.re + H ≤ X
  w₀ : L + 5 * H ≤ x₀
  w : x₀ ≤ x₁
  w₁ : x₁ ≤ R - 5 * H

lemma Cp.rr (c : Cp S A G L R H h X x₀ x₁ p q g) (i : Bool) : Rr S L R H h (rn p q i) := by cases i; exacts [c.rq, c.rp]
lemma Cp.four (c : Cp S A G L R H h X x₀ x₁ p q g) (rb : Rr S L R H h b) (i j : Bool) : Four (rn p q i) b g (rn p q j) H h := by
  have w : ∀ {f : ℝ → ℝ}, Rr S L R H h f → ∀ x, h ≤ f x ∧ f x ≤ h + H := fun r x => ⟨(r.rg x).1.le, (r.rg x).2.le⟩
  exact ⟨c.H0, (c.rr i).c, rb.c, c.rg.c, (c.rr j).c, w (c.rr i), w rb, w c.rg, w (c.rr j)⟩

/-- No joint square. -/
lemma Cp.nj (c : Cp S A G L R H h X x₀ x₁ p q g) (rb : Rr S L R H h b) (i j : Bool) : NJ (rn p q i) b g (rn p q j) (x₀ - 4 * H) (x₁ + 4 * H) := fun x hx a b' h1 h2 h3 => by
  have H0 := c.H0; have w0 := c.w₀; have w1 := c.w₁
  have J := crit_joint h3 h1 h2
  simp only [Da, Db] at h1 h2
  have r2 := rb.rg (x + a); have r3 := c.rg.rg (x + a - b'); have r4 := (c.rr j).rg (x - b')
  have m1 : x ∈ Ioo L R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e := joint_point c.st c.N ((c.rr i).mem x m1) (rb.mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (c.rg.mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ((c.rr j).mem _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) J
  have e2 := J.2
  rw [← e, sub_self, mul_zero, sub_eq_zero] at e2
  have iA : pt (rn p q i) x ∈ A := by cases i; exacts [(c.K.on m1).2, (c.K.on m1).1]
  have ex : x + a - b' = x := congrArg Complex.re e2
  rw [ex] at e2
  exact disjoint_left.1 c.dis iA (e2 ▸ PS_on c.P m1 (by have := c.hX _ iA; rw [pt_re] at this; linarith))

/-- The cap as one curve. -/
lemma Cp.chart (c : Cp S A G L R H h X x₀ x₁ p q g) : ∃ φ : ℝ → ℂ, Ch A L R H h (R - H / 4) p q φ := by
  have H0 := c.H0; have w0 := c.w₀; have w1 := c.w₁; have w := c.w
  have hρ : R - H / 4 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  obtain ⟨φ, cφ, e1, e2, e3, e4⟩ := c.K.chart c.rp.c c.rq.c hρ
  refine ⟨φ, hρ, cφ, e1, e2, e3, e4, fun s => ?_⟩
  by_cases k : s ∈ Icc L (2 * (R - H / 4) + 1 - L)
  · exact c.st _ (c.As (e4 s k))
  · rcases lt_or_ge s L with q1 | q1
    · rw [e1 s (by linarith)]; exact c.rp.rg s
    · have : 2 * (R - H / 4) + 1 - L < s := by by_contra! q; exact k ⟨q1, q⟩
      rw [e2 s (by linarith)]; exact c.rq.rg _

/-- **`B` moves:** the zeros with `C` below `G` stay removable. -/
theorem Cp.bend (c : Cp S A G L R H h X x₀ x₁ p q g) (Φ : Ch A L R H h ρ p q φ) (cσ : ContinuousOn σ {c | L < c.re ∧ c.re < X}) (σ0 : ∀ c ∈ {c : ℂ | L < c.re ∧ c.re < X}, σ c = 0 ↔ c ∈ G) {β : unitInterval → ℂ} (cβ : Continuous β) (βS : ∀ s, β s ∈ S) (βt : ∀ s, x₀ ≤ (β s).re)
    (hN : |L| + |2 * ρ + 1 - L| < N) (s s' : unitInterval) (r : Rem (bE φ (β s)) (Tot φ σ (β s)) (Metric.closedBall 0 N)) : Rem (bE φ (β s')) (Tot φ σ (β s')) (Metric.closedBall 0 N) := by
  have H0 := c.H0; have w0 := c.w₀
  have cφ := Φ.c
  set E : unitInterval × (ℝ × ℝ) → ℂ := fun z => bE φ (β z.1) z.2 with hE
  set C : unitInterval × (ℝ × ℝ) → ℂ := fun z => bC φ (β z.1) z.2 with hC
  have cE : Continuous E := by simp only [hE, bE]; fun_prop
  have cC : Continuous C := by simp only [hC, bC]; fun_prop
  have par : ∀ u : ℝ, L < (φ u).re → u ∈ Icc L (2 * ρ + 1 - L) := fun u hu => by
    have := Φ.hρ
    rcases le_total u ρ with k | k
    · rw [Φ.e₁ u k, pt_re] at hu; exact ⟨hu.le, by linarith [this.1]⟩
    · rcases le_total u (ρ + 1) with k' | k'
      · exact ⟨by linarith [this.1], by linarith [this.1]⟩
      · rw [Φ.e₂ u k', pt_re] at hu; exact ⟨by linarith [this.1], by linarith⟩
  have zer : ∀ z, E z = 0 → (z.2.1 ∈ Icc L (2 * ρ + 1 - L) ∧ z.2.2 ∈ Icc L (2 * ρ + 1 - L)) ∧ C z ∈ {c : ℂ | L < c.re ∧ c.re < X} ∧ σ (C z) ≠ 0 := fun z hz => by
    obtain ⟨r1, r2⟩ := bE_re hz
    have s1 := Φ.st z.2.1; have s2 := Φ.st z.2.2; have s3 := c.st _ (βS z.1); have t1 := βt z.1
    have m1 := par z.2.1 (by linarith); have m2 := par z.2.2 (by linarith)
    have a1 := Φ.mem _ m1; have a2 := Φ.mem _ m2
    have x2 := c.hX _ a2
    have eC : (C z).re = (β z.1).re + (φ z.2.2).re - (φ z.2.1).re := by simp [hC, bC]
    have mW : C z ∈ {c : ℂ | L < c.re ∧ c.re < X} := ⟨by rw [eC]; linarith, by rw [eC]; linarith⟩
    refine ⟨⟨m1, m2⟩, mW, fun h0 => ?_⟩
    have cG := (σ0 _ mW).1 h0
    have J1 : φ z.2.2 - φ z.2.1 = I * (β z.1 - φ z.2.1) := sub_eq_zero.1 hz
    have e := joint_point c.st c.N (c.As a1) (βS z.1) (c.Gs cG) (c.As a2) ⟨J1, by rw [← J1]; simp only [hC, bC]; ring⟩
    rw [← e, sub_self, mul_zero, sub_eq_zero] at J1
    have : C z = φ z.2.1 := by simp only [hC, bC]; rw [J1, ← e]; ring
    exact disjoint_left.1 c.dis a1 (this ▸ cG)
  have cT : IsClosed {z | E z = 0} := isClosed_eq cE continuous_const
  have cs : ContinuousOn (fun z => σ (C z)) {z | E z = 0} := cσ.comp cC.continuousOn fun z hz => (zer z hz).2.1
  have := Rem.transport' (F := E) (Z := {z | E z = 0} ∩ (fun z => σ (C z)) ⁻¹' Iic 0) (Z' := {z | E z = 0} ∩ (fun z => σ (C z)) ⁻¹' Ici 0) (C := Metric.closedBall 0 N) cE (cs.preimage_isClosed_of_isClosed cT isClosed_Iic) (cs.preimage_isClosed_of_isClosed cT isClosed_Ici)
    (disjoint_left.2 fun z h1 h2 => (zer z h1.1).2.2 (le_antisymm h1.2 h2.2)) (fun z hz => (le_total (σ (C z)) 0).imp (fun q => ⟨hz, q⟩) fun q => ⟨hz, q⟩) (isCompact_closedBall _ _) (fun z hz => by
      have ab : ∀ u ∈ Icc L (2 * ρ + 1 - L), |u| < N := fun u hu => by
        rw [abs_lt]; constructor
        · linarith [hu.1, neg_abs_le L, abs_nonneg (2 * ρ + 1 - L)]
        · linarith [hu.2, le_abs_self (2 * ρ + 1 - L), abs_nonneg L]
      obtain ⟨⟨m1, m2⟩, -⟩ := zer z hz.1
      exact mem_int (ab _ m1) (ab _ m2)) s s'
  exact this r

end CapCount

/-! ## Corollaries 19 and 20 for continuous runs -/

section Rough

open ParW366 (pt pt_re pt_im DArc)
open ParW367 (PS NoSq nn mir flop flip flip_inj flop_inj flop_flop flip_flip flip_re flip_im flop_re flop_im nosq_refl flip_dist flop_dist flip_sq flop_sq)
open ParW368 (Da Db Dx Joint)
open ParW369 (RCw PS_chart PS_on)

variable {S A G G₂ : Set ℂ} {L R H h X t N x₀ x₁ : ℝ} {p q b g f f₁ f₂ f₃ f₄ : ℝ → ℝ} {φ : ℝ → ℂ} {σ : ℂ → ℝ}

/-- The set of zeros is the union of the four pairs of runs. -/
lemma Tot_eq (B : ℂ) (ρ : ℝ) : Tot φ σ B = Tij φ σ B ρ true false ∪ (Tij φ σ B ρ true true ∪ (Tij φ σ B ρ false true ∪ Tij φ σ B ρ false false)) := by
  ext y
  simp only [Tij, mem_union, mem_ofPred_eq, Bool.false_eq_true, iff_true, iff_false]
  tauto
lemma Tij_dis (B : ℂ) (ρ : ℝ) {i j i' j' : Bool} (h : ¬ (i = i' ∧ j = j')) : Disjoint (Tij φ σ B ρ i j) (Tij φ σ B ρ i' j') :=
  disjoint_left.2 fun _ a b => h ⟨by have := a.2.1.symm.trans b.2.1; cases i <;> cases i' <;> simp_all, by have := a.2.2.symm.trans b.2.2; cases j <;> cases j' <;> simp_all⟩

/-- The side of `G` on which a point is. -/
lemma Cp.side (c : Cp S A G L R H h X x₀ x₁ p q g) : ∃ σ : ℂ → ℝ, ContinuousOn σ {c | L < c.re ∧ c.re < X} ∧ (∀ c ∈ {c : ℂ | L < c.re ∧ c.re < X}, σ c = 0 ↔ c ∈ G) ∧ ∀ t ∈ Icc x₀ x₁, ∀ x y, |x - t| ≤ H → (σ ⟨x, y⟩ ≤ 0 ↔ y ≤ g x) := by
  have H0 := c.H0; have w0 := c.w₀; have w1 := c.w₁
  obtain ⟨σ, cσ, σ0, σ1, σ2⟩ := c.P.sides
  refine ⟨σ, cσ, σ0, fun t ht x y hx => ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 hx
  have m : x ∈ Ioo L R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have xX : x < X := by have := c.hX _ (c.K.on m).1; rw [pt_re] at this; linarith
  rcases lt_trichotomy y (g x) with k | k | k
  · exact iff_of_true (σ1 ⟨x, y⟩ m.1 m.2 xX k).le k.le
  · have : σ ⟨x, y⟩ = 0 := (σ0 ⟨x, y⟩ ⟨m.1, xX⟩).2 (by rw [k]; exact PS_on c.P m xX.le)
    exact iff_of_true this.le k.le
  · exact iff_of_false (not_le.2 (σ2 ⟨x, y⟩ m.1 m.2 xX k)) (not_le.2 k)

/-- **The count at one cap.** `B` runs from the run `b` over `t` along a path in `S`, to the right of `x₀`; at its end all zeros with `C` below `G` are removable. If they are removable at the start for three of the four pairs of runs, then also for the fourth, `A` on `p` and `D` on `q`. -/
theorem Cp.count (c : Cp S A G L R H h X x₀ x₁ p q g) (rb : Rr S L R H h b) (ht : t ∈ Icc x₀ x₁)
    (path : ∀ φ, Ch A L R H h (R - H / 4) p q φ → ∃ β : unitInterval → ℂ, Continuous β ∧ (∀ s, β s ∈ S) ∧ (∀ s, x₀ ≤ (β s).re) ∧ β 0 = pt b t ∧ ((∀ y, bE φ (β 1) y ≠ 0) ∨ ∃ b', Rr S L R H h b' ∧ β 1 = pt b' t ∧ ∀ i j, RemG (rn p q i) b' g (rn p q j) t 1 0 1 1 1 (9 / 4 * H)))
    (h₁ : ∀ i j, ¬ (i = true ∧ j = false) → RemG (rn p q i) b g (rn p q j) t 1 0 1 1 1 (9 / 4 * H)) : RemG p b g q t 1 0 1 1 1 (9 / 4 * H) := by
  have H0 := c.H0; have w1 := c.w₁
  have hR : 2 * H < 9 / 4 * H := by linarith
  obtain ⟨φ, Φ⟩ := c.chart
  obtain ⟨σ, cσ, σ0, sg⟩ := c.side
  obtain ⟨β, cβ, βS, βt, b0, b1⟩ := path φ Φ
  set ρ := R - H / 4 with hρ
  have tρ : t + 2 * (9 / 4 * H) ≤ ρ := by linarith [ht.2]
  -- one large ball for everything
  have bd : ∀ i j, ∃ N, ps ρ t i j '' Metric.closedBall 0 (9 / 4 * H) ⊆ Metric.closedBall 0 N := fun i j => (((isCompact_closedBall (0 : ℝ × ℝ) (9 / 4 * H)).image (ps ρ t i j).continuous).isBounded.subset_closedBall 0)
  choose M hM using bd
  set N := |L| + |2 * ρ + 1 - L| + 1 + ∑ i, ∑ j, |M i j| with hN
  have MN : ∀ i j, M i j ≤ N := fun i j => by
    have a1 := Finset.single_le_sum (f := fun j => |M i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have a2 := Finset.single_le_sum (f := fun i => ∑ j, |M i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

    linarith [le_abs_self (M i j), abs_nonneg L, abs_nonneg (2 * ρ + 1 - L)]
  have hN' : |L| + |2 * ρ + 1 - L| < N := by
    have : 0 ≤ ∑ i, ∑ j, |M i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have fwd : ∀ {b'}, Rr S L R H h b' → ∀ i j, IsClosed (Tij φ σ (pt b' t) ρ i j) ∧ (RemG (rn p q i) b' g (rn p q j) t 1 0 1 1 1 (9 / 4 * H) → Rem (bE φ (pt b' t)) (Tij φ σ (pt b' t) ρ i j) (Metric.closedBall 0 N))
      ∧ (Rem (bE φ (pt b' t)) (Tij φ σ (pt b' t) ρ i j) (Metric.closedBall 0 N) → RemG (rn p q i) b' g (rn p q j) t 1 0 1 1 1 (9 / 4 * H)) := fun {b'} rb' i j => by
    obtain ⟨a1, a2, a3, -⟩ := Φ.rect i j (c.four rb' i j) hR tρ (rb'.rg t) (sg t ht)
    exact ⟨a1, a2 _ ((hM i j).trans (Metric.closedBall_subset_closedBall (MN i j))), a3 _ Metric.isBounded_closedBall⟩
  have cφ := Φ.c
  have cb : ∀ B, Continuous (bE φ B) := fun B => by unfold bE; fun_prop
  have three : ∀ {b'}, Rr S L R H h b' → (∀ i j, ¬ (i = true ∧ j = false) → RemG (rn p q i) b' g (rn p q j) t 1 0 1 1 1 (9 / 4 * H)) →
      Rem (bE φ (pt b' t)) (Tij φ σ (pt b' t) ρ true true ∪ (Tij φ σ (pt b' t) ρ false true ∪ Tij φ σ (pt b' t) ρ false false)) (Metric.closedBall 0 N) := fun {b'} rb' h => by
    have f := fwd rb'
    exact ((f true true).2.1 (h _ _ (by simp))).union (((f false true).2.1 (h _ _ (by simp))).union ((f false false).2.1 (h _ _ (by simp))) (f false true).1 (f false false).1 (Tij_dis _ _ (by simp))) (f true true).1 ((f false true).1.union (f false false).1)
      (disjoint_union_right.2 ⟨Tij_dis _ _ (by simp), Tij_dis _ _ (by simp)⟩)
  have cl3 : ∀ {b'}, Rr S L R H h b' → IsClosed (Tij φ σ (pt b' t) ρ true true ∪ (Tij φ σ (pt b' t) ρ false true ∪ Tij φ σ (pt b' t) ρ false false)) := fun {b'} rb' => (fwd rb' true true).1.union ((fwd rb' false true).1.union (fwd rb' false false).1)
  have ds : ∀ B, Disjoint (Tij φ σ B ρ true false) (Tij φ σ B ρ true true ∪ (Tij φ σ B ρ false true ∪ Tij φ σ B ρ false false)) := fun B =>
    disjoint_union_right.2 ⟨Tij_dis _ _ (by simp), disjoint_union_right.2 ⟨Tij_dis _ _ (by simp), Tij_dis _ _ (by simp)⟩⟩
  have e1 : Rem (bE φ (β 1)) (Tot φ σ (β 1)) (Metric.closedBall 0 N) := by
    rcases b1 with k | ⟨b', rb', eb, k⟩
    · rw [show Tot φ σ (β 1) = ∅ from eq_empty_iff_forall_notMem.2 fun y hy => k y hy.1]; exact Rem.empty (cb _)
    · rw [eb, Tot_eq _ ρ]
      exact ((fwd rb' true false).2.1 (k _ _)).union (three rb' fun i j _ => k i j) (fwd rb' true false).1 (cl3 rb') (ds _)
  have e0 := c.bend Φ cσ σ0 cβ βS βt hN' 1 0 e1
  rw [b0] at e0
  have KC : Tij φ σ (pt b t) ρ true true ∪ (Tij φ σ (pt b t) ρ false true ∪ Tij φ σ (pt b t) ρ false false) ⊆ Metric.closedBall 0 N := by
    have : ∀ i j, Tij φ σ (pt b t) ρ i j ⊆ Metric.closedBall 0 N := fun i j => by
      exact (Φ.rect i j (c.four rb i j) hR tρ (rb.rg t) (sg t ht)).2.2.2.trans ((hM i j).trans (Metric.closedBall_subset_closedBall (MN i j)))
    exact union_subset (this _ _) (union_subset (this _ _) (this _ _))
  rw [Tot_eq _ ρ] at e0
  exact (fwd rb true false).2.2 (e0.diff (three rb h₁) (fwd rb true false).1 (cl3 rb) (ds _) (cb _) KC)

/-- The integral of a quadruple. -/
lemma _root_.Gap.ParW371.Four.int (F : Four f₁ f₂ f₃ f₄ H h) : ∫ x in x₀..x₁, (f₁ x - f₂ x + f₃ x - f₄ x) = (∫ x in x₀..x₁, f₁ x) - (∫ x in x₀..x₁, f₂ x) + (∫ x in x₀..x₁, f₃ x) - ∫ x in x₀..x₁, f₄ x := by
  have i := fun {f : ℝ → ℝ} (c : Continuous f) => c.intervalIntegrable (μ := volume) x₀ x₁
  rw [intervalIntegral.integral_sub (((i F.c₁).sub (i F.c₂)).add (i F.c₃)) (i F.c₄), intervalIntegral.integral_add ((i F.c₁).sub (i F.c₂)) (i F.c₃), intervalIntegral.integral_sub (i F.c₁) (i F.c₂)]

lemma Cp.fall (c : Cp S A G L R H h X x₀ x₁ p q g) (rb : Rr S L R H h b) (ht : t ∈ Icc x₀ x₁) (i j : Bool)
    (A : (∫ x in x₀..x₁, rn p q i x) - (∫ x in x₀..x₁, b x) + (∫ x in x₀..x₁, g x) - (∫ x in x₀..x₁, rn p q j x) < -(6 * H ^ 2)) : RemG (rn p q i) b g (rn p q j) t 1 0 1 1 1 (9 / 4 * H) := by
  have H0 := c.H0
  have F := c.four rb i j
  exact F.fall (fun x hx => c.nj rb i j x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by linarith) c.w (by rw [F.int]; exact A) ht ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩

/-- The curve of the cap stays `H` to the left of `X`. -/
lemma Cp.left (c : Cp S A G L R H h X x₀ x₁ p q g) (Φ : Ch A L R H h (R - H / 4) p q φ) (s : ℝ) : (φ s).re + H ≤ X := by
  have hρ := Φ.hρ
  have H0 := c.H0
  have m := c.hX _ (c.K.on hρ).1
  rw [pt_re] at m
  by_cases k : s ∈ Icc L (2 * (R - H / 4) + 1 - L)
  · exact c.hX _ (Φ.mem s k)
  · rcases lt_or_ge s L with q1 | q1
    · rw [Φ.e₁ s (by linarith [hρ.1]), pt_re]; linarith [hρ.1]
    · have : 2 * (R - H / 4) + 1 - L < s := by by_contra! q; exact k ⟨q1, q⟩
      rw [Φ.e₂ s (by linarith [hρ.1]), pt_re]; linarith [hρ.1]

/-- **Two linked folds, one cap.** A second strand `G₂` with the run `f` passes the cap by `H` too. If `∫(p - q)` and `∫(f - g)` are `> 6H²`, then for the quadruple `(p, f, g, q)` the near-squares with `D > 0` are removable. -/
theorem Cp.linked (c : Cp S A G L R H h X x₀ x₁ p q g) (rf : Rr S L R H h f) (P₂ : PS G₂ L R X f) (s₂ : G₂ ⊆ S) (ht : t ∈ Icc x₀ x₁) (h₁ : 6 * H ^ 2 < ∫ x in x₀..x₁, (p x - q x)) (h₂ : 6 * H ^ 2 < ∫ x in x₀..x₁, (f x - g x)) :
    RemG p f g q t 1 0 1 1 1 (9 / 4 * H) := by
  have H0 := c.H0; have w0 := c.w₀; have w1 := c.w₁; have H2 : 0 < H ^ 2 := by positivity
  have ii := fun {f : ℝ → ℝ} (c : Continuous f) => c.intervalIntegrable (μ := volume) x₀ x₁
  rw [intervalIntegral.integral_sub (ii c.rp.c) (ii c.rq.c)] at h₁
  rw [intervalIntegral.integral_sub (ii rf.c) (ii c.rg.c)] at h₂
  refine c.count rf ht (fun φ Φ => ?_) fun i j hij => c.fall rf ht i j ?_
  · have hρ := Φ.hρ
    have m := c.left Φ (R - H / 4)
    rw [Φ.e₁ _ le_rfl, pt_re] at m
    obtain ⟨β, cβ, β1, β2, β3, β4⟩ := PS_chart P₂ rf.c hρ (by linarith)
    set ρ := R - H / 4 with hρ'
    have tρ : t ≤ ρ := by linarith [ht.2]
    have ar : ∀ s : unitInterval, t + s * (ρ + 1 - t) ∈ Icc t (ρ + 1) := fun s => by
      have s0 := s.2.1; have s1 := s.2.2
      constructor <;> nlinarith
    refine ⟨fun s => β (t + s * (ρ + 1 - t)), by fun_prop, fun s => s₂ (β4 _ ⟨by linarith [(ar s).1, ht.1], (ar s).2⟩), fun s => ?_, by simp [β1 t tρ], Or.inl fun y hy => ?_⟩
    · rcases le_total (t + s * (ρ + 1 - t)) ρ with k | k
      · simp only [β1 _ k, pt_re]; linarith [(ar s).1, ht.1]
      · linarith [β2 _ k, ht.1]
    · obtain ⟨-, r2⟩ := bE_re hy
      have e : t + ((1 : unitInterval) : ℝ) * (ρ + 1 - t) = ρ + 1 := by simp
      simp only [e] at r2
      linarith [c.left Φ y.1, (Φ.st y.1).1, (Φ.st y.2).2]
  · cases i <;> cases j <;> simp only [rn, Bool.false_eq_true, ite_true, ite_false] <;> first | (exact absurd ⟨rfl, rfl⟩ hij) | linarith

/-- **Three runs, one cap.** If `∫(p - q)` and `∫(q - g)` are `> 6H²`, then for `(p, q, g, q)` the near-squares with `D > 0` are removable. (`B` runs along the cap.) -/
theorem Cp.three (c : Cp S A G L R H h X x₀ x₁ p q g) (ht : t ∈ Icc x₀ x₁) (h₁ : 6 * H ^ 2 < ∫ x in x₀..x₁, (p x - q x)) (h₂ : 6 * H ^ 2 < ∫ x in x₀..x₁, (q x - g x)) :
    RemG p q g q t 1 0 1 1 1 (9 / 4 * H) := by
  have H0 := c.H0; have w0 := c.w₀; have w1 := c.w₁; have H2 : 0 < H ^ 2 := by positivity
  have ii := fun {f : ℝ → ℝ} (c : Continuous f) => c.intervalIntegrable (μ := volume) x₀ x₁
  rw [intervalIntegral.integral_sub (ii c.rp.c) (ii c.rq.c)] at h₁
  rw [intervalIntegral.integral_sub (ii c.rq.c) (ii c.rg.c)] at h₂
  refine c.count c.rq ht (fun φ Φ => ?_) fun i j hij => c.fall c.rq ht i j ?_
  · have hρ := Φ.hρ
    have cφ := Φ.c
    set ρ := R - H / 4 with hρ'
    have tρ : t ≤ ρ := by linarith [ht.2]
    have ar : ∀ s : unitInterval, 2 * ρ + 1 - t + s * (2 * t - (2 * ρ + 1)) ∈ Icc t (2 * ρ + 1 - t) := fun s => by
      have s0 := s.2.1; have s1 := s.2.2
      constructor <;> nlinarith
    refine ⟨fun s => φ (2 * ρ + 1 - t + s * (2 * t - (2 * ρ + 1))), by fun_prop, fun s => c.As (Φ.mem _ ⟨by linarith [(ar s).1, ht.1], by linarith [(ar s).2, ht.1]⟩), fun s => ?_, ?_, Or.inr ⟨p, c.rp, ?_, fun i j => c.fall c.rp ht i j ?_⟩⟩
    · rcases le_total (2 * ρ + 1 - t + s * (2 * t - (2 * ρ + 1))) ρ with k | k
      · simp only [Φ.e₁ _ k, pt_re]; linarith [(ar s).1, ht.1]
      · rcases le_total (2 * ρ + 1 - t + s * (2 * t - (2 * ρ + 1))) (ρ + 1) with k' | k'
        · linarith [Φ.e₃ _ ⟨k, k'⟩, ht.1]
        · simp only [Φ.e₂ _ k', pt_re]; linarith [(ar s).2, ht.1]
    · simp only [Set.Icc.coe_zero, zero_mul, add_zero]
      rw [Φ.e₂ _ (by linarith)]; congr 1; ring
    · simp only [Set.Icc.coe_one, one_mul]
      rw [show 2 * ρ + 1 - t + (2 * t - (2 * ρ + 1)) = t by ring]; exact Φ.e₁ t tρ
    · cases i <;> cases j <;> simp only [rn, Bool.false_eq_true, ite_true, ite_false] <;> linarith
  · cases i <;> cases j <;> simp only [rn, Bool.false_eq_true, ite_true, ite_false] <;> first | (exact absurd ⟨rfl, rfl⟩ hij) | linarith

end Rough

section RoughMain

open ParW366 (pt pt_re pt_im DArc)
open ParW367 (PS NoSq nn mir flop flip flip_inj flop_inj flop_flop flip_flip flip_re flip_im flop_re flop_im nosq_refl flip_dist flop_dist flip_sq flop_sq)
open ParW368 (Da Db Dx Joint)
open ParW369 (RCw)

variable {S A A' G G' G₁ G₂ G₃ G₄ : Set ℂ} {L R H h X X' t x₀ x₁ : ℝ} {p q g f f₁ f₂ f₃ f₄ U M V : ℝ → ℝ}

lemma Rr.turn (r : Rr S L R H h f) : Rr (flip '' (flop '' S)) (-R) (-L) H (-h - H) (nn (mir f)) :=
  ⟨(r.c.comp continuous_neg).neg, fun x => by have := r.rg (-x); simp only [nn, mir]; constructor <;> linarith,
    fun x hx => ⟨_, ⟨_, r.mem (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩, by apply Complex.ext <;> simp [nn, mir]⟩⟩

lemma int_turn (f g : ℝ → ℝ) : ∫ x in (-x₁)..(-x₀), (nn (mir f) x - nn (mir g) x) = ∫ x in x₀..x₁, (g x - f x) := by
  have := intervalIntegral.integral_comp_neg (a := -x₁) (b := -x₀) (fun x => g x - f x)
  rw [neg_neg, neg_neg] at this
  rw [← this]; congr 1; ext x; simp only [nn, mir]; ring

/-- `NJ.rot` backwards. -/
lemma NJ.rot' (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ f₂ f₃ f₄ f₁ (x₀ - H) (x₁ + H)) : NJ f₁ f₂ f₃ f₄ x₀ x₁ := fun x hx a b h1 h2 h3 => by
  simp only [Da, Db, Dx] at h1 h2 h3
  have r2 := F.r₂ (x + a); have r3 := F.r₃ (x + a - b)
  refine N (x + a) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (-b) a ?_ ?_ ?_ <;> simp only [Da, Db, Dx, add_sub_cancel_right, ← sub_eq_add_neg]
  · rw [show x + a - b - a = x - b by ring]; linarith
  · rw [show x + a - b - a = x - b by ring]; linarith
  · rw [show x + a - b - a = x - b by ring]; linarith

lemma _root_.Gap.ParW371.Four.turn (F : Four f₁ f₂ f₃ f₄ H h) : Four (nn (mir f₁)) (nn (mir f₂)) (nn (mir f₃)) (nn (mir f₄)) H (-h - H) := by
  have w : ∀ {f : ℝ → ℝ}, (∀ x, h ≤ f x ∧ f x ≤ h + H) → ∀ x, -h - H ≤ nn (mir f) x ∧ nn (mir f) x ≤ -h - H + H := fun r x => by
    have := r (-x); simp only [nn, mir]; constructor <;> linarith
  have k : ∀ {f : ℝ → ℝ}, Continuous f → Continuous (nn (mir f)) := fun c => (c.comp continuous_neg).neg
  exact ⟨F.H0, k F.c₁, k F.c₂, k F.c₃, k F.c₄, w F.r₁, w F.r₂, w F.r₃, w F.r₄⟩

/-- **The count at the other cap**, read in the half turn: there the names are moved on by two, so `D > 0` becomes `D < 0`. -/
theorem RemG.half (F : Four f₁ f₂ f₃ f₄ H h) (N : NJ (nn (mir f₃)) (nn (mir f₄)) (nn (mir f₁)) (nn (mir f₂)) (-t - 4 * H) (-t + 4 * H)) (r : RemG (nn (mir f₃)) (nn (mir f₄)) (nn (mir f₁)) (nn (mir f₂)) (-t) 1 0 1 1 1 (9 / 4 * H)) :
    RemG f₁ f₂ f₃ f₄ t 0 0 0 0 (-1) (9 / 4 * H) := by
  have H0 := F.H0
  have hR : 2 * H < 9 / 4 * H := by linarith
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have tt : -t ∈ Icc (-t) (-t) := ⟨le_rfl, le_rfl⟩
  have F1 := F.turn
  have F3 := F1.rot.rot
  have F2 : Four (nn (mir f₂)) (nn (mir f₃)) (nn (mir f₄)) (nn (mir f₁)) H (-h - H) := F1.rot
  have N2 : NJ (nn (mir f₂)) (nn (mir f₃)) (nn (mir f₄)) (nn (mir f₁)) (-t - 3 * H) (-t + 3 * H) := NJ.rot' F2 (by convert N using 1 <;> ring)
  have N1 : NJ (nn (mir f₁)) (nn (mir f₂)) (nn (mir f₃)) (nn (mir f₄)) (-t - 2 * H) (-t + 2 * H) := NJ.rot' F1 (by convert N2 using 1 <;> ring)
  have r0 := F3.moveG (x₀ := -t) (x₁ := -t) (fun x hx => N x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (Or.inl rfl) tt tt o z z z o z o z r
  have r1 := F2.moveG (x₀ := -t) (x₁ := -t) (fun x hx => N2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (Or.inr rfl) tt tt o z z z o z z z r0.rot
  have r2 := r1.rot
  rw [neg_neg] at r2
  exact RemG.turn (F1.moveG (x₀ := -t) (x₁ := -t) N1 hR (Or.inl rfl) tt tt o z z z o z z z r2)

/-- The setting at a left cap, turned. `A'` joins `p` and `q` on the left, `G` with the run `g` goes on beyond it. -/
lemma Cp.of_left (H0 : 0 < H) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (K : RCw (flop '' A) (-R) (-L) (mir p) (mir q)) (As : A ⊆ S) (rp : Rr S L R H h p) (rq : Rr S L R H h q) (rg : Rr S L R H h g) (P : PS (flop '' G) (-R) (-L) X (mir g)) (Gs : G ⊆ S) (dis : Disjoint A G)
    (hX : ∀ z ∈ A, -z.re + H ≤ X) (w₀ : L + 5 * H ≤ x₀) (w : x₀ ≤ x₁) (w₁ : x₁ ≤ R - 5 * H) : Cp (flip '' (flop '' S)) (flip '' (flop '' A)) (flip '' (flop '' G)) (-R) (-L) H (-h - H) X (-x₁) (-x₀) (nn (mir p)) (nn (mir q)) (nn (mir g)) where
  H0 := H0
  st := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; have := st z hz; simp only [flip_im, flop_im]; constructor <;> linarith
  N := nosq_refl flip_flip flip_dist flip_sq (nosq_refl flop_flop flop_dist flop_sq N)
  K := K.flip
  As := image_mono (image_mono As)
  rp := rp.turn
  rq := rq.turn
  rg := rg.turn
  P := P.flip
  Gs := image_mono (image_mono Gs)
  dis := (disjoint_image_iff flip_inj).2 ((disjoint_image_iff flop_inj).2 dis)
  hX := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hX z hz
  w₀ := by linarith
  w := by linarith
  w₁ := by linarith

/-- **Corollary 19 for continuous runs.** `S` is a set in a strip of height `H` without a square of side `< H`. Over `(L, R)` it contains three runs `U`, `M`, `V`, continuous graphs, of any slope. `U` and `M` are joined by a cap `A` on the right, `M` and `V` by a cap `A'` on the left; `V` goes on by `H` to the right beyond `A` (as a strand `G` disjoint from `A`), `U` by `H` to the left beyond `A'` (`G'`). Then over every window that keeps `5H` from the ends, `∫(U - M) ≤ 6H²` or `∫(M - V) ≤ 6H²`. No order of the runs is assumed, no slope bound, no regularity at the caps. -/
theorem rough_three (H0 : 0 < H) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (rU : Rr S L R H h U) (rM : Rr S L R H h M) (rV : Rr S L R H h V)
    (K : RCw A L R U M) (As : A ⊆ S) (P : PS G L R X V) (Gs : G ⊆ S) (dis : Disjoint A G) (hX : ∀ z ∈ A, z.re + H ≤ X)
    (K' : RCw (flop '' A') (-R) (-L) (mir M) (mir V)) (As' : A' ⊆ S) (P' : PS (flop '' G') (-R) (-L) X' (mir U)) (Gs' : G' ⊆ S) (dis' : Disjoint A' G') (hX' : ∀ z ∈ A', -z.re + H ≤ X')
    (w₀ : L + 5 * H ≤ x₀) (w : x₀ ≤ x₁) (w₁ : x₁ ≤ R - 5 * H) : (∫ x in x₀..x₁, (U x - M x)) ≤ 6 * H ^ 2 ∨ (∫ x in x₀..x₁, (M x - V x)) ≤ 6 * H ^ 2 := by
  by_contra! no
  obtain ⟨h1, h2⟩ := no
  have c : Cp S A G L R H h X x₀ x₁ U M V := ⟨H0, st, N, K, As, rU, rM, rV, P, Gs, dis, hX, w₀, w, w₁⟩
  have c' := Cp.of_left H0 st N K'.symm As' rV rM rU P' Gs' dis' hX' w₀ w w₁
  have ht : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, w⟩
  have ht' : -x₀ ∈ Icc (-x₁) (-x₀) := ⟨by linarith, le_rfl⟩
  have r := c.three ht h1 h2
  have r' := c'.three ht' (by rw [int_turn]; exact h2) (by rw [int_turn]; exact h1)
  have F : Four U M V M H h := c.four rM true false
  have nj : NJ U M V M (x₀ - 4 * H) (x₁ + 4 * H) := c.nj rM true false
  have nj' := c'.nj c'.rq true false
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hR : 2 * H < 9 / 4 * H := by linarith
  exact F.not_both (t := x₀) (fun x hx => nj x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (F.moveG (fun x hx => nj x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (Or.inl rfl) ht ht o z z z o z o z r)
    (RemG.half F (fun x hx => nj' x ⟨by linarith [hx.1], by linarith [hx.2]⟩) r')

/-- **Corollary 20 for continuous runs, without a condition on ties.** Two folds: `U` and `Y` joined by a cap `A` on the right, `Y'` and `U'` by a cap `A'` on the left, all four runs continuous graphs over `(L, R)` in a set `S` without a square of side `< H`. `Y'` and `U'` go on by `H` to the right beyond `A`, `Y` and `U` by `H` to the left beyond `A'`; `U'` is disjoint from `A`, `U` from `A'`. Then `∫(U - Y) ≤ 6H²` or `∫(Y' - U') ≤ 6H²`. -/
theorem rough_linked {U Y Y' U' : ℝ → ℝ} (H0 : 0 < H) (st : ∀ z ∈ S, h < z.im ∧ z.im < h + H) (N : NoSq S H) (rU : Rr S L R H h U) (rY : Rr S L R H h Y) (rY' : Rr S L R H h Y') (rU' : Rr S L R H h U')
    (K : RCw A L R U Y) (As : A ⊆ S) (P₁ : PS G₁ L R X Y') (s₁ : G₁ ⊆ S) (P₂ : PS G₂ L R X U') (s₂ : G₂ ⊆ S) (dis : Disjoint A G₂) (hX : ∀ z ∈ A, z.re + H ≤ X)
    (K' : RCw (flop '' A') (-R) (-L) (mir Y') (mir U')) (As' : A' ⊆ S) (P₃ : PS (flop '' G₃) (-R) (-L) X' (mir Y)) (s₃ : G₃ ⊆ S) (P₄ : PS (flop '' G₄) (-R) (-L) X' (mir U)) (s₄ : G₄ ⊆ S) (dis' : Disjoint A' G₄) (hX' : ∀ z ∈ A', -z.re + H ≤ X')
    (w₀ : L + 5 * H ≤ x₀) (w : x₀ ≤ x₁) (w₁ : x₁ ≤ R - 5 * H) : (∫ x in x₀..x₁, (U x - Y x)) ≤ 6 * H ^ 2 ∨ (∫ x in x₀..x₁, (Y' x - U' x)) ≤ 6 * H ^ 2 := by
  by_contra! no
  obtain ⟨h1, h2⟩ := no
  have c : Cp S A G₂ L R H h X x₀ x₁ U Y U' := ⟨H0, st, N, K, As, rU, rY, rU', P₂, s₂, dis, hX, w₀, w, w₁⟩
  have c' := Cp.of_left H0 st N K'.symm As' rU' rY' rU P₄ s₄ dis' hX' w₀ w w₁
  have ht : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, w⟩
  have ht' : -x₀ ∈ Icc (-x₁) (-x₀) := ⟨by linarith, le_rfl⟩
  have r := c.linked rY' P₁ s₁ ht h1 h2
  have r' := c'.linked rY.turn P₃.flip (image_mono (image_mono s₃)) ht' (by rw [int_turn]; exact h2) (by rw [int_turn]; exact h1)
  have F : Four U Y' U' Y H h := c.four rY' true false
  have nj : NJ U Y' U' Y (x₀ - 4 * H) (x₁ + 4 * H) := c.nj rY' true false
  have nj' := c'.nj rY.turn true false
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hR : 2 * H < 9 / 4 * H := by linarith
  exact F.not_both (t := x₀) (fun x hx => nj x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (F.moveG (fun x hx => nj x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hR (Or.inl rfl) ht ht o z z z o z o z r)
    (RemG.half F (fun x hx => nj' x ⟨by linarith [hx.1], by linarith [hx.2]⟩) r')

end RoughMain

end Gap.ParW372
