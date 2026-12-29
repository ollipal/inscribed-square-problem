import Gap.ParW642
import Gap.ParW640

/-!
# ParW643: arcs that turn back once, with many turns on one side of the turning circle, contain a square

Paper: "Limit shapes of spirals without inscribed squares", Theorem C (`theorem3`, `theorem3_inside`, `theorem3_neg`) and Lemma 4 (`lemma3`). The identity behind `lemma3` is V. Jandhyala's (*Inscribed rectangles at the quadratic variation threshold and on
distorted spirals*, Lemma 14.1, December 2026), here across a place where nothing is known, with infinite values allowed. Used from other files: `ParW640` (`polar`, and Theorem A of the paper "How winding forces an inscribed square"), `ParW470` (`tcell_zero`,
Poincaré–Miranda with the last sign only at zeros of the others), `ParW641`, `ParW642`.

**`lemma3`.** `f_n` continuous on `R`, `F_n = (f_n - b_n)/M_n`, `M_n → ∞`, infinitely many coils without square; `F_n` rises by `h` from `a'` to `b'` and from `c'` to `d'` in the limit. If `F_n → w` at `2a' - c'` and `F_n → w'` at `2b' - d'`, `w, w' ∈ [-∞, ∞]`, then `w' = w + h`.

**Theorem C** (`theorem3`, `theorem3_inside`, `theorem3_neg`). For `0 < β ≤ 1/20` there is `A₀(β)`: a continuous `f` on `[1 - β, 1 + 2β]`, nondecreasing up to `1` and nonincreasing after it, with `f(1 + β/2) - f(1 + β) ≥ A₀`, gives a square. The same with inside and outside exchanged, and for `-f`.
The hypotheses are those of the paper. `A₀` is not explicit, as in the paper.

**The proof** has the plan of the proof in the paper, with these differences.
* *No theorem of Helly.* The limits are taken along an ultrafilter on `ℕ`, so the profile exists at once, first with values in `[-∞, ∞]`.
* *Step 1* is one estimate for a single strand (`growth`): `≤ L` turns on `[T, T + W]` give `≤ 8L + 101` turns on `[T - 4δ, T]`, `δ ≤ W/16`. It comes from `ranges` (Lemma 8 of the paper on winding, with loss `12` in place of `2`, which is enough here) and Theorem A there. So the set where the profile is finite has no end inside `(0, 2β)`.
* *Step 2:* the drop `F(q - δ) - F(q + δ)` is monotone in `δ`; near its infimum the neighbours of the ring have few turns (`no_jump`).
* *Step 4* needs no point of continuity of `F` at `-s`. Take `-s' < -r < -s` and a height `v` between the values of the law at `-s` and `-s'`. If `F_n(-r) ≥ v`, the strand is too high at `-s`; if `F_n(-r) < v`, it is too low at `-s'`. Both contradict `transport` (`lemma3` with strict signs).
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
open scoped ComplexConjugate

namespace Gap.ParW643
open Gap.ParW303 Gap.ParW641 Gap.ParW642 Gap.ParW470

variable {p ς : ℝ} {g f : ℝ → ℝ}

/-! ## PART 1. One strand: four corners, transport of ranges, Theorem A, bounded growth -/

/-- In a ring of ratio `≤ 3/2` every four levels with `x₀ - x₁ + x₂ - x₃ = 0` belong to a square. -/
lemma gb {J : Set ℝ} {X : ℝ} (hX : 0 < X) (lev : ∀ y ∈ J, p + ς * y ∈ Icc X (X + X / 2)) : ∀ u : Fin 4 → ℝ, (∀ k, u k ∈ J) → u 0 = u 1 - u 2 + u 3 → Good (xx p ς u) :=
  fun u hu _ => good_box hX le_rfl fun j => lev _ (hu j)

/-- **Four corners on one strand.** The corners `1, 3` run over `[a, b]`, the corner `2` over `[c, d]`, the common rise is `s ∈ [s₀, s₁]`; the corner `0` has the level `x - y + z`. If it is below its wanted angle on the face `s = s₀` and above it on
the face `s = s₁` (or conversely), at those places where the three other corners have (nearly) their angles, there is a square. -/
theorem fourc {J : Set ℝ} (cg : ContinuousOn g J) (hG : ∀ u : Fin 4 → ℝ, (∀ k, u k ∈ J) → u 0 = u 1 - u 2 + u 3 → Good (xx p ς u)) {a b c d : ℝ} (h1 : uIcc a b ⊆ J) (h2 : uIcc c d ⊆ J)
    (h0 : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b, x - y + z ∈ J) {m₁ m₂ m₀ s₀ s₁ σ : ℝ} (hs : s₀ < s₁) (hσ : σ = 1 ∨ σ = -1)
    (ha : g a ≤ m₁ + s₀ - 3) (hb : m₁ + s₁ + 3 ≤ g b) (hc : g c ≤ m₂ + s₀ - 3) (hd : m₂ + s₁ + 3 ≤ g d)
    (f0 : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b, |g x - (m₁ + s₀)| ≤ 2 → |g y - (m₂ + s₀)| ≤ 2 → |g z - (m₁ + s₀)| ≤ 2 → σ * (g (x - y + z) - (m₀ + s₀)) ≤ -3)
    (f1 : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b, |g x - (m₁ + s₁)| ≤ 2 → |g y - (m₂ + s₁)| ≤ 2 → |g z - (m₁ + s₁)| ≤ 2 → 3 ≤ σ * (g (x - y + z) - (m₀ + s₁))) :
    AS p ς g J := by
  let u : ℝ → ℝ → ℝ → ℝ := fun a b t => a + t * (b - a)
  have hu : ∀ a b t : ℝ, 0 ≤ t → t ≤ 1 → u a b t ∈ uIcc a b := fun a b t h0 h1 => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]; constructor <;> simp only [u] <;> nlinarith
    · rw [uIcc_of_ge h]; constructor <;> simp only [u] <;> nlinarith
  let Y : (Fin 4 → ℝ) → Fin 4 → ℝ := fun t => ![u a b (t 0) - u c d (t 1) + u a b (t 2), u a b (t 0), u c d (t 1), u a b (t 2)]
  let s : (Fin 4 → ℝ) → ℝ := fun t => s₀ + t 3 * (s₁ - s₀)
  have cY : Continuous Y := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [Y, u] <;> fun_prop
  have b01 : ∀ t ∈ Q 4, ∀ j, 0 ≤ t j ∧ t j ≤ 1 := fun t ht j => ⟨ht.1 j, ht.2 j⟩
  have m1 : ∀ t ∈ Q 4, u a b (t 0) ∈ uIcc a b := fun t ht => hu _ _ _ (b01 t ht 0).1 (b01 t ht 0).2
  have m2 : ∀ t ∈ Q 4, u c d (t 1) ∈ uIcc c d := fun t ht => hu _ _ _ (b01 t ht 1).1 (b01 t ht 1).2
  have m3 : ∀ t ∈ Q 4, u a b (t 2) ∈ uIcc a b := fun t ht => hu _ _ _ (b01 t ht 2).1 (b01 t ht 2).2
  have YJ : ∀ t ∈ Q 4, ∀ k, Y t k ∈ J := fun t ht k => by
    fin_cases k
    exacts [h0 _ (m1 t ht) _ (m2 t ht) _ (m3 t ht), h1 (m1 t ht), h2 (m2 t ht), h1 (m3 t ht)]
  have gd : ∀ t ∈ Q 4, Good (xx p ς (Y t)) := fun t ht => hG _ (YJ t ht) rfl
  let N : Fin 4 → ℤ := ![round m₀, round m₁, round m₂, round m₁]
  let E : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k t => g (Y t k) - (N k + s t + (((k : ℕ) : ℝ) / 4 + om p ς k (Y t)))
  have cE : ∀ k, ContinuousOn (E k) (Q 4) := fun k => by
    have a1 : ContinuousOn (fun t => g (Y t k)) (Q 4) := cg.comp ((continuous_apply k).comp cY).continuousOn fun t ht => YJ t ht k
    have a2 : ContinuousOn (fun t => om p ς k (Y t)) (Q 4) := (om_cont (B := Y '' Q 4) (by rintro _ ⟨t, ht, rfl⟩; exact gd t ht) k).comp cY.continuousOn (mapsTo_image _ _)
    exact a1.sub (((by simp only [s]; fun_prop : Continuous fun t : Fin 4 → ℝ => (N k : ℝ) + s t).continuousOn).add (continuousOn_const.add a2))
  have r1 := abs_le.1 (abs_sub_round m₁); have r2 := abs_le.1 (abs_sub_round m₂); have r0 := abs_le.1 (abs_sub_round m₀)
  have an := fun t (ht : t ∈ Q 4) k => abs_le.1 (ang_le (gd t ht) k)
  have sI : ∀ t ∈ Q 4, s₀ ≤ s t ∧ s t ≤ s₁ := fun t ht => by
    obtain ⟨q1, q2⟩ := b01 t ht 3
    constructor <;> simp only [s] <;> nlinarith
  have n1 : (N 1 : ℝ) = round m₁ := rfl
  have n2 : (N 2 : ℝ) = round m₂ := rfl
  have n3 : (N 3 : ℝ) = round m₁ := rfl
  have n0 : (N 0 : ℝ) = round m₀ := rfl
  have T : TCell (fun t => ![E 1 t, E 2 t, E 3 t, σ * E 0 t]) 0 := by
    refine ⟨continuousOn_pi.2 fun k => ?_, fun k t ht e e0 => ?_, fun k t ht e e0 => ?_⟩
    · fin_cases k
      exacts [cE 1, cE 2, cE 3, continuousOn_const.mul (cE 0)]
    · have sI := sI t ht
      fin_cases k
      · have q : Y t 1 = a := by show u a b (t 0) = a; rw [show t 0 = 0 from e0]; simp [u]
        show E 1 t < 0
        simp only [E]; rw [q, n1]; linarith [(an t ht 1).1]
      · have q : Y t 2 = c := by show u c d (t 1) = c; rw [show t 1 = 0 from e0]; simp [u]
        show E 2 t < 0
        simp only [E]; rw [q, n2]; linarith [(an t ht 2).1]
      · have q : Y t 3 = a := by show u a b (t 2) = a; rw [show t 2 = 0 from e0]; simp [u]
        show E 3 t < 0
        simp only [E]; rw [q, n3]; linarith [(an t ht 3).1]
      · have z1 : E 1 t = 0 := e 0 (by decide)
        have z2 : E 2 t = 0 := e 1 (by decide)
        have z3 : E 3 t = 0 := e 2 (by decide)
        have es : s t = s₀ := by simp only [s]; rw [show t 3 = 0 from e0]; ring
        simp only [E] at z1 z2 z3
        rw [n1, es] at z1; rw [n2, es] at z2; rw [n3, es] at z3
        have w := f0 _ (m1 t ht) _ (m2 t ht) _ (m3 t ht) (by rw [abs_le]; have := an t ht 1; constructor <;> linarith! [this.1, this.2]) (by rw [abs_le]; have := an t ht 2; constructor <;> linarith! [this.1, this.2])
          (by rw [abs_le]; have := an t ht 3; constructor <;> linarith! [this.1, this.2])
        show σ * E 0 t < 0
        simp only [E]; rw [n0, es]
        have a0 := an t ht 0
        have w : σ * (g (Y t 0) - (m₀ + s₀)) ≤ -3 := w
        rcases hσ with h | h <;> rw [h] at w ⊢ <;> linarith [a0.1, a0.2]
    · have sI := sI t ht
      fin_cases k
      · have q : Y t 1 = b := by show u a b (t 0) = b; rw [show t 0 = 1 from e0]; simp [u]
        show 0 < E 1 t
        simp only [E]; rw [q, n1]; linarith [(an t ht 1).2]
      · have q : Y t 2 = d := by show u c d (t 1) = d; rw [show t 1 = 1 from e0]; simp [u]
        show 0 < E 2 t
        simp only [E]; rw [q, n2]; linarith [(an t ht 2).2]
      · have q : Y t 3 = b := by show u a b (t 2) = b; rw [show t 2 = 1 from e0]; simp [u]
        show 0 < E 3 t
        simp only [E]; rw [q, n3]; linarith [(an t ht 3).2]
      · have z1 : E 1 t = 0 := e 0 (by decide)
        have z2 : E 2 t = 0 := e 1 (by decide)
        have z3 : E 3 t = 0 := e 2 (by decide)
        have es : s t = s₁ := by simp only [s]; rw [show t 3 = 1 from e0]; ring
        simp only [E] at z1 z2 z3
        rw [n1, es] at z1; rw [n2, es] at z2; rw [n3, es] at z3
        have w := f1 _ (m1 t ht) _ (m2 t ht) _ (m3 t ht) (by rw [abs_le]; have := an t ht 1; constructor <;> linarith! [this.1, this.2]) (by rw [abs_le]; have := an t ht 2; constructor <;> linarith! [this.1, this.2])
          (by rw [abs_le]; have := an t ht 3; constructor <;> linarith! [this.1, this.2])
        show 0 < σ * E 0 t
        simp only [E]; rw [n0, es]
        have a0 := an t ht 0
        have w : 3 ≤ σ * (g (Y t 0) - (m₀ + s₁)) := w
        rcases hσ with h | h <;> rw [h] at w ⊢ <;> linarith [a0.1, a0.2]
  obtain ⟨t, ht, ez⟩ := tcell_zero T
  have z1 : E 1 t = 0 := congrFun ez 0
  have z2 : E 2 t = 0 := congrFun ez 1
  have z3 : E 3 t = 0 := congrFun ez 2
  have z0' : σ * E 0 t = 0 := congrFun ez 3
  have z0 : E 0 t = 0 := by rcases hσ with h | h <;> rw [h] at z0' <;> linarith
  refine AS.of_angles (y := Y t) (ψ := s t) (N := N) (YJ t ht) rfl (gd t ht) fun k => ?_
  have z : E k t = 0 := by fin_cases k; exacts [z0, z1, z2, z3]
  simp only [E] at z; linarith

/-- **Transport of ranges** (Lemma 8 of the paper on winding, with a larger constant): `≥ n` turns on `[a, b]` and on `[c, d]` and no square: more than `n - 12` turns on the levels `x - y + z`. -/
theorem ranges {J : Set ℝ} {X : ℝ} (cg : ContinuousOn g J) (hX : 0 < X) (lev : ∀ y ∈ J, p + ς * y ∈ Icc X (X + X / 2)) {a b c d : ℝ} (h1 : uIcc a b ⊆ J) (h2 : uIcc c d ⊆ J)
    (h0 : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b, x - y + z ∈ J) {n L P : ℝ} (hn : L + 12 ≤ n) (hL : 0 ≤ L) (r1 : n ≤ g b - g a) (r2 : n ≤ g d - g c)
    (r0 : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b, P ≤ g (x - y + z) ∧ g (x - y + z) ≤ P + L) : AS p ς g J :=
  fourc cg (gb hX lev) h1 h2 h0 (m₁ := g a + 3) (m₂ := g c + 3) (m₀ := P - 3) (s₀ := 0) (s₁ := n - 6) (σ := -1) (by linarith) (Or.inr rfl) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun x hx y hy z hz _ _ _ => by have := r0 x hx y hy z hz; linarith) (fun x hx y hy z hz _ _ _ => by have := r0 x hx y hy z hz; linarith)

/-- **Theorem A of the paper on winding** for a strand: the middle ring `[r, r + w]`, its two neighbours of the same width. -/
theorem ringA {r w τ : ℝ} (hς : ς = 1 ∨ ς = -1) (w0 : 0 < w) (cg : ContinuousOn g (Icc (r - w) (r + 2 * w))) (lev : ∀ y ∈ Icc r (r + w), w < p + ς * y)
    (n1 : ∀ y ∈ Icc (r - w) r, |g y - g r| ≤ τ) (n2 : ∀ y ∈ Icc (r + w) (r + 2 * w), |g y - g (r + w)| ≤ τ) (turn : 8 * τ + 5 ≤ |g (r + w) - g r|) : AS p ς g (Icc (r - w) (r + 2 * w)) := by
  have up : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (r - w) (r + 2 * w)) → (∀ y ∈ Icc (r - w) r, |g y - g r| ≤ τ) → (∀ y ∈ Icc (r + w) (r + 2 * w), |g y - g (r + w)| ≤ τ) → 8 * τ + 5 ≤ g (r + w) - g r →
      AS p ς g (Icc (r - w) (r + 2 * w)) := fun g cg n1 n2 turn => by
    let y : ℝ → ℝ := fun s => r - w + 3 * w * s
    have yI : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ Icc (r - w) (r + 2 * w) := fun s hs => by constructor <;> simp only [y] <;> nlinarith [hs.1, hs.2]
    have cy : Continuous y := by simp only [y]; fun_prop
    have e0 : y 0 = r - w := by simp [y]
    have e1 : y 1 = r + 2 * w := by simp only [y]; ring
    obtain ⟨R, hR, hb, he0, he1⟩ : ∃ R, w < R ∧ (∀ z, z ∈ Icc r (r + w) → p + ς * z ∈ Icc R (R + w)) ∧ (p + ς * (r - w) = R - w ∨ p + ς * (r - w) = R + 2 * w) ∧ (p + ς * (r + 2 * w) = R - w ∨ p + ς * (r + 2 * w) = R + 2 * w) := by
      rcases hς with h | h
      · refine ⟨p + ς * r, lev r ⟨le_rfl, by linarith⟩, fun z hz => ?_, Or.inl ?_, Or.inr ?_⟩ <;> rw [h]
        · constructor <;> linarith [hz.1, hz.2]
        · ring
        · ring
      · refine ⟨p + ς * (r + w), lev _ ⟨by linarith, le_rfl⟩, fun z hz => ?_, Or.inr ?_, Or.inl ?_⟩ <;> rw [h]
        · constructor <;> linarith [hz.1, hz.2]
        · ring
        · ring
    obtain ⟨s, sI, m, d, h1, h2, h3⟩ := Gap.ParW640.polar (A := fun s => g (y s)) (x := fun s => p + ς * y s) (R := R) (h := w) (τ := τ) (a := g r) (a' := g (r + w))
      (cg.comp cy.continuousOn yI) (by fun_prop) w0 hR (fun s hs => by
        have := yI s hs
        rcases le_or_gt (y s) r with h | h
        · exact Or.inr (Or.inl (n1 _ ⟨this.1, h⟩))
        rcases le_or_gt (y s) (r + w) with h' | h'
        · exact Or.inl (hb _ ⟨h.le, h'⟩)
        · exact Or.inr (Or.inr (n2 _ ⟨h'.le, this.2⟩)))
      (by rw [e0]; exact he0) (by rw [e1]; exact he1) (by show |g (y 0) - g r| ≤ τ; rw [e0]; exact n1 _ ⟨le_rfl, by linarith⟩) (by show |g (y 1) - g (r + w)| ≤ τ; rw [e1]; exact n2 _ ⟨by linarith, le_rfl⟩) (by linarith)
    refine ⟨m, d, fun h => ?_, fun k => ⟨y (s k), yI _ (sI k), h1 k⟩⟩
    rw [h, norm_zero] at h3; linarith [h3, w0]
  rcases le_abs.1 turn with h | h
  · exact up g cg n1 n2 h
  · refine AS.neg (up (fun y => -g y) cg.neg (fun y hy => ?_) (fun y hy => ?_) (by linarith))
    · rw [show -g y - -g r = -(g y - g r) by ring, abs_neg]; exact n1 y hy
    · rw [show -g y - -g (r + w) = -(g y - g (r + w)) by ring, abs_neg]; exact n2 y hy

/-- **Bounded growth across a level**: `g` nonincreasing on `[T - W, T + W]`, `≤ L` turns on `[T, T + W]`, no square: `≤ 8L + 101` turns on `[T - 4δ, T]`, `δ ≤ W/16`. -/
theorem growth {T W δ L X : ℝ} (hς : ς = 1 ∨ ς = -1) (δ0 : 0 < δ) (hδ : 16 * δ ≤ W) (cg : ContinuousOn g (Icc (T - W) (T + W))) (ag : AntitoneOn g (Icc (T - W) (T + W)))
    (hX : 0 < X) (lev : ∀ y ∈ Icc (T - W) (T + W), p + ς * y ∈ Icc X (X + X / 2)) (hL : g T - g (T + W) ≤ L) (no : ¬ AS p ς g (Icc (T - W) (T + W))) : g (T - 4 * δ) - g T ≤ 8 * L + 101 := by
  by_contra hc
  rw [not_le] at hc
  have W0 : 0 < W := by linarith
  have mm : ∀ x y, T - W ≤ x → x ≤ y → y ≤ T + W → g y ≤ g x := fun x y h1 h2 h3 => ag ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have L0 : 0 ≤ L := by linarith [mm T (T + W) (by linarith) (by linarith) le_rfl]
  refine no ?_
  rcases le_or_gt (L + 12) (g (T - W) - g (T - 8 * δ)) with h | h
  · have e1 : uIcc T (T - 4 * δ) = Icc (T - 4 * δ) T := uIcc_of_ge (by linarith)
    have e2 : uIcc (T - 8 * δ) (T - W) = Icc (T - W) (T - 8 * δ) := uIcc_of_ge (by linarith)
    have in0 : ∀ x ∈ Icc (T - 4 * δ) T, ∀ y ∈ Icc (T - W) (T - 8 * δ), ∀ z ∈ Icc (T - 4 * δ) T, T ≤ x - y + z ∧ x - y + z ≤ T + W := fun x hx y hy z hz => by
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
    refine ranges (a := T) (b := T - 4 * δ) (c := T - 8 * δ) (d := T - W) (n := L + 12) (L := L) (P := g (T + W)) cg hX lev ?_ ?_ ?_ le_rfl L0 (by linarith) h ?_
    · rw [e1]; exact Icc_subset_Icc (by linarith) (by linarith)
    · rw [e2]; exact Icc_subset_Icc le_rfl (by linarith)
    · rw [e1, e2]; intro x hx y hy z hz
      have := in0 x hx y hy z hz; constructor <;> linarith [this.1, this.2]
    · rw [e1, e2]; intro x hx y hy z hz
      obtain ⟨i1, i2⟩ := in0 x hx y hy z hz
      have := mm _ _ (by linarith) i2 le_rfl
      have := mm T _ (by linarith) i1 i2
      constructor <;> linarith
  · have sub : Icc (T - 8 * δ - 8 * δ) (T - 8 * δ + 2 * (8 * δ)) ⊆ Icc (T - W) (T + W) := Icc_subset_Icc (by linarith) (by linarith)
    have e : T - 8 * δ + 8 * δ = T := by ring
    refine (ringA (r := T - 8 * δ) (w := 8 * δ) (τ := L + 12) hς (by linarith) (cg.mono sub) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) ?_).mono sub
    · -- the levels are larger than the width
      have a1 := lev (T - W) ⟨le_rfl, by linarith⟩; have a2 := lev (T + W) ⟨by linarith, le_rfl⟩; have a3 := lev y (sub ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have : 2 * W ≤ X / 2 := by rcases hς with h | h <;> rw [h] at a1 a2 <;> linarith [a1.1, a1.2, a2.1, a2.2]
      linarith [a3.1]
    · have a1 := mm (T - W) y le_rfl (by linarith [hy.1]) (by linarith [hy.2]); have a2 := mm y (T - 8 * δ) (by linarith [hy.1]) hy.2 (by linarith)
      rw [abs_le]; constructor <;> linarith
    · rw [e] at hy ⊢
      have a1 := mm T y (by linarith) hy.1 (by linarith [hy.2]); have a2 := mm y (T + W) (by linarith [hy.1]) (by linarith [hy.2]) le_rfl
      rw [abs_le]; constructor <;> linarith
    · rw [e]
      have a1 := mm (T - 8 * δ) (T - 4 * δ) (by linarith) (by linarith) (by linarith)
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

/-- Turning the level coordinate round. -/
lemma AS.flip {S : Set ℝ} (h : AS p (-ς) (fun y => g (-y)) {y | -y ∈ S}) : AS p ς g S := by
  obtain ⟨m, d, d0, h⟩ := h
  refine ⟨m, d, d0, fun k => ?_⟩
  obtain ⟨y, hy, e⟩ := h k
  exact ⟨-y, hy, by rw [← e, pt, pt]; congr 3; congr 1; ring⟩

/-- The same as `growth` on the other side. -/
theorem growth' {T W δ L X : ℝ} (hς : ς = 1 ∨ ς = -1) (δ0 : 0 < δ) (hδ : 16 * δ ≤ W) (cg : ContinuousOn g (Icc (T - W) (T + W))) (ag : AntitoneOn g (Icc (T - W) (T + W)))
    (hX : 0 < X) (lev : ∀ y ∈ Icc (T - W) (T + W), p + ς * y ∈ Icc X (X + X / 2)) (hL : g (T - W) - g T ≤ L) (no : ¬ AS p ς g (Icc (T - W) (T + W))) : g T - g (T + 4 * δ) ≤ 8 * L + 101 := by
  have mp : ∀ y, y ∈ Icc (-T - W) (-T + W) → -y ∈ Icc (T - W) (T + W) := fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have := growth (p := p) (ς := -ς) (g := fun y => -g (-y)) (T := -T) (W := W) (δ := δ) (L := L) (X := X) (by rcases hς with h | h <;> rw [h] <;> norm_num) δ0 hδ
    ((cg.comp (by fun_prop) mp).neg) (fun x hx y hy hxy => neg_le_neg (ag (mp y hy) (mp x hx) (by linarith))) hX (fun y hy => by have := lev _ (mp y hy); rwa [show p + -ς * y = p + ς * -y by ring])
    (by show -g (- -T) - -g (-(-T + W)) ≤ L; rw [neg_neg, show -(-T + W) = T - W by ring]; linarith)
    (fun h => no (AS.flip (AS.neg (h.mono fun y hy => mp y hy))))
  have e : -g (-(-T - 4 * δ)) - -g (- -T) ≤ 8 * L + 101 := this
  rw [neg_neg, show -(-T - 4 * δ) = T + 4 * δ by ring] at e; linarith

/-! ## PART 2. Transport of the profile across a place where nothing is known -/

section transport
variable {ι : Type*} {l : Filter ι} {R : Set ℝ} {gn : ι → ℝ → ℝ} {M b : ι → ℝ}

/-- The heights of the strand `n`, in units of `M n`. -/
noncomputable def Fn (gn : ι → ℝ → ℝ) (M b : ι → ℝ) (n : ι) (y : ℝ) : ℝ := (gn n y - b n) / M n

/-- **`lemma3` with strict signs.** `a', b'` are the only places on `[a, b]` where the profile can have the heights `α`, `α + h`, and `c', d'` those on `[c, d]` for `γ`, `γ + h`. If near `2a' - c'` the profile is below `q` and near `2b' - d'`
above `q + h` (`σ = 1`; conversely for `σ = -1`), almost all strands contain squares. -/
theorem transport (hG : ∀ u : Fin 4 → ℝ, (∀ k, u k ∈ R) → u 0 = u 1 - u 2 + u 3 → Good (xx p ς u)) (cg : ∀ n, ContinuousOn (gn n) R) (hM : Tendsto M l atTop) {a b₁ c d a' b' c' d' α γ h q σ δ : ℝ}
    (h1 : uIcc a b₁ ⊆ R) (h2 : uIcc c d ⊆ R) (h0 : ∀ x ∈ uIcc a b₁, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b₁, x - y + z ∈ R) (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) (δ0 : 0 < δ)
    (ia : ∀ ε > 0, ∀ᶠ n in l, Fn gn M b n a < α + ε) (ib : ∀ ε > 0, ∀ᶠ n in l, α + h - ε < Fn gn M b n b₁) (ic : ∀ ε > 0, ∀ᶠ n in l, Fn gn M b n c < γ + ε) (id : ∀ ε > 0, ∀ᶠ n in l, γ + h - ε < Fn gn M b n d)
    (ja : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc a b₁, |Fn gn M b n y - α| < δ' → |y - a'| < δ) (jb : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc a b₁, |Fn gn M b n y - (α + h)| < δ' → |y - b'| < δ)
    (jc : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc c d, |Fn gn M b n y - γ| < δ' → |y - c'| < δ) (jd : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc c d, |Fn gn M b n y - (γ + h)| < δ' → |y - d'| < δ)
    (k0 : ∀ᶠ n in l, ∀ y ∈ R, |y - (2 * a' - c')| < δ → σ * (Fn gn M b n y - q) ≤ -δ) (k1 : ∀ᶠ n in l, ∀ y ∈ R, |y - (2 * b' - d')| < δ → δ ≤ σ * (Fn gn M b n y - (q + h))) :
    ∀ᶠ n in l, AS p ς (gn n) R := by
  obtain ⟨δ₁, d1, ja⟩ := ja (δ / 3) (by linarith)
  obtain ⟨δ₂, d2, jb⟩ := jb (δ / 3) (by linarith)
  obtain ⟨δ₃, d3, jc⟩ := jc (δ / 3) (by linarith)
  obtain ⟨δ₄, d4, jd⟩ := jd (δ / 3) (by linarith)
  obtain ⟨ε, e0, e1, e2, e3, e4, e5, e6⟩ : ∃ ε > 0, 2 * ε ≤ δ₁ ∧ 2 * ε ≤ δ₂ ∧ 2 * ε ≤ δ₃ ∧ 2 * ε ≤ δ₄ ∧ 2 * ε ≤ δ ∧ 4 * ε ≤ h := by
    refine ⟨min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ h) / 4, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      have m1 := min_le_left (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ h); have m2 := min_le_right (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ h)
      have m3 := min_le_left (min δ₁ δ₂) (min δ₃ δ₄); have m4 := min_le_right (min δ₁ δ₂) (min δ₃ δ₄)
      have m5 := min_le_left δ₁ δ₂; have m6 := min_le_right δ₁ δ₂; have m7 := min_le_left δ₃ δ₄; have m8 := min_le_right δ₃ δ₄; have m9 := min_le_left δ h; have m10 := min_le_right δ h
      linarith
  filter_upwards [ia (ε / 2) (by linarith), ib (ε / 2) (by linarith), ic (ε / 2) (by linarith), id (ε / 2) (by linarith), ja, jb, jc, jd, k0, k1, hM.eventually_gt_atTop 0, hM.eventually_ge_atTop (6 / ε)] with n ia ib ic id ja jb jc jd k0 k1 M0 M1
  have M2 : 6 ≤ M n * ε := by rw [div_le_iff₀ e0] at M1; exact M1
  have G : ∀ y, gn n y = b n + M n * Fn gn M b n y := fun y => by rw [Fn]; field_simp; ring
  have tr : ∀ y v, |gn n y - (b n + M n * v)| ≤ 2 → |Fn gn M b n y - v| < ε := fun y v hv => by
    rw [G, show b n + M n * Fn gn M b n y - (b n + M n * v) = M n * (Fn gn M b n y - v) by ring, abs_mul, abs_of_pos M0] at hv
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) M0.le; linarith
  have up : ∀ {u v : ℝ}, u < v → M n * u < M n * v := fun h => mul_lt_mul_of_pos_left h M0
  have sh : ∀ {y v w δ' : ℝ}, |Fn gn M b n y - v| < ε → |v - w| ≤ ε → 2 * ε ≤ δ' → |Fn gn M b n y - w| < δ' := fun {y v w δ'} h1 h2 h3 => by
    have := abs_sub_le (Fn gn M b n y) v w; linarith
  refine fourc (cg n) hG h1 h2 h0 (m₁ := b n + M n * α) (m₂ := b n + M n * γ) (m₀ := b n + M n * q) (s₀ := M n * ε) (s₁ := M n * (h - ε)) (σ := σ) (up (by linarith)) hσ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [G]; have := up ia; linarith
  · rw [G]; have := up ib; linarith
  · rw [G]; have := up ic; linarith
  · rw [G]; have := up id; linarith
  · intro x hx y hy z hz ex ey ez
    have a1 := ja x hx (sh (tr x (α + ε) (by rwa [show b n + M n * (α + ε) = b n + M n * α + M n * ε by ring])) (by rw [add_sub_cancel_left, abs_of_pos e0]) e1)
    have a2 := jc y hy (sh (tr y (γ + ε) (by rwa [show b n + M n * (γ + ε) = b n + M n * γ + M n * ε by ring])) (by rw [add_sub_cancel_left, abs_of_pos e0]) e3)
    have a3 := ja z hz (sh (tr z (α + ε) (by rwa [show b n + M n * (α + ε) = b n + M n * α + M n * ε by ring])) (by rw [add_sub_cancel_left, abs_of_pos e0]) e1)
    have a4 := k0 _ (h0 x hx y hy z hz) (by rw [abs_lt] at a1 a2 a3 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
    have a5 := mul_le_mul_of_nonneg_left a4 M0.le
    have a6 := mul_le_mul_of_nonneg_left e5 M0.le
    rw [G]
    rcases hσ with h | h <;> rw [h] at a5 ⊢ <;> linarith
  · intro x hx y hy z hz ex ey ez
    have w : ∀ v : ℝ, |v + h - ε - (v + h)| ≤ ε := fun v => by rw [show v + h - ε - (v + h) = -ε by ring, abs_neg, abs_of_pos e0]
    have a1 := jb x hx (sh (tr x (α + h - ε) (by rwa [show b n + M n * (α + h - ε) = b n + M n * α + M n * (h - ε) by ring])) (w α) e2)
    have a2 := jd y hy (sh (tr y (γ + h - ε) (by rwa [show b n + M n * (γ + h - ε) = b n + M n * γ + M n * (h - ε) by ring])) (w γ) e4)
    have a3 := jb z hz (sh (tr z (α + h - ε) (by rwa [show b n + M n * (α + h - ε) = b n + M n * α + M n * (h - ε) by ring])) (w α) e2)
    have a4 := k1 _ (h0 x hx y hy z hz) (by rw [abs_lt] at a1 a2 a3 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
    have a5 := mul_le_mul_of_nonneg_left a4 M0.le
    have a6 := mul_le_mul_of_nonneg_left e5 M0.le
    rw [G]
    rcases hσ with h | h <;> rw [h] at a5 ⊢ <;> linarith

/-- **Lemma 4 of the paper**, in a slightly different form. `F_n = (f_n - b_n)/M_n`, `J₁ = [a, b]`, `J₂ = [c, d]` (ends in any order), `J₁ + J₁ - J₂ ⊂ R`. (i) `limsup F_n(a) ≤ α`, `liminf F_n(b) ≥ α + h`, the same on `J₂` with `γ`; (ii) on `J₁` the heights `α`, `α + h` are taken in the limit
only at `a'`, `b'`, on `J₂` the heights `γ`, `γ + h` only at `c'`, `d'`; (iii) `F_n → w` at `2a' - c'` and `F_n → w'` at `2b' - d'`, with `w, w' ∈ [-∞, ∞]`. If infinitely many strands have no square, `w' = w + h`. -/
theorem lemma3 {fn : ι → ℝ → ℝ} (pos : ∀ x ∈ R, 0 < x) (short : ∀ x₁ ∈ R, ∀ x₂ ∈ R, ∀ x₃ ∈ R, x₁ + x₃ - x₂ ∈ R → (x₁ - x₃) ^ 2 < 4 * (x₁ + x₃ - x₂) * x₂) (cf : ∀ n, ContinuousOn (fn n) R) (hM : Tendsto M l atTop) {a b₁ c d a' b' c' d' α γ h : ℝ} {w w' : EReal}
    (h1 : uIcc a b₁ ⊆ R) (h2 : uIcc c d ⊆ R) (h0 : ∀ x ∈ uIcc a b₁, ∀ y ∈ uIcc c d, ∀ z ∈ uIcc a b₁, x + z - y ∈ R) (hh : 0 < h)
    (ia : ∀ ε > 0, ∀ᶠ n in l, Fn fn M b n a < α + ε) (ib : ∀ ε > 0, ∀ᶠ n in l, α + h - ε < Fn fn M b n b₁) (ic : ∀ ε > 0, ∀ᶠ n in l, Fn fn M b n c < γ + ε) (id : ∀ ε > 0, ∀ᶠ n in l, γ + h - ε < Fn fn M b n d)
    (ja : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc a b₁, |Fn fn M b n y - α| < δ' → |y - a'| < δ) (jb : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc a b₁, |Fn fn M b n y - (α + h)| < δ' → |y - b'| < δ)
    (jc : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc c d, |Fn fn M b n y - γ| < δ' → |y - c'| < δ) (jd : ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in l, ∀ y ∈ uIcc c d, |Fn fn M b n y - (γ + h)| < δ' → |y - d'| < δ)
    (k : Tendsto (fun z : ι × ℝ => ((Fn fn M b z.1 z.2 : ℝ) : EReal)) (l ×ˢ 𝓝[R] (2 * a' - c')) (𝓝 w)) (k' : Tendsto (fun z : ι × ℝ => ((Fn fn M b z.1 z.2 : ℝ) : EReal)) (l ×ˢ 𝓝[R] (2 * b' - d')) (𝓝 w'))
    (no : ∃ᶠ n in l, ¬ HasSq (fn n) R) : w' = w + h := by
  by_contra hne
  have hG : ∀ u : Fin 4 → ℝ, (∀ k, u k ∈ R) → u 0 = u 1 - u 2 + u 3 → Good (xx 0 1 u) := fun u hu e => by
    have a1 := pos _ (hu 0)
    have a2 := short _ (hu 1) _ (hu 2) _ (hu 3) (by rw [show u 1 + u 3 - u 2 = u 0 by linarith]; exact hu 0)
    simp only [Good, xx, zero_add, one_mul]
    exact ⟨by linarith, by rw [show u 1 - u 2 + u 3 = u 1 + u 3 - u 2 by ring]; exact a2⟩
  have ex : ∀ (P : ℝ → Prop) (v : ℝ), (∀ᶠ z in l ×ˢ 𝓝[R] v, P (Fn fn M b z.1 z.2)) → ∃ δ > 0, ∀ᶠ n in l, ∀ y ∈ R, |y - v| < δ → P (Fn fn M b n y) := fun P v hP => by
    obtain ⟨p1, h1, p2, h2, H⟩ := eventually_prod_iff.1 hP
    obtain ⟨δ, d0, hd⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
    exact ⟨δ, d0, h1.mono fun n hn y hy hyv => H hn (hd (by rwa [Real.dist_eq]) hy)⟩
  -- the general end
  have fin : ∀ (σ q δ : ℝ), (σ = 1 ∨ σ = -1) → 0 < δ → (∃ δ₁ > 0, ∀ᶠ n in l, ∀ y ∈ R, |y - (2 * a' - c')| < δ₁ → σ * (Fn fn M b n y - q) ≤ -δ) → (∃ δ₁ > 0, ∀ᶠ n in l, ∀ y ∈ R, |y - (2 * b' - d')| < δ₁ → δ ≤ σ * (Fn fn M b n y - (q + h))) → False := by
    rintro σ q δ hσ δ0 ⟨δ₁, d1, H1⟩ ⟨δ₂, d2, H2⟩
    have m1 := min_le_left δ (min δ₁ δ₂); have m2 := min_le_right δ (min δ₁ δ₂); have m3 := min_le_left δ₁ δ₂; have m4 := min_le_right δ₁ δ₂
    have := transport (p := 0) (ς := 1) (δ := min δ (min δ₁ δ₂)) (q := q) (σ := σ) hG cf hM h1 h2
      (fun x hx y hy z hz => by rw [show x - y + z = x + z - y by ring]; exact h0 x hx y hy z hz) hh hσ (lt_min δ0 (lt_min d1 d2)) ia ib ic id ja jb jc jd
      (H1.mono fun n hn y hy h => (hn y hy (by linarith)).trans (by linarith)) (H2.mono fun n hn y hy h => m1.trans (hn y hy (by linarith)))
    obtain ⟨n, e1, e2⟩ := (no.and_eventually this).exists
    exact e1 (hasSq_iff.2 e2)
  rcases lt_or_gt_of_ne hne with hl | hl
  · -- `w' < w + h`
    obtain ⟨r, r1, r2⟩ := EReal.lt_iff_exists_real_btwn.1 hl
    have r2' : ((r - h : ℝ) : EReal) < w := by
      induction w with
      | bot => simp at r2
      | top => exact EReal.coe_lt_top _
      | coe x => norm_cast at r2 ⊢; linarith
    obtain ⟨u, u1, u2⟩ := EReal.lt_iff_exists_real_btwn.1 r1
    obtain ⟨v, v1, v2⟩ := EReal.lt_iff_exists_real_btwn.1 r2'
    norm_cast at u2 v1
    refine fin (-1) (r - h) (min (r - u) (v - (r - h))) (Or.inr rfl) (lt_min (by linarith) (by linarith)) ?_ ?_
    · obtain ⟨δ, d0, H⟩ := ex (fun x => v < x) _ ((k.eventually_const_lt v2).mono fun z hz => by exact_mod_cast hz)
      exact ⟨δ, d0, H.mono fun n hn y hy hy' => by have := hn y hy hy'; have := min_le_right (r - u) (v - (r - h)); linarith⟩
    · obtain ⟨δ, d0, H⟩ := ex (fun x => x < u) _ ((k'.eventually_lt_const u1).mono fun z hz => by exact_mod_cast hz)
      exact ⟨δ, d0, H.mono fun n hn y hy hy' => by have := hn y hy hy'; have := min_le_left (r - u) (v - (r - h)); linarith⟩
  · obtain ⟨r, r1, r2⟩ := EReal.lt_iff_exists_real_btwn.1 hl
    have r1' : w < ((r - h : ℝ) : EReal) := by
      induction w with
      | bot => exact EReal.bot_lt_coe _
      | top => simp at r1
      | coe x => norm_cast at r1 ⊢; linarith
    obtain ⟨u, u1, u2⟩ := EReal.lt_iff_exists_real_btwn.1 r1'
    obtain ⟨v, v1, v2⟩ := EReal.lt_iff_exists_real_btwn.1 r2
    norm_cast at u2 v1
    refine fin 1 (r - h) (min (r - h - u) (v - r)) (Or.inl rfl) (lt_min (by linarith) (by linarith)) ?_ ?_
    · obtain ⟨δ, d0, H⟩ := ex (fun x => x < u) _ ((k.eventually_lt_const u1).mono fun z hz => by exact_mod_cast hz)
      exact ⟨δ, d0, H.mono fun n hn y hy hy' => by have := hn y hy hy'; have := min_le_left (r - h - u) (v - r); linarith⟩
    · obtain ⟨δ, d0, H⟩ := ex (fun x => v < x) _ ((k'.eventually_const_lt v2).mono fun z hz => by exact_mod_cast hz)
      exact ⟨δ, d0, H.mono fun n hn y hy hy' => by have := hn y hy hy'; have := min_le_right (r - h - u) (v - r); linarith⟩
end transport

/-! ## PART 3. Theorem C: arcs that turn back once -/

/-- A sequence of simple folds without squares, in the coordinate `y`, level `1 + ςy`: `g_n` rises on `[-β, 0]` and falls on `[0, 2β]`; `M_n → ∞` turns between `β/2` and `β`. The limits are taken along an ultrafilter (in place of Helly's theorem). -/
structure Fold (β ς : ℝ) (gn : ℕ → ℝ → ℝ) (M : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop where
  β0 : 0 < β
  β1 : β ≤ 1 / 20
  hς : ς = 1 ∨ ς = -1
  cont : ∀ n, ContinuousOn (gn n) (Icc (-β) (2 * β))
  up : ∀ n, MonotoneOn (gn n) (Icc (-β) 0)
  dn : ∀ n, AntitoneOn (gn n) (Icc 0 (2 * β))
  eM : ∀ n, M n = gn n (β / 2) - gn n β
  hM : Tendsto M U atTop
  no : ∀ n, ¬ AS 1 ς (gn n) (Icc (-β) (2 * β))

/-- A bounded real sequence converges along an ultrafilter. -/
lemma ultra_lim {ι : Type*} (U : Ultrafilter ι) {x : ι → ℝ} {K : ℝ} (h : ∀ᶠ n in U, |x n| ≤ K) : ∃ z, Tendsto x U (𝓝 z) := by
  have : (U.map x : Filter ℝ) ≤ 𝓟 (Icc (-K) K) := le_principal_iff.2 (h.mono fun n hn => abs_le.1 hn)
  obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map x) this
  exact ⟨z, hz⟩

section fold
variable {β ς : ℝ} {gn : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {U : Ultrafilter ℕ}

/-- `F_n(y) = (g_n(y) - g_n(β))/M_n`. -/
noncomputable def Fo (β : ℝ) (gn : ℕ → ℝ → ℝ) (M : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ := Fn gn M (fun n => gn n β) n y

lemma Fold.lev (W : Fold β ς gn M U) : ∀ y ∈ Icc (-β) (2 * β), 1 + ς * y ∈ Icc (9 / 10 : ℝ) (9 / 10 + 9 / 10 / 2) := fun y hy => by
  have := W.β1; have := W.β0
  rcases W.hς with h | h <;> rw [h] <;> constructor <;> linarith [hy.1, hy.2]

lemma Fold.gn_eq (W : Fold β ς gn M U) {n : ℕ} (h : 0 < M n) (y : ℝ) : gn n y = gn n β + M n * Fo β gn M n y := by
  rw [Fo, Fn]; field_simp; ring

lemma Fold.le (W : Fold β ς gn M U) {n : ℕ} (h : 0 < M n) {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ 2 * β) : Fo β gn M n y ≤ Fo β gn M n x :=
  div_le_div_of_nonneg_right (sub_le_sub_right (W.dn n ⟨h0, h1.trans h2⟩ ⟨h0.trans h1, h2⟩ h1) _) h.le

lemma Fold.le' (W : Fold β ς gn M U) {n : ℕ} (h : 0 < M n) {x y : ℝ} (h0 : -β ≤ x) (h1 : x ≤ y) (h2 : y ≤ 0) : Fo β gn M n x ≤ Fo β gn M n y :=
  div_le_div_of_nonneg_right (sub_le_sub_right (W.up n ⟨h0, h1.trans h2⟩ ⟨h0.trans h1, h2⟩ h1) _) h.le

lemma Fold.one (W : Fold β ς gn M U) {n : ℕ} (h : 0 < M n) : Fo β gn M n (β / 2) = 1 := by rw [Fo, Fn, ← W.eM n, div_self h.ne']
lemma Fold.zero (n : ℕ) : Fo β gn M n β = 0 := by rw [Fo, Fn, sub_self, zero_div]

lemma Fold.pos (W : Fold β ς gn M U) : ∀ᶠ n in U, 0 < M n := W.hM.eventually_gt_atTop 0

/-- Step 1, one step inwards. -/
lemma Fold.grow (W : Fold β ς gn M U) {T w δ K : ℝ} (δ0 : 0 < δ) (hδ : 16 * δ ≤ w) (h0 : 0 ≤ T - w) (h1 : T + w ≤ 2 * β) (hK : ∀ᶠ n in U, Fo β gn M n T - Fo β gn M n (T + w) ≤ K) :
    ∀ᶠ n in U, Fo β gn M n (T - 4 * δ) ≤ Fo β gn M n T + (8 * K + 1) := by
  have sub : Icc (T - w) (T + w) ⊆ Icc 0 (2 * β) := Icc_subset_Icc h0 h1
  have sub' : Icc (0 : ℝ) (2 * β) ⊆ Icc (-β) (2 * β) := Icc_subset_Icc (by linarith [W.β0]) le_rfl
  filter_upwards [hK, W.pos, W.hM.eventually_ge_atTop 101] with n hK M0 M1
  have := growth (p := 1) (L := M n * K) (T := T) (W := w) (δ := δ) W.hς δ0 hδ ((W.cont n).mono (sub.trans sub')) ((W.dn n).mono sub) (by norm_num) (fun y hy => W.lev y (sub' (sub hy)))
    (by rw [W.gn_eq M0 T, W.gn_eq M0 (T + w)]; have := mul_le_mul_of_nonneg_left hK M0.le; linarith) fun h => W.no n (h.mono (sub.trans sub'))
  rw [W.gn_eq M0 T, W.gn_eq M0 (T - 4 * δ)] at this
  refine le_of_mul_le_mul_left ?_ M0
  linarith

/-- Step 1, one step outwards. -/
lemma Fold.grow' (W : Fold β ς gn M U) {T w δ K : ℝ} (δ0 : 0 < δ) (hδ : 16 * δ ≤ w) (h0 : 0 ≤ T - w) (h1 : T + w ≤ 2 * β) (hK : ∀ᶠ n in U, Fo β gn M n (T - w) - Fo β gn M n T ≤ K) :
    ∀ᶠ n in U, Fo β gn M n T - (8 * K + 1) ≤ Fo β gn M n (T + 4 * δ) := by
  have sub : Icc (T - w) (T + w) ⊆ Icc 0 (2 * β) := Icc_subset_Icc h0 h1
  have sub' : Icc (0 : ℝ) (2 * β) ⊆ Icc (-β) (2 * β) := Icc_subset_Icc (by linarith [W.β0]) le_rfl
  filter_upwards [hK, W.pos, W.hM.eventually_ge_atTop 101] with n hK M0 M1
  have := growth' (p := 1) (L := M n * K) (T := T) (W := w) (δ := δ) W.hς δ0 hδ ((W.cont n).mono (sub.trans sub')) ((W.dn n).mono sub) (by norm_num) (fun y hy => W.lev y (sub' (sub hy)))
    (by rw [W.gn_eq M0 T, W.gn_eq M0 (T - w)]; have := mul_le_mul_of_nonneg_left hK M0.le; linarith) fun h => W.no n (h.mono (sub.trans sub'))
  rw [W.gn_eq M0 T, W.gn_eq M0 (T + 4 * δ)] at this
  refine le_of_mul_le_mul_left ?_ M0
  linarith

/-- Step 1: the limit is not `+∞` on `(0, 2β)`. -/
lemma Fold.bddAbove (W : Fold β ς gn M U) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 2 * β) : ∃ K, ∀ᶠ n in U, Fo β gn M n y ≤ K := by
  have b0 := W.β0
  rcases le_or_gt (β / 2) y with h | h
  · exact ⟨1, W.pos.mono fun n M0 => by rw [← W.one M0]; exact W.le M0 (by linarith) h h1⟩
  by_contra hc
  let B := {y | 0 < y ∧ y ≤ β / 2 ∧ ∃ K, ∀ᶠ n in U, Fo β gn M n y ≤ K}
  have hB : β / 2 ∈ B := ⟨by linarith, le_rfl, 1, W.pos.mono fun n M0 => (W.one M0).le⟩
  have lb : ∀ z ∈ B, y ≤ z := fun z ⟨z0, z1, K, hK⟩ => by
    by_contra hz
    exact hc ⟨K, by filter_upwards [hK, W.pos] with n a M0; exact (W.le M0 z0.le (not_le.1 hz).le h1).trans a⟩
  have bB : BddBelow B := ⟨y, lb⟩
  set e := sInf B with he
  have e0 : y ≤ e := le_csInf ⟨_, hB⟩ lb
  have e1 : e ≤ β / 2 := csInf_le bB hB
  have ep : 0 < e := h0.trans_le e0
  obtain ⟨z, ⟨z0, z1, K, hK⟩, hz⟩ := exists_lt_of_csInf_lt ⟨_, hB⟩ (show sInf B < e + e / 200 by linarith)
  have zT := W.grow (T := e + e / 200) (w := e / 2) (δ := e / 200) (K := K) (by linarith) (by linarith) (by linarith) (by linarith) (by
    filter_upwards [hK, W.pos] with n a M0
    have a1 := W.le M0 z0.le hz.le (by linarith)
    have a2 := W.le M0 (x := e + e / 200 + e / 2) (y := β) (by linarith) (by linarith) (by linarith)
    rw [Fold.zero] at a2; linarith)
  have mem : e + e / 200 - 4 * (e / 200) ∈ B := ⟨by linarith, by linarith, K + (8 * K + 1), by
    filter_upwards [zT, hK, W.pos] with n a a' M0
    have a1 := W.le M0 z0.le hz.le (by linarith); linarith⟩
  have := csInf_le bB mem
  linarith

/-- Step 1: the limit is not `-∞` on `(0, 2β)`. -/
lemma Fold.bddBelow (W : Fold β ς gn M U) {y : ℝ} (h0 : 0 < y) (h1 : y < 2 * β) : ∃ K, ∀ᶠ n in U, K ≤ Fo β gn M n y := by
  have b0 := W.β0
  rcases le_or_gt y β with h | h
  · exact ⟨0, W.pos.mono fun n M0 => by rw [← Fold.zero (β := β) (gn := gn) (M := M) n]; exact W.le M0 h0.le h (by linarith)⟩
  by_contra hc
  let B := {y | β ≤ y ∧ y < 2 * β ∧ ∃ K, ∀ᶠ n in U, K ≤ Fo β gn M n y}
  have hB : β ∈ B := ⟨le_rfl, by linarith, 0, Eventually.of_forall fun n => (Fold.zero n).ge⟩
  have ub : ∀ z ∈ B, z ≤ y := fun z ⟨z0, z1, K, hK⟩ => by
    by_contra hz
    exact hc ⟨K, by filter_upwards [hK, W.pos] with n a M0; exact a.trans (W.le M0 h0.le (not_le.1 hz).le z1.le)⟩
  have bB : BddAbove B := ⟨y, ub⟩
  set e := sSup B with he
  have e0 : e ≤ y := csSup_le ⟨_, hB⟩ ub
  have e1 : β ≤ e := le_csSup bB hB
  obtain ⟨w, w0, w1, w2⟩ : ∃ w > 0, w ≤ β / 2 ∧ w ≤ (2 * β - e) / 2 := ⟨min β (2 * β - e) / 2, by have := lt_min b0 (show 0 < 2 * β - e by linarith); linarith, by linarith [min_le_left β (2 * β - e)], by linarith [min_le_right β (2 * β - e)]⟩
  obtain ⟨z, ⟨z0, z1, K, hK⟩, hz⟩ := exists_lt_of_lt_csSup ⟨_, hB⟩ (show e - w / 100 < sSup B by linarith)
  obtain ⟨K', hK'⟩ := W.bddAbove (y := e - w / 100 - w) (by linarith) (by linarith)
  have low : ∀ᶠ n in U, K ≤ Fo β gn M n (e - w / 100) := by
    filter_upwards [hK, W.pos] with n a M0; exact a.trans (W.le M0 (by linarith) hz.le z1.le)
  have zT := W.grow' (T := e - w / 100) (w := w) (δ := w / 100) (K := K' - K) (by linarith) (by linarith) (by linarith) (by linarith) (by
    filter_upwards [low, hK'] with n a a'; linarith)
  have mem : e - w / 100 + 4 * (w / 100) ∈ B := ⟨by linarith, by linarith, K - (8 * (K' - K) + 1), by
    filter_upwards [zT, low] with n a a'; linarith⟩
  have := le_csSup bB mem
  linarith

/-- The limit profile on `(0, 2β)`. -/
lemma Fold.limit (W : Fold β ς gn M U) : ∃ G : ℝ → ℝ, ∀ y ∈ Ioo 0 (2 * β), Tendsto (fun n => Fo β gn M n y) U (𝓝 (G y)) := by
  have : ∀ y, ∃ z, y ∈ Ioo 0 (2 * β) → Tendsto (fun n => Fo β gn M n y) U (𝓝 z) := fun y => by
    by_cases hy : y ∈ Ioo 0 (2 * β)
    · obtain ⟨K, hK⟩ := W.bddAbove hy.1 hy.2.le
      obtain ⟨K', hK'⟩ := W.bddBelow hy.1 hy.2
      obtain ⟨z, hz⟩ := ultra_lim U (x := fun n => Fo β gn M n y) (K := max K (-K')) (by
        filter_upwards [hK, hK'] with n a a'
        rw [abs_le]; constructor
        · linarith [le_max_right K (-K')]
        · exact a.trans (le_max_left _ _))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose G hG using this
  exact ⟨G, hG⟩

variable {G : ℝ → ℝ}

lemma Fold.G_anti (W : Fold β ς gn M U) (hG : ∀ y ∈ Ioo 0 (2 * β), Tendsto (fun n => Fo β gn M n y) U (𝓝 (G y))) : AntitoneOn G (Ioo 0 (2 * β)) := fun x hx y hy h =>
  le_of_tendsto_of_tendsto (hG y hy) (hG x hx) (W.pos.mono fun n M0 => W.le M0 hx.1.le h hy.2.le)

/-- Step 2: no jumps. -/
lemma Fold.no_jump (W : Fold β ς gn M U) (hG : ∀ y ∈ Ioo 0 (2 * β), Tendsto (fun n => Fo β gn M n y) U (𝓝 (G y))) {q J : ℝ} (hq : q ∈ Ioo 0 (2 * β)) (hJ : 0 < J) :
    ∃ δ > 0, q - δ ∈ Ioo 0 (2 * β) ∧ q + δ ∈ Ioo 0 (2 * β) ∧ G (q - δ) - G (q + δ) < J := by
  by_contra hc
  push Not at hc
  have b1 := W.β1
  let D := {δ : ℝ | 0 < δ ∧ q - δ ∈ Ioo 0 (2 * β) ∧ q + δ ∈ Ioo 0 (2 * β)}
  have shr : ∀ δ ∈ D, ∀ δ', 0 < δ' → δ' ≤ δ → δ' ∈ D := fun δ ⟨a, b, c⟩ δ' h h' => ⟨h, ⟨by linarith [b.1], by linarith [b.2, hq.2]⟩, ⟨by linarith [hq.1], by linarith [c.2]⟩⟩
  have ne : D.Nonempty := by
    obtain ⟨δ, d0, d1⟩ := exists_between (lt_min hq.1 (show 0 < 2 * β - q by linarith [hq.2]))
    have := min_le_left q (2 * β - q); have := min_le_right q (2 * β - q)
    exact ⟨δ, d0, ⟨by linarith, by linarith [hq.2]⟩, ⟨by linarith [hq.1], by linarith⟩⟩
  let u : ℝ → ℝ := fun δ => G (q - δ) - G (q + δ)
  have bb : BddBelow (u '' D) := ⟨J, by rintro _ ⟨δ, ⟨a, b, c⟩, rfl⟩; exact hc δ a b c⟩
  obtain ⟨_, ⟨δ₀, hδ₀, rfl⟩, h0⟩ := exists_lt_of_csInf_lt (ne.image u) (show sInf (u '' D) < sInf (u '' D) + J / 40 by linarith)
  set δ := δ₀ / 3 with hδ
  have hD : δ ∈ D := shr δ₀ hδ₀ δ (by have := hδ₀.1; positivity) (by have := hδ₀.1; linarith)
  have h1 : sInf (u '' D) ≤ u δ := csInf_le bb ⟨δ, hD, rfl⟩
  have e3 : δ₀ = 3 * δ := by rw [hδ]; ring
  rw [e3] at h0 hδ₀
  obtain ⟨d0, i1, i2⟩ := hD
  obtain ⟨-, i3, i4⟩ := hδ₀
  have hJ' := hc δ d0 i1 i2
  have m1 := W.G_anti hG i3 i1 (by linarith)
  have m2 := W.G_anti hG i2 i4 (by linarith)
  have h0 : G (q - 3 * δ) - G (q + 3 * δ) < sInf (u '' D) + J / 40 := h0
  have h1 : sInf (u '' D) ≤ G (q - δ) - G (q + δ) := h1
  have t1 := ((hG _ i3).sub (hG _ i1)).eventually_lt_const (show G (q - 3 * δ) - G (q - δ) < J / 20 by linarith)
  have t2 := ((hG _ i2).sub (hG _ i4)).eventually_lt_const (show G (q + δ) - G (q + 3 * δ) < J / 20 by linarith)
  have t3 := ((hG _ i1).sub (hG _ i2)).eventually_const_lt (show 9 / 10 * J < G (q - δ) - G (q + δ) by linarith)
  obtain ⟨n, t1, t2, t3, M0, M1⟩ := (t1.and (t2.and (t3.and (W.pos.and (W.hM.eventually_ge_atTop (10 / J)))))).exists
  have M2 : 10 ≤ M n * J := by rw [div_le_iff₀ hJ] at M1; exact M1
  have e1 : q - δ - 2 * δ = q - 3 * δ := by ring
  have e2 : q - δ + 2 * δ = q + δ := by ring
  have e4 : q - δ + 2 * (2 * δ) = q + 3 * δ := by ring
  have sub : Icc (q - δ - 2 * δ) (q - δ + 2 * (2 * δ)) ⊆ Icc (-β) (2 * β) := by rw [e1, e4]; exact Icc_subset_Icc (by linarith [i3.1, W.β0]) i4.2.le
  have df : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * β → 0 ≤ gn n x - gn n y ∧ gn n x - gn n y = M n * (Fo β gn M n x - Fo β gn M n y) := fun x y h h' h'' => by
    refine ⟨sub_nonneg.2 (W.dn n ⟨h, h'.trans h''⟩ ⟨h.trans h', h''⟩ h'), ?_⟩
    rw [W.gn_eq M0 x, W.gn_eq M0 y]; ring
  refine W.no n ((ringA (p := 1) (r := q - δ) (w := 2 * δ) (τ := M n * (J / 20)) W.hς (by linarith) ((W.cont n).mono sub) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) ?_).mono sub)
  · have := (W.lev y (sub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1; linarith [i2.2, i1.1]
  · rw [e1] at hy
    have a1 := df (q - 3 * δ) y i3.1.le hy.1 (by linarith [hy.2, i1.2]); have a2 := df y (q - δ) (i3.1.le.trans hy.1) hy.2 i1.2.le; have a3 := df (q - 3 * δ) (q - δ) i3.1.le (by linarith) i1.2.le
    have := mul_le_mul_of_nonneg_left t1.le M0.le
    rw [abs_of_nonneg a2.1]; linarith [a1.1]
  · rw [e2, e4] at hy; rw [e2]
    have a1 := df (q + δ) y i2.1.le hy.1 (hy.2.trans i4.2.le)
    have a2 := df y (q + 3 * δ) (i2.1.le.trans hy.1) hy.2 i4.2.le; have a3 := df (q + δ) (q + 3 * δ) i2.1.le (by linarith) i4.2.le
    have := mul_le_mul_of_nonneg_left t2.le M0.le
    rw [abs_sub_comm, abs_of_nonneg a1.1]; linarith [a2.1]
  · rw [e2, abs_sub_comm]
    have a3 := df (q - δ) (q + δ) i1.1.le (by linarith) i2.2.le
    have := mul_le_mul_of_nonneg_left t3.le M0.le
    refine le_trans ?_ (le_abs_self _)
    rw [a3.2]; linarith

/-- Locally uniform convergence: monotone functions with a continuous limit. -/
lemma Fold.near (W : Fold β ς gn M U) (hG : ∀ y ∈ Ioo 0 (2 * β), Tendsto (fun n => Fo β gn M n y) U (𝓝 (G y))) {q ε : ℝ} (hq : q ∈ Ioo 0 (2 * β)) (hε : 0 < ε) :
    ∃ δ > 0, (∀ y, |y - q| < δ → y ∈ Ioo 0 (2 * β) ∧ |G y - G q| < ε) ∧ ∀ᶠ n in U, ∀ y, |y - q| < δ → |Fo β gn M n y - G y| < ε ∧ |Fo β gn M n y - G q| < ε := by
  obtain ⟨δ, d0, i1, i2, hJ⟩ := W.no_jump hG hq (show 0 < ε / 3 by linarith)
  have mG := W.G_anti hG
  have dom : ∀ y, |y - q| < δ → y ∈ Ioo 0 (2 * β) ∧ G (q + δ) ≤ G y ∧ G y ≤ G (q - δ) := fun y hy => by
    rw [abs_lt] at hy
    have hy' : y ∈ Ioo 0 (2 * β) := ⟨by linarith [i1.1], by linarith [i2.2]⟩
    exact ⟨hy', mG hy' i2 (by linarith), mG i1 hy' (by linarith)⟩
  have hqq := dom q (by rwa [sub_self, abs_zero])
  refine ⟨δ, d0, fun y hy => ⟨(dom y hy).1, by have := dom y hy; rw [abs_lt]; constructor <;> linarith [this.2.1, this.2.2, hqq.2.1, hqq.2.2]⟩, ?_⟩
  filter_upwards [(hG _ i1).eventually_lt_const (show G (q - δ) < G (q - δ) + ε / 3 by linarith), (hG _ i2).eventually_const_lt (show G (q + δ) - ε / 3 < G (q + δ) by linarith), W.pos] with n a1 a2 M0 y hy
  obtain ⟨hy', b1, b2⟩ := dom y hy
  rw [abs_lt] at hy
  have c1 := W.le M0 i1.1.le (show q - δ ≤ y by linarith) hy'.2.le
  have c2 := W.le M0 hy'.1.le (show y ≤ q + δ by linarith) i2.2.le
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [hqq.2.1, hqq.2.2]
end fold

section fold
variable {β ς : ℝ} {gn : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {U : Ultrafilter ℕ} {G : ℝ → ℝ}

/-- A height of a strictly decreasing profile is taken only near its place. -/
lemma Fold.sep (W : Fold β ς gn M U) (hG : ∀ y ∈ Ioo 0 (2 * β), Tendsto (fun n => Fo β gn M n y) U (𝓝 (G y))) (sG : StrictAntiOn G (Ioo 0 (2 * β))) {q δ : ℝ} (hq : q ∈ Ioo 0 (2 * β)) (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ᶠ n in U, ∀ y ∈ Ioo 0 (2 * β), |Fo β gn M n y - G q| < δ' → |y - q| < δ := by
  obtain ⟨r, r0, r1⟩ := exists_between (lt_min hδ (lt_min hq.1 (show 0 < 2 * β - q by linarith [hq.2])))
  have m1 := min_le_left δ (min q (2 * β - q)); have m2 := min_le_right δ (min q (2 * β - q)); have m3 := min_le_left q (2 * β - q); have m4 := min_le_right q (2 * β - q)
  have i1 : q - r ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith [hq.2]⟩
  have i2 : q + r ∈ Ioo 0 (2 * β) := ⟨by linarith [hq.1], by linarith⟩
  have s1 := sG i1 hq (by linarith)
  have s2 := sG hq i2 (by linarith)
  refine ⟨min (G (q - r) - G q) (G q - G (q + r)) / 2, by have := lt_min (sub_pos.2 s1) (sub_pos.2 s2); linarith, ?_⟩
  have m5 := min_le_left (G (q - r) - G q) (G q - G (q + r)); have m6 := min_le_right (G (q - r) - G q) (G q - G (q + r))
  filter_upwards [(hG _ i1).eventually_const_lt (show G q + (G (q - r) - G q) / 2 < G (q - r) by linarith), (hG _ i2).eventually_lt_const (show G (q + r) < G q - (G q - G (q + r)) / 2 by linarith), W.pos] with n a1 a2 M0 y hy h
  rw [abs_lt] at h ⊢
  constructor
  · by_contra hc
    have := W.le M0 hy.1.le (show y ≤ q - r by linarith) i1.2.le; linarith [h.2]
  · by_contra hc
    have := W.le M0 i2.1.le (show q + r ≤ y by linarith) hy.2.le; linarith [h.1]

/-- Step 3: the profile is affine in the level or a logarithm about the centre (`ParW642.corollary1`). -/
lemma Fold.law (W : Fold β ς gn M U) (hG : ∀ y ∈ Ioo 0 (2 * β), Tendsto (fun n => Fo β gn M n y) U (𝓝 (G y))) :
    (∃ m c, ∀ y ∈ Ioo 0 (2 * β), G y = m * (1 + ς * y) + c) ∨ ∃ A B, ∀ y ∈ Ioo 0 (2 * β), G y = A * Real.log (1 + ς * y) + B := by
  have b0 := W.β0; have b1 := W.β1
  have hς2 : ς * ς = 1 := by rcases W.hς with h | h <;> rw [h] <;> norm_num
  have back : ∀ y, ς * (1 + ς * y - 1) = y := fun y => by linear_combination y * hς2
  have back' : ∀ x, 1 + ς * (ς * (x - 1)) = x := fun x => by linear_combination (x - 1) * hς2
  obtain ⟨X₁, X₂, X0, h1, h2, h3⟩ : ∃ X₁ X₂ : ℝ, 0 < X₁ ∧ (∀ x ∈ Icc X₁ X₂, ς * (x - 1) ∈ Icc 0 (2 * β)) ∧ (∀ x ∈ Ioo X₁ X₂, ς * (x - 1) ∈ Ioo 0 (2 * β)) ∧ ∀ y ∈ Ioo 0 (2 * β), 1 + ς * y ∈ Ioo X₁ X₂ := by
    rcases W.hς with h | h
    · refine ⟨1, 1 + 2 * β, one_pos, ?_, ?_, ?_⟩ <;> intro x hx <;> rw [h] <;> constructor <;> linarith [hx.1, hx.2]
    · refine ⟨1 - 2 * β, 1, by linarith, ?_, ?_, ?_⟩ <;> intro x hx <;> rw [h] <;> constructor <;> linarith [hx.1, hx.2]
  have sub : Icc (0 : ℝ) (2 * β) ⊆ Icc (-β) (2 * β) := Icc_subset_Icc (by linarith) le_rfl
  have cont : Continuous fun x : ℝ => ς * (x - 1) := by fun_prop
  have tlu : TendstoLocallyUniformlyOn (fun n y => (gn n y - gn n β) / M n) G U (Ioo 0 (2 * β)) := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε q hq => ?_
    obtain ⟨δ, d0, -, hn⟩ := W.near hG hq hε
    refine ⟨Metric.ball q δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q d0), hn.mono fun n hn y hy => ?_⟩
    rw [dist_comm, Real.dist_eq]; exact (hn y (by rwa [← Real.dist_eq])).1
  have tlu' := tlu.comp (fun x => ς * (x - 1)) (fun x hx => h2 x hx) cont.continuousOn
  have mono : ∀ n, MonotoneOn (fun x => gn n (ς * (x - 1))) (Icc X₁ X₂) ∨ AntitoneOn (fun x => gn n (ς * (x - 1))) (Icc X₁ X₂) := fun n => by
    rcases W.hς with h | h
    · exact Or.inr fun x hx y hy hxy => W.dn n (h1 x hx) (h1 y hy) (by rw [h]; linarith)
    · exact Or.inl fun x hx y hy hxy => W.dn n (h1 y hy) (h1 x hx) (by rw [h]; linarith)
  rcases corollary1 (fn := fun n x => gn n (ς * (x - 1))) (b := fun n => gn n β) X0 (fun n => (W.cont n).comp cont.continuousOn fun x hx => sub (h1 x hx)) mono W.hM tlu'
    (Eventually.of_forall fun n h => W.no n (h.strand fun x hx => ⟨ς * (x - 1), sub (h1 x hx), back' x, rfl⟩)).frequently with ⟨m, c, L⟩ | ⟨A, B, L⟩
  · exact Or.inl ⟨m, c, fun y hy => by have := L _ (h3 y hy); simp only [Function.comp, back] at this; exact this⟩
  · exact Or.inr ⟨A, B, fun y hy => by have := L _ (h3 y hy); simp only [Function.comp, back] at this; exact this⟩

/-- Step 3, continued: the profile goes on to a strictly decreasing function on `[-β, 2β]` that a small affine map `y ↦ λy + ν` lowers by a constant, and this map carries `-s` to `s`. -/
lemma law_shift (b0 : 0 < β) (b1 : β ≤ 1 / 20) (hς : ς = 1 ∨ ς = -1) (e1 : G (β / 2) = 1) (e0 : G β = 0)
    (L : (∃ m c, ∀ y ∈ Ioo 0 (2 * β), G y = m * (1 + ς * y) + c) ∨ ∃ A B, ∀ y ∈ Ioo 0 (2 * β), G y = A * Real.log (1 + ς * y) + B) :
    ∃ H : ℝ → ℝ, (∀ y ∈ Ioo 0 (2 * β), G y = H y) ∧ StrictAntiOn H (Icc (-β) (2 * β)) ∧ ∀ s, 0 < s → s ≤ β / 100 → ∃ lam ν h : ℝ, lam * (-s) + ν = s ∧ (∀ y ∈ Icc (-s) β, y + s ≤ lam * y + ν ∧ lam * y + ν ≤ y + 3 * s) ∧
      ∀ y ∈ Icc (-s) β, H (lam * y + ν) = H y - h := by
  have i1 : β / 2 ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith⟩
  have i2 : β ∈ Ioo 0 (2 * β) := ⟨b0, by linarith⟩
  have hς2 : ς * ς = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have lv : ∀ y ∈ Icc (-β) (2 * β), 0 < 1 + ς * y := fun y hy => by rcases hς with h | h <;> rw [h] <;> linarith [hy.1, hy.2]
  rcases L with ⟨m, c, L⟩ | ⟨A, B, L⟩
  · rw [L _ i1] at e1; rw [L _ i2] at e0
    have neg : m * ς < 0 := by
      have : m * ς * β = -2 := by linear_combination 2 * e0 - 2 * e1
      by_contra h; have := mul_nonneg (not_lt.1 h) b0.le; linarith
    refine ⟨fun y => m * (1 + ς * y) + c, L, fun x hx y hy hxy => ?_, fun s s0 s1 => ⟨1, 2 * s, -2 * (m * ς) * s, by ring, fun y hy => by constructor <;> linarith, fun y hy => by ring⟩⟩
    have := mul_lt_mul_of_neg_left hxy neg
    show m * (1 + ς * y) + c < m * (1 + ς * x) + c; linarith
  · rw [L _ i1] at e1; rw [L _ i2] at e0
    have l1 := lv _ (show β / 2 ∈ Icc (-β) (2 * β) from ⟨by linarith, by linarith⟩)
    have l2 := lv _ (show β ∈ Icc (-β) (2 * β) from ⟨by linarith, by linarith⟩)
    have sg : A * (Real.log (1 + ς * (β / 2)) - Real.log (1 + ς * β)) = 1 := by linear_combination e1 - e0
    refine ⟨fun y => A * Real.log (1 + ς * y) + B, L, fun x hx y hy hxy => ?_, fun s s0 s1 => ?_⟩
    · show A * Real.log (1 + ς * y) + B < A * Real.log (1 + ς * x) + B
      have l3 := lv x hx; have l4 := lv y hy
      rcases hς with h | h
      · rw [h] at sg l1 l2 l3 l4 ⊢
        have a1 := Real.log_lt_log l1 (show 1 + 1 * (β / 2) < 1 + 1 * β by linarith)
        have a2 := Real.log_lt_log l3 (show 1 + 1 * x < 1 + 1 * y by linarith)
        have neg : A < 0 := by by_contra h'; nlinarith [mul_nonneg (not_lt.1 h') (sub_pos.2 a1).le]
        have := mul_lt_mul_of_neg_left a2 neg; linarith
      · rw [h] at sg l1 l2 l3 l4 ⊢
        have a1 := Real.log_lt_log l2 (show 1 + -1 * β < 1 + -1 * (β / 2) by linarith)
        have a2 := Real.log_lt_log l4 (show 1 + -1 * y < 1 + -1 * x by linarith)
        have pos : 0 < A := by by_contra h'; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h')) (sub_pos.2 a1).le]
        have := mul_lt_mul_of_pos_left a2 pos; linarith
    · have q1 : 0 < 1 - ς * s := by have := lv (-s) ⟨by linarith, by linarith⟩; linarith
      have q2 : 0 < 1 + ς * s := lv s ⟨by linarith, by linarith⟩
      have q3 : 1 - ς * s ≤ 1 + 1 / 2000 := by rcases hς with h | h <;> rw [h] <;> linarith
      have q4 : 1 - 1 / 2000 ≤ 1 - ς * s := by rcases hς with h | h <;> rw [h] <;> linarith
      set lam := (1 + ς * s) / (1 - ς * s) with hlam
      have el : lam * (1 - ς * s) = 1 + ς * s := by rw [hlam]; field_simp
      have lam0 : 0 < lam := div_pos q2 q1
      have key : ∀ y, 1 + ς * (lam * y + ς * (lam - 1)) = lam * (1 + ς * y) := fun y => by linear_combination (lam - 1) * hς2
      refine ⟨lam, ς * (lam - 1), -(A * Real.log lam), ?_, fun y hy => ?_, fun y hy => ?_⟩
      · have a1 : (1 - ς * s) * (lam * -s + ς * (lam - 1) - s) = 0 := by linear_combination (-s + ς) * el + (2 * s) * hς2
        have := (mul_eq_zero.1 a1).resolve_left q1.ne'; linarith
      · have a1 : (1 - ς * s) * (lam * y + ς * (lam - 1) - y) = 2 * s * (1 + ς * y) := by linear_combination (y + ς) * el + (2 * s) * hς2
        have a2 : 19 / 20 ≤ 1 + ς * y ∧ 1 + ς * y ≤ 21 / 20 := by rcases hς with h | h <;> rw [h] <;> constructor <;> linarith [hy.1, hy.2]
        constructor
        · by_contra hc
          have : (1 - ς * s) * (lam * y + ς * (lam - 1) - y) < (1 - ς * s) * s := mul_lt_mul_of_pos_left (by linarith) q1
          nlinarith
        · by_contra hc
          have : (1 - ς * s) * (3 * s) < (1 - ς * s) * (lam * y + ς * (lam - 1) - y) := mul_lt_mul_of_pos_left (by linarith) q1
          nlinarith
      · show A * Real.log (1 + ς * (lam * y + ς * (lam - 1))) + B = A * Real.log (1 + ς * y) + B - -(A * Real.log lam)
        rw [key, Real.log_mul lam0.ne' (lv y ⟨by linarith [hy.1], by linarith [hy.2]⟩).ne']; ring

/-- Step 4: the strand would have to go on beyond the fold as the law does. -/
theorem Fold.false (W : Fold β ς gn M U) : False := by
  have b0 := W.β0; have b1 := W.β1
  obtain ⟨G, hG⟩ := W.limit
  have i1 : β / 2 ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith⟩
  have i2 : β ∈ Ioo 0 (2 * β) := ⟨b0, by linarith⟩
  have e1 : G (β / 2) = 1 := tendsto_nhds_unique (hG _ i1) (tendsto_const_nhds.congr' (W.pos.mono fun n M0 => (W.one M0).symm))
  have e0 : G β = 0 := tendsto_nhds_unique (hG _ i2) (tendsto_const_nhds.congr fun n => (Fold.zero n).symm)
  obtain ⟨H, GH, sH, hS⟩ := law_shift b0 b1 W.hς e1 e0 (W.law hG)
  have sG : StrictAntiOn G (Ioo 0 (2 * β)) := fun x hx y hy h => by
    rw [GH x hx, GH y hy]; exact sH ⟨by linarith [hx.1], hx.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩ h
  -- what happens at `-s`
  have key : ∀ s σ κ : ℝ, 0 < s → s ≤ β / 100 → (σ = 1 ∨ σ = -1) → 0 < κ → (∃ δ > 0, ∀ᶠ n in U, ∀ y ∈ Icc (-β) (2 * β), |y - -s| < δ → 2 * κ ≤ σ * (Fo β gn M n y - H (-s))) → False := by
    rintro s σ κ s0 s1 hσ κ0 ⟨δ₁, d1, h1⟩
    obtain ⟨lam, ν, h, S1, S2, S3⟩ := hS s s0 s1
    have mb : β / 4 ∈ Icc (-s) β := ⟨by linarith, by linarith⟩
    have md : β / 2 + s ∈ Icc (-s) β := ⟨by linarith, by linarith⟩
    have ms : -s ∈ Icc (-s) β := ⟨le_rfl, by linarith⟩
    obtain ⟨a1, a2⟩ := S2 _ mb
    obtain ⟨c1, c2⟩ := S2 _ md
    have Hs := S3 _ ms; rw [S1] at Hs
    have Hb := S3 _ mb
    have Hd := S3 _ md
    have flag : 2 * (lam * (β / 4) + ν) - (lam * (β / 2 + s) + ν) = s := by linear_combination S1
    set a := lam * (β / 4) + ν with ha
    set c := lam * (β / 2 + s) + ν with hc
    have Ib : β / 4 ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith⟩
    have Id : β / 2 + s ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith⟩
    have Ia : a ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith⟩
    have Ic : c ∈ Ioo 0 (2 * β) := ⟨by linarith, by linarith⟩
    have Is : s ∈ Ioo 0 (2 * β) := ⟨s0, by linarith⟩
    have h0 : 0 < h := by have := sH (a := -s) (b := s) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith); linarith
    have u1 : uIcc a (β / 4) = Icc (β / 4) a := uIcc_of_ge (by linarith)
    have u2 : uIcc c (β / 2 + s) = Icc (β / 2 + s) c := uIcc_of_ge (by linarith)
    have w1 : Icc (β / 4) a ⊆ Ioo 0 (2 * β) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have w2 : Icc (β / 2 + s) c ⊆ Ioo 0 (2 * β) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have sub : Ioo 0 (2 * β) ⊆ Icc (-β) (2 * β) := fun y hy => ⟨by linarith [hy.1], hy.2.le⟩
    have Eb : G a + h = G (β / 4) := by rw [GH _ Ia, GH _ Ib, Hb]; ring
    have Ed : G c + h = G (β / 2 + s) := by rw [GH _ Ic, GH _ Id, Hd]; ring
    have lt : ∀ {q : ℝ}, q ∈ Ioo 0 (2 * β) → ∀ ε > 0, ∀ᶠ n in U, Fo β gn M n q < G q + ε := fun hq ε hε => (hG _ hq).eventually_lt_const (by linarith)
    have gt : ∀ {q : ℝ}, q ∈ Ioo 0 (2 * β) → ∀ ε > 0, ∀ᶠ n in U, G q - ε < Fo β gn M n q := fun hq ε hε => (hG _ hq).eventually_const_lt (by linarith)
    have sp : ∀ {q : ℝ} {J : Set ℝ}, q ∈ Ioo 0 (2 * β) → J ⊆ Ioo 0 (2 * β) → ∀ δ > 0, ∃ δ' > 0, ∀ᶠ n in U, ∀ y ∈ J, |Fo β gn M n y - G q| < δ' → |y - q| < δ := fun hq hJ δ hδ => by
      obtain ⟨δ', d', h'⟩ := W.sep hG sG hq hδ
      exact ⟨δ', d', h'.mono fun n hn y hy => hn y (hJ hy)⟩
    obtain ⟨δ₂, d2, -, h2⟩ := W.near hG Is (show 0 < κ / 2 by linarith)
    have m1 := min_le_left (κ / 2) (min δ₁ δ₂); have m2 := min_le_right (κ / 2) (min δ₁ δ₂); have m3 := min_le_left δ₁ δ₂; have m4 := min_le_right δ₁ δ₂
    have := transport (l := (U : Filter ℕ)) (p := 1) (ς := ς) (gn := gn) (M := M) (b := fun n => gn n β) (R := Icc (-β) (2 * β)) (a := a) (b₁ := β / 4) (c := c) (d := β / 2 + s) (a' := a) (b' := β / 4) (c' := c) (d' := β / 2 + s)
      (α := G a) (γ := G c) (h := h) (q := H s + σ * κ) (σ := σ) (δ := min (κ / 2) (min δ₁ δ₂)) (gb (by norm_num) W.lev) W.cont W.hM (by rw [u1]; exact w1.trans sub) (by rw [u2]; exact w2.trans sub)
      (by rw [u1, u2]; intro x hx y hy z hz; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]) h0 hσ (lt_min (by linarith) (lt_min d1 d2)) (lt Ia) (by rw [Eb]; exact gt Ib) (lt Ic) (by rw [Ed]; exact gt Id)
      (by rw [u1]; exact sp Ia w1) (by rw [u1, Eb]; exact sp Ib w1) (by rw [u2]; exact sp Ic w2) (by rw [u2, Ed]; exact sp Id w2)
      (by
        filter_upwards [h2] with n hn y hy hyv
        rw [flag] at hyv
        have b := (hn y (by linarith)).2
        rw [GH s Is, abs_lt] at b
        change σ * (Fo β gn M n y - (H s + σ * κ)) ≤ _
        rcases hσ with h | h <;> rw [h] <;> linarith [b.1, b.2])
      (by
        filter_upwards [h1] with n hn y hy hyv
        rw [show 2 * (β / 4) - (β / 2 + s) = -s by ring] at hyv
        have b := hn y hy (by linarith)
        change _ ≤ σ * (Fo β gn M n y - (H s + σ * κ + h))
        rw [show H (-s) = H s + h by linarith] at b
        rcases hσ with h | h <;> rw [h] at b ⊢ <;> linarith)
    obtain ⟨n, hn⟩ := this.exists
    exact W.no n hn
  -- two places beyond the fold
  have v := sH (a := -(β / 100)) (b := -(β / 300)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  set v₀ := (H (-(β / 100)) + H (-(β / 300))) / 2 with hv
  rcases U.em (fun n => v₀ ≤ Fo β gn M n (-(β / 200))) with h | h
  · refine key (β / 300) 1 ((v₀ - H (-(β / 300))) / 2) (by linarith) (by linarith) (Or.inl rfl) (by linarith) ⟨β / 600, by linarith, ?_⟩
    filter_upwards [h, W.pos] with n hn M0 y hy hyv
    rw [abs_lt] at hyv
    have := W.le' M0 (x := -(β / 200)) (y := y) (by linarith) (by linarith) (by linarith); linarith
  · refine key (β / 100) (-1) ((H (-(β / 100)) - v₀) / 2) (by linarith) (by linarith) (Or.inr rfl) (by linarith) ⟨β / 200, by linarith, ?_⟩
    filter_upwards [h, W.pos] with n hn M0 y hy hyv
    rw [abs_lt] at hyv
    have := W.le' M0 (x := y) (y := -(β / 200)) hy.1 (by linarith) (by linarith)
    have hn := not_le.1 hn
    linarith
end fold

/-- Theorem C in the coordinate `y`, level `1 + ςy`: `ς = 1` outwards, `ς = -1` inwards. -/
theorem fold {β ς : ℝ} (b0 : 0 < β) (b1 : β ≤ 1 / 20) (hς : ς = 1 ∨ ς = -1) : ∃ A₀ : ℝ, ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-β) (2 * β)) → MonotoneOn g (Icc (-β) 0) → AntitoneOn g (Icc 0 (2 * β)) →
    A₀ ≤ g (β / 2) - g β → AS 1 ς g (Icc (-β) (2 * β)) := by
  by_contra hc
  push Not at hc
  choose g h1 h2 h3 h4 h5 using fun n : ℕ => hc n
  exact Fold.false (gn := g) (M := fun n => g n (β / 2) - g n β) (U := hyperfilter ℕ) ⟨b0, b1, hς, h1, h2, h3, fun n => rfl, (tendsto_atTop_mono h4 tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop, h5⟩

/-- **Theorem C of the paper**, outside. For `0 < β ≤ 1/20` there is `A₀(β)` such that: if `f` is continuous on `[1 - β, 1 + 2β]`, nondecreasing on `[1 - β, 1]` and nonincreasing on `[1, 1 + 2β]`, and makes at least `A₀` turns between the levels
`1 + β/2` and `1 + β`, then the arc `√x e^{2πi f(x)}` contains the four vertices of a square. -/
theorem theorem3 {β : ℝ} (b0 : 0 < β) (b1 : β ≤ 1 / 20) : ∃ A₀ : ℝ, ∀ f : ℝ → ℝ, ContinuousOn f (Icc (1 - β) (1 + 2 * β)) → MonotoneOn f (Icc (1 - β) 1) → AntitoneOn f (Icc 1 (1 + 2 * β)) →
    A₀ ≤ f (1 + β / 2) - f (1 + β) → HasSq f (Icc (1 - β) (1 + 2 * β)) := by
  obtain ⟨A₀, H⟩ := fold b0 b1 (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  refine ⟨A₀, fun f cf uf df h => ?_⟩
  have := H (fun y => f (1 + y)) (cf.comp (by fun_prop) fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) (fun x hx y hy hxy => uf ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith))
    (fun x hx y hy hxy => df ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)) h
  exact this.coil fun y hy => by rw [one_mul]; exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩

/-- **Theorem C with inside and outside exchanged**: `[1 - 2β, 1 + β]`, the turns between the levels `1 - β` and `1 - β/2`. -/
theorem theorem3_inside {β : ℝ} (b0 : 0 < β) (b1 : β ≤ 1 / 20) : ∃ A₀ : ℝ, ∀ f : ℝ → ℝ, ContinuousOn f (Icc (1 - 2 * β) (1 + β)) → MonotoneOn f (Icc (1 - 2 * β) 1) → AntitoneOn f (Icc 1 (1 + β)) →
    A₀ ≤ f (1 - β / 2) - f (1 - β) → HasSq f (Icc (1 - 2 * β) (1 + β)) := by
  obtain ⟨A₀, H⟩ := fold b0 b1 (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  refine ⟨A₀, fun f cf uf df h => ?_⟩
  have := H (fun y => f (1 - y)) (cf.comp (by fun_prop) fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩) (fun x hx y hy hxy => df ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith))
    (fun x hx y hy hxy => uf ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)) h
  exact this.coil fun y hy => by rw [show 1 + -1 * y = 1 - y by ring]; exact ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, rfl⟩

lemma HasSq.neg {S : Set ℝ} (h : HasSq (fun x => -f x) S) : HasSq f S := hasSq_iff.2 (AS.neg (hasSq_iff.1 h))

/-- **Theorem C for `-f`**, outside and inside: `f` falls up to the level `1` and rises after it. -/
theorem theorem3_neg {β : ℝ} (b0 : 0 < β) (b1 : β ≤ 1 / 20) : ∃ A₀ : ℝ, ∀ f : ℝ → ℝ,
    (ContinuousOn f (Icc (1 - β) (1 + 2 * β)) → AntitoneOn f (Icc (1 - β) 1) → MonotoneOn f (Icc 1 (1 + 2 * β)) → A₀ ≤ f (1 + β) - f (1 + β / 2) → HasSq f (Icc (1 - β) (1 + 2 * β))) ∧
    (ContinuousOn f (Icc (1 - 2 * β) (1 + β)) → AntitoneOn f (Icc (1 - 2 * β) 1) → MonotoneOn f (Icc 1 (1 + β)) → A₀ ≤ f (1 - β) - f (1 - β / 2) → HasSq f (Icc (1 - 2 * β) (1 + β))) := by
  obtain ⟨A, HA⟩ := theorem3 b0 b1
  obtain ⟨B, HB⟩ := theorem3_inside b0 b1
  exact ⟨max A B, fun f => ⟨fun c u d h => HasSq.neg (HA _ c.neg u.neg d.neg (by linarith [le_max_left A B])), fun c u d h => HasSq.neg (HB _ c.neg u.neg d.neg (by linarith [le_max_right A B]))⟩⟩

#print axioms ranges
#print axioms lemma3
#print axioms theorem3
#print axioms theorem3_inside
#print axioms theorem3_neg

end Gap.ParW643
