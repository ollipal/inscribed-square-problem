import Mathlib
import Gap.ParW267
import Gap.Round41
import Gap.Round42

/-
# ParW303: two thin rings about one centre (SIMIL Theorem 1; referee RSIM)

Everything is unconditional: no action, no degree, no Whyburn lemma, no embeddedness.

PART A (`ring_step`). The one-step lemma for CONTINUA. `x = |z − c|²` is the depth. Three continua on `J` in the rings `I₁, I₂, I₃` with
angular extent `≥ 2πn`, and a continuum on `J` that crosses the ring `[l₀, u₀] ⊇ I₁ − I₂ + I₃` with extent `≤ 2π(n − 2)`: then `J` has an inscribed
square (side `> 0`) with corner `k` in ring `k`. Loss 2 turns (the note: 3). Proof: cube partition theorem (`Gap.Round42.cubePartition`) in the
`ring_step_four`: the same for four curves and four centres.
four variables (direction of `d`, `x₁, x₂, x₃`), with the planar crossing theorem on each pair of opposite faces.

PART B (`iteration`). Purely numerical: the rings `K_{j+1} = 2K_j − (second corner)`, relative widths bounded, `(*)` at every step.

PART C (`two_rings`). The conclusion for a closed curve, with `N` = number of arcs of diameter `≤ r₀/8` covering it (`exists_cover`: `N` exists). `two_rings_nu`: any strict bound `ν` for the turns in the outer annulus.

PART D. `two_rings_sharp` (RSIM's hypotheses, no `y ≤ 10ξ`) and `simil_one` (the note's constants).
-/

namespace Gap.ParW303

open Set Filter Topology Complex

/-!
# ParW303: four spiral arcs in annuli, and two annuli on a closed curve

Paper: "How winding forces an inscribed square", Lemma 8 and Theorem C.

* Part A, **`ring_step_four`** (contains Lemma 8): four compact connected sets in annuli, given in polar coordinates `(θ, |z|²)` with a lifted angle. Three of them turn at least `n` times; the fourth one crosses its annulus and turns at most `n − 2` times. Then there is a square with one vertex on each. `ring_step` is the case of one curve and one centre.
* Part B, `iteration`: the arithmetic of the widths and turns when the lemma is applied again and again.
* Part C: closed curves. `Rich γ c l u n`: an arc of the curve in the annulus `l ≤ |z - c|² ≤ u` makes at least `n` turns. `Cover γ δ N`: the curve is the union of `N` arcs of diameter `≤ δ`. `SquareFree γ r₀`: no square of diameter `< r₀`.
* Part D, **`two_rings_sharp`** (a version of Theorem C): a closed curve without small squares cannot have arcs with many turns in two annuli whose widths are small against their distance; the condition on the widths and the bound for the turns are explicit.
-/

section Ring

/-- Polar coordinates with the depth `x = |z|²`: `(θ, x) ↦ √x e^{iθ}`, `θ ∈ ℝ` on the covering. -/
noncomputable def dp (q : ℝ × ℝ) : ℂ := √q.2 * exp (q.1 * I)

/-- The four depths; the free corner has index `0` and depth `x₁ − x₂ + x₃` (flag identity). -/
def X (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1 - x 2 + x 3, x 1, x 2, x 3]

/-- the condition on the four depths. -/
def Good (x : Fin 4 → ℝ) : Prop := 0 < x 1 - x 2 + x 3 ∧ (x 1 - x 3) ^ 2 < 4 * (x 1 - x 2 + x 3) * x 2

noncomputable def RR (x : Fin 4 → ℝ) : ℝ := (4 * (x 1 - x 2 + x 3) * x 2 - (x 1 - x 3) ^ 2) / 4
/-- `|d|²`. -/
noncomputable def DD (x : Fin 4 → ℝ) : ℝ := ((x 1 + x 3) / 2 + √(RR x)) / 2
/-- `m/d`. -/
noncomputable def qq (x : Fin 4 → ℝ) : ℂ := (((x 1 - 2 * x 2 + x 3) / 4 / DD x : ℝ) : ℂ) + (((x 1 - x 3) / 4 / DD x : ℝ) : ℂ) * I
/-- `(m + iᵏd)/(iᵏd)`. -/
noncomputable def uu (k : Fin 4) (x : Fin 4 → ℝ) : ℂ := 1 + (-I) ^ (k : ℕ) * qq x
/-- The lifted angle of corner `k`; `x 0` is the direction of `d`. -/
noncomputable def th (k : Fin 4) (x : Fin 4 → ℝ) : ℝ := x 0 + k * (Real.pi / 2) + arg (uu k x)

variable {x : Fin 4 → ℝ}

lemma Good.x2 (h : Good x) : 0 < x 2 := by
  obtain ⟨h1, h2⟩ := h
  by_contra h3
  nlinarith [sq_nonneg (x 1 - x 3), mul_nonneg h1.le (neg_nonneg.2 (not_lt.1 h3))]

lemma Good.RR_pos (h : Good x) : 0 < RR x := by unfold RR; linarith [h.2]

lemma Good.DD_pos (h : Good x) : 0 < DD x := by
  have := Real.sqrt_pos.2 h.RR_pos
  have h1 := h.1; have h2 := h.x2
  unfold DD; linarith

/-- `D² − S D + |p|² = 0`, `S = (x₁ + x₃)/2`. -/
lemma Good.quad (h : Good x) : DD x ^ 2 - (x 1 + x 3) / 2 * DD x + (((x 1 - 2 * x 2 + x 3) / 4) ^ 2 + ((x 1 - x 3) / 4) ^ 2) = 0 := by
  have hs := Real.sq_sqrt h.RR_pos.le
  have : √(RR x) ^ 2 = (4 * (x 1 - x 2 + x 3) * x 2 - (x 1 - x 3) ^ 2) / 4 := hs
  unfold DD; linear_combination (1 / 4) * this

lemma Good.qq_lt (h : Good x) : normSq (qq x) < 1 := by
  have hD := h.DD_pos
  have hq := h.quad
  have hr := Real.sqrt_pos.2 h.RR_pos
  have e : normSq (qq x) = (((x 1 - 2 * x 2 + x 3) / 4) ^ 2 + ((x 1 - x 3) / 4) ^ 2) / DD x ^ 2 := by
    rw [qq, normSq_add_mul_I]; field_simp
  rw [e, div_lt_one (by positivity)]
  have : (x 1 + x 3) / 2 < 2 * DD x := by unfold DD; linarith
  nlinarith

lemma normSq_uu (k : Fin 4) (h : Good x) : DD x * normSq (uu k x) = X x k := by
  have hD := h.DD_pos.ne'
  have hq := h.quad
  have key : DD x * (1 + normSq (qq x)) = (x 1 + x 3) / 2 := by
    rw [qq, normSq_add_mul_I]; field_simp; linear_combination 32 * hq
  have hre : DD x * (qq x).re = (x 1 - 2 * x 2 + x 3) / 4 := by simp [qq]; field_simp
  have him : DD x * (qq x).im = (x 1 - x 3) / 4 := by simp [qq]; field_simp
  have e : ∀ v : ℂ, normSq v = v.re ^ 2 + v.im ^ 2 := fun v => by rw [normSq_apply]; ring
  rw [e] at key
  fin_cases k <;> simp [uu, X, e, pow_succ]
  · linear_combination key + 2 * hre
  · linear_combination key + 2 * him
  · linear_combination key - 2 * hre
  · linear_combination key - 2 * him

lemma Good.re_uu (h : Good x) (k : Fin 4) : 0 < (uu k x).re := by
  have h1 : ‖(-I) ^ (k : ℕ) * qq x‖ < 1 := by
    rw [norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul]
    have := h.qq_lt
    rw [normSq_eq_norm_sq] at this
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 this
  have h2 := (abs_le.1 (abs_re_le_norm ((-I) ^ (k : ℕ) * qq x))).1
  simp only [uu, add_re, one_re]; linarith

lemma Good.arg_uu (h : Good x) (k : Fin 4) : |arg (uu k x)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (h.re_uu k))

lemma exp_quarter (k : ℕ) : exp (((k * (Real.pi / 2) : ℝ) : ℂ) * I) = I ^ k := by
  rw [show ((k * (Real.pi / 2) : ℝ) : ℂ) * I = k * (Real.pi / 2 * I) by push_cast; ring, Complex.exp_nat_mul, exp_pi_div_two_mul_I]

/-- The corners in polar coordinates: `m + iᵏd` with `d = √D e^{iψ}`, `m = q d`; turns by multiples of `2π` allowed. -/
lemma dp_th (h : Good x) (k : Fin 4) (j : ℤ) :
    dp (th k x - j * (2 * Real.pi), X x k) = qq x * (√(DD x) * exp (x 0 * I)) + I ^ (k : ℕ) * (√(DD x) * exp (x 0 * I)) := by
  have h1 : √(X x k) = √(DD x) * ‖uu k x‖ := by
    rw [← normSq_uu k h, Real.sqrt_mul h.DD_pos.le, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : exp (((th k x - j * (2 * Real.pi) : ℝ) : ℂ) * I) = exp (x 0 * I) * I ^ (k : ℕ) * exp (arg (uu k x) * I) := by
    rw [← exp_quarter, ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-j, by simp only [th]; push_cast; ring⟩
  have h3 := norm_mul_exp_arg_mul_I (uu k x)
  have h4 : I ^ (k : ℕ) * (-I) ^ (k : ℕ) = 1 := by rw [← mul_pow]; simp
  rw [dp, h1, h2]
  calc _ = √(DD x) * exp (x 0 * I) * I ^ (k : ℕ) * (‖uu k x‖ * exp (arg (uu k x) * I)) := by push_cast; ring
    _ = _ := by rw [h3, uu]; linear_combination (√(DD x) * exp (x 0 * I) * qq x) * h4

lemma continuous_DD : Continuous DD := by unfold DD RR; fun_prop

lemma continuousOn_th {B : Set (Fin 4 → ℝ)} (hB : ∀ x ∈ B, Good x) (k : Fin 4) : ContinuousOn (th k) B := by
  have hD : ∀ x ∈ B, DD x ≠ 0 := fun x hx => (hB x hx).DD_pos.ne'
  have cD := continuous_DD.continuousOn (s := B)
  have hq : ContinuousOn qq B := by
    unfold qq
    refine ContinuousOn.add ?_ (ContinuousOn.mul ?_ continuousOn_const)
    · exact continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) cD hD)
    · exact continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) cD hD)
  have hu : ContinuousOn (uu k) B := by unfold uu; exact continuousOn_const.add (continuousOn_const.mul hq)
  unfold th
  refine ContinuousOn.add (by fun_prop) fun x hx => ?_
  exact (continuousAt_arg (Or.inl ((hB x hx).re_uu k))).comp_continuousWithinAt (hu x hx)

/-- A continuum in the ring of depths `[l, u]` about `c`, lifted to the covering, that lies on `J`. -/
structure Lifted (J : Set ℂ) (c : ℂ) (l u : ℝ) (C : Set (ℝ × ℝ)) : Prop where
  cpt : IsCompact C
  conn : IsConnected C
  dep : ∀ q ∈ C, q.2 ∈ Icc l u
  on : ∀ q ∈ C, c + dp q ∈ J

/-- **The ring lemma for four curves and four centres** (XX). As `ring_step` below, but the strand of
corner `k` lies on its own set `J k`, in a ring about its own centre `c k`. If `c k = C + iᵏv` and `d + v ≠ 0`, the four points are the corners of a square. -/
theorem ring_step_four {J : Fin 4 → Set ℂ} {c : Fin 4 → ℂ} {l u : Fin 4 → ℝ} {C : Fin 4 → Set (ℝ × ℝ)} {n : ℝ} (hC : ∀ k, Lifted (J k) (c k) (l k) (u k) (C k))
    (hrich : ∀ k, k ≠ 0 → ∃ p ∈ C k, ∃ q ∈ C k, 2 * Real.pi * n ≤ q.1 - p.1)
    (hl : ∃ p ∈ C 0, p.2 = l 0) (hu : ∃ p ∈ C 0, p.2 = u 0)
    (hpoor : ∀ p ∈ C 0, ∀ q ∈ C 0, q.1 - p.1 ≤ 2 * Real.pi * (n - 2))
    (h0 : l 0 ≤ l 1 - u 2 + l 3) (h0' : u 1 - l 2 + u 3 ≤ u 0)
    (hgood : ∀ x : Fin 4 → ℝ, (∀ k, k ≠ 0 → x k ∈ Icc (l k) (u k)) → Good x) :
    ∃ m d : ℂ, d ≠ 0 ∧ ∀ k : Fin 4, c k + (m + I ^ (k : ℕ) * d) ∈ J k ∧ ‖m + I ^ (k : ℕ) * d‖ ^ 2 ∈ Icc (l k) (u k) := by
  have hpi := Real.pi_pos
  -- extreme angles
  have hmin : ∀ k, ∃ p ∈ C k, ∀ q ∈ C k, p.1 ≤ q.1 := fun k =>
    (hC k).cpt.exists_isMinOn (hC k).conn.nonempty continuous_fst.continuousOn
  have hmax : ∀ k, ∃ p ∈ C k, ∀ q ∈ C k, q.1 ≤ p.1 := fun k =>
    (hC k).cpt.exists_isMaxOn (hC k).conn.nonempty continuous_fst.continuousOn
  choose p hp hp' using hmin
  choose q hq hq' using hmax
  have hext : ∀ k, k ≠ 0 → 2 * Real.pi * n ≤ (q k).1 - (p k).1 := fun k hk => by
    obtain ⟨a, ha, b, hb, h⟩ := hrich k hk
    linarith [hp' k a ha, hq' k b hb]
  have hext0 := hpoor _ (hp 0) _ (hq 0)
  have hpq0 := hp' 0 _ (hq 0)
  have hlu : ∀ k, l k ≤ u k := fun k => ((hC k).dep _ (hp k)).1.trans ((hC k).dep _ (hp k)).2
  -- the range of the direction `ψ`
  set ψ₀ := (p 0).1 - Real.pi / 2 with hψ₀
  set ψ₁ := (q 0).1 + Real.pi / 2 with hψ₁
  -- the turns that put the three strands over the needed angles
  have hj : ∀ k : Fin 4, ∃ j : ℤ, (p k).1 + j * (2 * Real.pi) ≤ ψ₀ + k * (Real.pi / 2) - Real.pi / 2 ∧
      ψ₀ + k * (Real.pi / 2) - Real.pi / 2 < (p k).1 + j * (2 * Real.pi) + 2 * Real.pi := fun k => by
    have h2 : 0 < 2 * Real.pi := by positivity
    refine ⟨⌊(ψ₀ + k * (Real.pi / 2) - Real.pi / 2 - (p k).1) / (2 * Real.pi)⌋, ?_, ?_⟩
    · have := (le_div_iff₀ h2).1 (Int.floor_le ((ψ₀ + k * (Real.pi / 2) - Real.pi / 2 - (p k).1) / (2 * Real.pi)))
      linarith
    · have := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one ((ψ₀ + k * (Real.pi / 2) - Real.pi / 2 - (p k).1) / (2 * Real.pi)))
      linarith
  choose j hj1 hj2 using hj
  let lo : Fin 4 → ℝ := ![ψ₀, l 1, l 2, l 3]
  let hi : Fin 4 → ℝ := ![ψ₁, u 1, u 2, u 3]
  have hlh : lo ≤ hi := by
    intro i
    fin_cases i
    · show ψ₀ ≤ ψ₁; linarith
    · exact hlu 1
    · exact hlu 2
    · exact hlu 3
  have hb0 : ∀ x ∈ Icc lo hi, x 0 ∈ Icc ψ₀ ψ₁ := fun x hx => ⟨hx.1 0, hx.2 0⟩
  have hb1 : ∀ x ∈ Icc lo hi, x 1 ∈ Icc (l 1) (u 1) := fun x hx => ⟨hx.1 1, hx.2 1⟩
  have hb2 : ∀ x ∈ Icc lo hi, x 2 ∈ Icc (l 2) (u 2) := fun x hx => ⟨hx.1 2, hx.2 2⟩
  have hb3 : ∀ x ∈ Icc lo hi, x 3 ∈ Icc (l 3) (u 3) := fun x hx => ⟨hx.1 3, hx.2 3⟩
  have hG : ∀ x ∈ Icc lo hi, Good x := fun x hx => hgood x fun k hk => by
    fin_cases k
    exacts [absurd rfl hk, hb1 x hx, hb2 x hx, hb3 x hx]
  have hX : ∀ x ∈ Icc lo hi, ∀ k, X x k ∈ Icc (l k) (u k) := fun x hx k => by
    have a1 := hb1 x hx; have a2 := hb2 x hx; have a3 := hb3 x hx
    fin_cases k
    · exact ⟨by simp only [X]; show l 0 ≤ x 1 - x 2 + x 3; linarith [a1.1, a2.2, a3.1],
        by simp only [X]; show x 1 - x 2 + x 3 ≤ u 0; linarith [a1.2, a2.1, a3.2]⟩
    exacts [a1, a2, a3]
  have hth : ∀ x ∈ Icc lo hi, ∀ k : Fin 4, x 0 + k * (Real.pi / 2) - Real.pi / 2 < th k x ∧ th k x < x 0 + k * (Real.pi / 2) + Real.pi / 2 :=
    fun x hx k => by
      have := abs_lt.1 ((hG x hx).arg_uu k)
      constructor <;> simp only [th] <;> linarith [this.1, this.2]
  -- the lifted corners; for `k = 0` no turn is needed
  let L : Fin 4 → (Fin 4 → ℝ) → ℝ × ℝ := fun k x => (th k x - ((if k = 0 then 0 else j k : ℤ) : ℝ) * (2 * Real.pi), X x k)
  have hXc : ∀ k, Continuous fun x : Fin 4 → ℝ => X x k := fun k => by
    fin_cases k <;> simp only [X] <;> [exact ((continuous_apply 1).sub (continuous_apply 2)).add (continuous_apply 3); exact continuous_apply 1; exact continuous_apply 2; exact continuous_apply 3]
  have hL : ∀ k, ContinuousOn (L k) (Icc lo hi) := fun k =>
    ((continuousOn_th hG k).sub continuousOn_const).prodMk (hXc k).continuousOn
  obtain ⟨x, hx, hxZ⟩ := Gap.Round42.cubePartition 4 lo hi hlh (fun k => Icc lo hi ∩ L k ⁻¹' C k)
    (fun k => (hL k).preimage_isClosed_of_isClosed isClosed_Icc (hC k).cpt.isClosed) (by
    intro i K hKQ hK hKl hKr
    obtain ⟨a, haK, ha⟩ := hKl
    obtain ⟨b, hbK, hb⟩ := hKr
    have ha' : a i = lo i := ha
    have hb' : b i = hi i := hb
    by_cases hi0 : i = 0
    · subst hi0
      -- the free corner turns past the poor continuum `C 0`
      have ha0 : a 0 = ψ₀ := ha'
      have hb0' : b 0 = ψ₁ := hb'
      have hsw : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ) := continuous_swap
      obtain ⟨-, ⟨x, hxK, rfl⟩, ⟨v, hv, hvx⟩⟩ := Gap.Round41.crossing (a₁ := l 0) (b₁ := u 0) (c₂ := (p 0).1) (d₂ := (q 0).1)
        (C := Prod.swap '' C 0) (K := (fun x => (L 0 x).swap) '' K)
        (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(hC 0).dep v hv, hp' 0 v hv, hq' 0 v hv⟩)
        ((hC 0).cpt.image hsw) ((hC 0).conn.image _ hsw.continuousOn)
        (by obtain ⟨v, hv, h⟩ := hl; exact ⟨_, mem_image_of_mem _ hv, h⟩)
        (by obtain ⟨v, hv, h⟩ := hu; exact ⟨_, mem_image_of_mem _ hv, h⟩)
        (by rintro _ ⟨x, hxK, rfl⟩; exact hX x (hKQ hxK) 0)
        (hK.image _ (hsw.comp_continuousOn ((hL 0).mono hKQ)))
        ⟨_, mem_image_of_mem _ haK, by
          have := (hth a (hKQ haK) 0).2
          simp only [L, Prod.swap, ite_true, Int.cast_zero, zero_mul, sub_zero]
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, ha0] at this
          linarith⟩
        ⟨_, mem_image_of_mem _ hbK, by
          have := (hth b (hKQ hbK) 0).1
          simp only [L, Prod.swap, ite_true, Int.cast_zero, zero_mul, sub_zero]
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, hb0'] at this
          linarith⟩
      refine ⟨x, hxK, hKQ hxK, ?_⟩
      have := Prod.swap_injective hvx
      show L 0 x ∈ C 0
      rw [← this]; exact hv
    · -- corner `i` crosses its rich strand
      have hext' := hext i hi0
      have hai : X a i = l i ∧ X b i = u i := by
        fin_cases i
        exacts [absurd rfl hi0, ⟨ha', hb'⟩, ⟨ha', hb'⟩, ⟨ha', hb'⟩]
      obtain ⟨-, ⟨x, hxK, rfl⟩, hxC⟩ := Gap.Round41.crossing (a₁ := (p i).1) (b₁ := (q i).1) (c₂ := l i) (d₂ := u i)
        (C := C i) (K := L i '' K)
        (fun v hv => ⟨⟨hp' i v hv, hq' i v hv⟩, (hC i).dep v hv⟩) (hC i).cpt (hC i).conn ⟨_, hp i, rfl⟩ ⟨_, hq i, rfl⟩
        (by
          rintro _ ⟨x, hxK, rfl⟩
          have h1 := hth x (hKQ hxK) i
          have h2 := hb0 x (hKQ hxK)
          have h3 := hj1 i; have h4 := hj2 i
          simp only [L, hi0, ite_false]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
        (hK.image _ ((hL i).mono hKQ))
        ⟨_, mem_image_of_mem _ haK, hai.1.le⟩ ⟨_, mem_image_of_mem _ hbK, hai.2.ge⟩
      exact ⟨x, hxK, hKQ hxK, hxC⟩)
  have hGx := hG x hx
  refine ⟨qq x * (√(DD x) * exp (x 0 * I)), √(DD x) * exp (x 0 * I), ?_, fun k => ?_⟩
  · exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 hGx.DD_pos).ne') (Complex.exp_ne_zero _)
  · have h1 : L k x ∈ C k := (hxZ k).2
    have h2 := (hC k).on _ h1
    have h3 := dp_th hGx k (if k = 0 then 0 else j k)
    have h4 := hX x hx k
    refine ⟨by rw [← h3]; exact h2, ?_⟩
    rw [← h3, dp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    · exact h4
    · rw [← normSq_uu k hGx]; exact mul_nonneg hGx.DD_pos.le (normSq_nonneg _)

/-- **The ring lemma for compact connected sets on one curve.** `C 1, C 2, C 3` lie on `J` in the rings of depths `[l k, u k]` about `c`
and have angular extent `≥ 2πn`; `(*)` holds for all depths in these rings; `[l 0, u 0] ⊇ I₁ − I₂ + I₃`. A continuum `C 0` on `J`
in the ring `[l 0, u 0]` that joins its two boundary circles and has angular extent `≤ 2π(n − 2)` forces an inscribed square `c + m + iᵏd`,
`d ≠ 0`, with corner `k` in ring `k`. No embeddedness, no slope, no closed enlargement of the rings. -/
theorem ring_step {J : Set ℂ} {c : ℂ} {l u : Fin 4 → ℝ} {C : Fin 4 → Set (ℝ × ℝ)} {n : ℝ} (hC : ∀ k, Lifted J c (l k) (u k) (C k))
    (hrich : ∀ k, k ≠ 0 → ∃ p ∈ C k, ∃ q ∈ C k, 2 * Real.pi * n ≤ q.1 - p.1)
    (hl : ∃ p ∈ C 0, p.2 = l 0) (hu : ∃ p ∈ C 0, p.2 = u 0)
    (hpoor : ∀ p ∈ C 0, ∀ q ∈ C 0, q.1 - p.1 ≤ 2 * Real.pi * (n - 2))
    (h0 : l 0 ≤ l 1 - u 2 + l 3) (h0' : u 1 - l 2 + u 3 ≤ u 0)
    (hgood : ∀ x : Fin 4 → ℝ, (∀ k, k ≠ 0 → x k ∈ Icc (l k) (u k)) → Good x) :
    ∃ m d : ℂ, d ≠ 0 ∧ ∀ k : Fin 4, c + (m + I ^ (k : ℕ) * d) ∈ J ∧ ‖m + I ^ (k : ℕ) * d‖ ^ 2 ∈ Icc (l k) (u k) :=
  ring_step_four (J := fun _ => J) (c := fun _ => c) hC hrich hl hu hpoor h0 h0' hgood

end Ring

/-! ## The arithmetic of the iteration -/

section Arith

/-- State of the iteration after `k` steps: rings `[a j, b j]`, reference depths `P j`, `Δ = y − ξ`. -/
structure Rings (ξ y ℓ₁ ℓ₂ lam mu : ℝ) (k : ℕ) (a b P : ℕ → ℝ) : Prop where
  a0 : a 0 = y
  b0 : b 0 = y + ℓ₁
  P0 : P 0 = y
  aP : ∀ j ≤ k, a j ≤ P j
  Pb : ∀ j ≤ k, P j ≤ b j
  ya : ∀ j ≤ k, y ≤ a j
  /-- the reference depth almost doubles -/
  grow : ∀ j ≤ k, (2 - 4 * mu) ^ j * (y - ξ) ≤ P j
  two : ∀ j < k, P (j + 1) ≤ 2 * P j
  /-- relative width `≤ λ(1 + 5μ)^j` -/
  wid : ∀ j ≤ k, b j - a j ≤ lam * (1 + 5 * mu) ^ j * P j
  /-- while the second corner stays in the inner ring, everything doubles exactly -/
  early : ∀ j ≤ k, 4 * mu * P j < y → P j = ξ + 2 ^ j * (y - ξ) ∧ b j - a j + ℓ₂ ≤ 2 ^ j * (lam * (y - ξ))
  /-- the step: corners 1, 3 in ring `j`, corner 2 in `[s, t]`, which is the inner ring or an earlier ring -/
  step : ∀ j < k, ∃ s t, ((s = ξ ∧ t = ξ + ℓ₂) ∨ ∃ i < j, s = a i ∧ t = b i) ∧ a (j + 1) = 2 * a j - t ∧ b (j + 1) = 2 * b j - s ∧
    0 < s ∧ t ≤ a j ∧ (b j - a j) ^ 2 < 4 * a (j + 1) * s

/-- The last index with `P i ≤ c`. -/
lemma exists_last {P : ℕ → ℝ} {c : ℝ} (h0 : P 0 ≤ c) : ∀ j : ℕ, c < P j → ∃ i < j, P i ≤ c ∧ c < P (i + 1)
  | 0, h => absurd h0 (not_le.2 h)
  | j + 1, h => by
    by_cases h' : c < P j
    · obtain ⟨i, hi, h1⟩ := exists_last h0 j h'
      exact ⟨i, by omega, h1⟩
    · exact ⟨j, by omega, not_lt.1 h', h⟩

lemma growth_le_two {mu : ℝ} (h0 : 0 ≤ mu) {j k : ℕ} (hj : j ≤ k) (hk : k * mu ≤ 1 / 9) : (1 + 5 * mu) ^ j ≤ 2 := by
  have e1 : (1 + 5 * mu) ^ j ≤ Real.exp (5 * mu) ^ j := by gcongr; linarith [Real.add_one_le_exp (5 * mu)]
  have e3 : (j : ℝ) * (5 * mu) ≤ Real.log 2 := by
    have : (j : ℝ) * mu ≤ k * mu := by gcongr
    linarith [Real.log_two_gt_d9]
  rw [← Real.exp_nat_mul] at e1
  exact e1.trans ((Real.exp_le_exp.2 e3).trans (Real.exp_log two_pos).le)

variable {ξ y ℓ₁ ℓ₂ lam mu : ℝ} {k : ℕ} {a b P : ℕ → ℝ}

lemma Rings.wid2 (H : Rings ξ y ℓ₁ ℓ₂ lam mu k a b P) (hy : 0 < y) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hk : k * mu ≤ 1 / 9) {j : ℕ} (hj : j ≤ k) :
    b j - a j ≤ 2 * lam * P j := by
  have h3 := (H.ya j hj).trans (H.aP j hj)
  refine (H.wid j hj).trans ?_
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (growth_le_two hmu hj hk) hlam) (by linarith : 0 ≤ P j)
  linarith

/-- One more ring. -/
lemma Rings.extend (H : Rings ξ y ℓ₁ ℓ₂ lam mu k a b P) {a' b' P' s t : ℝ} (c1 : a' ≤ P') (c2 : P' ≤ b') (c3 : P' ≤ 2 * P k)
    (c5 : (2 - 4 * mu) ^ (k + 1) * (y - ξ) ≤ P') (c6 : b' - a' ≤ lam * (1 + 5 * mu) ^ (k + 1) * P')
    (c7 : 4 * mu * P' < y → P' = ξ + 2 ^ (k + 1) * (y - ξ) ∧ b' - a' + ℓ₂ ≤ 2 ^ (k + 1) * (lam * (y - ξ)))
    (c8 : (s = ξ ∧ t = ξ + ℓ₂) ∨ ∃ i < k, s = a i ∧ t = b i) (c9 : a' = 2 * a k - t) (c10 : b' = 2 * b k - s) (c11 : 0 < s)
    (c12 : t ≤ a k) (c13 : (b k - a k) ^ 2 < 4 * a' * s) : ∃ a b P : ℕ → ℝ, Rings ξ y ℓ₁ ℓ₂ lam mu (k + 1) a b P := by
  let A : ℕ → ℝ := fun j => if j = k + 1 then a' else a j
  let B : ℕ → ℝ := fun j => if j = k + 1 then b' else b j
  let Q : ℕ → ℝ := fun j => if j = k + 1 then P' else P j
  have A1 : A (k + 1) = a' := by simp [A]
  have B1 : B (k + 1) = b' := by simp [B]
  have Q1 : Q (k + 1) = P' := by simp [Q]
  have A2 : ∀ j ≤ k, A j = a j := fun j hj => by simp only [A]; rw [ite_eq_right]; omega
  have B2 : ∀ j ≤ k, B j = b j := fun j hj => by simp only [B]; rw [ite_eq_right]; omega
  have Q2 : ∀ j ≤ k, Q j = P j := fun j hj => by simp only [Q]; rw [ite_eq_right]; omega
  clear_value A B Q
  have hc : ∀ j ≤ k + 1, j ≤ k ∨ j = k + 1 := fun j hj => by omega
  have hc' : ∀ j < k + 1, j < k ∨ j = k := fun j hj => by omega
  refine ⟨A, B, Q, by rw [A2 0 (by omega), H.a0], by rw [B2 0 (by omega), H.b0], by rw [Q2 0 (by omega), H.P0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rcases hc j hj with h | rfl
    · rw [A2 j h, Q2 j h]; exact H.aP j h
    · rw [A1, Q1]; exact c1
  · intro j hj; rcases hc j hj with h | rfl
    · rw [B2 j h, Q2 j h]; exact H.Pb j h
    · rw [B1, Q1]; exact c2
  · intro j hj; rcases hc j hj with h | rfl
    · rw [A2 j h]; exact H.ya j h
    · rw [A1, c9]; linarith [H.ya k le_rfl]
  · intro j hj; rcases hc j hj with h | rfl
    · rw [Q2 j h]; exact H.grow j h
    · rw [Q1]; exact c5
  · intro j hj; rcases hc' j hj with h | rfl
    · rw [Q2 j h.le, Q2 (j + 1) (by omega)]; exact H.two j h
    · rw [Q1, Q2 j le_rfl]; exact c3
  · intro j hj; rcases hc j hj with h | rfl
    · rw [A2 j h, B2 j h, Q2 j h]; exact H.wid j h
    · rw [A1, B1, Q1]; exact c6
  · intro j hj; rcases hc j hj with h | rfl
    · rw [A2 j h, B2 j h, Q2 j h]; exact H.early j h
    · rw [A1, B1, Q1]; exact c7
  · intro j hj; rcases hc' j hj with h | rfl
    · obtain ⟨s, t, h3, h4, h5, h6, h7, h8⟩ := H.step j h
      rw [A2 j h.le, B2 j h.le, A2 (j + 1) (by omega), B2 (j + 1) (by omega)]
      refine ⟨s, t, ?_, h4, h5, h6, h7, h8⟩
      rcases h3 with h3 | ⟨i, hi, h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨i, hi, by rw [A2 i (by omega), B2 i (by omega)]; exact h3⟩
    · rw [A1, B1, A2 j le_rfl, B2 j le_rfl]
      refine ⟨s, t, ?_, c9, c10, c11, c12, c13⟩
      rcases c8 with h3 | ⟨i, hi, h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨i, hi, by rw [A2 i hi.le, B2 i hi.le]; exact h3⟩

/-- Phase A: the second corner stays in the inner ring. -/
lemma Rings.stepA (H : Rings ξ y ℓ₁ ℓ₂ lam mu k a b P) (hξ : 0 < ξ) (hy : ξ < y) (h2 : 0 ≤ ℓ₂) (h2y : ξ + ℓ₂ ≤ y) (hlam : 0 ≤ lam) (hl : lam ≤ 3 / 20)
    (hmu : 0 < mu) (hmu' : mu ≤ 1 / 45) (hly : lam ^ 2 * y ≤ 10 * ξ * mu) (hcase : 4 * mu * P k < y) :
    ∃ a b P : ℕ → ℝ, Rings ξ y ℓ₁ ℓ₂ lam mu (k + 1) a b P := by
  have hΔ : 0 < y - ξ := by linarith
  obtain ⟨e1, e2⟩ := H.early k le_rfl hcase
  have hak := H.aP k le_rfl
  have hbk := H.Pb k le_rfl
  have hya := H.ya k le_rfl
  have hP : 0 < P k := by linarith
  have hE : 2 ^ k * (lam * (y - ξ)) = lam * (P k - ξ) := by rw [e1]; ring
  have hE' : 2 ^ (k + 1) * (lam * (y - ξ)) = lam * (2 * P k - ξ - ξ) := by rw [e1, pow_succ]; ring
  have hP' : 2 * P k - ξ = ξ + 2 ^ (k + 1) * (y - ξ) := by rw [e1, pow_succ]; ring
  have hlξ : 0 ≤ lam * ξ := mul_nonneg hlam hξ.le
  rw [hE] at e2
  have hwk : b k - a k + ℓ₂ ≤ lam * P k := by nlinarith
  have hlP : lam * P k ≤ 3 / 20 * P k := mul_le_mul_of_nonneg_right hl hP.le
  have hPξ : ξ ≤ P k := by linarith
  refine H.extend (a' := 2 * a k - (ξ + ℓ₂)) (b' := 2 * b k - ξ) (P' := 2 * P k - ξ) (s := ξ) (t := ξ + ℓ₂) (by linarith) (by linarith)
    (by linarith) ?_ ?_ (fun _ => ⟨hP', ?_⟩) (Or.inl ⟨rfl, rfl⟩) rfl rfl hξ (by linarith) ?_
  · rw [hP']
    have h3 : (2 - 4 * mu) ^ (k + 1) ≤ 2 ^ (k + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have := mul_le_mul_of_nonneg_right h3 hΔ.le
    linarith
  · have h3 : 2 * b k - ξ - (2 * a k - (ξ + ℓ₂)) ≤ lam * (2 * P k - ξ) := by nlinarith
    have h4 : 1 ≤ (1 + 5 * mu) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h5 : 0 ≤ lam * (2 * P k - ξ) := mul_nonneg hlam (by linarith)
    calc _ ≤ lam * (2 * P k - ξ) := h3
      _ ≤ lam * (2 * P k - ξ) * (1 + 5 * mu) ^ (k + 1) := le_mul_of_one_le_right h5 h4
      _ = _ := by ring
  · rw [hE']; linarith
  · have h3 : (b k - a k) ^ 2 ≤ (lam * P k) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : 7 / 10 * P k ≤ 2 * a k - (ξ + ℓ₂) := by linarith
    -- `λ²P ≤ 5ξ/2`
    have h5 : lam ^ 2 * P k * (4 * mu) ≤ 10 * ξ * mu := by
      have := mul_le_mul_of_nonneg_left hcase.le (sq_nonneg lam)
      linarith
    have h6 : lam ^ 2 * P k ≤ 5 / 2 * ξ := by
      by_contra h
      have := mul_lt_mul_of_pos_right (not_le.1 h) (by linarith : 0 < 4 * mu)
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hP.le
    have h8 := mul_le_mul_of_nonneg_right h4 hξ.le
    have h9 : 0 < ξ * P k := by positivity
    calc _ ≤ (lam * P k) ^ 2 := h3
      _ = lam ^ 2 * P k * P k := by ring
      _ ≤ 5 / 2 * ξ * P k := h7
      _ < 4 * (7 / 10 * P k * ξ) := by linarith
      _ ≤ _ := by linarith

/-- Phase B: the second corner follows in an earlier ring, whose depth is between `2μP` and `4μP`. -/
lemma Rings.stepB (H : Rings ξ y ℓ₁ ℓ₂ lam mu k a b P) (hξ : 0 < ξ) (hy : ξ < y) (hlam : 0 ≤ lam) (hl : lam ≤ 3 / 20)
    (hmu : 0 < mu) (hmu' : mu ≤ 1 / 45) (hlm : lam ^ 2 ≤ mu) (hk : k * mu ≤ 1 / 9) (hcase : y ≤ 4 * mu * P k) :
    ∃ a b P : ℕ → ℝ, Rings ξ y ℓ₁ ℓ₂ lam mu (k + 1) a b P := by
  have hy0 : 0 < y := hξ.trans hy
  have hak := H.aP k le_rfl
  have hbk := H.Pb k le_rfl
  have hya := H.ya k le_rfl
  have hP : 0 < P k := by linarith
  have hwk := H.wid2 hy0 hlam hmu.le hk le_rfl
  have hlP : lam * P k ≤ 3 / 20 * P k := mul_le_mul_of_nonneg_right hl hP.le
  have hmP : 4 * mu * P k ≤ 4 / 45 * P k := mul_le_mul_of_nonneg_right (by linarith) hP.le
  obtain ⟨i, hik, hi1, hi2⟩ := exists_last (by rw [H.P0]; exact hcase) k (by linarith : 4 * mu * P k < P k)
  have hi3 := H.two i hik
  have hi4 := H.wid2 hy0 hlam hmu.le hk hik.le
  have hi5 := H.aP i hik.le
  have hi6 := H.Pb i hik.le
  have hPi : 0 < P i := by linarith [H.ya i hik.le]
  have hi8 : lam * P i ≤ 3 / 20 * P i := mul_le_mul_of_nonneg_right hl hPi.le
  have hai : 7 / 10 * P i ≤ a i := by linarith
  have hmP0 : 0 < mu * P k := mul_pos hmu hP
  refine H.extend (a' := 2 * a k - b i) (b' := 2 * b k - a i) (P' := 2 * P k - P i) (s := a i) (t := b i) (by linarith) (by linarith)
    (by linarith) ?_ ?_ (fun h => ?_) (Or.inr ⟨i, hik, rfl, rfl⟩) rfl rfl (by linarith) (by linarith) ?_
  · have := mul_le_mul_of_nonneg_left (H.grow k le_rfl) (by linarith : 0 ≤ 2 - 4 * mu)
    rw [pow_succ]; linarith
  · have g1 : b i - a i ≤ lam * (1 + 5 * mu) ^ k * P i := by
      refine (H.wid i hik.le).trans ?_
      have : (1 + 5 * mu) ^ i ≤ (1 + 5 * mu) ^ k := pow_le_pow_right₀ (by linarith) hik.le
      gcongr
    have g2 : 2 * P k + P i ≤ (1 + 5 * mu) * (2 * P k - P i) := by
      have := mul_le_mul_of_nonneg_left hi1 (by linarith : 0 ≤ 2 + 5 * mu)
      have := mul_le_mul_of_nonneg_right hmu' hmP0.le
      nlinarith
    have g3 : 0 ≤ lam * (1 + 5 * mu) ^ k := by positivity
    have g4 := H.wid k le_rfl
    calc _ ≤ lam * (1 + 5 * mu) ^ k * (2 * P k + P i) := by linarith
      _ ≤ lam * (1 + 5 * mu) ^ k * ((1 + 5 * mu) * (2 * P k - P i)) := mul_le_mul_of_nonneg_left g2 g3
      _ = _ := by rw [pow_succ]; ring
  · exfalso
    have : 4 * mu * P k ≤ 4 * mu * (2 * P k - P i) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · have h3 : (b k - a k) ^ 2 ≤ (2 * lam * P k) ^ 2 := pow_le_pow_left₀ (by linarith) hwk 2
    have h4 : 5 / 4 * P k ≤ 2 * a k - b i := by linarith
    have h5 : 7 / 5 * (mu * P k) ≤ a i := by linarith
    have h6 : 5 / 4 * P k * (7 / 5 * (mu * P k)) ≤ (2 * a k - b i) * a i := mul_le_mul h4 h5 (by positivity) (by linarith)
    have h7 : 0 < mu * P k * P k := by positivity
    have h8 := mul_le_mul_of_nonneg_right hlm (by positivity : 0 ≤ P k * P k)
    calc _ ≤ (2 * lam * P k) ^ 2 := h3
      _ = 4 * (lam ^ 2 * (P k * P k)) := by ring
      _ ≤ 4 * (mu * (P k * P k)) := by linarith
      _ < 4 * (5 / 4 * P k * (7 / 5 * (mu * P k))) := by linarith
      _ ≤ _ := by linarith

/-- **The iteration (purely numerical).** `0 < ξ < y` (no bound for `y/ξ`), `ℓ₁ + ℓ₂ ≤ λ(y − ξ)`, `λ ≤ 3/20`, and a number
`0 < μ ≤ 1/45` with `λ² ≤ μ`, `λ²y ≤ 10ξμ`, `kμ ≤ 1/9`. Then `k` steps are possible: the reference depth grows by a factor in `[2 − 4μ, 2]`,
the relative widths stay `≤ 2λ` (`Rings.wid2`) and `(*)` holds at every step. The second corner stays in the inner ring as long as `4μP_j < y`;
afterwards it lies in the last ring of depth `≤ 4μP_j`. -/
theorem iteration (hξ : 0 < ξ) (hy : ξ < y) (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂) (hlam : 0 ≤ lam) (hw : ℓ₁ + ℓ₂ ≤ lam * (y - ξ)) (hl : lam ≤ 3 / 20)
    (hmu : 0 < mu) (hmu' : mu ≤ 1 / 45) (hlm : lam ^ 2 ≤ mu) (hly : lam ^ 2 * y ≤ 10 * ξ * mu) :
    ∀ k : ℕ, k * mu ≤ 1 / 9 → ∃ a b P : ℕ → ℝ, Rings ξ y ℓ₁ ℓ₂ lam mu k a b P := by
  intro k
  induction k with
  | zero =>
    intro _
    have hz : ∀ {j : ℕ}, j ≤ 0 → j = 0 := fun h => by omega
    have hlξ : 0 ≤ lam * ξ := mul_nonneg hlam hξ.le
    refine ⟨fun _ => y, fun _ => y + ℓ₁, fun _ => y, rfl, rfl, rfl, fun _ _ => le_rfl, fun _ _ => by linarith, fun _ _ => le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hz hj]; simp only [pow_zero, one_mul]; linarith
    · intro j hj; omega
    · intro j hj; rw [hz hj]; simp only [pow_zero, mul_one]; linarith
    · intro j hj _; rw [hz hj]; simp only [pow_zero, one_mul]; constructor <;> linarith
    · intro j hj; omega
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) * mu ≤ 1 / 9 := by push_cast at hk; linarith
    obtain ⟨a, b, P, H⟩ := ih hk'
    rcases lt_or_ge (4 * mu * P k) y with h | h
    · exact H.stepA hξ hy h2 (by have := mul_le_mul_of_nonneg_right hl (sub_nonneg.2 hy.le); linarith) hlam hl hmu hmu' hly h
    · exact H.stepB hξ hy hlam hl hmu hmu' hlm hk' h

end Arith

/-! ## Closed curves: crossing arcs, number of turns of an arc, and the theorem -/

section Curve

variable {γ : ℝ → ℂ} {c : ℂ}

/-- A sub-arc of the closed curve `γ` (period 1) in the ring of depths `[l, u]` about `c` with range `≥ 2πn` (`n`-rich). -/
def Rich (γ : ℝ → ℂ) (c : ℂ) (l u n : ℝ) : Prop :=
  ∃ s t : ℝ, s ≤ t ∧ t ≤ s + 1 ∧ ∃ Θ : ℝ → ℝ, ContinuousOn Θ (Icc s t) ∧
    (∀ v ∈ Icc s t, ‖γ v - c‖ ^ 2 ∈ Icc l u ∧ γ v = c + dp (Θ v, ‖γ v - c‖ ^ 2)) ∧
    ∃ v ∈ Icc s t, ∃ v' ∈ Icc s t, 2 * Real.pi * n ≤ Θ v' - Θ v

lemma Rich.mono {l u n n' : ℝ} (h : Rich γ c l u n) (hn : n' ≤ n) : Rich γ c l u n' := by
  obtain ⟨s, t, h1, h2, Θ, h3, h4, v, hv, v', hv', h5⟩ := h
  refine ⟨s, t, h1, h2, Θ, h3, h4, v, hv, v', hv', le_trans ?_ h5⟩
  have := Real.pi_pos
  gcongr

lemma lifted_arc (hγ : Continuous γ) {l u s t : ℝ} (hst : s ≤ t) {Θ : ℝ → ℝ} (hΘ : ContinuousOn Θ (Icc s t))
    (h : ∀ v ∈ Icc s t, ‖γ v - c‖ ^ 2 ∈ Icc l u ∧ γ v = c + dp (Θ v, ‖γ v - c‖ ^ 2)) :
    Lifted (range γ) c l u ((fun v => (Θ v, ‖γ v - c‖ ^ 2)) '' Icc s t) := by
  have hc : ContinuousOn (fun v => (Θ v, ‖γ v - c‖ ^ 2)) (Icc s t) := hΘ.prodMk (by fun_prop)
  refine ⟨isCompact_Icc.image_of_continuousOn hc, (isConnected_Icc hst).image _ hc, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact (h v hv).1
  · rintro _ ⟨v, hv, rfl⟩; exact ⟨v, (h v hv).2⟩

lemma Rich.lifted (hγ : Continuous γ) {l u n : ℝ} (h : Rich γ c l u n) :
    ∃ C, Lifted (range γ) c l u C ∧ ∃ p ∈ C, ∃ q ∈ C, 2 * Real.pi * n ≤ q.1 - p.1 := by
  obtain ⟨s, t, h1, h2, Θ, h3, h4, v, hv, v', hv', h5⟩ := h
  exact ⟨_, lifted_arc hγ h1 h3 h4, _, mem_image_of_mem _ hv, _, mem_image_of_mem _ hv', h5⟩

/-- A real function that is `≤ l` at `v₀` and `≥ u` at `v₁` crosses `[l, u]` on a sub-interval. -/
lemma exists_crossing {f : ℝ → ℝ} (hf : Continuous f) {v₀ v₁ l u : ℝ} (hv : v₀ ≤ v₁) (hlu : l ≤ u) (h0 : f v₀ ≤ l) (h1 : u ≤ f v₁) :
    ∃ s t, v₀ ≤ s ∧ s ≤ t ∧ t ≤ v₁ ∧ f s = l ∧ f t = u ∧ ∀ v ∈ Icc s t, f v ∈ Icc l u := by
  obtain ⟨t, ⟨⟨ht0, ht1⟩, htu⟩, htm⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hf)).exists_isLeast
    (s := Icc v₀ v₁ ∩ {v | u ≤ f v}) ⟨v₁, ⟨hv, le_rfl⟩, h1⟩
  have hft : f t = u := by
    refine le_antisymm ?_ htu
    by_contra h
    obtain ⟨v, hv', hfv⟩ := intermediate_value_Icc ht0 hf.continuousOn (show u ∈ Icc (f v₀) (f t) from ⟨h0.trans hlu, (not_le.1 h).le⟩)
    have : t ≤ v := htm ⟨⟨hv'.1, hv'.2.trans ht1⟩, hfv.ge⟩
    rw [le_antisymm hv'.2 this] at hfv
    exact h hfv.le
  obtain ⟨s, ⟨⟨hs0, hs1⟩, hsl⟩, hsm⟩ := (isCompact_Icc.inter_right (isClosed_le hf continuous_const)).exists_isGreatest
    (s := Icc v₀ t ∩ {v | f v ≤ l}) ⟨v₀, ⟨le_rfl, ht0⟩, h0⟩
  have hfs : f s = l := by
    refine le_antisymm hsl ?_
    by_contra h
    obtain ⟨v, hv', hfv⟩ := intermediate_value_Icc hs1 hf.continuousOn (show l ∈ Icc (f s) (f t) from ⟨(not_le.1 h).le, by rw [hft]; exact hlu⟩)
    have : v ≤ s := hsm ⟨⟨hs0.trans hv'.1, hv'.2⟩, hfv.le⟩
    rw [le_antisymm this hv'.1] at hfv
    exact h hfv.ge
  refine ⟨s, t, hs0, hs1, ht1, hfs, hft, fun v hv' => ⟨?_, ?_⟩⟩
  · by_contra h
    have : v ≤ s := hsm ⟨⟨hs0.trans hv'.1, hv'.2⟩, (not_le.1 h).le⟩
    rw [le_antisymm this hv'.1, hfs] at h
    exact h le_rfl
  · by_contra h
    have : t ≤ v := htm ⟨⟨hs0.trans hv'.1, hv'.2.trans ht1⟩, (not_le.1 h).le⟩
    rw [le_antisymm hv'.2 this, hft] at h
    exact h le_rfl

/-- `J` is the union of `N` consecutive arcs of diameter `≤ δ` (`τ` = the division points on the covering). -/
def Cover (γ : ℝ → ℂ) (δ : ℝ) (N : ℕ) : Prop :=
  ∃ τ : ℤ → ℝ, Monotone τ ∧ (∀ i, τ (i + N) = τ i + 1) ∧ ∀ i, ∀ u ∈ Icc (τ i) (τ (i + 1)), ∀ v ∈ Icc (τ i) (τ (i + 1)), ‖γ u - γ v‖ ≤ δ

/-- A sub-arc of parameter length `≤ 1` meets at most `N + 1` consecutive pieces. -/
lemma Cover.pieces {δ : ℝ} {N : ℕ} (h : Cover γ δ N) (s : ℝ) : ∃ σ : ℕ → ℝ, Monotone σ ∧ σ 0 ≤ s ∧ s + 1 ≤ σ (N + 1) ∧
    ∀ i, ∀ u ∈ Icc (σ i) (σ (i + 1)), ∀ v ∈ Icc (σ i) (σ (i + 1)), ‖γ u - γ v‖ ≤ δ := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  have hk : ∀ k : ℕ, ∀ i, τ (i + k * N) = τ i + k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [show i + ((k + 1 : ℕ) : ℤ) * N = (i + k * N) + N by push_cast; ring, h2, ih]; push_cast; ring
  obtain ⟨m, hm⟩ := exists_nat_gt (s - τ 0)
  obtain ⟨m', hm'⟩ := exists_nat_gt (τ 0 - s)
  have hub : s < τ (0 + m * N) := by rw [hk]; linarith
  have hlb : τ (0 - m' * N) ≤ s := by
    have := hk m' (0 - m' * N)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨i, hi, hi'⟩ := Int.exists_greatest_of_bdd (P := fun i => τ i ≤ s)
    ⟨0 + m * N, fun z hz => by by_contra h; exact absurd (h1 (not_le.1 h).le) (not_le.2 (lt_of_le_of_lt hz hub))⟩ ⟨_, hlb⟩
  have hi2 : s < τ (i + 1) := by
    by_contra h
    have := hi' _ (not_lt.1 h); omega
  refine ⟨fun j => τ (i + j), fun j j' hj => h1 (by simpa using hj), by simpa using hi, ?_, fun j => ?_⟩
  · have := h2 (i + 1)
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show i + ((N : ℤ) + 1) = i + 1 + N by ring, this]; linarith
  · have := h3 (i + j)
    simpa [add_assoc] using this

/-- Two points at distance `≥ ρ` from `c` seen under the angle `π/3` have distance `≥ ρ`. -/
lemma dist_sixty {ρ x x' θ θ' : ℝ} (hρ : 0 ≤ ρ) (hx : ρ ^ 2 ≤ x) (hx' : ρ ^ 2 ≤ x') (h : |θ' - θ| = Real.pi / 3) :
    ρ ≤ ‖dp (θ', x') - dp (θ, x)‖ := by
  have h0 : 0 ≤ x := (sq_nonneg ρ).trans hx
  have h0' : 0 ≤ x' := (sq_nonneg ρ).trans hx'
  have hc : Real.cos (θ' - θ) = 1 / 2 := by rw [← Real.cos_abs, h, Real.cos_pi_div_three]
  have e : ‖dp (θ', x') - dp (θ, x)‖ ^ 2 = √x' ^ 2 + √x ^ 2 - 2 * (√x' * √x) * Real.cos (θ' - θ) := by
    rw [← normSq_eq_norm_sq, normSq_apply, Real.cos_sub]
    simp only [dp, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    linear_combination √x' ^ 2 * Real.sin_sq_add_cos_sq θ' + √x ^ 2 * Real.sin_sq_add_cos_sq θ
  have hr : ρ ≤ √x := Real.le_sqrt_of_sq_le hx
  have hr' : ρ ≤ √x' := Real.le_sqrt_of_sq_le hx'
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [e, hc]
  nlinarith [sq_nonneg (√x' - √x), mul_le_mul hr' hr hρ (Real.sqrt_nonneg _)]

/-- **An arc at distance `≥ ρ` from `c` with `N` pieces of diameter `≤ δ < ρ` turns by less than `(N + 1)π/3`.** -/
lemma Rich.turns_lt {l u n ρ δ : ℝ} {N : ℕ} (h : Rich γ c l u n) (hρ : 0 < ρ) (hl : ρ ^ 2 ≤ l) (hδ : δ < ρ) (hN : Cover γ δ N) :
    2 * Real.pi * n < (N + 1) * (Real.pi / 3) := by
  have hpi := Real.pi_pos
  obtain ⟨s, t, h1, h2, Θ, h3, h4, v, hv, v', hv', h5⟩ := h
  obtain ⟨σ, m1, m2, m3, m4⟩ := hN.pieces s
  -- one piece
  have one : ∀ i : ℕ, ∀ p q, p ≤ q → p ∈ Icc s t → q ∈ Icc s t → p ∈ Icc (σ i) (σ (i + 1)) → q ∈ Icc (σ i) (σ (i + 1)) → |Θ q - Θ p| < Real.pi / 3 := by
    intro i p q hpq hp hq hp' hq'
    by_contra hc
    have hsub : Icc p q ⊆ Icc s t := Icc_subset_Icc hp.1 hq.2
    have hcont : ContinuousOn (fun r => |Θ r - Θ p|) (Icc p q) := ((h3.mono hsub).sub continuousOn_const).abs
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hpq hcont (show Real.pi / 3 ∈ Icc _ _ from ⟨by simp; positivity, not_lt.1 hc⟩)
    have hr1 := h4 r (hsub hr)
    have hp1 := h4 p hp
    have h6 := dist_sixty hρ.le (hl.trans hp1.1.1) (hl.trans hr1.1.1) hr'
    have h7 := m4 i r ⟨hp'.1.trans hr.1, hr.2.trans hq'.2⟩ p hp'
    rw [show γ r - γ p = dp (Θ r, ‖γ r - c‖ ^ 2) - dp (Θ p, ‖γ p - c‖ ^ 2) by rw [← sub_eq_iff_eq_add'.2 hr1.2, ← sub_eq_iff_eq_add'.2 hp1.2]; ring] at h7
    linarith
  -- all pieces
  have all : ∀ A B, A ≤ B → A ∈ Icc s t → B ∈ Icc s t → |Θ B - Θ A| < (N + 1) * (Real.pi / 3) := by
    intro A B hAB hA hB
    let g : ℕ → ℝ := fun j => max A (min B (σ j))
    have hg : ∀ j, g j ∈ Icc A B := fun j => ⟨le_max_left _ _, max_le hAB (min_le_left _ _)⟩
    have hgm : ∀ j, g j ≤ g (j + 1) := fun j => max_le_max le_rfl (min_le_min le_rfl (m1 (Nat.le_succ j)))
    have g0 : g 0 = A := by simp only [g]; exact max_eq_left ((min_le_right _ _).trans (m2.trans hA.1))
    have gN : g (N + 1) = B := by
      simp only [g]; rw [min_eq_left (hB.2.trans (h2.trans m3)), max_eq_right hAB]
    have hst : ∀ j, g j ∈ Icc s t := fun j => ⟨hA.1.trans (hg j).1, (hg j).2.trans hB.2⟩
    have hstep : ∀ j, |Θ (g (j + 1)) - Θ (g j)| < Real.pi / 3 := by
      intro j
      by_cases c1 : σ (j + 1) < A
      · have e1 : g (j + 1) = A := max_eq_left ((min_le_right _ _).trans c1.le)
        have e2 : g j = A := le_antisymm (e1 ▸ hgm j) (hg j).1
        rw [e1, e2]; simp; positivity
      by_cases c2 : B < σ j
      · have e1 : g j = B := by simp only [g]; rw [min_eq_left c2.le, max_eq_right hAB]
        have e2 : g (j + 1) = B := le_antisymm (hg _).2 (e1 ▸ hgm j)
        rw [e1, e2]; simp; positivity
      have hj := m1 (Nat.le_succ j)
      have c1' := not_lt.1 c1; have c2' := not_lt.1 c2
      refine one j _ _ (hgm j) (hst j) (hst (j + 1)) ⟨le_max_of_le_right (le_min c2' le_rfl), ?_⟩ ⟨?_, max_le c1' (min_le_right _ _)⟩
      · exact (hgm j).trans (max_le c1' (min_le_right _ _))
      · exact le_trans (le_max_of_le_right (le_min c2' le_rfl)) (hgm j)
    have hsum : ∀ j : ℕ, |Θ (g (j + 1)) - Θ (g 0)| < (j + 1) * (Real.pi / 3) := by
      intro j
      induction j with
      | zero => simpa using hstep 0
      | succ j ih =>
        have h8 := hstep (j + 1)
        have h9 := abs_sub_le (Θ (g (j + 1 + 1))) (Θ (g (j + 1))) (Θ (g 0))
        push_cast; linarith
    have := hsum N
    rwa [g0, gN] at this
  rcases le_total v v' with h6 | h6
  · exact lt_of_le_of_lt h5 ((le_abs_self _).trans_lt (all v v' h6 hv hv'))
  · have := all v' v h6 hv' hv
    rw [abs_sub_comm] at this
    exact lt_of_le_of_lt h5 ((le_abs_self _).trans_lt this)

/-- The curve has no inscribed square of diameter `< r₀` (centre `z`, half-diagonal `d`; corners need not be in cyclic order on the curve). -/
def SquareFree (γ : ℝ → ℂ) (r₀ : ℝ) : Prop :=
  ∀ z d : ℂ, d ≠ 0 → (∀ k : Fin 4, z + I ^ (k : ℕ) * d ∈ range γ) → r₀ ≤ 2 * ‖d‖

/-- **One step on a closed curve (contrapositive of the ring lemma).** Corners 1, 3 in the rich ring `[a, b]`, corner 2 in the rich ring
`[s, t]`, `b ≤ r₀²/16`; `γ` has points on both sides of the ring `[2a − t, 2b − s]`. Then this ring is `(n − 2)`-rich, and every
sub-arc that crosses it has range `> 2π(n − 2)`. -/
theorem rich_step (hγ : Continuous γ) (hper : Function.Periodic γ 1) {r₀ a b s t n : ℝ} (hr₀ : 0 < r₀) (hfree : SquareFree γ r₀)
    (hab : Rich γ c a b n) (hst : Rich γ c s t n) (hb : b ≤ r₀ ^ 2 / 16)
    (hs : 0 < s) (hpos : 0 < 2 * a - t) (hgood : (b - a) ^ 2 < 4 * (2 * a - t) * s)
    (hin : ∃ v, ‖γ v - c‖ ^ 2 ≤ 2 * a - t) (hout : ∃ v, 2 * b - s ≤ ‖γ v - c‖ ^ 2) : Rich γ c (2 * a - t) (2 * b - s) (n - 2) := by
  obtain ⟨C₁, L₁, R₁⟩ := hab.lifted hγ
  obtain ⟨C₂, L₂, R₂⟩ := hst.lifted hγ
  have hab' : a ≤ b := by obtain ⟨p, hp, -⟩ := R₁; exact (L₁.dep p hp).1.trans (L₁.dep p hp).2
  have hst' : s ≤ t := by obtain ⟨p, hp, -⟩ := R₂; exact (L₂.dep p hp).1.trans (L₂.dep p hp).2
  -- the crossing arc and its lift
  obtain ⟨v₀, hv₀⟩ := hin
  obtain ⟨v₁, hv₁⟩ := hout
  obtain ⟨v₂, ⟨h1, h2⟩, h3⟩ := hper.exists_mem_Ico one_pos v₁ v₀
  rw [h3] at hv₁
  obtain ⟨p, q, k1, k2, k3, k4, k5, k6⟩ := exists_crossing (f := fun v => ‖γ v - c‖ ^ 2) (by fun_prop) h1 (by linarith) hv₀ hv₁
  obtain ⟨Θ, hΘ, hΘ'⟩ := Gap.ParW267.exists_angle_lift (convex_Icc p q) (nonempty_Icc.2 k2) (f := fun v => γ v - c) (by fun_prop) (fun v hv h => by
    have := (k6 v hv).1
    simp only [h, norm_zero] at this
    linarith)
  have hon : ∀ v ∈ Icc p q, ‖γ v - c‖ ^ 2 ∈ Icc (2 * a - t) (2 * b - s) ∧ γ v = c + dp (Θ v, ‖γ v - c‖ ^ 2) := fun v hv => by
    refine ⟨k6 v hv, ?_⟩
    have := hΘ' v hv
    simp only [dp, Real.sqrt_sq (norm_nonneg _)]
    rw [← this]; ring
  by_contra hpoor
  have hpoor' : ∀ v ∈ Icc p q, ∀ v' ∈ Icc p q, Θ v' - Θ v ≤ 2 * Real.pi * (n - 2) := fun v hv v' hv' => by
    by_contra h
    exact hpoor ⟨p, q, k2, by linarith, Θ, hΘ, hon, v, hv, v', hv', (not_le.1 h).le⟩
  have L₀ := lifted_arc hγ k2 hΘ hon
  obtain ⟨m, d, hd, hk⟩ := ring_step (J := range γ) (c := c) (l := ![2 * a - t, a, s, a]) (u := ![2 * b - s, b, t, b])
    (C := ![_, C₁, C₂, C₁]) (n := n) (by intro k; fin_cases k; exacts [L₀, L₁, L₂, L₁])
    (by intro k hk; fin_cases k; exacts [absurd rfl hk, R₁, R₂, R₁])
    ⟨_, mem_image_of_mem _ (left_mem_Icc.2 k2), k4⟩ ⟨_, mem_image_of_mem _ (right_mem_Icc.2 k2), k5⟩
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩; exact hpoor' v hv v' hv')
    (by show 2 * a - t ≤ a - t + a; linarith) (by show b - s + b ≤ 2 * b - s; linarith)
    (by
      intro x hx
      have x1 : x 1 ∈ Icc a b := hx 1 (by decide)
      have x2 : x 2 ∈ Icc s t := hx 2 (by decide)
      have x3 : x 3 ∈ Icc a b := hx 3 (by decide)
      have e1 : 2 * a - t ≤ x 1 - x 2 + x 3 := by linarith [x1.1, x2.2, x3.1]
      have e2 : (x 1 - x 3) ^ 2 ≤ (b - a) ^ 2 := sq_le_sq' (by linarith [x1.1, x3.2]) (by linarith [x1.2, x3.1])
      have e3 : (2 * a - t) * s ≤ (x 1 - x 2 + x 3) * x 2 := mul_le_mul e1 x2.1 hs.le (by linarith)
      exact ⟨by linarith, by linarith⟩)
  have h4 := hfree (c + m) d hd (fun k => by rw [add_assoc]; exact (hk k).1)
  have e0 : ‖m + d‖ ^ 2 ≤ 2 * b - s := by simpa using (hk 0).2.2
  have e2 : ‖m - d‖ ^ 2 ≤ t := by simpa [I_sq, sub_eq_add_neg] using (hk 2).2.2
  have e3 := parallelogram_law_with_norm ℝ m d
  nlinarith [sq_nonneg ‖m‖, norm_nonneg d]

/-- `ν` bounds the turns about `c` of the sub-arcs in the annulus `0.35·r₀²/16 ≤ |z − c|² ≤ r₀²/16` (strictly). -/
def TurnsBelow (γ : ℝ → ℂ) (c : ℂ) (r₀ ν : ℝ) : Prop := ∀ l u n, 7 / 20 * (r₀ ^ 2 / 16) ≤ l → u ≤ r₀ ^ 2 / 16 → Rich γ c l u n → n < ν

lemma Cover.turnsBelow {r₀ : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (hN : Cover γ (r₀ / 8) N) : TurnsBelow γ c r₀ ((N + 1) / 6) := by
  intro l u n hl _ hR
  have hpi := Real.pi_pos
  have h := hR.turns_lt (ρ := 7 / 50 * r₀) (δ := r₀ / 8) (by positivity) (by refine le_trans ?_ hl; nlinarith [sq_nonneg r₀]) (by linarith) hN
  have h2 : 2 * Real.pi * n < 2 * Real.pi * ((N + 1) / 6) := by linarith
  exact lt_of_mul_lt_mul_left h2 (by positivity)

/-- `two_rings` below, with any strict bound `ν` for the turns in the outer annulus in place of `(N + 1)/6`. -/
theorem two_rings_nu (hγ : Continuous γ) (hper : Function.Periodic γ 1) {r₀ ξ y ℓ₁ ℓ₂ lam mu n ν : ℝ} {K : ℕ} (hr₀ : 0 < r₀)
    (hfree : SquareFree γ r₀) (hout : ∃ v, r₀ / 4 ≤ ‖γ v - c‖) (hN : TurnsBelow γ c r₀ ν)
    (hξ : 0 < ξ) (hy : ξ < y) (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂) (hy1 : y + ℓ₁ ≤ r₀ ^ 2 / 16) (hlam : 0 ≤ lam) (hw : ℓ₁ + ℓ₂ ≤ lam * (y - ξ))
    (hK : r₀ ^ 2 / 16 ≤ 2 ^ K * (y - ξ)) (hmu : 0 < mu) (hmu' : mu ≤ 1 / 45) (hKmu : (K + 1) * mu ≤ 1 / 9)
    (hlm : lam ^ 2 ≤ mu) (hly : lam ^ 2 * y ≤ 10 * ξ * mu) (hn : 2 * K + ν ≤ n) :
    ¬ (Rich γ c y (y + ℓ₁) n ∧ Rich γ c ξ (ξ + ℓ₂) n) := by
  rintro ⟨R₁, R₂⟩
  have hpi := Real.pi_pos
  have hl : lam ≤ 3 / 20 := by
    by_contra h
    nlinarith [not_le.1 h]
  have hΔ : 0 < y - ξ := by linarith
  have hy0 : 0 < y := by linarith
  have h2y : ξ + ℓ₂ ≤ y := by have := mul_le_mul_of_nonneg_right hl hΔ.le; linarith
  have hKmu' : ((K + 1 : ℕ) : ℝ) * mu ≤ 1 / 9 := by push_cast; exact hKmu
  set Y := r₀ ^ 2 / 16 with hY
  have hYpos : 0 < Y := by positivity
  obtain ⟨a, b, P, H⟩ := iteration hξ hy h1 h2 hlam hw hl hmu hmu' hlm hly (K + 1) hKmu'
  -- the depth `Y` is passed within `K + 1` steps
  have hpass : Y < b (K + 1) := by
    refine lt_of_lt_of_le ?_ ((H.grow (K + 1) le_rfl).trans (H.Pb (K + 1) le_rfl))
    have hb : 1 + ((K + 1 : ℕ) : ℝ) * (-(2 * mu)) ≤ (1 + -(2 * mu)) ^ (K + 1) := one_add_mul_le_pow (by linarith) (K + 1)
    have e : (2 - 4 * mu) ^ (K + 1) = 2 * 2 ^ K * (1 + -(2 * mu)) ^ (K + 1) := by
      rw [show 2 - 4 * mu = 2 * (1 + -(2 * mu)) by ring, mul_pow, pow_succ]; ring
    have h3 : 7 / 9 ≤ (1 + -(2 * mu)) ^ (K + 1) := by linarith
    have h4 : 0 < 2 ^ K * (y - ξ) := by positivity
    rw [e]
    calc Y ≤ 2 ^ K * (y - ξ) := hK
      _ < 2 * (2 ^ K * (y - ξ)) * (7 / 9) := by linarith
      _ ≤ 2 * (2 ^ K * (y - ξ)) * (1 + -(2 * mu)) ^ (K + 1) := by gcongr
      _ = _ := by ring
  -- the first ring that leaves depth `Y`
  classical
  have hex : ∃ j, Y < b j := ⟨K + 1, hpass⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec hex
    rw [h, H.b0] at this
    linarith
  have hiK : i ≤ K := by have := Nat.find_min' hex hpass; omega
  have hnext : Y < b (i + 1) := hi ▸ Nat.find_spec hex
  have hbelow : ∀ j ≤ i, b j ≤ Y := fun j hj => not_lt.1 (Nat.find_min hex (by omega))
  obtain ⟨v₁, hv₁⟩ := hout
  have hv₁' : Y ≤ ‖γ v₁ - c‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hv₁ 2
    rw [hY]; linarith
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ‖γ v₀ - c‖ ^ 2 ≤ y := by
    obtain ⟨s, t, h3, -, Θ, -, h4, -⟩ := R₂
    exact ⟨s, (h4 s ⟨le_rfl, h3⟩).1.2.trans h2y⟩
  -- all rings up to `i` are rich
  have hrich : ∀ j ≤ i, Rich γ c (a j) (b j) (n - 2 * j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases j with _ | j
      · rw [H.a0, H.b0]; simpa using R₁
      obtain ⟨s, t, h3, h4, h5, h6, h7, h8⟩ := H.step j (by omega)
      have hst : Rich γ c s t (n - 2 * j) := by
        rcases h3 with ⟨rfl, rfl⟩ | ⟨i', hi', rfl, rfl⟩
        · exact R₂.mono (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        · refine (ih i' (by omega) (by omega)).mono ?_
          have : (i' : ℝ) ≤ j := by exact_mod_cast hi'.le
          linarith
      have hya := H.ya (j + 1) (by omega)
      have hbj := hbelow j (by omega)
      have hbj' := hbelow (j + 1) hj
      have hajb : a j ≤ b j := (H.aP j (by omega)).trans (H.Pb j (by omega))
      rw [h4] at hya h8
      rw [h5] at hbj'
      have := rich_step hγ hper hr₀ hfree (ih j (by omega) (by omega)) hst hbj h6 (by linarith) h8
        ⟨v₀, hv₀.trans hya⟩ ⟨v₁, hbj'.trans hv₁'⟩
      rw [h4, h5]
      convert this using 1
      push_cast; ring
  -- the last ring is at distance `> r₀/8`, where the winding is bounded
  have hR := hrich i le_rfl
  obtain ⟨s, t, -, -, h5, h6, -, -⟩ := H.step i (by omega)
  have hw2 := H.wid2 hy0 hlam hmu.le hKmu' (show i ≤ K + 1 by omega)
  have hPb := H.Pb i (by omega)
  have hP0 : 0 < P i := by linarith [H.ya i (by omega), H.aP i (by omega)]
  have hlP : lam * P i ≤ 3 / 20 * P i := mul_le_mul_of_nonneg_right hl hP0.le
  have hdeep : 7 / 20 * Y ≤ a i := by linarith
  have hlt := hN _ _ _ hdeep (hbelow i le_rfl) hR
  have hiK' : (i : ℝ) ≤ K := by exact_mod_cast hiK
  linarith

end Curve

/-! ## The two forms on record -/

section Forms

variable {γ : ℝ → ℂ} {c : ℂ}

lemma ceil_log {Y Δ : ℝ} (hY : 0 < Y) (hΔ : 0 < Δ) : Y ≤ 2 ^ ⌈Real.logb 2 (Y / Δ)⌉₊ * Δ := by
  rw [← div_le_iff₀ hΔ, ← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 (Nat.le_ceil _)

/-- `two_rings_sharp` below, with any strict bound `ν` for the turns in the outer annulus. -/
theorem two_rings_sharp_nu (hγ : Continuous γ) (hper : Function.Periodic γ 1) {r₀ ξ y ℓ₁ ℓ₂ n ν : ℝ} (hr₀ : 0 < r₀)
    (hfree : SquareFree γ r₀) (hout : ∃ v, r₀ / 4 ≤ ‖γ v - c‖) (hN : TurnsBelow γ c r₀ ν)
    (hξ : 0 < ξ) (hy : ξ < y) (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂) (hy1 : y + ℓ₁ ≤ r₀ ^ 2 / 16)
    (hlam : (ℓ₁ + ℓ₂) / (y - ξ) ≤ min 1 √(ξ / (y - ξ)) / (4 * √(⌈Real.logb 2 (r₀ ^ 2 / 16 / (y - ξ))⌉₊ + 2)))
    (hn : 2 * (⌈Real.logb 2 (r₀ ^ 2 / 16 / (y - ξ))⌉₊ : ℝ) + ν ≤ n) :
    ¬ (Rich γ c y (y + ℓ₁) n ∧ Rich γ c ξ (ξ + ℓ₂) n) := by
  have hΔ : 0 < y - ξ := by linarith
  have hK1 : 1 ≤ ⌈Real.logb 2 (r₀ ^ 2 / 16 / (y - ξ))⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.logb_pos (by norm_num) ((one_lt_div hΔ).2 (by linarith)))).ne'
  have hKb := ceil_log (by positivity : 0 < r₀ ^ 2 / 16) hΔ
  generalize ⌈Real.logb 2 (r₀ ^ 2 / 16 / (y - ξ))⌉₊ = K at *
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set lam := (ℓ₁ + ℓ₂) / (y - ξ) with hl
  have hl0 : 0 ≤ lam := by positivity
  have hsq : lam ^ 2 ≤ (min 1 √(ξ / (y - ξ))) ^ 2 / (16 * (K + 2)) := by
    refine (pow_le_pow_left₀ hl0 hlam 2).trans (le_of_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hm0 : 0 ≤ min 1 √(ξ / (y - ξ)) := le_min zero_le_one (Real.sqrt_nonneg _)
  have hm1 : (min 1 √(ξ / (y - ξ))) ^ 2 ≤ 1 := pow_le_one₀ hm0 (min_le_left _ _)
  have hm2 : (min 1 √(ξ / (y - ξ))) ^ 2 ≤ ξ / (y - ξ) := by
    refine (pow_le_pow_left₀ hm0 (min_le_right _ _) 2).trans (le_of_eq (Real.sq_sqrt (by positivity)))
  have hM : (0 : ℝ) < 16 * (K + 2) := by positivity
  have h3 : lam ^ 2 ≤ 1 / (16 * (K + 2)) := hsq.trans (by gcongr)
  have h4 : lam ^ 2 * (y - ξ) ≤ ξ * (1 / (16 * (K + 2))) := by
    have : lam ^ 2 ≤ ξ / (y - ξ) / (16 * (K + 2)) := hsq.trans (by gcongr)
    refine (mul_le_mul_of_nonneg_right this hΔ.le).trans (le_of_eq ?_)
    field_simp
  refine two_rings_nu hγ hper (lam := lam) (mu := 1 / (16 * (K + 2))) hr₀ hfree hout hN hξ hy h1 h2 hy1 hl0 (le_of_eq ?_) hKb (by positivity) ?_ ?_ h3 ?_ hn
  · rw [hl, div_mul_cancel₀ _ hΔ.ne']
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [mul_one_div, div_le_iff₀ hM]; linarith
  · have := mul_le_mul_of_nonneg_left h3 hξ.le
    have h5 : 0 ≤ ξ * (1 / (16 * ((K : ℝ) + 2))) := by positivity
    nlinarith

/-- **The theorem on two annuli:** no bound for `y/ξ`; with `K = ⌈log₂(r₀²/(16Δ))⌉`, `Δ = y − ξ`, `λ = (ℓ₁ + ℓ₂)/Δ`: `λ ≤ min(1, √(ξ/Δ))/(4√(K + 2))`. Turns: `n ≥ 2K + (N + 1)/6`. -/
theorem two_rings_sharp (hγ : Continuous γ) (hper : Function.Periodic γ 1) {r₀ ξ y ℓ₁ ℓ₂ n : ℝ} {N : ℕ} (hr₀ : 0 < r₀)
    (hfree : SquareFree γ r₀) (hout : ∃ v, r₀ / 4 ≤ ‖γ v - c‖) (hN : Cover γ (r₀ / 8) N)
    (hξ : 0 < ξ) (hy : ξ < y) (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂) (hy1 : y + ℓ₁ ≤ r₀ ^ 2 / 16)
    (hlam : (ℓ₁ + ℓ₂) / (y - ξ) ≤ min 1 √(ξ / (y - ξ)) / (4 * √(⌈Real.logb 2 (r₀ ^ 2 / 16 / (y - ξ))⌉₊ + 2)))
    (hn : 2 * (⌈Real.logb 2 (r₀ ^ 2 / 16 / (y - ξ))⌉₊ : ℝ) + (N + 1) / 6 ≤ n) :
    ¬ (Rich γ c y (y + ℓ₁) n ∧ Rich γ c ξ (ξ + ℓ₂) n) :=
  two_rings_sharp_nu hγ hper hr₀ hfree hout (hN.turnsBelow hr₀) hξ hy h1 h2 hy1 hlam hn

end Forms

end Gap.ParW303

