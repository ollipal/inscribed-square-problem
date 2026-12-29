import Mathlib

/-!
# ParW630: comparing increments of two functions over arbitrarily small steps

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

**In plain words.** Suppose that for arbitrarily small `ξ > 0` every increment of `g` over a step `ξ` in `[c, d]` is at most every increment of `f` over a step `ξ` in `[a, b]`. Then the same holds for steps of every length (`steps`), and the chord slopes of `g` on ALL of `[c, d]` are at most the mean slope of `f` on `[a, b]` (`lemma7`).

* `SlopeLe f C a b`, `SlopeGe f C a b`: chord slopes on `[a, b]` bounded above, below by `C`. `OneSided f a b`: one of the two for some `C`.
* `lemma7'`: the other sign, the slopes of `f` are at most the mean slope of `g`.

The bound is explicit, holds on the whole interval, and arbitrarily small `ξ` are enough (not all small `ξ`).

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW630

open Set Filter Topology

/-- Chord slopes on `[a, b]` are at most `C`. -/
def SlopeLe (f : ℝ → ℝ) (C a b : ℝ) : Prop := ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f y - f x ≤ C * (y - x)
/-- Chord slopes on `[a, b]` are at least `C`. -/
def SlopeGe (f : ℝ → ℝ) (C a b : ℝ) : Prop := ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → C * (y - x) ≤ f y - f x
/-- Chord slopes on `[a, b]` are bounded on one side. -/
def OneSided (f : ℝ → ℝ) (a b : ℝ) : Prop := (∃ C, SlopeLe f C a b) ∨ ∃ C, SlopeGe f C a b

lemma SlopeLe.mono {f : ℝ → ℝ} {C a b a' b' : ℝ} (h : SlopeLe f C a b) (ha : a ≤ a') (hb : b' ≤ b) : SlopeLe f C a' b' :=
  fun x hx y hy => h x ⟨ha.trans hx.1, hx.2.trans hb⟩ y ⟨ha.trans hy.1, hy.2.trans hb⟩
lemma SlopeGe.mono {f : ℝ → ℝ} {C a b a' b' : ℝ} (h : SlopeGe f C a b) (ha : a ≤ a') (hb : b' ≤ b) : SlopeGe f C a' b' :=
  fun x hx y hy => h x ⟨ha.trans hx.1, hx.2.trans hb⟩ y ⟨ha.trans hy.1, hy.2.trans hb⟩
lemma OneSided.mono {f : ℝ → ℝ} {a b a' b' : ℝ} (h : OneSided f a b) (ha : a ≤ a') (hb : b' ≤ b) : OneSided f a' b' := by
  rcases h with ⟨C, h⟩ | ⟨C, h⟩
  exacts [.inl ⟨C, h.mono ha hb⟩, .inr ⟨C, h.mono ha hb⟩]

lemma SlopeLe.neg {f : ℝ → ℝ} {C a b : ℝ} (h : SlopeLe (fun x => -f x) C a b) : SlopeGe f (-C) a b := fun x hx y hy hxy => by
  have := h x hx y hy hxy; simp only at this; linarith
lemma SlopeGe.neg {f : ℝ → ℝ} {C a b : ℝ} (h : SlopeGe (fun x => -f x) C a b) : SlopeLe f (-C) a b := fun x hx y hy hxy => by
  have := h x hx y hy hxy; simp only at this; linarith
lemma OneSided.neg {f : ℝ → ℝ} {a b : ℝ} (h : OneSided (fun x => -f x) a b) : OneSided f a b := by
  rcases h with ⟨C, h⟩ | ⟨C, h⟩
  exacts [.inr ⟨_, h.neg⟩, .inl ⟨_, h.neg⟩]

variable {f g : ℝ → ℝ} {a b c d : ℝ}

/-- Increments of `g` over steps `ξ` are at most increments of `f` over steps `ξ`. -/
def Below (f g : ℝ → ℝ) (a b c d ξ : ℝ) : Prop := ∀ r k, a ≤ r → r + ξ ≤ b → c ≤ k → k + ξ ≤ d → g (k + ξ) - g k ≤ f (r + ξ) - f r

/-- **Steps are summed up.** -/
theorem steps (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d)) (H : ∃ᶠ ξ in 𝓝[>] (0 : ℝ), Below f g a b c d ξ) {x : ℝ} (x0 : 0 ≤ x) :
    Below f g a b c d x := by
  intro r k h1 h2 h3 h4
  obtain ⟨ξ, hξ, H⟩ := exists_seq_forall_of_frequently H
  have ξl : Tendsto ξ atTop (𝓝 0) := hξ.mono_right nhdsWithin_le_nhds
  have ξp : ∀ᶠ n in atTop, 0 < ξ n := hξ.eventually self_mem_nhdsWithin
  -- the multiples of the steps
  let y : ℕ → ℝ := fun n => (⌊x / ξ n⌋₊ : ℝ) * ξ n
  have yb : ∀ᶠ n in atTop, 0 ≤ y n ∧ y n ≤ x ∧ x - ξ n ≤ y n := by
    filter_upwards [ξp] with n hn
    refine ⟨by positivity, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg x0 hn.le); rwa [le_div_iff₀ hn] at this
    · have := Nat.lt_floor_add_one (x / ξ n); rw [div_lt_iff₀ hn] at this; simp only [y]; linarith
  have yl : Tendsto y atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub ξl) tendsto_const_nhds
    (yb.mono fun n h => h.2.2) (yb.mono fun n h => h.2.1)
  have key : ∀ᶠ n in atTop, g (k + y n) - g k ≤ f (r + y n) - f r := by
    filter_upwards [ξp, yb] with n hn hy
    have : ∀ m : ℕ, (m : ℝ) * ξ n ≤ x → g (k + m * ξ n) - g k ≤ f (r + m * ξ n) - f r := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        push_cast at hm ⊢
        have m0 : 0 ≤ (m : ℝ) * ξ n := by positivity
        have h5 := ih (by linarith)
        have h6 := H n (r + m * ξ n) (k + m * ξ n) (by linarith) (by linarith) (by linarith) (by linarith)
        rw [show r + (m + 1) * ξ n = r + m * ξ n + ξ n by ring, show k + (m + 1) * ξ n = k + m * ξ n + ξ n by ring]
        linarith
    exact this _ hy.2.1
  have lim : ∀ {h : ℝ → ℝ} {p q s : ℝ}, ContinuousOn h (Icc p q) → p ≤ s → s + x ≤ q → Tendsto (fun n => h (s + y n)) atTop (𝓝 (h (s + x))) := by
    intro h p q s ch h7 h8
    refine (ch (s + x) ⟨by linarith, h8⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨yl.const_add s, ?_⟩)
    filter_upwards [yb] with n hn using ⟨by linarith, by linarith⟩
  exact le_of_tendsto_of_tendsto ((lim cg h3 h4).sub_const _) ((lim cf h1 h2).sub_const _) key

/-- **The slopes of `g` are at most the mean slope of `f`.** -/
theorem lemma7 (ab : a < b) (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d)) (H : ∃ᶠ ξ in 𝓝[>] (0 : ℝ), Below f g a b c d ξ) :
    SlopeLe g ((f b - f a) / (b - a)) c d := by
  set C := (f b - f a) / (b - a) with hC
  have ba := sub_pos.2 ab
  have H' : ∃ᶠ ξ in 𝓝[>] (0 : ℝ), Below (fun x => C * x) g 0 (d - c) c d ξ := by
    have t : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
    refine t.frequently (Eventually.of_forall fun n => ?_).frequently
    intro r k _ _ h3 h4
    set ξ := (b - a) / ((n : ℝ) + 1) with hξ
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have ξ0 : 0 < ξ := by positivity
    have e : ((n : ℝ) + 1) * ξ = b - a := by rw [hξ]; field_simp
    have h5 : ∀ i ∈ Finset.range (n + 1), g (k + ξ) - g k ≤ f (a + ((i + 1 : ℕ) : ℝ) * ξ) - f (a + (i : ℝ) * ξ) := by
      intro i hi
      have hi' : ((i : ℝ) + 1) ≤ n + 1 := by exact_mod_cast Finset.mem_range.1 hi
      have h6 := mul_le_mul_of_nonneg_right hi' ξ0.le
      have h7 := steps cf cg H ξ0.le (a + i * ξ) k (by have : 0 ≤ (i : ℝ) * ξ := by positivity
                                                       linarith) (by linarith) h3 h4
      rw [show a + ((i + 1 : ℕ) : ℝ) * ξ = a + i * ξ + ξ by push_cast; ring]; exact h7
    have h8 := Finset.sum_le_sum h5
    rw [Finset.sum_range_sub (fun i : ℕ => f (a + (i : ℝ) * ξ))] at h8
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, e, add_sub_cancel] at h8
    have h9 : C * ξ * (n + 1) = f b - f a := by rw [mul_assoc, mul_comm ξ, e, hC]; field_simp
    have : g (k + ξ) - g k ≤ C * ξ := by
      by_contra! h
      have := mul_lt_mul_of_pos_right h n0
      linarith
    simp only; linarith
  intro x hx y hy hxy
  have := steps (by fun_prop) cg H' (sub_nonneg.2 hxy) 0 x le_rfl (by linarith [hx.1, hy.2]) hx.1 (by linarith [hy.2])
  rw [add_sub_cancel] at this; simp only at this; linarith

/-- **The other sign**: the slopes of `f` are at most the mean slope of `g`. -/
theorem lemma7' (cd : c < d) (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d)) (H : ∃ᶠ ξ in 𝓝[>] (0 : ℝ), Below f g a b c d ξ) :
    SlopeGe f ((g d - g c) / (d - c)) a b := by
  have := lemma7 (f := fun x => -g x) (g := fun x => -f x) cd cg.neg cf.neg (H.mono fun ξ h r k h1 h2 h3 h4 => by have := h k r h3 h4 h1 h2; linarith)
  have := this.neg
  rwa [← neg_div, show -(-g d - -g c) = g d - g c by ring] at this

#print axioms steps
#print axioms lemma7
#print axioms lemma7'

end Gap.ParW630
