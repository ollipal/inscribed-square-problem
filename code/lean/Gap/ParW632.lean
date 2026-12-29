import Gap.ParW630
import Gap.ParW631

/-!
# ParW632: one of two functions is convex, concave, or has chord slopes bounded above

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

**In plain words.** Write `G(r) = f₁(r + ξ) - f₁(r)` and `K(k) = f₃(k) - f₃(k - ξ)`. Suppose that for all small `ξ > 0` there is some function `E` such that `G(r) - E(r - k)` and `G(r) - K(k)` have the same sign for all `r ∈ [A, B]`, `k ∈ [c, d]` (relation (4.3); `r - k = 2q`). Then `f₁` is convex or concave on an interval in `[A, B]`, or the chord slopes of `f₁` on such an interval, or those of `f₃` on `[c, d]`, are bounded above.

* `signs`: (4.3) gives `Shared` (ParW631).
* `one_xi`: for one `ξ`: if on each of the nine boxes `G - K` takes both signs, `G` is monotone on the middle part of one of the thirds.
* **`one_function`**: the conclusion above.
* **`one_sided`**: hence chord slopes bounded on one side for `f₁` on an interval, or for `f₃` on `[c, d]`.
* `increasing_P`: (4.3) from `P(f₁(r) - f₀(s) - f₂(q)) = f₁(r) - 2f₀(s) + f₃(k)`, `r = s + q`, `k = s - q`, `P` strictly increasing.
* **`bundle_side`**: all steps together.

Continuity of `E`, `f₀`, `f₂`, `P` is not needed.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW632

open Set Filter Topology
open Gap.ParW630 Gap.ParW631

variable {G K E f₀ f₁ f₂ f₃ : ℝ → ℝ} {A B c d ξ η : ℝ}

/-- (4.3) for one `ξ`. -/
def SameSign (G K E : ℝ → ℝ) (A B c d : ℝ) : Prop := ∀ r ∈ Icc A B, ∀ k ∈ Icc c d, SignType.sign (G r - E (r - k)) = SignType.sign (G r - K k)

lemma SameSign.lt (h : SameSign G K E A B c d) {r k : ℝ} (hr : r ∈ Icc A B) (hk : k ∈ Icc c d) : (K k < G r ↔ E (r - k) < G r) ∧ (G r < K k ↔ G r < E (r - k)) := by
  have := h r hr k hk
  constructor
  · rw [← sub_pos, ← sign_eq_one_iff, ← this, sign_eq_one_iff, sub_pos]
  · rw [← sub_neg, ← sign_eq_neg_one_iff, ← this, sign_eq_neg_one_iff, sub_neg]

/-- **(4.3) gives `Shared`.** -/
lemma signs (h : SameSign G K E A B c d) : Shared G K A B c d := by
  intro r hr r' hr' e k hk hk'
  have h1 := h.lt hr hk
  have h2 := h.lt hr' hk'
  rw [show r' - (k + (r' - r)) = r - k by ring, ← e] at h2
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Both signs of `G - K` on a box. -/
def Both (G K : ℝ → ℝ) (a b c d : ℝ) : Prop := (∃ r ∈ Icc a b, ∃ k ∈ Icc c d, K k < G r) ∧ ∃ r ∈ Icc a b, ∃ k ∈ Icc c d, G r < K k

/-- Left end of the part `j` of the third `i`. -/
noncomputable def pt (A B : ℝ) (i j : ℕ) : ℝ := A + (i + j / 3) * ((B - A) / 3)

/-- **One `ξ`.** -/
theorem one_xi (AB : A < B) (cG : ContinuousOn G (Icc A B)) (cK : ContinuousOn K (Icc c d)) (w : B - A ≤ d - c) (H : Shared G K A B c d)
    (nK : ∃ k ∈ Icc c d, ∃ k' ∈ Icc c d, K k < K k') (nine : ∀ i j : Fin 3, Both G K (pt A B i j) (pt A B i (j + 1 : ℕ)) c d) :
    ∃ i : Fin 3, Mon G (pt A B i 1) (pt A B i 2) := by
  have cd : c ≤ d := by linarith
  obtain ⟨k₁, hk₁, m1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 cd) cK
  obtain ⟨k₂, hk₂, m2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 cd) cK
  have lo : ∀ k ∈ Icc c d, K k₁ ≤ K k := fun k hk => m1 hk
  have hi : ∀ k ∈ Icc c d, K k ≤ K k₂ := fun k hk => m2 hk
  have lt : K k₁ < K k₂ := by obtain ⟨k, hk, k', hk', h⟩ := nK; linarith [lo k hk, hi k' hk']
  -- the function cut off
  let g : ℝ → ℝ := fun x => max (K k₁) (min (K k₂) (G x))
  have cg : ContinuousOn g (Icc A B) := (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn cG
  have g1 : ∀ {x γ}, K k₁ < γ → γ < K k₂ → (g x < γ ↔ G x < γ) ∧ (γ < g x ↔ γ < G x) := by
    intro x γ h1 h2
    simp only [g, max_lt_iff, min_lt_iff, lt_max_iff, lt_min_iff]
    exact ⟨⟨fun h => h.2.resolve_left (by linarith), fun h => ⟨h1, .inr h⟩⟩, ⟨fun h => (h.resolve_left (by linarith)).2, fun h => .inr ⟨h2, h⟩⟩⟩
  have gl : ∀ x, K k₁ ≤ g x := fun x => le_max_left _ _
  have gu : ∀ x, g x ≤ K k₂ := fun x => max_le lt.le (min_le_left _ _)
  have a1 : ∀ γ, ¬ Alt g A B γ := by
    rintro γ ⟨x₁, x₂, x₃, x₄, b1, b2, b3, b4, b5, h1, h2, h3, h4⟩
    have l1 := (gl _).trans_lt h1; have l2 := h2.trans_le (gu _)
    exact no_alt cG cK w H hk₁ hk₂ l1 l2 ⟨x₁, x₂, x₃, x₄, b1, b2, b3, b4, b5, (g1 l1 l2).1.1 h1, (g1 l1 l2).2.1 h2, (g1 l1 l2).1.1 h3, (g1 l1 l2).2.1 h4⟩
  have a2 : ∀ γ, ¬ Alt (fun x => -g x) A B (-γ) := by
    rintro γ ⟨x₁, x₂, x₃, x₄, b1, b2, b3, b4, b5, h1, h2, h3, h4⟩
    simp only [neg_lt_neg_iff] at h1 h2 h3 h4
    have l1 := (gl _).trans_lt h2; have l2 := h1.trans_le (gu _)
    refine no_alt' cG cK w H hk₁ hk₂ l1 l2 ⟨x₁, x₂, x₃, x₄, b1, b2, b3, b4, b5, ?_, ?_, ?_, ?_⟩ <;> rw [neg_lt_neg_iff]
    exacts [(g1 l1 l2).2.1 h1, (g1 l1 l2).1.1 h2, (g1 l1 l2).2.1 h3, (g1 l1 l2).1.1 h4]
  obtain ⟨i, hm⟩ := thirds_of_pieces AB.le (pieces AB.le cg a1 a2)
  refine ⟨i, ?_⟩
  have u0 : 0 < (B - A) / 3 := by linarith
  obtain ⟨⟨r₁, hr₁, k, hk, s1⟩, r₂, hr₂, k', hk', s2⟩ := nine i 0
  obtain ⟨⟨r₃, hr₃, k'', hk'', s3⟩, r₄, hr₄, k''', hk''', s4⟩ := nine i 2
  simp only [pt, Fin.val_zero, Fin.val_two, zero_add, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, mem_Icc] at hr₁ hr₂ hr₃ hr₄
  have T : ∀ x, pt A B i 1 ≤ x → x ≤ pt A B i 2 → (∃ r ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)), g r ≤ g x ∧ K k₁ < G r) ∧
      (∃ r ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)), g x ≤ g r ∧ G r < K k₂) := by
    intro x h1 h2
    simp only [pt, Nat.cast_one, Nat.cast_ofNat] at h1 h2
    have hx : x ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := ⟨by linarith, by linarith⟩
    have i1 : r₁ ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := ⟨by linarith, by linarith⟩
    have i2 : r₂ ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := ⟨by linarith, by linarith⟩
    have i3 : r₃ ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := ⟨by linarith, by linarith⟩
    have i4 : r₄ ∈ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := ⟨by linarith, by linarith⟩
    rcases hm with hm | hm
    · exact ⟨⟨r₁, i1, hm i1 hx (by linarith), by linarith [lo k hk]⟩, r₄, i4, hm hx i4 (by linarith), by linarith [hi k''' hk''']⟩
    · exact ⟨⟨r₃, i3, hm hx i3 (by linarith), by linarith [lo k'' hk'']⟩, r₂, i2, hm i2 hx (by linarith), by linarith [hi k' hk']⟩
  have eq : ∀ x ∈ Icc (pt A B i 1) (pt A B i 2), g x = G x := by
    intro x hx
    obtain ⟨⟨r, -, h1, h2⟩, r', -, h3, h4⟩ := T x hx.1 hx.2
    have h5 : K k₁ < g r := lt_max_of_lt_right (lt_min lt h2)
    have h6 : g r' < K k₂ := max_lt lt (min_lt_of_right_lt h4)
    have h7 := h5.trans_le h1
    have h8 := h3.trans_lt h6
    rcases max_cases (K k₁) (min (K k₂) (G x)) with ⟨e, -⟩ | ⟨e, -⟩
    · linarith [show g x = K k₁ from e]
    rcases min_cases (K k₂) (G x) with ⟨e2, -⟩ | ⟨e2, -⟩
    · linarith [show g x = K k₂ from e.trans e2]
    · exact e.trans e2
  have sub : Icc (pt A B i 1) (pt A B i 2) ⊆ Icc (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := by
    apply Icc_subset_Icc <;> simp only [pt, Nat.cast_one, Nat.cast_ofNat] <;> linarith
  rcases hm with hm | hm
  · left; intro x hx y hy l; rw [← eq x hx, ← eq y hy]; exact hm (sub hx) (sub hy) l
  · right; intro x hx y hy l; rw [← eq x hx, ← eq y hy]; exact hm (sub hx) (sub hy) l


/-- Convex or concave functions have bounded chord slopes on a smaller interval. -/
lemma slope_of_convex {f : ℝ → ℝ} {a b : ℝ} (ab : a < b) (h : ConvexOn ℝ (Icc a b) f) : ∃ C, SlopeLe f C a ((a + b) / 2) := by
  refine ⟨(f b - f ((a + b) / 2)) / (b - (a + b) / 2), fun x hx y hy hxy => ?_⟩
  rcases hxy.eq_or_lt with rfl | lt
  · simp
  have mb : (a + b) / 2 < b := by linarith
  have h1 : (f y - f x) / (y - x) ≤ (f b - f y) / (b - y) :=
    h.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, le_rfl⟩ lt (by linarith [hy.2])
  have h2 : (f b - f y) / (b - y) ≤ (f b - f ((a + b) / 2)) / (b - (a + b) / 2) := by
    rcases hy.2.eq_or_lt with e | lt'
    · rw [e]
    · exact h.secant_mono (a := b) ⟨by linarith, le_rfl⟩ ⟨hy.1, by linarith⟩ ⟨by linarith, mb.le⟩ (by linarith) (by linarith) hy.2 |> fun h => by
        rwa [← neg_sub (f b), ← neg_sub b, neg_div_neg_eq, ← neg_sub (f b), ← neg_sub b, neg_div_neg_eq] at h
  rw [← div_le_iff₀ (sub_pos.2 lt)]; exact h1.trans h2

/-- The two increments. -/
def Gx (f₁ : ℝ → ℝ) (ξ r : ℝ) : ℝ := f₁ (r + ξ) - f₁ r
def Kx (f₃ : ℝ → ℝ) (ξ k : ℝ) : ℝ := f₃ k - f₃ (k - ξ)

/-- **One of two functions.** -/
theorem one_function (AB : A < B) (w : B - A ≤ d - c) (η0 : 0 < η) (c₁ : ContinuousOn f₁ (Icc A (B + η))) (c₃ : ContinuousOn f₃ (Icc (c - η) d))
    (H : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∃ E, SameSign (Gx f₁ ξ) (Kx f₃ ξ) E A B c d) :
    (∃ a b, A ≤ a ∧ a < b ∧ b ≤ B ∧ (ConvexOn ℝ (Icc a b) f₁ ∨ ConcaveOn ℝ (Icc a b) f₁ ∨ ∃ C, SlopeLe f₁ C a b)) ∨ ∃ C, SlopeLe f₃ C c d := by
  have cd : c < d := by linarith
  have c1 : ContinuousOn f₁ (Icc A B) := c₁.mono (Icc_subset_Icc le_rfl (by linarith))
  have c3 : ContinuousOn f₃ (Icc c d) := c₃.mono (Icc_subset_Icc (by linarith) le_rfl)
  by_contra! hn
  obtain ⟨n1, n3⟩ := hn
  have pos : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < ξ := self_mem_nhdsWithin
  have small : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ < η := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds η0)
  have ptm : ∀ i j : Fin 3, A ≤ pt A B i j ∧ pt A B i j < pt A B i (j + 1 : ℕ) ∧ pt A B i (j + 1 : ℕ) ≤ B := by
    intro i j
    have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have u0 : 0 < (B - A) / 3 := by linarith
    simp only [pt]; push_cast
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ ((i : ℕ) + ((j : ℕ) : ℝ) / 3) * ((B - A) / 3) := by positivity
      linarith
    · have := mul_lt_mul_of_pos_right (show ((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) / 3 < (i : ℕ) + (((j : ℕ) : ℝ) + 1) / 3 by linarith) u0
      linarith
    · have := mul_le_mul_of_nonneg_right (show ((i : ℕ) : ℝ) + (((j : ℕ) : ℝ) + 1) / 3 ≤ 3 by linarith) u0.le
      linarith
  -- `ParW630.lemma7` on the nine boxes
  have nine : ∀ i j : Fin 3, ∀ᶠ ξ in 𝓝[>] (0 : ℝ), Both (Gx f₁ ξ) (Kx f₃ ξ) (pt A B i j) (pt A B i (j + 1 : ℕ)) c d := by
    intro i j
    obtain ⟨p1, p2, p3⟩ := ptm i j
    have s1 : ContinuousOn f₁ (Icc (pt A B i j) (pt A B i (j + 1 : ℕ))) := c1.mono (Icc_subset_Icc p1 p3)
    refine Eventually.and ?_ ?_
    · by_contra h
      rw [not_eventually] at h
      refine (n1 _ _ p1 p2 p3).2.2 _ (lemma7 cd c3 s1 ((h.and_eventually pos).mono ?_))
      rintro ξ ⟨h, ξ0⟩ r k h1 h2 h3 h4
      push Not at h
      have := h k ⟨h3, by linarith⟩ (r + ξ) ⟨by linarith, h2⟩
      simpa only [Gx, Kx, add_sub_cancel_right] using this
    · by_contra h
      rw [not_eventually] at h
      refine n3 _ (lemma7 p2 s1 c3 ((h.and_eventually pos).mono ?_))
      rintro ξ ⟨h, ξ0⟩ r k h1 h2 h3 h4
      push Not at h
      have := h r ⟨h1, by linarith⟩ (k + ξ) ⟨by linarith, h4⟩
      simpa only [Gx, Kx, add_sub_cancel_right] using this
  have nK : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∃ k ∈ Icc c d, ∃ k' ∈ Icc c d, Kx f₃ ξ k < Kx f₃ ξ k' := by
    by_contra h
    rw [not_eventually] at h
    refine n3 _ (lemma7 cd c3 c3 ((h.and_eventually pos).mono ?_))
    rintro ξ ⟨h, ξ0⟩ r k h1 h2 h3 h4
    push Not at h
    have := h (r + ξ) ⟨by linarith, h2⟩ (k + ξ) ⟨by linarith, h4⟩
    simpa only [Kx, add_sub_cancel_right] using this
  -- monotone on one of three fixed intervals
  have mon : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∃ i : Fin 3, Mon (Gx f₁ ξ) (pt A B i 1) (pt A B i 2) := by
    filter_upwards [H, pos, small, nK, eventually_all.2 fun i => eventually_all.2 (nine i)] with ξ ⟨E, hE⟩ h1 h2 h3 h4
    refine one_xi AB ?_ ?_ w (signs hE) h3 h4
    · exact (c₁.comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub c1
    · exact c3.sub (c₃.comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have no : ∀ i : Fin 3, ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ¬ Mon (Gx f₁ ξ) (pt A B i 1) (pt A B i 2) := by
    intro i
    obtain ⟨p1, p2, p3⟩ := ptm i 1
    simp only [Fin.val_one, Nat.reduceAdd] at p1 p2 p3
    have s1 : ContinuousOn f₁ (Icc (pt A B i 1) (pt A B i 2)) := c1.mono (Icc_subset_Icc p1 p3)
    obtain ⟨m1, m2, -⟩ := n1 _ _ p1 p2 p3
    have pick : ∀ {P : ℝ → Prop}, (∃ᶠ ξ in 𝓝[>] (0 : ℝ), P ξ) → ∀ e > 0, ∃ ξ, 0 < ξ ∧ ξ < e ∧ P ξ := fun h e e0 => by
      obtain ⟨ξ, h1, h2, h3⟩ := (h.and_eventually (pos.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e0)))).exists
      exact ⟨ξ, h2, h3, h1⟩
    have e1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ¬ MonotoneOn (Gx f₁ ξ) (Icc (pt A B i 1) (pt A B i 2)) := by
      by_contra h; simp only [not_eventually, not_not] at h
      refine m1 (Gap.ParW131.convexOn_of_local_midpoint s1 fun t ht e e0 => ?_)
      obtain ⟨ξ, x0, x1, hx⟩ := pick h (min e (t - pt A B i 1)) (lt_min e0 (sub_pos.2 ht.1))
      rw [lt_min_iff] at x1
      refine ⟨ξ, x0, x1.1, ?_⟩
      have := hx (show t - ξ ∈ _ from ⟨by linarith, by linarith [ht.2]⟩) (show t ∈ _ from ⟨ht.1.le, ht.2.le⟩) (by linarith)
      simpa only [Gx, sub_add_cancel] using this
    have e2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ¬ AntitoneOn (Gx f₁ ξ) (Icc (pt A B i 1) (pt A B i 2)) := by
      by_contra h; simp only [not_eventually, not_not] at h
      refine m2 (neg_convexOn_iff.1 (Gap.ParW131.convexOn_of_local_midpoint s1.neg fun t ht e e0 => ?_))
      obtain ⟨ξ, x0, x1, hx⟩ := pick h (min e (t - pt A B i 1)) (lt_min e0 (sub_pos.2 ht.1))
      rw [lt_min_iff] at x1
      refine ⟨ξ, x0, x1.1, ?_⟩
      have := hx (show t - ξ ∈ _ from ⟨by linarith, by linarith [ht.2]⟩) (show t ∈ _ from ⟨ht.1.le, ht.2.le⟩) (by linarith)
      simp only [Gx, sub_add_cancel] at this
      simp only [Pi.neg_apply]; linarith
    filter_upwards [e1, e2] with ξ h1 h2 h
    exact h.elim h1 h2
  obtain ⟨ξ, ⟨i, h1⟩, h2⟩ := (mon.and (eventually_all.2 no)).exists
  exact h2 i h1

/-- **Chord slopes bounded on one side,** for `f₁` on an interval or for `f₃` on `[c, d]`. -/
theorem one_sided (AB : A < B) (w : B - A ≤ d - c) (η0 : 0 < η) (c₁ : ContinuousOn f₁ (Icc A (B + η))) (c₃ : ContinuousOn f₃ (Icc (c - η) d))
    (H : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∃ E, SameSign (Gx f₁ ξ) (Kx f₃ ξ) E A B c d) :
    (∃ a b, A ≤ a ∧ a < b ∧ b ≤ B ∧ OneSided f₁ a b) ∨ ∃ C, SlopeLe f₃ C c d := by
  rcases one_function AB w η0 c₁ c₃ H with ⟨a, b, h1, h2, h3, h | h | ⟨C, h⟩⟩ | h
  · exact .inl ⟨a, (a + b) / 2, h1, by linarith, by linarith, .inl (slope_of_convex h2 h)⟩
  · obtain ⟨C, hC⟩ := slope_of_convex h2 (neg_convexOn_iff.2 h)
    exact .inl ⟨a, (a + b) / 2, h1, by linarith, by linarith, .inr ⟨_, hC.neg⟩⟩
  · exact .inl ⟨a, b, h1, h2, h3, .inl ⟨C, h⟩⟩
  · exact .inr h

/-! ## Relation (4.3) from an increasing function -/

/-- **(4.3).** `P` strictly increasing with `P(f₁(s + q) - f₀(s) - f₂(q)) = f₁(s + q) - 2f₀(s) + f₃(s - q)` on a square `|s - s₀|, |q - q₀| ≤ δ`. -/
lemma increasing_P {P : ℝ → ℝ} {S : Set ℝ} {s₀ q₀ δ : ℝ} (hP : StrictMonoOn P S)
    (h : ∀ s q, |s - s₀| ≤ δ → |q - q₀| ≤ δ → f₁ (s + q) - f₀ s - f₂ q ∈ S ∧ P (f₁ (s + q) - f₀ s - f₂ q) = f₁ (s + q) - 2 * f₀ s + f₃ (s - q))
    (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ δ / 2) :
    SameSign (Gx f₁ ξ) (Kx f₃ ξ) (fun x => f₂ (x / 2 + ξ) - f₂ (x / 2)) (s₀ + q₀ - δ / 2) (s₀ + q₀ + δ / 2) (s₀ - q₀ - δ / 2) (s₀ - q₀ + δ / 2) := by
  intro r hr k hk
  have a1 : |(r + k) / 2 - s₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hk.1, hk.2]
  have a2 : |(r - k) / 2 - q₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hk.1, hk.2]
  have a3 : |(r - k) / 2 + ξ - q₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hk.1, hk.2]
  obtain ⟨m1, e1⟩ := h _ _ a1 a2
  obtain ⟨m2, e2⟩ := h _ _ a1 a3
  rw [show (r + k) / 2 + (r - k) / 2 = r by ring, show (r + k) / 2 - (r - k) / 2 = k by ring] at e1
  rw [show (r + k) / 2 + (r - k) / 2 = r by ring] at m1
  rw [show (r + k) / 2 + ((r - k) / 2 + ξ) = r + ξ by ring, show (r + k) / 2 - ((r - k) / 2 + ξ) = k - ξ by ring] at e2
  rw [show (r + k) / 2 + ((r - k) / 2 + ξ) = r + ξ by ring] at m2
  simp only [Gx, Kx]
  rcases lt_trichotomy (f₁ r - f₀ ((r + k) / 2) - f₂ ((r - k) / 2)) (f₁ (r + ξ) - f₀ ((r + k) / 2) - f₂ ((r - k) / 2 + ξ)) with l | l | l
  · have := hP m1 m2 l
    rw [sign_pos (by linarith), sign_pos (by linarith)]
  · have := congrArg P l
    rw [show f₁ (r + ξ) - f₁ r - (f₂ ((r - k) / 2 + ξ) - f₂ ((r - k) / 2)) = 0 by linarith, show f₁ (r + ξ) - f₁ r - (f₃ k - f₃ (k - ξ)) = 0 by linarith]
  · have := hP m2 m1 l
    rw [sign_neg (by linarith), sign_neg (by linarith)]

/-- **All steps** (a side, `p` increasing). `f₁` near `s₀ + q₀` or `f₃` near `s₀ - q₀` has chord slopes bounded on one side on an interval. -/
theorem bundle_side {P : ℝ → ℝ} {S : Set ℝ} {s₀ q₀ δ : ℝ} (δ0 : 0 < δ) (hP : StrictMonoOn P S)
    (c₁ : ContinuousOn f₁ (Icc (s₀ + q₀ - δ) (s₀ + q₀ + δ))) (c₃ : ContinuousOn f₃ (Icc (s₀ - q₀ - δ) (s₀ - q₀ + δ)))
    (h : ∀ s q, |s - s₀| ≤ δ → |q - q₀| ≤ δ → f₁ (s + q) - f₀ s - f₂ q ∈ S ∧ P (f₁ (s + q) - f₀ s - f₂ q) = f₁ (s + q) - 2 * f₀ s + f₃ (s - q)) :
    (∃ a b, s₀ + q₀ - δ / 2 ≤ a ∧ a < b ∧ b ≤ s₀ + q₀ + δ / 2 ∧ OneSided f₁ a b) ∨ ∃ C, SlopeLe f₃ C (s₀ - q₀ - δ / 2) (s₀ - q₀ + δ / 2) := by
  refine one_sided (η := δ / 2) (by linarith) (by linarith) (by linarith) (c₁.mono (Icc_subset_Icc (by linarith) (by linarith)))
    (c₃.mono (Icc_subset_Icc (by linarith) (by linarith))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < δ / 2 by linarith))] with ξ h1 h2
  exact ⟨_, increasing_P hP h (le_of_lt h1) (le_of_lt h2)⟩

#print axioms one_xi
#print axioms one_function
#print axioms one_sided
#print axioms bundle_side

end Gap.ParW632
