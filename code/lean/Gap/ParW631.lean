import Gap.ParW131

/-!
# ParW631: values that are taken at most twice, and three intervals of monotonicity

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

**In plain words.** `G` and `K` are continuous functions on intervals `[A, B]` and `[c, d]`. Whenever `G` takes a value `γ` at two places, the sets `{K < γ}` and `{K > γ}` are carried into themselves by the shift from one place to the other (`Shared`).

* `euclid`: two periods of one level set are whole multiples of one number, which is at least the length that no period can be shorter than (`long`).
* **`no_alt`**: `G` does not cross a value between two values of `K` three times in alternate senses.
* **`lemma8`**: all values strictly between two values of `K`, but countably many, are taken by `G` at most twice.
* **`repair`**: a continuous function that takes all but countably many values at most twice is monotone on each of three intervals that fill `[A, B]`; so on one of the three equal thirds (`thirds`).
* `halves_false`: an example: each value at most twice, but monotone on neither half.

**The proof.** The quotient of the two gaps takes finitely many values, but is strictly monotone in `γ`; so three crossings cannot occur for all levels.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW631

open Set Filter Topology

variable {G K g : ℝ → ℝ} {A B c d γ a b ρ : ℝ}

/-- `a` is a period of the level `γ` of `K` in the window `[c, d]`. -/
def Per (K : ℝ → ℝ) (c d γ a : ℝ) : Prop := ∀ k ∈ Icc c d, k + a ∈ Icc c d → (K k < γ ↔ K (k + a) < γ) ∧ (γ < K k ↔ γ < K (k + a))

lemma Per.sub (ha : Per K c d γ a) (hb : Per K c d γ b) (a0 : 0 < a) (ab : a ≤ b) (h : a + b ≤ d - c) : Per K c d γ (b - a) := by
  intro k hk hk'
  by_cases h1 : k + b ≤ d
  · have p1 : k + b ∈ Icc c d := ⟨by linarith [hk.1], h1⟩
    have e : k + (b - a) + a = k + b := by ring
    have h2 := ha _ hk' (by rw [e]; exact p1)
    rw [e] at h2
    exact ⟨(hb k hk p1).1.trans h2.1.symm, (hb k hk p1).2.trans h2.2.symm⟩
  · have p1 : k - a ∈ Icc c d := ⟨by linarith, by linarith [hk.2]⟩
    have h2 := ha _ p1 (by rw [sub_add_cancel]; exact hk)
    have e : k - a + b = k + (b - a) := by ring
    have h3 := hb _ p1 (by rw [e]; exact hk')
    rw [sub_add_cancel] at h2; rw [e] at h3
    exact ⟨h2.1.symm.trans h3.1, h2.2.symm.trans h3.2⟩

/-- **No short periods.** -/
lemma long {k k' : ℝ} (hk : k ∈ Icc c d) (hk' : k' ∈ Icc c d) (h1 : K k < γ) (h2 : ∀ x ∈ Icc c d, |x - k'| < ρ → γ < K x) (a0 : 0 < a) (ha : Per K c d γ a) : ρ ≤ a := by
  by_contra! h
  rcases le_total k k' with kk | kk
  · have st : ∀ m : ℕ, k + m * a ≤ k' → K (k + m * a) < γ := by
      intro m
      induction m with
      | zero => intro _; simpa using h1
      | succ m ih =>
        intro hm; push_cast at hm ⊢
        have m0 : 0 ≤ (m : ℝ) * a := by positivity
        have e : k + (m + 1) * a = k + m * a + a := by ring
        rw [e] at hm ⊢
        exact (ha _ ⟨by linarith [hk.1], by linarith [hk'.2]⟩ ⟨by linarith [hk.1], by linarith [hk'.2]⟩).1.1 (ih (by linarith))
    have f1 := Nat.floor_le (div_nonneg (sub_nonneg.2 kk) a0.le)
    have f2 := Nat.lt_floor_add_one ((k' - k) / a)
    rw [le_div_iff₀ a0] at f1; rw [div_lt_iff₀ a0] at f2
    have m0 : 0 ≤ (⌊(k' - k) / a⌋₊ : ℝ) * a := by positivity
    have := h2 (k + ⌊(k' - k) / a⌋₊ * a) ⟨by linarith [hk.1], by linarith [hk'.2]⟩ (by rw [abs_lt]; constructor <;> linarith)
    linarith [st _ (by linarith)]
  · have st : ∀ m : ℕ, k' ≤ k - m * a → K (k - m * a) < γ := by
      intro m
      induction m with
      | zero => intro _; simpa using h1
      | succ m ih =>
        intro hm; push_cast at hm ⊢
        have m0 : 0 ≤ (m : ℝ) * a := by positivity
        have e : k - m * a = k - (m + 1) * a + a := by ring
        have := ih (by linarith)
        rw [e] at this
        exact (ha _ ⟨by linarith [hk'.1], by linarith [hk.2]⟩ ⟨by linarith [hk'.1], by linarith [hk.2]⟩).1.2 this
    have f1 := Nat.floor_le (div_nonneg (sub_nonneg.2 kk) a0.le)
    have f2 := Nat.lt_floor_add_one ((k - k') / a)
    rw [le_div_iff₀ a0] at f1; rw [div_lt_iff₀ a0] at f2
    have m0 : 0 ≤ (⌊(k - k') / a⌋₊ : ℝ) * a := by positivity
    have := h2 (k - ⌊(k - k') / a⌋₊ * a) ⟨by linarith [hk'.1], by linarith [hk.2]⟩ (by rw [abs_lt]; constructor <;> linarith)
    linarith [st _ (by linarith)]

/-- **The group of periods is `eℤ`,** in the form that is used. -/
lemma euclid (L : ∀ e, 0 < e → Per K c d γ e → ρ ≤ e) : ∀ (N : ℕ) (a b : ℝ), a + b ≤ N * ρ → 0 < a → 0 < b → a + b ≤ d - c → Per K c d γ a → Per K c d γ b →
    ∃ (e : ℝ) (m n : ℕ), ρ ≤ e ∧ a = m * e ∧ b = n * e := by
  intro N
  induction N with
  | zero => intro a b h a0 b0; simp at h; linarith
  | succ N ih =>
    intro a b h a0 b0 w ha hb
    push_cast at h
    rcases lt_trichotomy a b with ab | rfl | ab
    · obtain ⟨e, m, n, h1, h2, h3⟩ := ih a (b - a) (by linarith [L a a0 ha]) a0 (sub_pos.2 ab) (by linarith) ha (ha.sub hb a0 ab.le w)
      exact ⟨e, m, m + n, h1, h2, by push_cast; linarith⟩
    · exact ⟨a, 1, 1, L a a0 ha, by simp, by simp⟩
    · obtain ⟨e, m, n, h1, h2, h3⟩ := ih (a - b) b (by linarith [L b b0 hb]) (sub_pos.2 ab) b0 (by linarith) (hb.sub ha b0 ab.le (by linarith)) hb
      exact ⟨e, m + n, n, h1, by push_cast; linarith, h3⟩

/-! ## Crossing points -/

/-- First place where a rising function reaches the value `γ`. -/
lemma rise {p q γ₁ γ₂ : ℝ} (pq : p ≤ q) (cG : ContinuousOn G (Icc p q)) (h1 : G p < γ₁) (h2 : γ₂ < G q) :
    ∃ r : ℝ → ℝ, StrictMonoOn r (Icc γ₁ γ₂) ∧ ∀ γ ∈ Icc γ₁ γ₂, r γ ∈ Icc p q ∧ G (r γ) = γ := by
  let S : ℝ → Set ℝ := fun γ => Icc p q ∩ G ⁻¹' Ici γ
  have cS : ∀ γ, IsCompact (S γ) := fun γ => isCompact_Icc.of_isClosed_subset (cG.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have nS : ∀ γ ∈ Icc γ₁ γ₂, (S γ).Nonempty := fun γ hγ => ⟨q, ⟨pq, le_rfl⟩, show γ ≤ G q by linarith [hγ.2]⟩
  have mS : ∀ γ ∈ Icc γ₁ γ₂, sInf (S γ) ∈ S γ := fun γ hγ => (cS γ).sInf_mem (nS γ hγ)
  have eq : ∀ γ ∈ Icc γ₁ γ₂, G (sInf (S γ)) = γ := by
    intro γ hγ
    obtain ⟨h3, h4⟩ := mS γ hγ
    refine le_antisymm ?_ h4
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc h3.1 (cG.mono (Icc_subset_Icc le_rfl h3.2)) (show γ ∈ Icc _ _ from ⟨by linarith [hγ.1], h.le⟩)
    have : sInf (S γ) ≤ x := csInf_le (cS γ).bddBelow ⟨⟨hx.1, hx.2.trans h3.2⟩, hx'.ge⟩
    rw [le_antisymm hx.2 this] at hx'; linarith
  refine ⟨fun γ => sInf (S γ), ?_, fun γ hγ => ⟨(mS γ hγ).1, eq γ hγ⟩⟩
  intro γ hγ γ' hγ' lt
  refine lt_of_le_of_ne (csInf_le_csInf (cS γ).bddBelow (nS γ' hγ') fun x hx => ⟨hx.1, lt.le.trans hx.2⟩) fun h => ?_
  have h1 := eq γ hγ
  have h2 := eq γ' hγ'
  simp only at h; rw [h] at h1; linarith

/-- The same for a falling function. -/
lemma fall {p q γ₁ γ₂ : ℝ} (pq : p ≤ q) (cG : ContinuousOn G (Icc p q)) (h1 : γ₂ < G p) (h2 : G q < γ₁) :
    ∃ r : ℝ → ℝ, StrictAntiOn r (Icc γ₁ γ₂) ∧ ∀ γ ∈ Icc γ₁ γ₂, r γ ∈ Icc p q ∧ G (r γ) = γ := by
  obtain ⟨r, r1, r2⟩ := rise (G := fun x => -G x) (γ₁ := -γ₂) (γ₂ := -γ₁) pq cG.neg (neg_lt_neg h1) (neg_lt_neg h2)
  have m : ∀ γ ∈ Icc γ₁ γ₂, -γ ∈ Icc (-γ₂) (-γ₁) := fun γ h => ⟨neg_le_neg h.2, neg_le_neg h.1⟩
  exact ⟨fun γ => r (-γ), fun γ h γ' h' l => r1 (m _ h') (m _ h) (neg_lt_neg l), fun γ h => ⟨(r2 _ (m _ h)).1, neg_injective (r2 _ (m _ h)).2⟩⟩

/-! ## No three crossings in alternate senses -/

/-- Equal values of `G` give periods of the level sets of `K`. -/
def Shared (G K : ℝ → ℝ) (A B c d : ℝ) : Prop := ∀ r ∈ Icc A B, ∀ r' ∈ Icc A B, G r = G r' → Per K c d (G r) (r' - r)

/-- `g` passes `γ` up, down, up. -/
def Alt (g : ℝ → ℝ) (A B γ : ℝ) : Prop := ∃ x₁ x₂ x₃ x₄, A ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ ≤ B ∧ g x₁ < γ ∧ γ < g x₂ ∧ g x₃ < γ ∧ γ < g x₄

theorem no_alt (cG : ContinuousOn G (Icc A B)) (cK : ContinuousOn K (Icc c d)) (w : B - A ≤ d - c) (H : Shared G K A B c d)
    {k k' : ℝ} (hk : k ∈ Icc c d) (hk' : k' ∈ Icc c d) (h1 : K k < γ) (h2 : γ < K k') : ¬ Alt G A B γ := by
  rintro ⟨x₁, x₂, x₃, x₄, a1, x12, x23, x34, a4, g1, g2, g3, g4⟩
  obtain ⟨γ₁, l1, l2⟩ := exists_between (max_lt h1 (max_lt g1 g3))
  obtain ⟨γ₂, u1, u2⟩ := exists_between (lt_min h2 (lt_min g2 g4))
  simp only [max_lt_iff] at l1; simp only [lt_min_iff] at u2
  -- no short periods, for all these levels
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ > 0, ∀ x ∈ Icc c d, |x - k'| < ρ → γ₂ < K x := by
    have := (cK k' hk').eventually (lt_mem_nhds u2.1)
    obtain ⟨ρ, ρ0, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
    exact ⟨ρ, ρ0, fun x hx hx' => h (by rwa [Real.dist_eq]) hx⟩
  have L : ∀ y ∈ Icc γ₁ γ₂, ∀ e, 0 < e → Per K c d y e → ρ ≤ e := fun y hy e e0 he =>
    long hk hk' (l1.1.trans_le hy.1) (fun x hx hx' => hy.2.trans_lt (hρ x hx hx')) e0 he
  obtain ⟨r₁, m1, e1⟩ := rise x12.le (cG.mono (Icc_subset_Icc a1 (by linarith))) l1.2.1 u2.2.1
  obtain ⟨r₂, m2, e2⟩ := fall x23.le (cG.mono (Icc_subset_Icc (by linarith) (by linarith))) u2.2.1 l1.2.2
  obtain ⟨r₃, m3, e3⟩ := rise x34.le (cG.mono (Icc_subset_Icc (by linarith) a4)) l1.2.2 u2.2.2
  have o12 : ∀ y ∈ Icc γ₁ γ₂, r₁ y < r₂ y := fun y hy => lt_of_le_of_ne ((e1 y hy).1.2.trans (e2 y hy).1.1) fun h => by
    have h3 : r₁ y = x₂ := le_antisymm (e1 y hy).1.2 (h ▸ (e2 y hy).1.1)
    have h4 := (e1 y hy).2; rw [h3] at h4; linarith [hy.2]
  have o23 : ∀ y ∈ Icc γ₁ γ₂, r₂ y < r₃ y := fun y hy => lt_of_le_of_ne ((e2 y hy).1.2.trans (e3 y hy).1.1) fun h => by
    have h3 : r₂ y = x₃ := le_antisymm (e2 y hy).1.2 (h ▸ (e3 y hy).1.1)
    have h4 := (e2 y hy).2; rw [h3] at h4; linarith [hy.1]
  obtain ⟨N, hN⟩ := exists_nat_ge ((B - A) / ρ)
  rw [div_le_iff₀ ρ0] at hN
  let F : Set ℝ := (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) '' (Iic N ×ˢ Iic N)
  have fF : F.Finite := ((finite_Iic N).prod (finite_Iic N)).image _
  have inF : MapsTo (fun y => (r₂ y - r₁ y) / (r₃ y - r₂ y)) (Icc γ₁ γ₂) F := by
    intro y hy
    have p1 := sub_pos.2 (o12 y hy)
    have p2 := sub_pos.2 (o23 y hy)
    have s1 := (e1 y hy).1.1; have s3 := (e3 y hy).1.2
    have q1 : r₁ y ∈ Icc A B := ⟨by linarith, by linarith⟩
    have q2 : r₂ y ∈ Icc A B := ⟨by linarith, by linarith⟩
    have q3 : r₃ y ∈ Icc A B := ⟨by linarith, by linarith⟩
    have P1 := H _ q1 _ q2 ((e1 y hy).2.trans (e2 y hy).2.symm)
    have P2 := H _ q2 _ q3 ((e2 y hy).2.trans (e3 y hy).2.symm)
    rw [(e1 y hy).2] at P1; rw [(e2 y hy).2] at P2
    obtain ⟨e, m, n, he, hm, hn⟩ := euclid (L y hy) N _ _ (by linarith) p1 p2 (by linarith) P1 P2
    have e0 : 0 < e := ρ0.trans_le he
    have bd : ∀ i : ℕ, (i : ℝ) * e ≤ B - A → i ≤ N := fun i hi => by
      have h5 : (i : ℝ) * ρ ≤ N * ρ := (mul_le_mul_of_nonneg_left he i.cast_nonneg).trans (hi.trans hN)
      exact_mod_cast le_of_mul_le_mul_right h5 ρ0
    refine ⟨(m, n), ⟨bd m (by linarith), bd n (by linarith)⟩, ?_⟩
    simp only; rw [hm, hn, mul_div_mul_right _ _ e0.ne']
  have anti : StrictAntiOn (fun y => (r₂ y - r₁ y) / (r₃ y - r₂ y)) (Icc γ₁ γ₂) := by
    intro y hy y' hy' lt
    have t1 := m1 hy hy' lt; have t2 := m2 hy hy' lt; have t3 := m3 hy hy' lt
    exact div_lt_div₀ (by linarith) (by linarith) (sub_pos.2 (o12 y hy)).le (sub_pos.2 (o23 y hy))
  exact infinite_of_injOn_mapsTo anti.injOn inF (Icc_infinite (l2.trans u1)) fF

lemma Per.neg (h : Per K c d γ a) : Per (fun x => -K x) c d (-γ) a := fun k hk hk' =>
  ⟨by rw [neg_lt_neg_iff, neg_lt_neg_iff]; exact (h k hk hk').2, by rw [neg_lt_neg_iff, neg_lt_neg_iff]; exact (h k hk hk').1⟩

lemma Shared.neg (h : Shared G K A B c d) : Shared (fun x => -G x) (fun x => -K x) A B c d := fun r hr r' hr' e => (h r hr r' hr' (neg_injective e)).neg

/-- Down, up, down does not occur either. -/
theorem no_alt' (cG : ContinuousOn G (Icc A B)) (cK : ContinuousOn K (Icc c d)) (w : B - A ≤ d - c) (H : Shared G K A B c d)
    {k k' : ℝ} (hk : k ∈ Icc c d) (hk' : k' ∈ Icc c d) (h1 : K k < γ) (h2 : γ < K k') : ¬ Alt (fun x => -G x) A B (-γ) :=
  no_alt cG.neg cK.neg w H.neg hk' hk (neg_lt_neg h2) (neg_lt_neg h1)

/-- `G = γ` at three places of `[A, B]`. -/
def Thrice (G : ℝ → ℝ) (A B γ : ℝ) : Prop := ∃ r₁ r₂ r₃, A ≤ r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ ≤ B ∧ G r₁ = γ ∧ G r₂ = γ ∧ G r₃ = γ

/-- A value taken three times is crossed three times in alternate senses, or belongs to a countable set. -/
lemma alt_of_thrice (G : ℝ → ℝ) (A B : ℝ) : ∃ C : Set ℝ, C.Countable ∧ ∀ γ ∉ C, Thrice G A B γ → Alt G A B γ ∨ Alt (fun x => -G x) A B (-γ) := by
  refine ⟨Gap.ParW131.LocMinVals G ∪ Neg.neg ⁻¹' Gap.ParW131.LocMinVals (fun x => -G x) ∪ {G A, G B},
    (((Gap.ParW131.locMinVals_countable _).union ((Gap.ParW131.locMinVals_countable _).preimage neg_injective)).union (by simp)), ?_⟩
  rintro γ hγ ⟨r₁, r₂, r₃, h1, h12, h23, h3, e1, e2, e3⟩
  simp only [mem_union, not_or, mem_insert_iff, mem_singleton_iff, mem_preimage] at hγ
  obtain ⟨⟨n1, n2⟩, nA, nB⟩ := hγ
  have h1' : A < r₁ := lt_of_le_of_ne h1 fun h => nA (h ▸ e1.symm)
  have h3' : r₃ < B := lt_of_le_of_ne h3 fun h => nB (h ▸ e3.symm)
  have both : ∀ r, G r = γ → ∀ R > 0, (∃ t, |t - r| ≤ R ∧ G t < γ) ∧ ∃ t, |t - r| ≤ R ∧ γ < G t := by
    intro r hr R R0
    constructor
    · by_contra! h
      exact n1 ⟨r, R, R0, hr, fun t ht => hr ▸ h t ht⟩
    · by_contra! h
      exact n2 ⟨r, R, R0, by simp [hr], fun t ht => neg_le_neg (hr ▸ h t ht)⟩
  obtain ⟨R, R0, l1, l2, l3, l4⟩ : ∃ R > 0, R < r₁ - A ∧ R < (r₂ - r₁) / 2 ∧ R < (r₃ - r₂) / 2 ∧ R < B - r₃ := by
    obtain ⟨R, h, h'⟩ := exists_between (show (0 : ℝ) < min (min (r₁ - A) ((r₂ - r₁) / 2)) (min ((r₃ - r₂) / 2) (B - r₃)) from
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
    simp only [lt_min_iff] at h'
    exact ⟨R, h, h'.1.1, h'.1.2, h'.2.1, h'.2.2⟩
  obtain ⟨⟨u₁, a1, b1⟩, v₁, c1, d1⟩ := both r₁ e1 R R0
  obtain ⟨⟨u₂, a2, b2⟩, v₂, c2, d2⟩ := both r₂ e2 R R0
  obtain ⟨⟨u₃, a3, b3⟩, v₃, c3, d3⟩ := both r₃ e3 R R0
  rw [abs_le] at a1 c1 a2 c2 a3 c3
  rcases lt_trichotomy u₁ v₁ with h | h | h
  · left; exact ⟨u₁, v₁, u₂, v₃, by linarith, h, by linarith, by linarith, by linarith, b1, d1, b2, d3⟩
  · rw [h] at b1; linarith
  · right; exact ⟨v₁, u₁, v₂, u₃, by linarith, h, by linarith, by linarith, by linarith, neg_lt_neg d1, neg_lt_neg b1, neg_lt_neg d2, neg_lt_neg b3⟩

/-- **At most two places.** All values strictly between two values of `K`, but countably many, are taken by `G` at most twice. -/
theorem lemma8 (cG : ContinuousOn G (Icc A B)) (cK : ContinuousOn K (Icc c d)) (w : B - A ≤ d - c) (H : Shared G K A B c d) :
    {γ | (∃ k ∈ Icc c d, K k < γ) ∧ (∃ k ∈ Icc c d, γ < K k) ∧ Thrice G A B γ}.Countable := by
  obtain ⟨C, cC, hC⟩ := alt_of_thrice G A B
  refine cC.mono ?_
  rintro γ ⟨⟨k, hk, h1⟩, ⟨k', hk', h2⟩, h3⟩
  by_contra h
  rcases hC γ h h3 with h4 | h4
  · exact no_alt cG cK w H hk hk' h1 h2 h4
  · exact no_alt' cG cK w H hk hk' h1 h2 h4

/-! ## Three intervals of monotonicity -/

/-- Monotone in one of the two senses. -/
def Mon (g : ℝ → ℝ) (a b : ℝ) : Prop := MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)

lemma Mon.mono {a' b' : ℝ} (h : Mon g a b) (ha : a ≤ a') (hb : b' ≤ b) : Mon g a' b' := by
  rcases h with h | h
  exacts [.inl (h.mono (Icc_subset_Icc ha hb)), .inr (h.mono (Icc_subset_Icc ha hb))]

lemma Mon.neg (h : Mon (fun x => -g x) a b) : Mon g a b := by
  rcases h with h | h
  exacts [.inr fun x hx y hy l => neg_le_neg_iff.1 (h hx hy l), .inl fun x hx y hy l => neg_le_neg_iff.1 (h hx hy l)]

lemma pieces_aux (h' : ∀ γ, ¬ Alt (fun x => -g x) A B (-γ)) {y z : ℝ} (hy : y ∈ Icc A B) (hz : z ∈ Icc A B) (yz : y ≤ z)
    (My : ∀ x ∈ Icc A B, g x ≤ g y) (mz : ∀ x ∈ Icc A B, g z ≤ g x) : MonotoneOn g (Icc A y) ∧ AntitoneOn g (Icc y z) ∧ MonotoneOn g (Icc z B) := by
  have bad : ∀ {x₁ x₂ x₃ x₄ : ℝ}, A ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ ≤ x₄ → x₄ ≤ B → max (g x₂) (g x₄) < min (g x₁) (g x₃) → False := by
    intro x₁ x₂ x₃ x₄ a1 a2 a3 a4 a5 l
    obtain ⟨γ, g1, g2⟩ := exists_between l
    rw [max_lt_iff] at g1; rw [lt_min_iff] at g2
    refine h' γ ⟨x₁, x₂, x₃, x₄, a1, lt_of_le_of_ne a2 ?_, lt_of_le_of_ne a3 ?_, lt_of_le_of_ne a4 ?_, a5, neg_lt_neg g2.1, neg_lt_neg g1.1, neg_lt_neg g2.2, neg_lt_neg g1.2⟩
    all_goals rintro rfl; linarith [g1.1, g1.2, g2.1, g2.2]
  refine ⟨fun p hp p' hp' l => ?_, fun p hp p' hp' l => ?_, fun p hp p' hp' l => ?_⟩ <;> by_contra! lt
  · have q1 := My p ⟨hp.1, hp.2.trans hy.2⟩
    have q2 := mz p' ⟨hp'.1, hp'.2.trans hy.2⟩
    exact bad hp.1 l hp'.2 yz hz.2 (by rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨lt, by linarith⟩, by linarith, by linarith⟩)
  · have q1 := My p' ⟨hy.1.trans hp'.1, hp'.2.trans hz.2⟩
    have q2 := mz p ⟨hy.1.trans hp.1, hp.2.trans hz.2⟩
    exact bad hy.1 hp.1 l hp'.2 hz.2 (by rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨by linarith, lt⟩, by linarith, by linarith⟩)
  · have q1 := My p ⟨hz.1.trans hp.1, hp.2⟩
    have q2 := mz p' ⟨hz.1.trans hp'.1, hp'.2⟩
    exact bad hy.1 yz hp.1 l hp'.2 (by rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith, lt⟩)

/-- No value is crossed three times in alternate senses ⟹ three intervals of monotonicity. -/
theorem pieces (AB : A ≤ B) (cg : ContinuousOn g (Icc A B)) (h : ∀ γ, ¬ Alt g A B γ) (h' : ∀ γ, ¬ Alt (fun x => -g x) A B (-γ)) :
    ∃ p q, A ≤ p ∧ p ≤ q ∧ q ≤ B ∧ Mon g A p ∧ Mon g p q ∧ Mon g q B := by
  obtain ⟨y, hy, My⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 AB) cg
  obtain ⟨z, hz, mz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 AB) cg
  rcases le_total y z with yz | zy
  · obtain ⟨h1, h2, h3⟩ := pieces_aux h' hy hz yz (fun x hx => My hx) fun x hx => mz hx
    exact ⟨y, z, hy.1, yz, hz.2, .inl h1, .inr h2, .inl h3⟩
  · obtain ⟨h1, h2, h3⟩ := pieces_aux (g := fun x => -g x) (A := A) (B := B) (fun γ => by simpa using h (-γ)) hz hy zy
      (fun x hx => neg_le_neg (mz hx)) fun x hx => neg_le_neg (My hx)
    exact ⟨z, y, hz.1, zy, hy.2, Mon.neg (.inl h1), Mon.neg (.inr h2), Mon.neg (.inl h3)⟩

/-- Three intervals of monotonicity ⟹ monotone on one of the three equal thirds. -/
lemma thirds_of_pieces (AB : A ≤ B) (h : ∃ p q, A ≤ p ∧ p ≤ q ∧ q ≤ B ∧ Mon g A p ∧ Mon g p q ∧ Mon g q B) :
    ∃ i : Fin 3, Mon g (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := by
  obtain ⟨p, q, -, -, -, h1, h2, h3⟩ := h
  have u0 : 0 ≤ (B - A) / 3 := by linarith
  by_cases c1 : A + (B - A) / 3 ≤ p
  · exact ⟨0, h1.mono (by simp) (by simpa using c1)⟩
  by_cases c2 : A + 2 * ((B - A) / 3) ≤ q
  · exact ⟨1, h2.mono (by simp; linarith) (by norm_num; linarith)⟩
  · exact ⟨2, h3.mono (by norm_num; linarith) (by norm_num; linarith)⟩

/-- **Three intervals.** A continuous function on `[A, B]` that takes all values but countably many at most twice is monotone on each of three intervals that fill `[A, B]`. -/
theorem repair (AB : A ≤ B) (cg : ContinuousOn g (Icc A B)) {C : Set ℝ} (cC : C.Countable) (h : ∀ γ ∉ C, ¬ Thrice g A B γ) :
    ∃ p q, A ≤ p ∧ p ≤ q ∧ q ≤ B ∧ Mon g A p ∧ Mon g p q ∧ Mon g q B := by
  have key : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc A B) → ∀ {C : Set ℝ}, C.Countable → (∀ γ ∉ C, ¬ Thrice f A B γ) → ∀ γ, ¬ Alt f A B γ := by
    rintro f cf C cC h γ ⟨x₁, x₂, x₃, x₄, a1, x12, x23, x34, a4, g1, g2, g3, g4⟩
    obtain ⟨y, hyC, hy⟩ := (cC.dense_compl ℝ).exists_between (lt_min g2 g4)
    have hy2 := lt_min_iff.1 hy.2
    obtain ⟨r₁, h1, e1⟩ := intermediate_value_Ioo x12.le (cf.mono (Icc_subset_Icc a1 (by linarith))) (show y ∈ Ioo _ _ from ⟨g1.trans hy.1, hy2.1⟩)
    obtain ⟨r₂, h2, e2⟩ := intermediate_value_Ioo' x23.le (cf.mono (Icc_subset_Icc (by linarith) (by linarith))) (show y ∈ Ioo _ _ from ⟨g3.trans hy.1, hy2.1⟩)
    obtain ⟨r₃, h3, e3⟩ := intermediate_value_Ioo x34.le (cf.mono (Icc_subset_Icc (by linarith) a4)) (show y ∈ Ioo _ _ from ⟨g3.trans hy.1, hy2.2⟩)
    exact h y hyC ⟨r₁, r₂, r₃, a1.trans h1.1.le, h1.2.trans h2.1, h2.2.trans h3.1, h3.2.le.trans a4, e1, e2, e3⟩
  refine pieces AB cg (key cg cC h) fun γ => key (f := fun x => -g x) cg.neg (C := Neg.neg ⁻¹' C) (cC.preimage neg_injective) ?_ _
  rintro γ hγ ⟨r₁, r₂, r₃, a1, a2, a3, a4, e1, e2, e3⟩
  exact h (-γ) hγ ⟨r₁, r₂, r₃, a1, a2, a3, a4, by linarith, by linarith, by linarith⟩

/-- So it is monotone on one of the three equal thirds. -/
theorem thirds (AB : A ≤ B) (cg : ContinuousOn g (Icc A B)) {C : Set ℝ} (cC : C.Countable) (h : ∀ γ ∉ C, ¬ Thrice g A B γ) :
    ∃ i : Fin 3, Mon g (A + (i : ℕ) * ((B - A) / 3)) (A + ((i : ℕ) + 1) * ((B - A) / 3)) := thirds_of_pieces AB (repair AB cg cC h)

/-- An example: `0 ↦ 1/2`, `1/4 ↦ 1`, `3/4 ↦ 0`, `1 ↦ 1/4`, linear in between. -/
noncomputable def zig (x : ℝ) : ℝ := max (min (1 / 2 + 2 * x) (3 / 2 - 2 * x)) (x - 3 / 4)

/-- **"Monotone on one half" is false:** `zig` is continuous, takes each value at most twice, and is monotone on neither half of `[0, 1]`. -/
theorem halves_false : Continuous zig ∧ (∀ γ, ¬ Thrice zig 0 1 γ) ∧ ¬ Mon zig 0 (1 / 2) ∧ ¬ Mon zig (1 / 2) 1 := by
  have z1 : ∀ x, x ≤ 1 / 4 → zig x = 1 / 2 + 2 * x ∨ x < 0 := fun x hx => by
    by_cases h : x < 0
    · exact .inr h
    · left; unfold zig; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  have z2 : ∀ x, 1 / 4 ≤ x → x ≤ 3 / 4 → zig x = 3 / 2 - 2 * x := fun x h1 h2 => by unfold zig; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have z3 : ∀ x, 3 / 4 ≤ x → zig x = x - 3 / 4 := fun x h => by unfold zig; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have v0 : zig 0 = 1 / 2 := by rcases z1 0 (by norm_num) with h | h <;> linarith
  have v1 : zig (1 / 4) = 1 := by rw [z2 _ (by norm_num) (by norm_num)]; norm_num
  have v2 : zig (1 / 2) = 1 / 2 := by rw [z2 _ (by norm_num) (by norm_num)]; norm_num
  have v3 : zig (3 / 4) = 0 := by rw [z3 _ (by norm_num)]; norm_num
  have v4 : zig 1 = 1 / 4 := by rw [z3 _ (by norm_num)]; norm_num
  refine ⟨by unfold zig; fun_prop, ?_, ?_, ?_⟩
  · rintro γ ⟨x, y, z, x0, xy, yz, z1', e1, e2, e3⟩
    have c : ∀ t, 0 ≤ t → t ≤ 1 → (t ≤ 1 / 4 ∧ zig t = 1 / 2 + 2 * t) ∨ (1 / 4 < t ∧ t ≤ 3 / 4 ∧ zig t = 3 / 2 - 2 * t) ∨ (3 / 4 < t ∧ zig t = t - 3 / 4) := by
      intro t t0 t1
      rcases le_or_gt t (1 / 4) with h | h
      · exact .inl ⟨h, (z1 t h).resolve_right (by linarith)⟩
      rcases le_or_gt t (3 / 4) with h' | h'
      · exact .inr (.inl ⟨h, h', z2 t h.le h'⟩)
      · exact .inr (.inr ⟨h', z3 t h'.le⟩)
    rcases c x (by linarith) (by linarith) with h | h | h <;> rcases c y (by linarith) (by linarith) with h' | h' | h' <;>
      rcases c z (by linarith) (by linarith) with h'' | h'' | h'' <;> obtain ⟨_, h⟩ := h <;> obtain ⟨_, h'⟩ := h' <;> obtain ⟨_, h''⟩ := h'' <;>
      linarith
  · rintro (h | h)
    · have := h (show (1 / 4 : ℝ) ∈ _ by constructor <;> norm_num) (show (1 / 2 : ℝ) ∈ _ by constructor <;> norm_num) (by norm_num); linarith
    · have := h (show (0 : ℝ) ∈ _ by constructor <;> norm_num) (show (1 / 4 : ℝ) ∈ _ by constructor <;> norm_num) (by norm_num); linarith
  · rintro (h | h)
    · have := h (show (1 / 2 : ℝ) ∈ _ by constructor <;> norm_num) (show (3 / 4 : ℝ) ∈ _ by constructor <;> norm_num) (by norm_num); linarith
    · have := h (show (3 / 4 : ℝ) ∈ _ by constructor <;> norm_num) (show (1 : ℝ) ∈ _ by constructor <;> norm_num) (by norm_num); linarith

#print axioms no_alt
#print axioms lemma8
#print axioms repair
#print axioms thirds
#print axioms halves_false

end Gap.ParW631
