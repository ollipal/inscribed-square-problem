import Gap.ParW369

/-!
# ParW370: what follows from the rules, and any number of runs

Paper: "Folded arcs in thin strips contain small squares", Corollaries 19, 20 and 21.

**Words.** A *run* is a branch of the paper: a part of the arc that is the graph of a function over the window. A *cap* is a turn: it joins two runs
beyond one end of the window. Squares have the corners `A, B, C, D`, counter-clockwise. The strip is `h < y < h + H`.

* First part, without curves and for every `κ` (`K = κH²`): the rules of Theorem 3 are hypotheses about a relation between runs and about their integrals. `Rules.three_runs` (Corollary 19),
  `Rules.two_folds` (Corollary 20), `Rules.stack` (Corollary 21).
* Second part, for runs of slope `≤ 1/8` and `κ = 1`: `En.rules` (the rules (1) and (2) hold), `turn_pass`, `turn_cap` (rule (3c) for caps on both sides and for both orders of the runs).
  `stackW_light` (Corollary 21, for one simple arc; Corollary 19 is the case of three runs): among `m + 1 ≥ 3` consecutive runs two neighbours enclose an area `≤ H²`.
  `two_folds_light` (Corollary 20). The caps are arbitrary continuous curves.
-/

namespace Gap.ParW370

open Set Filter Topology MeasureTheory
open Complex (I)
open ParW366 (pt Lp)
open ParW369

/-! ## The combinatorial half: rules (1), (2), (3) as hypotheses, for every `κ`

Nothing about curves is used here. `D` is the set of the runs, `Ar p` is the integral of the run `p` over the window, `K = κH²`, and `s` is any sign. So the case of continuous runs follows as soon as its rules are there. -/

section Comb

variable {ρ : Type*} {D : Set ρ} {Ar : ρ → ℝ} {K : ℝ} {s : ρ → ρ → ρ → ρ → Prop}

/-- Rules (1) and (2). `s a b c d` stands for `s(a, b, c, d) = +`. -/
structure Rules (D : Set ρ) (Ar : ρ → ℝ) (K : ℝ) (s : ρ → ρ → ρ → ρ → Prop) : Prop where
  rot : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, ¬ (a = b ∧ b = c ∧ c = d) → (s b c d a ↔ ¬ s a b c d)
  area : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, ¬ (a = b ∧ b = c ∧ c = d) → s a b c d → -K ≤ Ar a - Ar b + Ar c - Ar d

lemma Rules.neg (R : Rules D Ar K s) {a b c d : ρ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) (ne : ¬ (a = b ∧ b = c ∧ c = d)) (n : ¬ s a b c d) : Ar a - Ar b + Ar c - Ar d ≤ K := by
  have := R.area b hb c hc d hd a ha (fun h => ne ⟨by rw [h.1, h.2.1, h.2.2], h.1, h.2.1⟩) ((R.rot a ha b hb c hc d hd ne).2 n)
  linarith

/-- **Corollary 19 from the rules.** `c₁` is (3c) at the cap `U`–`M`, `c₂` the half turn of (3c) at the cap `M`–`V`. -/
theorem Rules.three_runs (R : Rules D Ar K s) {U M V : ρ} (hU : U ∈ D) (hM : M ∈ D) (hV : V ∈ D) (h₁ : U ≠ M) (h₂ : M ≠ V) (c₁ : s U M V U ↔ s U M V M) (c₂ : s U M V M ↔ s U V V M) : Ar U - Ar M ≤ K ∨ Ar M - Ar V ≤ K := by
  by_cases k : s U M V M
  · right; linarith [R.area U hU M hM V hV U hU (fun h => h₁ h.1) (c₁.2 k)]
  · left; linarith [R.neg hU hV hV hM (fun h => h₂ h.2.2.symm) (fun h => k (c₂.2 h))]

/-- **Corollary 20 from the rules.** `c₁` is (3b) at the cap `U`–`X`, `c₂` the half turn of (3b) at the cap `X'`–`U'`. -/
theorem Rules.two_folds (R : Rules D Ar K s) {U X X' U' : ρ} (hU : U ∈ D) (hX : X ∈ D) (hX' : X' ∈ D) (hU' : U' ∈ D) (h₁ : U ≠ X) (h₂ : X' ≠ U') (c₁ : s U X' U' U ↔ s U X' U' X) (c₂ : s U X' U' X ↔ s U U' U' X) : Ar U - Ar X ≤ K ∨ Ar X' - Ar U' ≤ K := by
  by_cases k : s U X' U' X
  · right; linarith [R.area U hU X' hX' U' hU' U hU (fun h => h₂ h.2.1) (c₁.2 k)]
  · left; linarith [R.neg hU hU' hU' hX (fun h => h₁ (h.1.trans h.2.2)) (fun h => k (c₂.2 h))]

/-- `y` is strictly between `x` and `z`. -/
def Btw (x y z : ℝ) : Prop := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

/-- "`r'` is further from `k` than `r`", in terms of heights and of `n = (s(r', k, r, k) = +)`. -/
def Fur (n : Prop) (r' k r : ℝ) : Prop := (k < r' ∧ r < k ∧ n) ∨ (r' < k ∧ k < r ∧ ¬ n) ∨ Btw k r r'

lemma Fur.neg {n : Prop} {r' k r : ℝ} (F : Fur n r' k r) : Fur (¬ n) (-r') (-k) (-r) := by
  rcases F with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr (Or.inl ⟨by linarith, by linarith, not_not.2 c⟩)
  · exact Or.inl ⟨by linarith, by linarith, c⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
lemma Fur.asymm {n : Prop} {r' k r : ℝ} (F : Fur n r' k r) (F' : Fur n r k r') : False := by
  rcases F with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases F' with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;> first | linarith | exact c' c | exact c c'
lemma Fur.total {n : Prop} {r' k r : ℝ} (h1 : r' ≠ k) (h2 : r ≠ k) (h3 : r ≠ r') : Fur n r' k r ∨ Fur n r k r' := by
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b
  · rcases lt_or_gt_of_ne h3 with c | c
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, a⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨c, b⟩)))
  · by_cases k : n
    · exact Or.inr (Or.inl ⟨b, a, k⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨a, b, k⟩))
  · by_cases k : n
    · exact Or.inl (Or.inl ⟨a, b, k⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, a, k⟩))
  · rcases lt_or_gt_of_ne h3 with c | c
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨b, c⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, c⟩)))

/-- What rule (2) says about a sign `n` whose quadruple has the area `x`. -/
def Say (K : ℝ) (n : Prop) (x : ℝ) : Prop := (n → -K ≤ x) ∧ (¬ n → x ≤ K)
lemma Say.neg {n : Prop} {x : ℝ} (h : Say K n x) : Say K (¬ n) (-x) := ⟨fun k => by linarith [h.2 k], fun k => by linarith [h.1 (not_not.1 k)]⟩

/-- **A local minimum is light**. Runs `1, 2, 3, 4` with heights `yᵢ` and areas `xᵢ`; the caps `{1, 2}` and `{3, 4}` are on one side. `Nij…`: the signs `s(a, k, b, k)`; `T…`: the signs of the quadruples of area `b - k`; `E₁`, `E₂`: the product rule. If `1` is further from `2` than `3`, and `4` further from `3` than `2`, one of the three gaps is light. -/
lemma min_comb {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ} {N₁ N₁' T₁ T₁' N₂ N₂' T₂ T₂' : Prop} (K0 : 0 ≤ K)
    (m12 : y₁ < y₂ → x₁ ≤ x₂) (m21 : y₂ < y₁ → x₂ ≤ x₁) (m23 : y₂ < y₃ → x₂ ≤ x₃) (m32 : y₃ < y₂ → x₃ ≤ x₂) (m34 : y₃ < y₄ → x₃ ≤ x₄) (m43 : y₄ < y₃ → x₄ ≤ x₃) (m13 : y₁ < y₃ → x₁ ≤ x₃) (m31 : y₃ < y₁ → x₃ ≤ x₁) (m24 : y₂ < y₄ → x₂ ≤ x₄) (m42 : y₄ < y₂ → x₄ ≤ x₂) (m14 : y₁ < y₄ → x₁ ≤ x₄) (m41 : y₄ < y₁ → x₄ ≤ x₁)
    (n₁ : Say K N₁ (x₁ + x₃ - 2 * x₂)) (n₁' : Say K N₁' (x₁ + x₄ - 2 * x₂)) (t₁ : Say K T₁ (x₃ - x₂)) (t₁' : Say K T₁' (x₄ - x₂))
    (n₂ : Say K N₂ (x₄ + x₂ - 2 * x₃)) (n₂' : Say K N₂' (x₄ + x₁ - 2 * x₃)) (t₂ : Say K T₂ (x₂ - x₃)) (t₂' : Say K T₂' (x₁ - x₃))
    (E₁ : (T₁ ↔ T₁') ↔ (N₁ ↔ N₁')) (E₂ : (T₂ ↔ T₂') ↔ (N₂ ↔ N₂')) (F₁ : Fur N₁ y₁ y₂ y₃) (F₂ : Fur N₂ y₄ y₃ y₂) (il : Btw y₁ y₃ y₂ ↔ Btw y₁ y₄ y₂) (d14 : y₁ ≠ y₄) : |x₁ - x₂| ≤ K ∨ |x₂ - x₃| ≤ K ∨ |x₃ - x₄| ≤ K := by
  -- the case `y₃ < y₂`; the other one is its image under the reflection in a horizontal line
  have key : ∀ {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ} {N₁ N₁' T₁ T₁' N₂ N₂' T₂ T₂' : Prop}, (y₁ < y₂ → x₁ ≤ x₂) → (y₂ < y₁ → x₂ ≤ x₁) → (y₂ < y₃ → x₂ ≤ x₃) → (y₃ < y₂ → x₃ ≤ x₂) → (y₃ < y₄ → x₃ ≤ x₄) → (y₄ < y₃ → x₄ ≤ x₃) → (y₁ < y₃ → x₁ ≤ x₃) → (y₃ < y₁ → x₃ ≤ x₁) → (y₂ < y₄ → x₂ ≤ x₄) → (y₄ < y₂ → x₄ ≤ x₂) → (y₁ < y₄ → x₁ ≤ x₄) → (y₄ < y₁ → x₄ ≤ x₁) →
      Say K N₁ (x₁ + x₃ - 2 * x₂) → Say K N₁' (x₁ + x₄ - 2 * x₂) → Say K T₁ (x₃ - x₂) → Say K T₁' (x₄ - x₂) → Say K N₂ (x₄ + x₂ - 2 * x₃) → Say K N₂' (x₄ + x₁ - 2 * x₃) → Say K T₂ (x₂ - x₃) → Say K T₂' (x₁ - x₃) →
      ((T₁ ↔ T₁') ↔ (N₁ ↔ N₁')) → ((T₂ ↔ T₂') ↔ (N₂ ↔ N₂')) → Fur N₁ y₁ y₂ y₃ → Fur N₂ y₄ y₃ y₂ → (Btw y₁ y₃ y₂ ↔ Btw y₁ y₄ y₂) → y₁ ≠ y₄ → y₃ < y₂ → |x₁ - x₂| ≤ K ∨ |x₂ - x₃| ≤ K ∨ |x₃ - x₄| ≤ K := by
    intro x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ N₁ N₁' T₁ T₁' N₂ N₂' T₂ T₂' m12 m21 m23 m32 m34 m43 m13 m31 m24 m42 m14 m41 n₁ n₁' t₁ t₁' n₂ n₂' t₂ t₂' E₁ E₂ F₁ F₂ il d14 o
    by_contra! no
    obtain ⟨h1, h2, h3⟩ := no
    have e := m32 o
    rw [abs_of_nonneg (by linarith)] at h2
    have F₁ : (y₂ < y₁ ∧ N₁) ∨ (y₁ < y₃) := by
      rcases F₁ with ⟨a, -, c⟩ | ⟨-, b, -⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, c⟩
      · linarith
      · linarith
      · exact Or.inr a
    have F₂ : (y₄ < y₃ ∧ ¬ N₂) ∨ (y₂ < y₄) := by
      rcases F₂ with ⟨-, b, -⟩ | ⟨a, -, c⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · linarith
      · exact Or.inl ⟨a, c⟩
      · exact Or.inr b
      · linarith
    rcases F₁ with ⟨a, k⟩ | a <;> rcases F₂ with ⟨b, k'⟩ | b
    · -- Case 1: `1` above `2`, `4` below `3`
      have c2 := m43 b; have c3 := m42 (b.trans o); have c4 := m31 (o.trans a)
      have q1 : ¬ T₁ := fun t => by linarith [t₁.1 t]
      have q2 : ¬ T₁' := fun t => by linarith [t₁'.1 t]
      have q3 : N₁' := (E₁.1 (iff_of_false q1 q2)).1 k
      have q4 : T₂ := by by_contra t; linarith [t₂.2 t]
      have q5 : T₂' := by by_contra t; linarith [t₂'.2 t, m21 a]
      have q6 : ¬ N₂' := fun h => k' ((E₂.1 (iff_of_true q4 q5)).2 h)
      linarith [n₁'.1 q3, n₂'.2 q6]
    · -- Case 3: `4` above `2`; the cap `{3, 4}` goes round `{1, 2}`
      have nb : ¬ Btw y₁ y₃ y₂ := by rintro (⟨p, q⟩ | ⟨p, q⟩) <;> linarith
      have c1 : y₁ < y₄ := lt_of_le_of_ne (by by_contra! c; exact nb (il.2 (Or.inr ⟨b, c⟩))) d14
      have c2 := m21 a; have c3 := m24 b; have c4 := m34 (o.trans b)
      rw [abs_of_nonneg (by linarith)] at h1
      rw [abs_of_nonpos (by linarith)] at h3
      have c5 := m14 c1
      have q1 : T₁' := by by_contra t; linarith [t₁'.2 t]
      have q2 : N₁' := by by_contra t; linarith [n₁'.2 t]
      have q3 : T₁ := (E₁.2 (iff_of_true k q2)).2 q1
      linarith [t₁.1 q3]
    · -- Case 2: the cap `{1, 2}` goes round `{3, 4}`
      have c : Btw y₁ y₄ y₂ := il.1 (Or.inl ⟨a, o⟩)
      have c1 : y₁ < y₄ := by rcases c with ⟨p, q⟩ | ⟨p, q⟩ <;> linarith
      have c2 := m43 b; have c3 := m14 c1; have c4 := m13 a
      rw [abs_of_nonneg (by linarith)] at h3
      have q1 : ¬ T₂' := fun t => by linarith [t₂'.1 t]
      have q2 : ¬ N₂' := fun t => by linarith [n₂'.1 t]
      have q3 : ¬ T₂ := fun t => q1 ((E₂.2 (iff_of_false k' q2)).1 t)
      linarith [t₂.2 q3]
    · -- Case 4: the two caps would cross
      have c := il.1 (Or.inl ⟨a, o⟩)
      rcases c with ⟨p, q⟩ | ⟨p, q⟩ <;> linarith
  have o : y₃ < y₂ ∨ y₂ < y₃ := by
    rcases F₁ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩
    exacts [Or.inl b, Or.inr b, Or.inr a, Or.inl b]
  rcases o with o | o
  · exact key m12 m21 m23 m32 m34 m43 m13 m31 m24 m42 m14 m41 n₁ n₁' t₁ t₁' n₂ n₂' t₂ t₂' E₁ E₂ F₁ F₂ il d14 o
  · have nb : ∀ {a b c : ℝ}, Btw (-a) (-b) (-c) ↔ Btw a b c := fun {a b c} => by
      simp only [Btw, neg_lt_neg_iff]; exact or_comm.trans (or_congr and_comm and_comm)
    have ni : ∀ {a b c d : Prop}, ((a ↔ b) ↔ (c ↔ d)) → ((¬ a ↔ ¬ b) ↔ (¬ c ↔ ¬ d)) := fun h => (not_iff_not.trans h).trans not_iff_not.symm
    have := key (x₁ := -x₁) (x₂ := -x₂) (x₃ := -x₃) (x₄ := -x₄) (y₁ := -y₁) (y₂ := -y₂) (y₃ := -y₃) (y₄ := -y₄) (fun h => neg_le_neg (m21 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m12 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m32 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m23 (neg_lt_neg_iff.1 h)))
      (fun h => neg_le_neg (m43 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m34 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m31 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m13 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m42 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m24 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m41 (neg_lt_neg_iff.1 h))) (fun h => neg_le_neg (m14 (neg_lt_neg_iff.1 h)))
      (by convert n₁.neg using 1; ring) (by convert n₁'.neg using 1; ring) (by convert t₁.neg using 1; ring) (by convert t₁'.neg using 1; ring) (by convert n₂.neg using 1; ring) (by convert n₂'.neg using 1; ring) (by convert t₂.neg using 1; ring) (by convert t₂'.neg using 1; ring)
      (ni E₁) (ni E₂) F₁.neg F₂.neg (nb.trans (il.trans nb.symm)) (fun h => d14 (neg_injective h)) (neg_lt_neg o)
    simpa only [← neg_sub', abs_neg] using this

/-- The two quadruples of area `b - k` at a cap that joins `a` and `k`: `(a, k, b, a)` and `(a, a, b, k)`. Which one rule (3c) compares with `(a, k, b, k)` depends on the side of the cap and on which of its runs is the upper one. -/
def Tr (s : ρ → ρ → ρ → ρ → Prop) (r : Bool) (a k b : ρ) : Prop := if r then s a k b a else s a a b k

lemma Rules.say_Tr (R : Rules D Ar K s) (r : Bool) {a k b : ρ} (ha : a ∈ D) (hk : k ∈ D) (hb : b ∈ D) (h : a ≠ k) : Say K (Tr s r a k b) (Ar b - Ar k) := by
  cases r
  · have ne : ¬ (a = a ∧ a = b ∧ b = k) := fun e => h (e.2.1.trans e.2.2)
    exact ⟨fun t => by linarith [R.area a ha a ha b hb k hk ne (by simpa [Tr] using t)], fun t => by linarith [R.neg ha ha hb hk ne (by simpa [Tr] using t)]⟩
  · have ne : ¬ (a = k ∧ k = b ∧ b = a) := fun e => h e.1
    exact ⟨fun t => by linarith [R.area a ha k hk b hb a ha ne (by simpa [Tr] using t)], fun t => by linarith [R.neg ha hk hb ha ne (by simpa [Tr] using t)]⟩
lemma Rules.say_N (R : Rules D Ar K s) {a k b : ρ} (ha : a ∈ D) (hk : k ∈ D) (hb : b ∈ D) (h : a ≠ k) : Say K (s a k b k) (Ar a + Ar b - 2 * Ar k) := by
  have ne : ¬ (a = k ∧ k = b ∧ b = k) := fun e => h e.1
  exact ⟨fun t => by linarith [R.area a ha k hk b hb k hk ne t], fun t => by linarith [R.neg ha hk hb hk ne t]⟩
/-- "Nearer" is symmetric: `s(a, k, b, k) = s(b, k, a, k)`. -/
lemma Rules.sym (R : Rules D Ar K s) {a k b : ρ} (ha : a ∈ D) (hk : k ∈ D) (hb : b ∈ D) (h : a ≠ k) : s a k b k ↔ s b k a k := by
  have r1 := R.rot a ha k hk b hb k hk fun e => h e.1
  have r2 := R.rot k hk b hb k hk a ha fun e => h (e.1.trans (e.2.1.trans e.2.2)).symm
  rw [r2, r1, not_not]

/-- A strand `b` that passes a cap (rule (3c)) and is far from its run `k` in area: the other run `a` is nearer to `k`. -/
lemma fur_of_pass {T n : Prop} {a k b xk xb : ℝ} (t : Say K T (xb - xk)) (e : T ↔ n) (nb : ¬ Btw a b k) (ak : a ≠ k) (bk : b ≠ k) (ab : a ≠ b) (mb : k < b → xk ≤ xb) (mb' : b < k → xb ≤ xk) (hv : K < |xb - xk|) : Fur n b k a := by
  rcases lt_or_gt_of_ne bk with c | c
  · rw [abs_of_nonpos (by linarith [mb' c])] at hv
    rcases lt_or_gt_of_ne ak with d | d
    · rcases lt_or_gt_of_ne ab with f | f
      · exact (nb (Or.inl ⟨f, c⟩)).elim
      · exact Or.inr (Or.inr (Or.inr ⟨f, d⟩))
    · exact Or.inr (Or.inl ⟨c, d, fun h => by linarith [t.1 (e.2 h)]⟩)
  · rw [abs_of_nonneg (by linarith [mb c])] at hv
    rcases lt_or_gt_of_ne ak with d | d
    · exact Or.inl ⟨c, d, by by_contra h; linarith [t.2 fun x => h (e.1 x)]⟩
    · rcases lt_or_gt_of_ne ab with f | f
      · exact Or.inr (Or.inr (Or.inl ⟨d, f⟩))
      · exact (nb (Or.inr ⟨c, f⟩)).elim

/-- **Corollary 21 from the rules, for every `κ`.** Runs `0, …, m`, `m ≥ 2`; the cap `k` joins `k` and `k + 1`; the caps `k` and `k + 2` are on the same side. `ht` is the order of the runs from bottom to top. Hypotheses besides (1), (2):
* `first`, `last`: run `0` passes the cap `{1, 2}` and run `m` the cap `{m - 2, m - 1}`: rule (3c), and the strand that passes is not between the two runs of the cap;
* `prod`: the product rule for the caps `{j, j + 1}` and `{j + 2, j + 3}`, in both roles; `il`: these two caps do not interlace.
Then two consecutive runs enclose an area `≤ K`. -/
theorem Rules.stack {Ar : ℕ → ℝ} {s : ℕ → ℕ → ℕ → ℕ → Prop} {m : ℕ} (R : Rules {i | i ≤ m} Ar K s) (K0 : 0 ≤ K) (hm : 2 ≤ m) {ht : ℕ → ℝ} (inj : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → ht i ≠ ht j) (mono : ∀ i ≤ m, ∀ j ≤ m, ht i < ht j → Ar i ≤ Ar j)
    (first : ¬ Btw (ht 2) (ht 0) (ht 1) ∧ ∃ r, (Tr s r 2 1 0 ↔ s 2 1 0 1))
    (last : ∀ j, j + 2 = m → ¬ Btw (ht j) (ht (j + 2)) (ht (j + 1)) ∧ ∃ r, (Tr s r j (j + 1) (j + 2) ↔ s j (j + 1) (j + 2) (j + 1)))
    (prod : ∀ j, j + 3 ≤ m → (∃ r, (Tr s r j (j + 1) (j + 2) ↔ Tr s r j (j + 1) (j + 3)) ↔ (s j (j + 1) (j + 2) (j + 1) ↔ s j (j + 1) (j + 3) (j + 1))) ∧
      ∃ r, (Tr s r (j + 3) (j + 2) (j + 1) ↔ Tr s r (j + 3) (j + 2) j) ↔ (s (j + 3) (j + 2) (j + 1) (j + 2) ↔ s (j + 3) (j + 2) j (j + 2)))
    (il : ∀ j, j + 3 ≤ m → (Btw (ht j) (ht (j + 2)) (ht (j + 1)) ↔ Btw (ht j) (ht (j + 3)) (ht (j + 1)))) : ∃ k < m, |Ar k - Ar (k + 1)| ≤ K := by
  by_contra! no
  have D3 : ∀ {i}, i ≤ m → i ∈ {i | i ≤ m} := fun h => h
  have d0 : Fur (s 0 1 2 1) (ht 0) (ht 1) (ht 2) := by
    obtain ⟨nb, r, e⟩ := first
    exact fur_of_pass (R.say_Tr r (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by norm_num)) (e.trans (R.sym (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by norm_num))) nb (inj _ hm _ (by omega) (by norm_num)) (inj _ (by omega) _ (by omega) (by norm_num)) (inj _ hm _ (by omega) (by norm_num)) (mono _ (by omega) _ (by omega)) (mono _ (by omega) _ (by omega)) (no 0 (by omega))
  have e0 : Fur (s (m - 2) (m - 2 + 1) (m - 2 + 2) (m - 2 + 1)) (ht (m - 2 + 2)) (ht (m - 2 + 1)) (ht (m - 2)) := by
    obtain ⟨nb, r, e⟩ := last (m - 2) (by omega)
    exact fur_of_pass (R.say_Tr r (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) e nb (inj _ (by omega) _ (by omega) (by omega)) (inj _ (by omega) _ (by omega) (by omega)) (inj _ (by omega) _ (by omega) (by omega)) (mono _ (by omega) _ (by omega)) (mono _ (by omega) _ (by omega)) (by rw [abs_sub_comm]; exact no (m - 2 + 1) (by omega))
  obtain ⟨j, hj, F₁, F₂⟩ := ParW367.local_min hm (D := fun k => Fur (s k (k + 1) (k + 2) (k + 1)) (ht k) (ht (k + 1)) (ht (k + 2))) (E := fun k => Fur (s k (k + 1) (k + 2) (k + 1)) (ht (k + 2)) (ht (k + 1)) (ht k))
    (fun k hk => Fur.total (inj _ (by omega) _ (by omega) (by omega)) (inj _ (by omega) _ (by omega) (by omega)) (inj _ (by omega) _ (by omega) (by omega))) (fun k _ F F' => F.asymm F') d0 e0
  obtain ⟨⟨r, E₁⟩, r', E₂⟩ := prod j hj
  have F₂ : Fur (s (j + 3) (j + 2) (j + 1) (j + 2)) (ht (j + 3)) (ht (j + 2)) (ht (j + 1)) := by
    rw [R.sym (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)]; exact F₂
  have M := fun a b (ha : a ≤ m) (hb : b ≤ m) => mono a ha b hb
  rcases min_comb K0 (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega)) (M _ _ (by omega) (by omega))
    (R.say_N (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_N (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_Tr r (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_Tr r (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_N (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_N (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_Tr r' (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) (R.say_Tr r' (D3 (by omega)) (D3 (by omega)) (D3 (by omega)) (by omega)) E₁ E₂ F₁ F₂ (il j hj) (inj _ (by omega) _ (by omega) (by omega)) with k | k | k
  · exact absurd k (not_le.2 (no j (by omega)))
  · exact absurd k (not_le.2 (no (j + 1) (by omega)))
  · exact absurd k (not_le.2 (no (j + 2) (by omega)))

end Comb

/-! ## Caps on both sides, both orders of the runs -/

section Sides

open ParW367 (PS NoSq Bl nn mir flop flip_inj flop_inj flop_flop flip_flip flip_cont flop_cont flip_re flip_im flop_re flop_im nosq_refl flip_dist flop_dist flip_sq flop_sq)
open ParW366 (DArc pt_re pt_im)

variable {S A G W : Set ℂ} {L R H h X x₁ x₂ : ℝ} {a k b b' p q f g r r' f₁ f₂ f₃ f₄ : ℝ → ℝ} {s : ℂ → ℝ} {t : ℝ}

/-- A square-free set in the strip, a window of length `≥ 8H`. -/
structure En (S : Set ℂ) (L R H h : ℝ) : Prop where
  H0 : 0 < H
  LR : 8 * H ≤ R - L
  st : ∀ z ∈ S, h < z.im ∧ z.im < h + H
  N : NoSq S H

lemma En.flip (E : En S L R H h) : En (ParW367.flip '' S) L R H (-h - H) :=
  ⟨E.H0, E.LR, by rintro _ ⟨z, hz, rfl⟩; have := E.st z hz; simp only [flip_im]; constructor <;> linarith, nosq_refl flip_flip flip_dist flip_sq E.N⟩
lemma En.flop (E : En S L R H h) : En (ParW367.flop '' S) (-R) (-L) H h :=
  ⟨E.H0, by linarith [E.LR], by rintro _ ⟨z, hz, rfl⟩; exact E.st z hz, nosq_refl flop_flop flop_dist flop_sq E.N⟩

lemma _root_.Gap.ParW369.Rn.nn (r : Rn S L R H h f) : Rn (ParW367.flip '' S) L R H (-h - H) (nn f) :=
  ⟨ParW367.nn_Lp r.lp, fun x => by have := r.rg x; simp only [ParW367.nn]; constructor <;> linarith, fun x hx => ⟨_, r.mem x hx, by apply Complex.ext <;> simp [ParW367.nn]⟩⟩
lemma _root_.Gap.ParW369.Rn.mir (r : Rn S L R H h f) : Rn (ParW367.flop '' S) (-R) (-L) H h (mir f) :=
  ⟨ParW367.mir_Lp r.lp, fun x => r.rg (-x), fun x hx => ⟨_, r.mem (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, by apply Complex.ext <;> simp [ParW367.mir]⟩⟩

lemma _root_.Gap.ParW369.RCw.symm (h : RCw A L R f g) : RCw A L R g f := by
  obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := h
  have n : ∀ {u v r : ℝ}, r ∈ Icc (-v) (-u) → -r ∈ Icc u v := fun hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨fun t => γ (-t), -b₂, -b₁, -a₂, -a₁, ⟨D.cont.comp continuous_neg, le_rfl, by linarith [D.o4], by linarith [D.o3], by linarith [D.o2], fun r hr => ?_, fun r hr => D.cap _ (n hr), fun x hx y hy xy => D.mM (n hy) (n hx) (by linarith), fun r hr => D.gM _ (n hr), by simp only [neg_neg, D.l4], by simp only [neg_neg, D.l3], fun x hx y hy xy => D.mU (n hy) (n hx) (by linarith), fun r hr => D.gU _ (n hr), by simp only [neg_neg, D.l2], by simp only [neg_neg, D.l1]⟩, ?_⟩
  · have : r = -b₂ := le_antisymm hr.2 hr.1
    simp only [this, neg_neg, D.l4, le_refl]
  · rw [← im]; ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, n ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [neg_neg]⟩
lemma _root_.Gap.ParW369.RCw.flip (h : RCw A L R f g) : RCw (ParW367.flip '' A) L R (nn f) (nn g) := by
  obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := h
  exact ⟨fun t => ParW367.flip (γ t), a₁, a₂, b₁, b₂, ⟨flip_cont.comp D.cont, D.o1, D.o2, D.o3, D.o4, D.pre, D.cap, D.mU, fun r hr => by simp only [flip_re, flip_im, D.gU r hr, ParW367.nn], D.l1, D.l2, D.mM, fun r hr => by simp only [flip_re, flip_im, D.gM r hr, ParW367.nn], D.l3, D.l4⟩, by rw [← im, image_image]⟩

lemma cap_conn (h : RCw A L R f g) (hLR : L < R) (cs : ContinuousOn s W) (hW : ∀ z ∈ A, L < z.re → z ∈ W ∧ s z ≠ 0) {X₀ : ℝ} (hX : X₀ ∈ Ioo L R) (h1 : 0 < s (pt f X₀)) (h2 : s (pt g X₀) < 0) : False := by
  obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := h
  have o2 := D.o2; have o3 := D.o3; have o4 := D.o4
  obtain ⟨u, hu, eu⟩ := D.exU ⟨hX.1.le, hX.2.le⟩
  obtain ⟨v, hv, ev⟩ := D.exM ⟨hX.1.le, hX.2.le⟩
  have uv : u ≤ v := by linarith [hu.2, hv.1]
  have re : ∀ t ∈ Icc u v, L < (γ t).re := fun t ht => by
    rcases le_total t a₂ with c | c
    · have := D.mU.monotoneOn hu ⟨hu.1.trans ht.1, c⟩ ht.1
      simp only [eu, pt_re] at this; linarith [hX.1]
    · rcases le_total t b₁ with c' | c'
      · linarith [D.cap t ⟨c, c'⟩]
      · have := D.mM.antitoneOn ⟨c', ht.2.trans hv.2⟩ hv ht.2
        simp only [ev, pt_re] at this; linarith [hX.1]
  have mem : ∀ t ∈ Icc u v, γ t ∈ W ∧ s (γ t) ≠ 0 := fun t ht => hW _ (im ▸ ⟨t, ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩, rfl⟩) (re t ht)
  have := ParW366.keep_pos (u := fun t => s (γ t)) (S := Icc u v) isPreconnected_Icc (cs.comp D.cont.continuousOn fun t ht => (mem t ht).1) (fun t ht => (mem t ht).2) (a := u) ⟨le_rfl, uv⟩ (by simp only [eu]; exact h1.le) v ⟨uv, le_rfl⟩
  simp only [ev] at this; linarith

/-- **Two disjoint caps on the same side do not interlace.** -/
theorem no_interlace (h : RCw A L R f g) (h' : RCw G L R r' r) (hLR : L < R) (dis : Disjoint A G) (o1 : ∀ x, g x < r x) (o2 : ∀ x, r x < f x) (o3 : ∀ x, f x < r' x) : False := by
  obtain ⟨s, cs, s0, s1, s2⟩ := h'.sides fun x => (o2 x).trans (o3 x)
  have m : (L + R) / 2 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  exact cap_conn h hLR cs (fun z hz h1 => ⟨h1, fun e => disjoint_left.1 dis hz ((s0 z h1).1 e)⟩) m (s1 _ m.1 m.2 (o2 _) (o3 _)) (s2 _ m.1 m.2 (Or.inl (o1 _)))

/-- **A strand that passes a cap is not between its two runs.** -/
theorem no_pass (h : RCw A L R f g) (h' : PS G L R X r) (hLR : L < R) (dis : Disjoint A G) (hX : ∀ z ∈ A, z.re < X) (hR : R < X) (o1 : ∀ x, g x < r x) (o2 : ∀ x, r x < f x) : False := by
  obtain ⟨s, cs, s0, s1, s2⟩ := h'.sides
  have m : (L + R) / 2 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  exact cap_conn h hLR cs (fun z hz h1 => ⟨⟨h1, hX z hz⟩, fun e => disjoint_left.1 dis hz ((s0 z ⟨h1, hX z hz⟩).1 e)⟩) m (s2 _ m.1 m.2 (m.2.trans hR) (o2 _)) (s1 _ m.1 m.2 (m.2.trans hR) (o1 _))

/-- `s(…) = +` at the place `t`, as a relation between runs. -/
def Ts (t : ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ) : Prop := Pos f₁ f₂ f₃ f₄ t

lemma En.neg_iff (E : En S L R H h) (r₁ : Rn S L R H h f₁) (r₂ : Rn S L R H h f₂) (r₃ : Rn S L R H h f₃) (r₄ : Rn S L R H h f₄) (ne : ∀ x ∈ Ioo L R, ¬ (f₁ x = f₂ x ∧ f₂ x = f₃ x ∧ f₃ x = f₄ x)) (ht : t ∈ Icc (L + H) (R - H)) : Neg f₁ f₂ f₃ f₄ t ↔ ¬ Pos f₁ f₂ f₃ f₄ t := by
  rcases sign r₁.lp r₂.lp r₃.lp r₄.lp ordConnected_Icc (free_of E.st E.N r₁ r₂ r₃ r₄ ne) with k | k
  · exact iff_of_false (k.2 t ht) (not_not.2 (k.1 t ht))
  · exact iff_of_true (k.1 t ht) (k.2 t ht)

lemma neg_flop : Neg (mir f₁) (mir f₄) (mir f₃) (mir f₂) t ↔ Neg f₁ f₂ f₃ f₄ (-t) :=
  pos_rot.symm.trans ((pos_flop (f₁ := f₄) (f₂ := f₁) (f₃ := f₂) (f₄ := f₃)).trans neg_rot.symm)

lemma Bl.ne (o : Bl k a ∨ Bl a k) (x : ℝ) : a x ≠ k x := by
  rcases o with o | o
  · exact (o x).ne'
  · exact (o x).ne

lemma Tr_nn (E : En S L R H h) (ra : Rn S L R H h a) (rk : Rn S L R H h k) (rb : Rn S L R H h b) (o : Bl k a ∨ Bl a k) (ht : t ∈ Icc (L + H) (R - H)) :
    (Ts t (nn a) (nn k) (nn b) (nn a) ↔ ¬ Tr (Ts t) false a k b) ∧ (Ts t (nn a) (nn k) (nn b) (nn k) ↔ ¬ Ts t a k b k) := by
  constructor
  · refine (pos_flip (f₁ := a) (f₂ := a) (f₃ := b) (f₄ := k)).trans ?_
    simp only [Tr, Bool.false_eq_true, ite_false]
    exact E.neg_iff ra ra rb rk (fun x _ e => Bl.ne o x (e.2.1.trans e.2.2)) ht
  · exact (pos_flip (f₁ := a) (f₂ := k) (f₃ := b) (f₄ := k)).trans (E.neg_iff ra rk rb rk (fun x _ e => Bl.ne o x e.1) ht)
lemma Tr_mir (r : Bool) : Tr (Ts t) r (mir a) (mir k) (mir b) ↔ Tr (Ts (-t)) (!r) a k b := by
  cases r
  · simp only [Tr, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    exact pos_flop (f₁ := a) (f₂ := k) (f₃ := b) (f₄ := a)
  · simp only [Tr, Bool.false_eq_true, ite_false, Bool.not_true, ite_true]
    exact pos_flop (f₁ := a) (f₂ := a) (f₃ := b) (f₄ := k)

/-- **(3c) at a right cap that joins `a` and `k`, in any order.** -/
lemma turn_right (E : En S L R H h) (K : RCw A L R a k) (As : A ⊆ S) (ra : Rn S L R H h a) (rk : Rn S L R H h k) (rb : Rn S L R H h b) (o : Bl k a ∨ Bl a k) (P : PS G L R X b) (Gs : G ⊆ S) (dis : Disjoint A G) (hX : ∀ z ∈ A, z.re + H / 2 ≤ X) :
    ∃ r, ∀ t ∈ Icc (L + H) (R - H), (Tr (Ts t) r a k b ↔ Ts t a k b k) := by
  rcases o with o | o
  · exact ⟨true, fun t ht => by simp only [Tr, ite_true]; exact cap_three E.LR E.st E.N K As ra rk rb (fun x _ => o x) P Gs dis hX t ht⟩
  · refine ⟨false, fun t ht => ?_⟩
    have := cap_three E.flip.LR E.flip.st E.flip.N K.flip (image_mono As) ra.nn rk.nn rb.nn (fun x _ => neg_lt_neg (o x)) P.flip (image_mono Gs) ((disjoint_image_iff flip_inj).2 dis) (by rintro _ ⟨z, hz, rfl⟩; exact hX z hz) t ht
    have n := Tr_nn E ra rk rb (Or.inr o) ht
    exact not_iff_not.1 (n.1.symm.trans (this.trans n.2))

/-- **The product rule at a right cap.** -/
lemma turn_right_cap (E : En S L R H h) (K : RCw A L R a k) (As : A ⊆ S) (ra : Rn S L R H h a) (rk : Rn S L R H h k) (rb : Rn S L R H h b) (rb' : Rn S L R H h b') (o : Bl k a ∨ Bl a k) (K' : RCw G L R b b') (o' : Bl b' b ∨ Bl b b') (Gs : G ⊆ S) (dis : Disjoint A G) :
    ∃ r, ∀ t ∈ Icc (L + H) (R - H), ((Tr (Ts t) r a k b ↔ Tr (Ts t) r a k b') ↔ (Ts t a k b k ↔ Ts t a k b' k)) := by
  -- the lower run of the second cap last
  have up : ∀ {S A G : Set ℂ} {h : ℝ} {a k b b' : ℝ → ℝ}, En S L R H h → RCw A L R a k → A ⊆ S → Rn S L R H h a → Rn S L R H h k → Rn S L R H h b → Rn S L R H h b' → Bl k a → RCw G L R b b' → (Bl b' b ∨ Bl b b') → G ⊆ S → Disjoint A G →
      ∀ t ∈ Icc (L + H) (R - H), ((Ts t a k b a ↔ Ts t a k b' a) ↔ (Ts t a k b k ↔ Ts t a k b' k)) := fun {S A G h a k b b'} E K As ra rk rb rb' o K' o' Gs dis t ht => by
    rcases o' with o' | o'
    · exact cap_three_cap E.LR E.st E.N K As ra rk rb rb' (fun x _ => o x) K' Gs o' dis t ht
    · have := cap_three_cap E.LR E.st E.N K As ra rk rb' rb (fun x _ => o x) K'.symm Gs o' dis t ht
      exact iff_comm.trans (this.trans iff_comm)
  rcases o with o | o
  · exact ⟨true, fun t ht => by simpa only [Tr, ite_true] using up E K As ra rk rb rb' o K' o' Gs dis t ht⟩
  · refine ⟨false, fun t ht => ?_⟩
    have := up E.flip K.flip (image_mono As) ra.nn rk.nn rb.nn rb'.nn o.nn K'.flip (o'.symm.imp Bl.nn Bl.nn) (image_mono Gs) ((disjoint_image_iff flip_inj).2 dis) t ht
    have n := Tr_nn E ra rk rb (Or.inr o) ht
    have n' := Tr_nn E ra rk rb' (Or.inr o) ht
    rw [n.1, n.2, n'.1, n'.2, not_iff_not, not_iff_not] at this
    exact this

/-- A cap with the runs `a`, `k`, on the right (`σ = true`) or on the left. -/
def CapS (σ : Bool) (A : Set ℂ) (L R : ℝ) (a k : ℝ → ℝ) : Prop := if σ then RCw A L R a k else RCw (flop '' A) (-R) (-L) (mir a) (mir k)
/-- `G` is a strand with the run `b` that goes on beyond the cap `A` on its side by `η`. -/
def PassS (σ : Bool) (A G : Set ℂ) (L R η : ℝ) (b : ℝ → ℝ) : Prop :=
  if σ then ∃ X, PS G L R X b ∧ ∀ z ∈ A, z.re + η ≤ X else ∃ X, PS (flop '' G) (-R) (-L) X (mir b) ∧ ∀ z ∈ flop '' A, z.re + η ≤ X

lemma mem_neg (ht : t ∈ Icc (L + H) (R - H)) : -t ∈ Icc (-R + H) (-L - H) := ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma CapS.symm {σ : Bool} (K : CapS σ A L R a k) : CapS σ A L R k a := by
  cases σ
  · simp only [CapS, Bool.false_eq_true, ite_false] at K ⊢; exact K.symm
  · simp only [CapS, ite_true] at K ⊢; exact K.symm

/-- **(3c) at any cap.** -/
theorem turn_pass {σ : Bool} (E : En S L R H h) (K : CapS σ A L R a k) (As : A ⊆ S) (ra : Rn S L R H h a) (rk : Rn S L R H h k) (rb : Rn S L R H h b) (o : Bl k a ∨ Bl a k) (P : PassS σ A G L R (H / 2) b) (Gs : G ⊆ S) (dis : Disjoint A G) :
    ∃ r, ∀ t ∈ Icc (L + H) (R - H), (Tr (Ts t) r a k b ↔ Ts t a k b k) := by
  cases σ
  · simp only [CapS, PassS, Bool.false_eq_true, ite_false] at K P
    obtain ⟨X, P, hX⟩ := P
    obtain ⟨r, e⟩ := turn_right E.flop K (image_mono As) ra.mir rk.mir rb.mir (o.imp Bl.mir Bl.mir) P (image_mono Gs) ((disjoint_image_iff flop_inj).2 dis) hX
    refine ⟨!r, fun t ht => ?_⟩
    have := e (-t) (mem_neg ht)
    rw [Tr_mir, neg_neg] at this
    refine this.trans ((pos_flop (f₁ := a) (f₂ := k) (f₃ := b) (f₄ := k)).trans ?_)
    rw [neg_neg]; rfl
  · simp only [CapS, PassS, ite_true] at K P
    obtain ⟨X, P, hX⟩ := P
    exact turn_right E K As ra rk rb o P Gs dis hX
/-- **The product rule for two caps on one side.** -/
theorem turn_cap {σ : Bool} (E : En S L R H h) (K : CapS σ A L R a k) (As : A ⊆ S) (ra : Rn S L R H h a) (rk : Rn S L R H h k) (rb : Rn S L R H h b) (rb' : Rn S L R H h b') (o : Bl k a ∨ Bl a k) (K' : CapS σ G L R b b') (o' : Bl b' b ∨ Bl b b') (Gs : G ⊆ S) (dis : Disjoint A G) :
    ∃ r, ∀ t ∈ Icc (L + H) (R - H), ((Tr (Ts t) r a k b ↔ Tr (Ts t) r a k b') ↔ (Ts t a k b k ↔ Ts t a k b' k)) := by
  cases σ
  · simp only [CapS, Bool.false_eq_true, ite_false] at K K'
    obtain ⟨r, e⟩ := turn_right_cap E.flop K (image_mono As) ra.mir rk.mir rb.mir rb'.mir (o.imp Bl.mir Bl.mir) K' (o'.imp Bl.mir Bl.mir) (image_mono Gs) ((disjoint_image_iff flop_inj).2 dis)
    refine ⟨!r, fun t ht => ?_⟩
    have := e (-t) (mem_neg ht)
    rw [Tr_mir, Tr_mir, neg_neg] at this
    have e1 : ∀ c : ℝ → ℝ, Ts (-t) (mir a) (mir k) (mir c) (mir k) ↔ Ts t a k c k := fun c => (pos_flop (f₁ := a) (f₂ := k) (f₃ := c) (f₄ := k)).trans (by rw [neg_neg]; rfl)
    rwa [e1, e1] at this
  · simp only [CapS, ite_true] at K K'
    exact turn_right_cap E K As ra rk rb rb' o K' o' Gs dis

/-- A strand that passes a cap is not between its runs. -/
lemma pass_btw {σ : Bool} (E : En S L R H h) (K : CapS σ A L R a k) (P : PassS σ A G L R (H / 2) b) (dis : Disjoint A G) (o₁ : Bl b a ∨ Bl a b) (o₂ : Bl b k ∨ Bl k b) : ¬ Btw (a t) (b t) (k t) := by
  have H0 := E.H0; have LR := E.LR
  have key : ∀ {A G : Set ℂ} {L R : ℝ} {a k b : ℝ → ℝ} {X : ℝ}, 8 * H ≤ R - L → RCw A L R a k → PS G L R X b → (∀ z ∈ A, z.re + H / 2 ≤ X) → Disjoint A G → Bl k b → Bl b a → False := fun {A G L R a k b X} LR K P hX dis h1 h2 => by
    have hR : R < X := by
      obtain ⟨γ, a₁, a₂, b₁, b₂, D, im⟩ := K
      have := hX (γ a₂) (im ▸ ⟨a₂, ⟨D.o2.le, by linarith [D.o3, D.o4]⟩, rfl⟩)
      rw [D.l2] at this; linarith
    exact no_pass K P (by linarith) dis (fun z hz => by linarith [hX z hz]) hR h1 h2
  have both : (Bl k b ∧ Bl b a) ∨ (Bl a b ∧ Bl b k) → False := by
    cases σ
    · simp only [CapS, PassS, Bool.false_eq_true, ite_false] at K P
      obtain ⟨X, P, hX⟩ := P
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact key (by linarith) K P hX ((disjoint_image_iff flop_inj).2 dis) h1.mir h2.mir
      · exact key (by linarith) K.symm P hX ((disjoint_image_iff flop_inj).2 dis) h1.mir h2.mir
    · simp only [CapS, PassS, ite_true] at K P
      obtain ⟨X, P, hX⟩ := P
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact key LR K P hX dis h1 h2
      · exact key LR K.symm P hX dis h1 h2
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact both (Or.inr ⟨o₁.resolve_left fun h => lt_asymm h1 (h t), o₂.resolve_right fun h => lt_asymm h2 (h t)⟩)
  · exact both (Or.inl ⟨o₂.resolve_left fun h => lt_asymm h1 (h t), o₁.resolve_right fun h => lt_asymm h2 (h t)⟩)

/-- Two caps on one side do not interlace. -/
lemma cap_btw {σ : Bool} (E : En S L R H h) (K : CapS σ A L R a k) (K' : CapS σ G L R b b') (dis : Disjoint A G) (o₁ : Bl b a ∨ Bl a b) (o₂ : Bl b k ∨ Bl k b) (o₃ : Bl b' a ∨ Bl a b') (o₄ : Bl b' k ∨ Bl k b') (B : Btw (a t) (b t) (k t)) : Btw (a t) (b' t) (k t) := by
  have H0 := E.H0; have LR := E.LR
  have key : ∀ {A G : Set ℂ} {L R : ℝ} {a k b b' : ℝ → ℝ}, L < R → RCw A L R a k → RCw G L R b b' → Disjoint A G → Bl k b → Bl b a → (Bl a b' ∨ Bl b' k) → False := fun {A G L R a k b b'} LR K K' dis h1 h2 h3 => by
    rcases h3 with h3 | h3
    · exact no_interlace K K'.symm LR dis h1 h2 h3
    · exact no_interlace K'  K LR dis.symm h3 h1 h2
  have both : (Bl k b ∧ Bl b a ∧ (Bl a b' ∨ Bl b' k)) ∨ (Bl a b ∧ Bl b k ∧ (Bl k b' ∨ Bl b' a)) → False := by
    cases σ
    · simp only [CapS, Bool.false_eq_true, ite_false] at K K'
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact key (by linarith) K K' ((disjoint_image_iff flop_inj).2 dis) h1.mir h2.mir (h3.imp Bl.mir Bl.mir)
      · exact key (by linarith) K.symm K' ((disjoint_image_iff flop_inj).2 dis) h1.mir h2.mir (h3.imp Bl.mir Bl.mir)
    · simp only [CapS, ite_true] at K K'
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact key (by linarith) K K' dis h1 h2 h3
      · exact key (by linarith) K.symm K' dis h1 h2 h3
  rcases B with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have q1 := o₁.resolve_left fun h => lt_asymm h1 (h t); have q2 := o₂.resolve_right fun h => lt_asymm h2 (h t)
    exact Or.inl ⟨(o₃.resolve_left fun h => both (Or.inr ⟨q1, q2, Or.inr h⟩)) t, (o₄.resolve_right fun h => both (Or.inr ⟨q1, q2, Or.inl h⟩)) t⟩
  · have q1 := o₂.resolve_left fun h => lt_asymm h1 (h t); have q2 := o₁.resolve_right fun h => lt_asymm h2 (h t)
    exact Or.inr ⟨(o₄.resolve_left fun h => both (Or.inl ⟨q1, q2, Or.inr h⟩)) t, (o₃.resolve_right fun h => both (Or.inl ⟨q1, q2, Or.inl h⟩)) t⟩

end Sides

/-! ## Corollaries 19, 20 and 21 with `κ = 1`, no regularity at the caps -/

section Inst

open ParW367 (PS NoSq Bl nn mir flop flip_inj flop_inj flop_flop flip_flip flip_cont flop_cont flip_re flip_im flop_re flop_im nosq_refl flip_dist flop_dist flip_sq flop_sq)
open ParW366 (DArc pt_re pt_im)

variable {S A G : Set ℂ} {L R H h x₁ x₂ t : ℝ} {ι : Type*} {D : Set ι} {F : ι → ℝ → ℝ}

/-- **Rules (1) and (2) with `κ = 1`** for a family of runs, no two of which meet. -/
theorem En.rules (E : En S L R H h) (rn : ∀ i ∈ D, Rn S L R H h (F i)) (bl : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Bl (F i) (F j) ∨ Bl (F j) (F i)) (hx₁ : L + 3 / 2 * H ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ R - 3 / 2 * H) (ht : t ∈ Icc (L + H) (R - H)) :
    Rules D (fun i => ∫ x in x₁..x₂, F i x) (H ^ 2) (fun a b c d => Ts t (F a) (F b) (F c) (F d)) := by
  have ne : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, ¬ (a = b ∧ b = c ∧ c = d) → ∀ x ∈ Ioo L R, ¬ (F a x = F b x ∧ F b x = F c x ∧ F c x = F d x) := fun a ha b hb c hc d hd n x _ e => by
    have q : ∀ i ∈ D, ∀ j ∈ D, F i x = F j x → i = j := fun i hi j hj e => by
      by_contra k; exact Bl.ne (bl j hj i hi (Ne.symm k)) x e
    exact n ⟨q a ha b hb e.1, q b hb c hc e.2.1, q c hc d hd e.2.2⟩
  constructor
  · intro a ha b hb c hc d hd n
    exact pos_rot.trans (E.neg_iff (rn a ha) (rn b hb) (rn c hc) (rn d hd) (ne a ha b hb c hc d hd n) ht)
  · intro a ha b hb c hc d hd n p
    have r := fun i hi x => (show h ≤ F i x ∧ F i x ≤ h + H from ⟨((rn i hi).rg x).1.le, ((rn i hi).rg x).2.le⟩)
    have := area_pos (rn a ha).lp (rn b hb).lp (rn c hc).lp (rn d hd).lp ordConnected_Icc (free_of E.st E.N (rn a ha) (rn b hb) (rn c hc) (rn d hd) (ne a ha b hb c hc d hd n)) (r a ha) (r b hb) (r c hc) (r d hd) ⟨t, ht, p⟩ hx
      ⟨by linarith, by linarith [E.H0]⟩ ⟨by linarith [E.H0], by linarith⟩
    have ii := fun i hi => (rn i hi).lp.continuous.intervalIntegrable (μ := volume) x₁ x₂
    rwa [intervalIntegral.integral_sub (((ii a ha).sub (ii b hb)).add (ii c hc)) (ii d hd), intervalIntegral.integral_add ((ii a ha).sub (ii b hb)) (ii c hc), intervalIntegral.integral_sub (ii a ha) (ii b hb)] at this

/-- **Corollary 21 with the constant 1, for sets.** Runs `F 0, …, F m`, `m ≥ 2`, in a square-free set `S` in the strip of height `H`, no two of which meet; the run `k` and the run `k + 1` are joined by a cap `A k` in `S`, on the side `σ k`, with `σ (k + 2) = σ k`; the caps `k` and `k + 2` are disjoint. The run `0` goes on (as a strand `G₀` in `S`, disjoint from the cap `1`) by `H/2` beyond the cap `1`, the run `m` (`G₁`) by `H/2` beyond the cap `m - 2`. Then two consecutive runs enclose an area `≤ H²` over the window. The caps are images of continuous paths, nothing else. -/
theorem light_of_sets {F : ℕ → ℝ → ℝ} {m : ℕ} {A : ℕ → Set ℂ} {σ : ℕ → Bool} {G₀ G₁ : Set ℂ} (E : En S L R H h) (hm : 2 ≤ m) (rn : ∀ i ≤ m, Rn S L R H h (F i)) (bl : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → Bl (F i) (F j) ∨ Bl (F j) (F i))
    (K : ∀ k < m, CapS (σ k) (A k) L R (F k) (F (k + 1))) (As : ∀ k < m, A k ⊆ S) (hσ : ∀ k, σ (k + 2) = σ k) (dis : ∀ k, k + 2 < m → Disjoint (A k) (A (k + 2)))
    (P₀ : PassS (σ 1) (A 1) G₀ L R (H / 2) (F 0)) (s₀ : G₀ ⊆ S) (d₀ : Disjoint (A 1) G₀)
    (P₁ : ∀ j, j + 2 = m → PassS (σ j) (A j) G₁ L R (H / 2) (F (j + 2)) ∧ Disjoint (A j) G₁) (s₁ : G₁ ⊆ S)
    (hx₁ : L + 3 / 2 * H ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ R - 3 / 2 * H) : ∃ k < m, |∫ x in x₁..x₂, (F k x - F (k + 1) x)| ≤ H ^ 2 := by
  have H0 := E.H0; have LR := E.LR
  obtain ⟨t, ht⟩ : ∃ t, t ∈ Icc (L + H) (R - H) := ⟨L + H, ⟨le_rfl, by linarith⟩⟩
  have Ru := E.rules (D := {i | i ≤ m}) (F := F) (fun i hi => rn i hi) (fun i hi j hj => bl i hi j hj) hx₁ hx hx₂ ht
  have ii := fun i (hi : i ≤ m) => (rn i hi).lp.continuous.intervalIntegrable (μ := volume) x₁ x₂
  have bs := fun i j (hi : i ≤ m) (hj : j ≤ m) (n : i ≠ j) => bl i hi j hj n
  obtain ⟨k, hk, e⟩ := Ru.stack (by positivity) hm (ht := fun i => F i t) (fun i hi j hj n => Bl.ne (bl j hj i hi (Ne.symm n)) t)
    (fun i hi j hj l => intervalIntegral.integral_mono_on hx (ii i hi) (ii j hj) fun x _ => by
      rcases bl i hi j hj (by rintro rfl; exact lt_irrefl _ l) with k | k
      · exact (k x).le
      · exact absurd l (lt_asymm (k t)))
    (by
      have K1 := (K 1 (by omega)).symm
      refine ⟨pass_btw E K1 P₀ d₀ (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)), ?_⟩
      obtain ⟨r, e⟩ := turn_pass E K1 (As 1 (by omega)) (rn 2 hm) (rn 1 (by omega)) (rn 0 (by omega)) (bs _ _ (by omega) (by omega) (by omega)) P₀ s₀ d₀
      exact ⟨r, e t ht⟩)
    (fun j hj => by
      obtain ⟨P, d⟩ := P₁ j hj
      refine ⟨pass_btw E (K j (by omega)) P d (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)), ?_⟩
      obtain ⟨r, e⟩ := turn_pass E (K j (by omega)) (As j (by omega)) (rn j (by omega)) (rn (j + 1) (by omega)) (rn (j + 2) (by omega)) (bs _ _ (by omega) (by omega) (by omega)) P s₁ d
      exact ⟨r, e t ht⟩)
    (fun j hj => by
      have K2 := K (j + 2) (by omega); rw [hσ] at K2
      have K1 := K j (by omega)
      have d := dis j (by omega)
      obtain ⟨r, e⟩ := turn_cap E K1 (As j (by omega)) (rn j (by omega)) (rn (j + 1) (by omega)) (rn (j + 2) (by omega)) (rn (j + 3) (by omega)) (bs _ _ (by omega) (by omega) (by omega)) K2 (bs _ _ (by omega) (by omega) (by omega)) (As _ (by omega)) d
      obtain ⟨r', e'⟩ := turn_cap E K2.symm (As _ (by omega)) (rn (j + 3) (by omega)) (rn (j + 2) (by omega)) (rn (j + 1) (by omega)) (rn j (by omega)) (bs _ _ (by omega) (by omega) (by omega)) K1.symm (bs _ _ (by omega) (by omega) (by omega)) (As j (by omega)) d.symm
      exact ⟨⟨r, e t ht⟩, r', e' t ht⟩)
    (fun j hj => by
      have K2 := K (j + 2) (by omega); rw [hσ] at K2
      have K1 := K j (by omega)
      have d := dis j (by omega)
      exact ⟨cap_btw E K1 K2 d (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)),
        cap_btw E K1 K2.symm d (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega)) (bs _ _ (by omega) (by omega) (by omega))⟩)
  exact ⟨k, hk, by rwa [intervalIntegral.integral_sub (ii k hk.le) (ii (k + 1) hk)]⟩

lemma pos_turn {f₁ f₂ f₃ f₄ : ℝ → ℝ} : Pos (nn (mir f₁)) (nn (mir f₂)) (nn (mir f₃)) (nn (mir f₄)) t ↔ Neg f₁ f₂ f₃ f₄ (-t) :=
  (pos_flip (f₁ := mir f₁) (f₂ := mir f₄) (f₃ := mir f₃) (f₄ := mir f₂)).trans neg_flop

/-- **Corollary 20 with the constant 1, for sets.** Two folds, one above the other: `U` above `X`, joined on the right by the cap `A`; below them `X'` above `U'`, joined on the left by the cap `A'`. `X'` and `U'` go on by `H` to the right beyond `A` (`X'` as a strand disjoint from `A`), `X` and `U` by `H` to the left beyond `A'` (`X` disjoint from `A'`). Then one of the two folds has area `≤ H²`. -/
theorem two_folds_light {U X X' U' : ℝ → ℝ} {A A' G₁ G₂ G₃ G₄ : Set ℂ} {Y Y' : ℝ} (E : En S L R H h) (rU : Rn S L R H h U) (rX : Rn S L R H h X) (rX' : Rn S L R H h X') (rU' : Rn S L R H h U') (o₁ : Bl X U) (o₂ : Bl X' X) (o₃ : Bl U' X')
    (K : RCw A L R U X) (As : A ⊆ S) (K' : RCw (flop '' A') (-R) (-L) (mir X') (mir U')) (As' : A' ⊆ S)
    (P₁ : PS G₁ L R Y X') (s₁ : G₁ ⊆ S) (d₁ : Disjoint A G₁) (P₂ : PS G₂ L R Y U') (s₂ : G₂ ⊆ S) (hY : ∀ z ∈ A, z.re + H ≤ Y)
    (P₃ : PS (flop '' G₃) (-R) (-L) Y' (mir X)) (s₃ : G₃ ⊆ S) (d₃ : Disjoint A' G₃) (P₄ : PS (flop '' G₄) (-R) (-L) Y' (mir U)) (s₄ : G₄ ⊆ S) (hY' : ∀ z ∈ A', -z.re + H ≤ Y')
    (hx₁ : L + 3 / 2 * H ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ R - 3 / 2 * H) : (∫ x in x₁..x₂, (U x - X x)) ≤ H ^ 2 ∨ (∫ x in x₁..x₂, (X' x - U' x)) ≤ H ^ 2 := by
  have H0 := E.H0; have LR := E.LR
  obtain ⟨t, ht⟩ : ∃ t, t ∈ Icc (L + H) (R - H) := ⟨L + H, ⟨le_rfl, by linarith⟩⟩
  have UX' : Bl X' U := fun x => (o₂ x).trans (o₁ x)
  have UU' : Bl U' U := fun x => (o₃ x).trans (UX' x)
  have XU' : Bl U' X := fun x => (o₃ x).trans (o₂ x)
  have ne : ∀ {a b : ℝ → ℝ}, Bl b a → a ≠ b := fun h e => by have := h 0; rw [e] at this; exact lt_irrefl _ this
  have Ru := E.rules (D := {f | f = U ∨ f = X ∨ f = X' ∨ f = U'}) (F := id) (by rintro i (rfl | rfl | rfl | rfl) <;> assumption)
    (by
      rintro i (rfl | rfl | rfl | rfl) j (rfl | rfl | rfl | rfl) n <;> first | exact absurd rfl n | (left; assumption) | (right; assumption)) hx₁ hx hx₂ ht
  have c₁ := cap_two H0 (by linarith) E.st E.N K As rU rX rX' rU' (fun x _ => o₁ x) (fun x _ => o₂ x) P₁ P₂ s₁ s₂ d₁ hY t ht
  have Ef := E.flop.flip
  have c₂ := cap_two H0 (by linarith) Ef.st Ef.N K'.symm.flip (image_mono (image_mono As')) rU'.mir.nn rX'.mir.nn rX.mir.nn rU.mir.nn (fun x _ => neg_lt_neg (o₃ (-x))) (fun x _ => neg_lt_neg (o₂ (-x))) P₃.flip P₄.flip (image_mono (image_mono s₃)) (image_mono (image_mono s₄))
    ((disjoint_image_iff flip_inj).2 ((disjoint_image_iff flop_inj).2 d₃)) (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hY' z hz) (-t) (mem_neg ht)
  rw [pos_turn, pos_turn, neg_neg, ← pos_rot, ← pos_rot] at c₂
  have n1 := (pos_rot (f₁ := X) (f₂ := U) (f₃ := X') (f₄ := U') (t := t)).trans (E.neg_iff rX rU rX' rU' (fun x _ e => (o₁ x).ne e.1) ht)
  have n2 := (pos_rot (f₁ := X) (f₂ := U) (f₃ := U') (f₄ := U') (t := t)).trans (E.neg_iff rX rU rU' rU' (fun x _ e => (o₁ x).ne e.1) ht)
  have := Ru.two_folds (U := U) (X := X) (X' := X') (U' := U') (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) (ne o₁) (ne o₃) c₁ (n1.trans ((not_congr c₂.symm).trans n2.symm))
  have ii := fun {f} (r : Rn S L R H h f) => r.lp.continuous.intervalIntegrable (μ := volume) x₁ x₂
  rwa [intervalIntegral.integral_sub (ii rU) (ii rX), intervalIntegral.integral_sub (ii rX') (ii rU')]

end Inst

/-! ## Corollary 21 for one arc, with caps that are only continuous -/

section StackW

open ParW367 (PS NoSq Bl nn mir flop flip_inj flop_inj flop_flop flop_cont flop_re flop_im InS image_sub)
open ParW366 (DArc LpOn ext ext_Lp ext_eq int_ext keep_pos keep_neg pt_re pt_im)

variable {γ : ℝ → ℂ} {L R H h p q x₁ x₂ : ℝ} {m : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℕ → ℝ}

/-- `ParW367.Stack` without the condition (TAME): `m + 1` runs of one simple arc in the strip `h < y < h + H`, joined by caps that are arbitrary continuous pieces in `x ≥ R` or `x ≤ L`. **(E):** the beginning goes on by `H/2` past the second cap (`goL`), the end by `H/2` past the last cap but one (`goE`, `goO`). -/
structure StackW (γ : ℝ → ℂ) (L R H h : ℝ) (m : ℕ) (f : ℕ → ℝ → ℝ) (a b : ℕ → ℝ) (p q : ℝ) : Prop where
  H0 : 0 < H
  cont : Continuous γ
  pa : p ≤ a 0
  ab : ∀ k ≤ m, a k < b k
  ba : ∀ k < m, b k < a (k + 1)
  bq : b m ≤ q
  inj : InjOn γ (Icc p q)
  strip : ∀ r ∈ Icc p q, h < (γ r).im ∧ (γ r).im < h + H
  gr : ∀ k ≤ m, ∀ r ∈ Icc (a k) (b k), (γ r).im = f k (γ r).re
  lp : ∀ k ≤ m, LpOn (f k) L R
  runE : ∀ k ≤ m, Even k → StrictMonoOn (fun r => (γ r).re) (Icc (a k) (b k)) ∧ (γ (a k)).re = L ∧ (γ (b k)).re = R
  runO : ∀ k ≤ m, Odd k → StrictAntiOn (fun r => (γ r).re) (Icc (a k) (b k)) ∧ (γ (a k)).re = R ∧ (γ (b k)).re = L
  capE : ∀ k < m, Even k → ∀ r ∈ Icc (b k) (a (k + 1)), R ≤ (γ r).re
  capO : ∀ k < m, Odd k → ∀ r ∈ Icc (b k) (a (k + 1)), (γ r).re ≤ L
  pre : ∀ r ∈ Icc p (a 0), (γ r).re ≤ L
  postE : Even m → ∀ r ∈ Icc (b m) q, R ≤ (γ r).re
  postO : Odd m → ∀ r ∈ Icc (b m) q, (γ r).re ≤ L
  goL : ∀ r ∈ Icc (b 1) (a 2), (γ p).re + H / 2 ≤ (γ r).re
  goE : ∀ j, j + 2 = m → Even j → ∀ r ∈ Icc (b j) (a (j + 1)), (γ r).re + H / 2 ≤ (γ q).re
  goO : ∀ j, j + 2 = m → Odd j → ∀ r ∈ Icc (b j) (a (j + 1)), (γ q).re + H / 2 ≤ (γ r).re

variable (T : StackW γ L R H h m f a b p q)
include T

lemma StackW.lt {j k : ℕ} (jk : j < k) (hk : k ≤ m) : b j < a k := by
  induction k, jk using Nat.le_induction with
  | base => exact T.ba j (by omega)
  | succ k hk' ih => exact (ih (by omega)).trans ((T.ab k (by omega)).trans (T.ba k (by omega)))

lemma StackW.pa' {k : ℕ} (hk : k ≤ m) : p ≤ a k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact T.pa
  · linarith [T.pa, T.ab 0 (by omega), T.lt h hk]
lemma StackW.bq' {k : ℕ} (hk : k ≤ m) : b k ≤ q := by
  rcases hk.eq_or_lt with rfl | h
  · exact T.bq
  · linarith [T.bq, T.ab m le_rfl, T.lt h le_rfl]

/-- Every place of `[L, R]` is on every run. -/
lemma StackW.on {k : ℕ} (hk : k ≤ m) {X : ℝ} (hX : X ∈ Icc L R) : ∃ r ∈ Icc (a k) (b k), γ r = pt (f k) X := by
  have c : ContinuousOn (fun r => (γ r).re) (Icc (a k) (b k)) := (Complex.continuous_re.comp T.cont).continuousOn
  obtain ⟨r, hr, e⟩ : ∃ r ∈ Icc (a k) (b k), (γ r).re = X := by
    rcases Nat.even_or_odd k with e | e
    · obtain ⟨-, e1, e2⟩ := T.runE k hk e
      have := intermediate_value_Icc (T.ab k hk).le c
      simp only [e1, e2] at this; exact this hX
    · obtain ⟨-, e1, e2⟩ := T.runO k hk e
      have := intermediate_value_Icc' (T.ab k hk).le c
      simp only [e1, e2] at this; exact this hX
  exact ⟨r, hr, Complex.ext e (by rw [T.gr k hk r hr, e]; rfl)⟩

lemma StackW.reE {k : ℕ} (hk : k ≤ m) {r : ℝ} (hr : r ∈ Icc (a k) (b k)) : (γ r).re ∈ Icc L R := by
  have ab := (T.ab k hk).le
  rcases Nat.even_or_odd k with e | e
  · obtain ⟨s, e1, e2⟩ := T.runE k hk e
    exact ⟨by rw [← e1]; exact s.monotoneOn ⟨le_rfl, ab⟩ hr hr.1, by rw [← e2]; exact s.monotoneOn hr ⟨ab, le_rfl⟩ hr.2⟩
  · obtain ⟨s, e1, e2⟩ := T.runO k hk e
    exact ⟨by rw [← e2]; exact s.antitoneOn hr ⟨ab, le_rfl⟩ hr.2, by rw [← e1]; exact s.antitoneOn ⟨le_rfl, ab⟩ hr hr.1⟩

/-- The set of the cap `k` with its two runs, and disjointness. -/
lemma StackW.dis {u v u' v' : ℝ} (h1 : p ≤ u) (h2 : v < u') (h3 : v' ≤ q) : Disjoint (γ '' Icc u v) (γ '' Icc u' v') := by
  rw [disjoint_left]
  rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', e⟩
  have := T.inj ⟨by linarith [hr'.1, hr.1, hr.2], by linarith [hr'.2]⟩ ⟨by linarith [hr.1], by linarith [hr.2, hr'.1, hr'.2]⟩ e
  linarith [hr.2, hr'.1]

variable (hLR : L ≤ R) (LR : 8 * H ≤ R - L) (N : NoSq (γ '' Icc p q) H)

lemma StackW.lf {k : ℕ} (hk : k ≤ m) : Lp (ext hLR (f k)) := ext_Lp hLR (T.lp k hk)
lemma StackW.mem {k : ℕ} (hk : k ≤ m) : InS (γ '' Icc p q) L R (ext hLR (f k)) := fun X hX => by
  obtain ⟨r, hr, e⟩ := T.on hk hX
  exact ⟨r, ⟨(T.pa' hk).trans hr.1, hr.2.trans (T.bq' hk)⟩, by rw [e, pt, pt, ext_eq hLR hX]⟩

/-- Two runs do not meet, so one is above the other. -/
lemma StackW.bl {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) (jk : j ≠ k) : Bl (ext hLR (f j)) (ext hLR (f k)) ∨ Bl (ext hLR (f k)) (ext hLR (f j)) := by
  have ne : ∀ {j k : ℕ}, j ≤ m → k ≤ m → j < k → ∀ X ∈ Icc L R, f j X ≠ f k X := fun {j k} hj hk jk X hX e => by
    obtain ⟨r, hr, e1⟩ := T.on hj hX
    obtain ⟨r', hr', e2⟩ := T.on hk hX
    have := T.lt jk hk
    have := T.inj ⟨(T.pa' hj).trans hr.1, hr.2.trans (T.bq' hj)⟩ ⟨(T.pa' hk).trans hr'.1, hr'.2.trans (T.bq' hk)⟩ (by rw [e1, e2, pt, pt, e])
    linarith [hr.2, hr'.1]
  have ne' : ∀ x, ext hLR (f j) x - ext hLR (f k) x ≠ 0 := fun x => by
    rw [sub_ne_zero]
    rcases lt_or_gt_of_ne jk with c | c
    · exact ne hj hk c _ (projIcc L R hLR x).2
    · exact (ne hk hj c _ (projIcc L R hLR x).2).symm
  have c : Continuous fun x => ext hLR (f j) x - ext hLR (f k) x := (T.lf hLR hj).continuous.sub (T.lf hLR hk).continuous
  rcases lt_or_gt_of_ne (ne' 0) with s | s
  · refine Or.inl fun x => ?_
    have := lt_of_le_of_ne (keep_neg isPreconnected_univ c.continuousOn (fun x _ => ne' x) (mem_univ 0) s.le x (mem_univ x)) (ne' x); linarith
  · refine Or.inr fun x => ?_
    have := lt_of_le_of_ne (keep_pos isPreconnected_univ c.continuousOn (fun x _ => ne' x) (mem_univ 0) s.le x (mem_univ x)) (ne' x).symm; linarith

lemma StackW.st : ∀ z ∈ γ '' Icc p q, h < z.im ∧ z.im < h + H := by rintro _ ⟨r, hr, rfl⟩; exact T.strip r hr

include LR N

lemma StackW.en : En (γ '' Icc p q) L R H h := ⟨T.H0, LR, T.st, N⟩

omit LR N in
lemma StackW.rn {k : ℕ} (hk : k ≤ m) : Rn (γ '' Icc p q) L R H h (ext hLR (f k)) :=
  ⟨T.lf hLR hk, fun x => T.st _ (by
    have := T.mem hLR hk _ (projIcc L R hLR x).2
    rwa [show pt (ext hLR (f k)) (projIcc L R hLR x : ℝ) = (⟨(projIcc L R hLR x : ℝ), ext hLR (f k) x⟩ : ℂ) from Complex.ext rfl (by rw [pt_im, ext_eq hLR (projIcc L R hLR x).2]; rfl)] at this), fun x hx => T.mem hLR hk x ⟨hx.1.le, hx.2.le⟩⟩

omit LR N in
/-- The cap between the runs `k` and `k + 1`: on the right for even `k`, on the left for odd `k`. -/
lemma StackW.caps {k : ℕ} (hk : k < m) : CapS (decide (Even k)) (γ '' Icc (a k) (b (k + 1))) L R (ext hLR (f k)) (ext hLR (f (k + 1))) := by
  rcases Nat.even_or_odd k with e | e
  · obtain ⟨m1, e1, e2⟩ := T.runE k hk.le e
    obtain ⟨m2, e3, e4⟩ := T.runO (k + 1) hk e.add_one
    have D : DArc γ L R (f k) (f (k + 1)) (a k) (a k) (b k) (a (k + 1)) (b (k + 1)) := ⟨T.cont, le_rfl, T.ab k hk.le, (T.ba k hk).le, T.ab _ hk, fun r hr => by rw [le_antisymm hr.2 hr.1, e1], T.capE k hk e, m1, T.gr k hk.le, e1, e2, m2, T.gr _ hk, e3, e4⟩
    simp only [CapS, e, decide_true, ite_true]
    exact ⟨γ, _, _, _, _, D.ext hLR, rfl⟩
  · obtain ⟨m1, e1, e2⟩ := T.runO k hk.le e
    obtain ⟨m2, e3, e4⟩ := T.runE (k + 1) hk e.add_one
    have D : DArc (fun r => flop (γ r)) (-R) (-L) (mir (ext hLR (f k))) (mir (ext hLR (f (k + 1)))) (a k) (a k) (b k) (a (k + 1)) (b (k + 1)) :=
      ⟨flop_cont.comp T.cont, le_rfl, T.ab k hk.le, (T.ba k hk).le, T.ab _ hk, fun r hr => by rw [le_antisymm hr.2 hr.1, flop_re, e1], fun r hr => by rw [flop_re]; linarith [T.capO k hk e r hr], fun x hx y hy xy => neg_lt_neg (m1 hx hy xy),
        fun r hr => by rw [flop_im, flop_re, mir, neg_neg, T.gr k hk.le r hr, ext_eq hLR (T.reE hk.le hr)], by rw [flop_re, e1], by rw [flop_re, e2], fun x hx y hy xy => neg_lt_neg (m2 hx hy xy),
        fun r hr => by rw [flop_im, flop_re, mir, neg_neg, T.gr _ hk r hr, ext_eq hLR (T.reE hk hr)], by rw [flop_re, e3], by rw [flop_re, e4]⟩
    simp only [CapS, Nat.not_even_iff_odd.2 e, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨_, _, _, _, _, D, by rw [image_image]⟩

omit LR N in
/-- The beginning goes on beyond the second cap. -/
lemma StackW.passL (hm : 2 ≤ m) : PassS (decide (Even 1)) (γ '' Icc (a 1) (b 2)) (γ '' Icc p (b 0)) L R (H / 2) (ext hLR (f 0)) := by
  have H0 := T.H0
  obtain ⟨m0, e1, e2⟩ := T.runE 0 (by omega) (by simp)
  have ab0 := T.ab 0 (by omega)
  have pa := T.pa
  have pL : (γ p).re + H / 2 ≤ L := by
    have := T.goL (b 1) ⟨le_rfl, (T.ba 1 (by omega)).le⟩
    rwa [(T.runO 1 (by omega) odd_one).2.2] at this
  simp only [PassS, Nat.not_even_one, decide_false, Bool.false_eq_true, ite_false]
  refine ⟨-(γ p).re, ⟨fun r => flop (γ (-r)), -b 0, -p, flop_cont.comp (T.cont.comp continuous_neg), by linarith, by simp only [neg_neg, flop_re, e2, le_refl], by simp only [neg_neg, flop_re, le_refl], fun t ht h1 h2 => ?_, ?_⟩, ?_⟩
  · simp only [flop_re, flop_im] at h1 h2 ⊢
    have : a 0 ≤ -t := by by_contra! c; linarith [T.pre (-t) ⟨by linarith [ht.2], c.le⟩]
    have mt : -t ∈ Icc (a 0) (b 0) := ⟨this, by linarith [ht.1]⟩
    rw [T.gr 0 (by omega) _ mt, mir, neg_neg, ext_eq hLR (T.reE (by omega) mt)]
  · rw [image_image]; ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [neg_neg]⟩
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rw [flop_re]
    rcases le_total r (b 1) with c | c
    · linarith [(T.reE (by omega : 1 ≤ m) ⟨hr.1, c⟩).1]
    · rcases le_total r (a 2) with c' | c'
      · linarith [T.goL r ⟨c, c'⟩]
      · linarith [(T.reE hm ⟨c', hr.2⟩).1]

omit LR N in
/-- The end goes on beyond the last cap but one. -/
lemma StackW.passR {j : ℕ} (hj : j + 2 = m) : PassS (decide (Even j)) (γ '' Icc (a j) (b (j + 1))) (γ '' Icc (a (j + 2)) q) L R (H / 2) (ext hLR (f (j + 2))) := by
  have H0 := T.H0
  have abm := T.ab m le_rfl
  have bq := T.bq
  rcases Nat.even_or_odd j with e | e
  · have em : Even m := by rw [← hj]; exact e.add (by decide)
    obtain ⟨-, e1, e2⟩ := T.runE m le_rfl em
    have qR : R + H / 2 ≤ (γ q).re := by
      have := T.goE j hj e (b j) ⟨le_rfl, (T.ba j (by omega)).le⟩
      rwa [(T.runE j (by omega) e).2.2] at this
    simp only [PassS, e, decide_true, ite_true, hj]
    refine ⟨(γ q).re, ⟨γ, a m, q, T.cont, by linarith, e1.le, le_rfl, fun t ht h1 h2 => ?_, rfl⟩, ?_⟩
    · have : t ≤ b m := by by_contra! c; linarith [T.postE em t ⟨c.le, ht.2⟩]
      rw [T.gr m le_rfl t ⟨ht.1, this⟩, ext_eq hLR ⟨h1.le, h2.le⟩]
    · rintro _ ⟨r, hr, rfl⟩
      rcases le_total r (b j) with c | c
      · linarith [(T.reE (by omega : j ≤ m) ⟨hr.1, c⟩).2]
      · rcases le_total r (a (j + 1)) with c' | c'
        · exact T.goE j hj e r ⟨c, c'⟩
        · linarith [(T.reE (by omega : j + 1 ≤ m) ⟨c', hr.2⟩).2]
  · have em : Odd m := by rw [← hj]; exact e.add_even (by decide)
    obtain ⟨-, e1, e2⟩ := T.runO m le_rfl em
    have qL : (γ q).re + H / 2 ≤ L := by
      have := T.goO j hj e (b j) ⟨le_rfl, (T.ba j (by omega)).le⟩
      rwa [(T.runO j (by omega) e).2.2] at this
    simp only [PassS, Nat.not_even_iff_odd.2 e, decide_false, Bool.false_eq_true, ite_false, hj]
    refine ⟨-(γ q).re, ⟨fun r => flop (γ r), a m, q, flop_cont.comp T.cont, by linarith, by rw [flop_re, e1], le_rfl, fun t ht h1 h2 => ?_, by rw [image_image]⟩, ?_⟩
    · rw [flop_re] at h1 h2
      have : t ≤ b m := by by_contra! c; linarith [T.postO em t ⟨c.le, ht.2⟩]
      rw [flop_im, flop_re, mir, neg_neg, T.gr m le_rfl t ⟨ht.1, this⟩, ext_eq hLR ⟨by linarith, by linarith⟩]
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [flop_re]
      rcases le_total r (b j) with c | c
      · linarith [(T.reE (by omega : j ≤ m) ⟨hr.1, c⟩).1]
      · rcases le_total r (a (j + 1)) with c' | c'
        · linarith [T.goO j hj e r ⟨c, c'⟩]
        · linarith [(T.reE (by omega : j + 1 ≤ m) ⟨c', hr.2⟩).1]

omit hLR in
/-- **Corollary 21 with the constant 1, without (TAME).** A simple arc in a strip of height `H`, with `m + 1 ≥ 3` runs of slopes `≤ 1/8` over `[L, R]`, `R - L ≥ 8H`, whose ends go on by `H/2` beyond the second cap and the last cap but one, and without a square of side `< H`: two consecutive runs enclose an area `≤ H²` over `[x₁, x₂] ⊆ [L + 3H/2, R - 3H/2]`. Nothing is asked about the order or the number of the runs, nor about the caps. For `m = 2` this is Corollary 19. -/
theorem stackW_light (hm : 2 ≤ m) (hx₁ : L + 3 / 2 * H ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ R - 3 / 2 * H) :
    ∃ k < m, |∫ t in x₁..x₂, (f k t - f (k + 1) t)| ≤ H ^ 2 := by
  have H0 := T.H0
  have hLR : L ≤ R := by linarith
  obtain ⟨k, hk, e⟩ := light_of_sets (A := fun k => γ '' Icc (a k) (b (k + 1))) (σ := fun k => decide (Even k)) (T.en LR N) hm (fun i hi => T.rn hLR hi) (fun i hi j hj n => T.bl hLR hi hj n)
    (fun k hk => T.caps hLR hk) (fun k hk => image_sub (T.pa' hk.le) (T.bq' hk)) (fun k => by simp [Nat.even_add]) (fun k hk => T.dis (T.pa' (by omega)) (T.ba (k + 1) (by omega)) (T.bq' (by omega)))
    (T.passL hLR hm) (image_sub le_rfl (T.bq' (by omega))) (T.dis le_rfl (T.ba 0 (by omega)) (T.bq' hm)).symm
    (G₁ := γ '' Icc (a m) q) (fun j hj => by
      subst hj
      exact ⟨T.passR hLR rfl, T.dis (T.pa' (by omega)) (T.ba (j + 1) (by omega)) le_rfl⟩) (image_sub (T.pa' le_rfl) le_rfl) hx₁ hx hx₂
  exact ⟨k, hk, by rwa [int_ext hLR ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at e⟩

end StackW

end Gap.ParW370
