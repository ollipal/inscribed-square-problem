import Gap.ParW617

/-!
# ParW618: rectangles of squares, crossed rectangles, the choice of a sign

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `Arc F A`: `A` is a closed arc on which the label `F` is constant.
* `Crossed t O j k l m`: there are arcs `A`, `B` in leaves at the corners `j`, `k` such that all squares with `z_j ∈ A`, `z_k ∈ B` are in `O`, and among them there are two on which the labels `l`, `m` move together, and two on which they move against each other.
* `boxes`: at a square of `O` there are chart boxes `W_j`, `W_k` such that all squares with `z_j ∈ W_j`, `z_k ∈ W_k` are in `O`. The boxes are preimages of discs of `ℝ × ℝ` under the given charts, so **equal label in a box means same plaque**.
* **`kind`**: no crossed rectangle of kind `{jk}` in `O` ⟹ on a smaller open set there is one sign `σ` with `σ Δt_l Δt_m ≥ 0` for ALL pairs of squares with equal labels `j`, `k`.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW618

open Set Filter Topology Metric Complex
open Gap.ParW591 (sq)
open Gap.ParW595 (Ord)
open Gap.ParW616 Gap.ParW617

/-- The square with corners `z_l = p.1`, `z_m = p.2`. -/
noncomputable def G (l m : Fin 4) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 - (p.1 - p.2) / (I ^ (l : ℕ) - I ^ (m : ℕ)) * I ^ (l : ℕ), (p.1 - p.2) / (I ^ (l : ℕ) - I ^ (m : ℕ)))

variable {j k l m : Fin 4}

lemma Gne (h : l ≠ m) : I ^ (l : ℕ) - I ^ (m : ℕ) ≠ 0 :=
  sub_ne_zero.2 fun e => h (Gap.ParW591.sq_inj (m := 0) (u := 1) one_ne_zero (by simp [Gap.ParW591.sq, e]))

lemma Gc : Continuous (G l m) := by unfold G; fun_prop
lemma G1 (p : ℂ × ℂ) : sq (G l m p).1 (G l m p).2 l = p.1 := by simp [G, Gap.ParW591.sq]
lemma G2 (h : l ≠ m) (p : ℂ × ℂ) : sq (G l m p).1 (G l m p).2 m = p.2 := by
  have := Gne h; simp only [G, Gap.ParW591.sq]; field_simp; ring
lemma G3 (h : l ≠ m) (Q : ℂ × ℂ) : G l m (sq Q.1 Q.2 l, sq Q.1 Q.2 m) = Q := by
  have : (sq Q.1 Q.2 l - sq Q.1 Q.2 m) / (I ^ (l : ℕ) - I ^ (m : ℕ)) = Q.2 := by
    rw [div_eq_iff (Gne h)]; simp only [Gap.ParW591.sq]; ring
  simp only [G, this]; simp [Gap.ParW591.sq]

/-- The label `j` of the square `Q`. -/
noncomputable abbrev L (t : Fin 4 → ℂ → ℝ) (j : Fin 4) (Q : ℂ × ℂ) : ℝ := t j (sq Q.1 Q.2 j)

/-- A closed arc of a leaf. -/
def Arc (F : ℂ → ℝ) (A : Set ℂ) : Prop := (∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ A = γ '' Icc 0 1) ∧ ∀ x ∈ A, ∀ y ∈ A, F x = F y

/-- The squares with `z_j ∈ A`, `z_k ∈ B`. -/
def Rect (j k : Fin 4) (A B : Set ℂ) : Set (ℂ × ℂ) := {Q | sq Q.1 Q.2 j ∈ A ∧ sq Q.1 Q.2 k ∈ B}

/-- **Crossed rectangle** of kind `{jk}` in `O`; `l`, `m` are the two other corners. -/
def Crossed (t : Fin 4 → ℂ → ℝ) (O : Set (ℂ × ℂ)) (j k l m : Fin 4) : Prop := ∃ A B, Arc (t j) A ∧ Arc (t k) B ∧ Rect j k A B ⊆ O ∧
  (∃ Q ∈ Rect j k A B, ∃ Q' ∈ Rect j k A B, 0 < (L t l Q' - L t l Q) * (L t m Q' - L t m Q)) ∧
  ∃ Q ∈ Rect j k A B, ∃ Q' ∈ Rect j k A B, (L t l Q' - L t l Q) * (L t m Q' - L t m Q) < 0

lemma Crossed.mono {t : Fin 4 → ℂ → ℝ} {O O' : Set (ℂ × ℂ)} (h : O ⊆ O') (H : Crossed t O j k l m) : Crossed t O' j k l m := by
  obtain ⟨A, B, h1, h2, h3, h4⟩ := H; exact ⟨A, B, h1, h2, h3.trans h, h4⟩

/-! ## Chart boxes -/

/-- `W` is the box of radius `r` about `p` in the chart `e` of the label `F`. -/
structure Box (F : ℂ → ℝ) (p : ℂ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (r : ℝ) : Prop where
  pos : 0 < r
  mem : p ∈ e.source
  lab : ∀ x ∈ e.source, F x = (e x).2
  tar : ball (e p) r ⊆ e.target

/-- The points of the box. -/
def W (p : ℂ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (r : ℝ) : Set ℂ := e.source ∩ e ⁻¹' ball (e p) r

section box
variable {F : ℂ → ℝ} {p : ℂ} {e : OpenPartialHomeomorph ℂ (ℝ × ℝ)} {r : ℝ}

lemma Wo : IsOpen (W p e r) := e.isOpen_inter_preimage isOpen_ball
lemma Box.self (b : Box F p e r) : p ∈ W p e r := ⟨b.mem, mem_ball_self b.pos⟩
lemma Box.sym (b : Box F p e r) {q : ℝ × ℝ} (hq : q ∈ ball (e p) r) : e.symm q ∈ W p e r ∧ F (e.symm q) = q.2 :=
  ⟨⟨e.map_target (b.tar hq), by rw [mem_preimage, e.right_inv (b.tar hq)]; exact hq⟩, label_symm b.lab (b.tar hq)⟩

/-- Four points of one plaque of a box lie on an arc of this plaque. -/
lemma Box.arc (b : Box F p e r) {x : Fin 4 → ℂ} (hx : ∀ i, x i ∈ W p e r) {c : ℝ} (hc : ∀ i, F (x i) = c) : ∃ A, Arc F A ∧ A ⊆ W p e r ∧ ∀ i, x i ∈ A := by
  have hb := fun i => mem_pball.1 (hx i).2
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => (e (x i)).1
  obtain ⟨i', hi'⟩ := Finite.exists_max fun i => (e (x i)).1
  obtain ⟨α, α1, α2⟩ := exists_between (show (e p).1 - r < (e (x i)).1 by linarith [(abs_lt.1 (hb i).1).1])
  obtain ⟨β, β1, β2⟩ := exists_between (show (e (x i')).1 < (e p).1 + r by linarith [(abs_lt.1 (hb i').1).2])
  have αβ : α < β := by linarith [hi i']
  have cr : |c - (e p).2| < r := by rw [← hc i, b.lab _ (hx i).1]; exact (hb i).2
  have inb : ∀ s ∈ Icc (0 : ℝ) 1, (α + s * (β - α), c) ∈ ball (e p) r := fun s hs => mem_pball.2 ⟨by
    rw [abs_lt]; constructor
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 αβ.le)]
    · nlinarith [mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 αβ.le)], cr⟩
  refine ⟨(fun s : ℝ => e.symm (α + s * (β - α), c)) '' Icc 0 1, ⟨⟨_, ?_, ?_, rfl⟩, ?_⟩, ?_, fun i₀ => ?_⟩
  · exact e.continuousOn_symm.comp (by fun_prop) fun s hs => b.tar (inb s hs)
  · intro s hs s' hs' h
    have := congrArg Prod.fst (e.symm.injOn (b.tar (inb s hs)) (b.tar (inb s' hs')) h)
    simp only at this
    exact mul_right_cancel₀ (sub_pos.2 αβ).ne' (add_left_cancel this)
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    simp only; rw [(b.sym (inb s hs)).2, (b.sym (inb s' hs')).2]
  · rintro _ ⟨s, hs, rfl⟩; exact (b.sym (inb s hs)).1
  · have d := sub_pos.2 αβ
    refine ⟨((e (x i₀)).1 - α) / (β - α), ⟨div_nonneg (by linarith [hi i₀]) d.le, (div_le_one d).2 (by linarith [hi' i₀])⟩, ?_⟩
    simp only
    rw [div_mul_cancel₀ _ d.ne', add_sub_cancel, ← hc i₀, b.lab _ (hx i₀).1]
    exact e.left_inv (hx i₀).1

/-- Labels near `F p` are taken near `p`. -/
lemma _root_.Gap.ParW617.IsLabel.lift {t : ℂ → ℝ} {p : ℂ} (h : IsLabel t p) {U : Set ℂ} (hU : U ∈ 𝓝 p) : ∀ᶠ c in 𝓝 (t p), ∃ x ∈ U, t x = c := by
  obtain ⟨e, hp, he⟩ := h
  obtain ⟨r, r0, h1, h2⟩ := box hp hU
  filter_upwards [ball_mem_nhds (t p) r0] with c hc
  have : ((e p).1, c) ∈ ball (e p) r := mem_pball.2 ⟨by simpa using r0, by rw [← he p hp]; simpa [Real.dist_eq] using hc⟩
  exact ⟨_, h2 _ this, label_symm he (h1 this)⟩

end box

variable {t : Fin 4 → ℂ → ℝ} {O : Set (ℂ × ℂ)}

/-- Two boxes at a square of `O` whose rectangle lies in `O`. -/
lemma boxes (jk : j ≠ k) (oO : IsOpen O) (ht : ∀ Q ∈ O, ∀ i, IsLabel (t i) (sq Q.1 Q.2 i)) {Q : ℂ × ℂ} (hQ : Q ∈ O) :
    ∃ e r e' r', Box (t j) (sq Q.1 Q.2 j) e r ∧ Box (t k) (sq Q.1 Q.2 k) e' r' ∧
      Rect j k (W (sq Q.1 Q.2 j) e r) (W (sq Q.1 Q.2 k) e' r') ⊆ O := by
  have h1 := (Gc (l := j) (m := k)).tendsto (sq Q.1 Q.2 j, sq Q.1 Q.2 k)
  rw [G3 jk] at h1
  have h2 := h1 (oO.mem_nhds hQ)
  rw [Filter.mem_map, mem_nhds_prod_iff] at h2
  obtain ⟨U, hU, V, hV, hUV⟩ := h2
  obtain ⟨e, he, he'⟩ := ht Q hQ j
  obtain ⟨f, hf, hf'⟩ := ht Q hQ k
  obtain ⟨r, r0, r1, r2⟩ := box he hU
  obtain ⟨s, s0, s1, s2⟩ := box hf hV
  refine ⟨e, r, f, s, ⟨r0, he, he', r1⟩, ⟨s0, hf, hf', s1⟩, fun P hP => ?_⟩
  have a := r2 _ hP.1.2
  have b := s2 _ hP.2.2
  rw [e.left_inv hP.1.1] at a
  rw [f.left_inv hP.2.1] at b
  have : (sq P.1 P.2 j, sq P.1 P.2 k) ∈ U ×ˢ V := ⟨a, b⟩
  have := hUV this
  rwa [mem_preimage, G3 jk] at this

lemma Rect_open {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) : IsOpen (Rect j k A B) := (hA.preimage (sq_cont j)).inter (hB.preimage (sq_cont k))

lemma L_cont (ht : ∀ Q ∈ O, ∀ i, IsLabel (t i) (sq Q.1 Q.2 i)) (i : Fin 4) {Q : ℂ × ℂ} (hQ : Q ∈ O) : ContinuousAt (L t i) Q :=
  ContinuousAt.comp (f := fun Q : ℂ × ℂ => sq Q.1 Q.2 i) (ht Q hQ i).noext.1 (sq_cont i).continuousAt

/-- Pairs of labels near those of `Q` are taken near `Q`. -/
lemma lift (jk : j ≠ k) (ht : ∀ Q ∈ O, ∀ i, IsLabel (t i) (sq Q.1 Q.2 i)) {Q : ℂ × ℂ} (hQ : Q ∈ O) {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 Q) :
    ∀ᶠ c in 𝓝 (L t j Q, L t k Q), ∃ R ∈ V, L t j R = c.1 ∧ L t k R = c.2 := by
  have h1 := (Gc (l := j) (m := k)).tendsto (sq Q.1 Q.2 j, sq Q.1 Q.2 k)
  rw [G3 jk] at h1
  have h2 := h1 hV
  rw [Filter.mem_map, mem_nhds_prod_iff] at h2
  obtain ⟨A, hA, B, hB, hAB⟩ := h2
  rw [nhds_prod_eq]
  filter_upwards [((ht Q hQ j).lift hA).prod_mk ((ht Q hQ k).lift hB)] with c hc
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc
  exact ⟨G j k (x, y), hAB ⟨hx, hy⟩, by rw [L, G1]; exact hx', by rw [L, G2 jk]; exact hy'⟩

/-- **The choice of a sign.** -/
theorem kind (jk : j ≠ k) (l m : Fin 4) (oO : IsOpen O) (nO : O.Nonempty) (ht : ∀ Q ∈ O, ∀ i, IsLabel (t i) (sq Q.1 Q.2 i)) (no : ¬ Crossed t O j k l m) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ Q ∈ O', ∀ Q' ∈ O', L t j Q = L t j Q' → L t k Q = L t k Q' → 0 ≤ σ * ((L t l Q' - L t l Q) * (L t m Q' - L t m Q)) := by
  obtain ⟨Q₀, hQ₀⟩ := nO
  obtain ⟨e, r, e', r', b, b', hN⟩ := boxes jk oO ht hQ₀
  set A := W (sq Q₀.1 Q₀.2 j) e r
  set B := W (sq Q₀.1 Q₀.2 k) e' r'
  have oN : IsOpen (Rect j k A B) := Rect_open Wo Wo
  by_cases h : ∃ Q ∈ Rect j k A B, ∃ Q' ∈ Rect j k A B, L t j Q = L t j Q' ∧ L t k Q = L t k Q' ∧ 0 < (L t l Q' - L t l Q) * (L t m Q' - L t m Q)
  swap
  · refine ⟨_, hN, oN, ⟨Q₀, b.self, b'.self⟩, -1, .inr rfl, fun Q hQ Q' hQ' h1 h2 => ?_⟩
    push Not at h
    have := h Q hQ Q' hQ' h1 h2
    linarith
  obtain ⟨Q, hQ, Q', hQ', h1, h2, h3⟩ := h
  -- the product stays positive nearby
  have ev : ∀ᶠ P in 𝓝 (Q, Q'), 0 < (L t l P.2 - L t l P.1) * (L t m P.2 - L t m P.1) := by
    have c1 : ∀ i, ContinuousAt (fun P : (ℂ × ℂ) × ℂ × ℂ => L t i P.1) (Q, Q') := fun i => ContinuousAt.comp (f := Prod.fst) (L_cont ht i (hN hQ)) continuousAt_fst
    have c2 : ∀ i, ContinuousAt (fun P : (ℂ × ℂ) × ℂ × ℂ => L t i P.2) (Q, Q') := fun i => ContinuousAt.comp (f := Prod.snd) (L_cont ht i (hN hQ')) continuousAt_snd
    exact (((c2 l).sub (c1 l)).mul ((c2 m).sub (c1 m))).eventually (lt_mem_nhds h3)
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 ev
  have l1 := lift jk ht (hN hQ) (inter_mem hV (oN.mem_nhds hQ))
  have l2 := lift jk ht (hN hQ') (inter_mem hV' (oN.mem_nhds hQ'))
  rw [← h1, ← h2] at l2
  obtain ⟨D, hD, oD, QD⟩ := _root_.eventually_nhds_iff.1 (l1.and l2)
  have cL : ContinuousOn (fun P => (L t j P, L t k P)) (Rect j k A B) := fun P hP => ((L_cont ht j (hN hP)).prodMk (L_cont ht k (hN hP))).continuousWithinAt
  refine ⟨Rect j k A B ∩ (fun P => (L t j P, L t k P)) ⁻¹' D, inter_subset_left.trans hN, cL.isOpen_inter_preimage oN oD, ⟨Q, hQ, QD⟩, 1, .inl rfl, ?_⟩
  rintro P ⟨hP, PD⟩ P' ⟨hP', -⟩ g1 g2
  by_contra! hc
  rw [one_mul] at hc
  obtain ⟨⟨R, ⟨RV, RN⟩, R1, R2⟩, R', ⟨RV', RN'⟩, R1', R2'⟩ := hD _ PD
  simp only at R1 R2 R1' R2'
  -- the crossed rectangle
  obtain ⟨X, aX, XA, hX⟩ := b.arc (x := ![sq R.1 R.2 j, sq R'.1 R'.2 j, sq P.1 P.2 j, sq P'.1 P'.2 j]) (c := L t j P)
    (by intro i; fin_cases i; exacts [RN.1, RN'.1, hP.1, hP'.1]) (by intro i; fin_cases i; exacts [R1, R1', rfl, g1.symm])
  obtain ⟨Y, aY, YB, hY⟩ := b'.arc (x := ![sq R.1 R.2 k, sq R'.1 R'.2 k, sq P.1 P.2 k, sq P'.1 P'.2 k]) (c := L t k P)
    (by intro i; fin_cases i; exacts [RN.2, RN'.2, hP.2, hP'.2]) (by intro i; fin_cases i; exacts [R2, R2', rfl, g2.symm])
  exact no ⟨X, Y, aX, aY, fun S hS => hN ⟨XA hS.1, YB hS.2⟩, ⟨R, ⟨hX 0, hY 0⟩, R', ⟨hX 1, hY 1⟩, hVV (show (R, R') ∈ V ×ˢ V' from ⟨RV, RV'⟩)⟩,
    ⟨P, ⟨hX 2, hY 2⟩, P', ⟨hX 3, hY 3⟩, hc⟩⟩

#print axioms kind

end Gap.ParW618
