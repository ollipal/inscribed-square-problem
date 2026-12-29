import Mathlib
import Gap.Round40

/-!
# Round41: closed sets that separate the faces of a cube, and paths that cross a rectangle

* `CubePartition n`: `n` closed sets in a box of `ℝⁿ`, the `i`-th separating the two `i`-faces, have a common point. **`cubePartition_of_pm`**: it follows from the theorem of Poincaré and Miranda (`Round40`), for every `n`. `sepFun`: a function that is `≤ 0` and `≥ 0`
  on the two sides and vanishes only on the separating set.
* **`crossing`**: a compact connected set that joins the two ends of a rectangle meets every connected set from below it to above it. The proof uses the plane case only.
-/

namespace Gap.Round41

open Set Filter Topology Metric Round40

/-! ## the cube partition theorem from Poincaré–Miranda -/

section SepFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q Z A B : Set E}

/-- `Z` meets every connected subset of `Q` that meets both `A` and `B`. -/
def SepN (Q Z A B : Set E) : Prop :=
  ∀ K ⊆ Q, IsConnected K → (K ∩ A).Nonempty → (K ∩ B).Nonempty → (K ∩ Z).Nonempty

/-- Points of `Q ∖ Z` reachable from `A` by a preconnected subset of `Q ∖ Z`. -/
def reachN (Q Z A : Set E) : Set E :=
  {q | ∃ K ⊆ Q \ Z, IsPreconnected K ∧ q ∈ K ∧ (K ∩ A).Nonempty}

omit [NormedSpace ℝ E] in
lemma reachN_sub : reachN Q Z A ⊆ Q \ Z := fun _ ⟨_, hK, _, hq, _⟩ => hK hq

lemma reachN_local (hQ : Convex ℝ Q) (hZ : IsClosed Z) {q : E} (hq : q ∈ Q) (hqZ : q ∉ Z) :
    ∃ r > 0, (∀ y ∈ Z, r ≤ dist q y) ∧ ∀ p ∈ Q, dist p q < r → (p ∈ reachN Q Z A ↔ q ∈ reachN Q Z A) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl q hqZ
  refine ⟨r, hr, fun y hy => ?_, fun p hp hpq => ?_⟩
  · by_contra h; push Not at h
    exact hball (by rw [mem_ball, dist_comm]; exact h) hy
  have hseg : segment ℝ q p ⊆ Q \ Z := by
    intro z hz
    refine ⟨hQ.segment_subset hq hp hz, fun hzZ => hball ?_ hzZ⟩
    exact (convex_ball q r).segment_subset (mem_ball_self hr) (by rw [mem_ball]; exact hpq) hz
  have hsc : IsPreconnected (segment ℝ q p) := (convex_segment q p).isPreconnected
  constructor
  · rintro ⟨K, hK, hKc, hpK, hKA⟩
    refine ⟨K ∪ segment ℝ q p, union_subset hK hseg, hKc.union p hpK (right_mem_segment ℝ q p) hsc,
      Or.inr (left_mem_segment ℝ q p), hKA.mono (inter_subset_inter_left _ subset_union_left)⟩
  · rintro ⟨K, hK, hKc, hqK, hKA⟩
    refine ⟨K ∪ segment ℝ q p, union_subset hK hseg, hKc.union q hqK (left_mem_segment ℝ q p) hsc,
      Or.inr (right_mem_segment ℝ q p), hKA.mono (inter_subset_inter_left _ subset_union_left)⟩

/-- **Separation function**. -/
theorem sepFun (hQ : Convex ℝ Q) (hZ : IsClosed Z) (hsep : SepN Q Z A B)
    (hA : (Q ∩ A).Nonempty) (hB : (Q ∩ B).Nonempty) :
    ∃ φ : E → ℝ, Continuous φ ∧ (∀ q ∈ Q ∩ A, φ q ≤ 0) ∧ (∀ q ∈ Q ∩ B, 0 ≤ φ q) ∧
      ∀ q ∈ Q, φ q = 0 → q ∈ Z := by
  set U := reachN Q Z A
  set U' := (Q \ Z) \ U
  have hAU : ∀ q ∈ Q ∩ A, q ∉ Z → q ∈ U := fun q hq hqZ =>
    ⟨{q}, singleton_subset_iff.mpr ⟨hq.1, hqZ⟩, isPreconnected_singleton, rfl, ⟨q, rfl, hq.2⟩⟩
  have hBU : ∀ q ∈ Q ∩ B, q ∉ U := by
    rintro q hq ⟨K, hK, hKc, hqK, hKA⟩
    obtain ⟨z, hzK, hzZ⟩ := hsep K (hK.trans sdiff_subset) ⟨⟨q, hqK⟩, hKc⟩ hKA ⟨q, hqK, hq.2⟩
    exact (hK hzK).2 hzZ
  have hne1 : (Z ∪ U).Nonempty := by
    obtain ⟨q, hq⟩ := hA
    by_cases hqZ : q ∈ Z
    · exact ⟨q, Or.inl hqZ⟩
    · exact ⟨q, Or.inr (hAU q hq hqZ)⟩
  have hne2 : (Z ∪ U').Nonempty := by
    obtain ⟨q, hq⟩ := hB
    by_cases hqZ : q ∈ Z
    · exact ⟨q, Or.inl hqZ⟩
    · exact ⟨q, Or.inr ⟨⟨hq.1, hqZ⟩, hBU q hq⟩⟩
  have hpos : ∀ q ∈ Q, q ∉ Z → (q ∈ U → 0 < infDist q (Z ∪ U')) ∧ (q ∉ U → 0 < infDist q (Z ∪ U)) := by
    intro q hq hqZ
    obtain ⟨r, hr, hZr, hloc⟩ := reachN_local (A := A) hQ hZ hq hqZ
    constructor
    · intro hqU
      refine lt_of_lt_of_le hr ((le_infDist hne2).mpr fun y hy => ?_)
      rcases hy with hy | ⟨⟨hyQ, _⟩, hyU⟩
      · exact hZr y hy
      · by_contra h; push Not at h
        exact hyU ((hloc y hyQ (by rw [dist_comm]; exact h)).mpr hqU)
    · intro hqU
      refine lt_of_lt_of_le hr ((le_infDist hne1).mpr fun y hy => ?_)
      rcases hy with hy | hyU
      · exact hZr y hy
      · by_contra h; push Not at h
        exact hqU ((hloc y (reachN_sub hyU).1 (by rw [dist_comm]; exact h)).mp hyU)
  refine ⟨fun q => infDist q (Z ∪ U) - infDist q (Z ∪ U'),
    continuous_infDist_pt _ |>.sub (continuous_infDist_pt _), ?_, ?_, ?_⟩
  · intro q hq
    show infDist q (Z ∪ U) - infDist q (Z ∪ U') ≤ 0
    by_cases hqZ : q ∈ Z
    · rw [infDist_zero_of_mem (s := Z ∪ U) (Or.inl hqZ), infDist_zero_of_mem (s := Z ∪ U') (Or.inl hqZ)]
      simp
    · rw [infDist_zero_of_mem (s := Z ∪ U) (Or.inr (hAU q hq hqZ))]
      linarith [infDist_nonneg (x := q) (s := Z ∪ U')]
  · intro q hq
    show 0 ≤ infDist q (Z ∪ U) - infDist q (Z ∪ U')
    by_cases hqZ : q ∈ Z
    · rw [infDist_zero_of_mem (s := Z ∪ U) (Or.inl hqZ), infDist_zero_of_mem (s := Z ∪ U') (Or.inl hqZ)]
      simp
    · rw [infDist_zero_of_mem (s := Z ∪ U') (Or.inr ⟨⟨hq.1, hqZ⟩, hBU q hq⟩)]
      linarith [infDist_nonneg (x := q) (s := Z ∪ U)]
  · intro q hq h0
    change infDist q (Z ∪ U) - infDist q (Z ∪ U') = 0 at h0
    by_contra hqZ
    by_cases hqU : q ∈ U
    · rw [infDist_zero_of_mem (s := Z ∪ U) (Or.inr hqU)] at h0
      linarith [(hpos q hq hqZ).1 hqU]
    · rw [infDist_zero_of_mem (s := Z ∪ U') (Or.inr ⟨⟨hq, hqZ⟩, hqU⟩)] at h0
      linarith [(hpos q hq hqZ).2 hqU]

end SepFun

/-- **Cube partition theorem** (Eilenberg–Otto): in a box of `ℝⁿ`, closed sets `Z i` such that `Z i`
meets every connected subset of the box joining the two `i`-faces have a common point in the box.
-/
def CubePartition (n : ℕ) : Prop :=
  ∀ lo hi : Fin n → ℝ, lo ≤ hi → ∀ Z : Fin n → Set (Fin n → ℝ), (∀ i, IsClosed (Z i)) →
    (∀ i, SepN (Icc lo hi) (Z i) {x | x i = lo i} {x | x i = hi i}) →
    ∃ x ∈ Icc lo hi, ∀ i, x ∈ Z i

/-- **The cube partition theorem from Poincaré–Miranda** (every dimension): separation functions (`sepFun`) and one
Poincaré–Miranda zero. No perturbation, no degenerate case. -/
theorem cubePartition_of_pm {n : ℕ} (hPM : PoincareMiranda n) : CubePartition n := by
  intro lo hi hlh Z hZ hsep
  have hQ : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hhi : hi ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  have hφ : ∀ i, ∃ φ : (Fin n → ℝ) → ℝ, Continuous φ ∧
      (∀ q ∈ Icc lo hi ∩ {x | x i = lo i}, φ q ≤ 0) ∧ (∀ q ∈ Icc lo hi ∩ {x | x i = hi i}, 0 ≤ φ q) ∧
      ∀ q ∈ Icc lo hi, φ q = 0 → q ∈ Z i :=
    fun i => sepFun hQ (hZ i) (hsep i) ⟨lo, hlo, rfl⟩ ⟨hi, hhi, rfl⟩
  choose φ hc hL hR hz using hφ
  obtain ⟨x, hx, hF⟩ := hPM lo hi hlh (fun x i => φ i x)
    (continuous_pi fun i => hc i).continuousOn
    (fun x hx i hxi => hL i x ⟨hx, hxi⟩) (fun x hx i hxi => hR i x ⟨hx, hxi⟩)
  exact ⟨x, hx, fun i => hz i x hx (congrFun hF i)⟩

theorem cubePartition_of_brouwer {n : ℕ} (hB : BrouwerBox n) : CubePartition n :=
  cubePartition_of_pm (poincareMiranda_of_brouwer hB)

/-! ## Paths that cross a rectangle -/

section Crossing

/-- **Joining lemma**: in a preconnected set `K` whose nearby points are joined in `S`, all points are joined in `S`. -/
lemma joined_of_local {X : Type*} [MetricSpace X] {S K : Set X} (hK : IsPreconnected K)
    (hloc : ∀ y ∈ K, ∃ r > 0, ∀ z ∈ K, dist z y < r → JoinedIn S y z) {k₁ : X} (hk₁ : k₁ ∈ K)
    (hk₁S : k₁ ∈ S) : ∀ k ∈ K, JoinedIn S k₁ k := by
  set P := {y | JoinedIn S k₁ y} with hP
  have open_aux : ∀ Pr : X → Prop, IsOpen {z | ∃ y ∈ K, Pr y ∧ ∃ r > 0,
      (∀ z' ∈ K, dist z' y < r → JoinedIn S y z') ∧ dist z y < r} := by
    intro Pr
    rw [Metric.isOpen_iff]
    rintro z ⟨y, hyK, hy, r, hr, hl, hz⟩
    refine ⟨r - dist z y, by linarith, fun z' hz' => ⟨y, hyK, hy, r, hr, hl, ?_⟩⟩
    rw [mem_ball] at hz'
    calc dist z' y ≤ dist z' z + dist z y := dist_triangle _ _ _
      _ < r := by linarith
  set u := {z | ∃ y ∈ K, y ∈ P ∧ ∃ r > 0, (∀ z' ∈ K, dist z' y < r → JoinedIn S y z') ∧ dist z y < r}
  set v := {z | ∃ y ∈ K, y ∉ P ∧ ∃ r > 0, (∀ z' ∈ K, dist z' y < r → JoinedIn S y z') ∧ dist z y < r}
  have hcov : K ⊆ u ∪ v := by
    intro y hy
    obtain ⟨r, hr, hl⟩ := hloc y hy
    by_cases hyP : y ∈ P
    · exact Or.inl ⟨y, hy, hyP, r, hr, hl, by simp [hr]⟩
    · exact Or.inr ⟨y, hy, hyP, r, hr, hl, by simp [hr]⟩
  have hu : ∀ z ∈ K, z ∈ u → z ∈ P := by
    rintro z hzK ⟨y, _, hyP, r, _, hl, hz⟩
    exact JoinedIn.trans hyP (hl z hzK hz)
  have hdis : K ∩ (u ∩ v) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzK hzu ⟨y, _, hyP, r, _, hl, hz⟩
    exact hyP (JoinedIn.trans (hu z hzK hzu) (hl z hzK hz).symm)
  have hk₁P : k₁ ∈ P := JoinedIn.refl hk₁S
  have hk₁u : k₁ ∈ u := by
    rcases hcov hk₁ with h | ⟨y, _, hyP, r, _, hl, hz⟩
    · exact h
    · exact absurd (JoinedIn.trans hk₁P (hl k₁ hk₁ hz).symm) hyP
  rcases isPreconnected_iff_subset_of_disjoint.mp hK u v (open_aux _) (open_aux _) hcov hdis with h | h
  · exact fun k hk => hu k hk (h hk)
  · have : k₁ ∈ K ∩ (u ∩ v) := ⟨hk₁, hk₁u, h hk₁⟩
    rw [hdis] at this; exact absurd this (notMem_empty _)

/-- Coordinatewise clamp into `Icc a₁ b₁ ×ˢ Icc c₂ d₂`. -/
noncomputable def clamp2 (a₁ b₁ c₂ d₂ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (max a₁ (min b₁ y.1), max c₂ (min d₂ y.2))

lemma clamp1_le {a b u v : ℝ} (h1 : a ≤ v) (h2 : v ≤ b) : |max a (min b u) - v| ≤ |u - v| := by
  rcases le_total v u with h | h
  · have hX1 : v ≤ max a (min b u) := le_max_of_le_right (le_min h2 h)
    have hX2 : max a (min b u) ≤ u := max_le (h1.trans h) (min_le_right _ _)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have hX1 : max a (min b u) ≤ v := max_le h1 ((min_le_right _ _).trans h)
    have hX2 : u ≤ max a (min b u) := le_max_of_le_right (le_min (h.trans h2) le_rfl)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

lemma clamp2_dist {a₁ b₁ c₂ d₂ : ℝ} {c : ℝ × ℝ} (hc : c ∈ Icc a₁ b₁ ×ˢ Icc c₂ d₂) (y : ℝ × ℝ) :
    dist (clamp2 a₁ b₁ c₂ d₂ y) c ≤ dist y c := by
  simp only [Prod.dist_eq, Real.dist_eq, clamp2]
  exact max_le_max (clamp1_le hc.1.1 hc.1.2) (clamp1_le hc.2.1 hc.2.2)

lemma clamp2_fix {a₁ b₁ c₂ d₂ : ℝ} {c : ℝ × ℝ} (hc : c ∈ Icc a₁ b₁ ×ˢ Icc c₂ d₂) :
    clamp2 a₁ b₁ c₂ d₂ c = c := by
  simp only [clamp2]
  rw [min_eq_right hc.1.2, max_eq_right hc.1.1, min_eq_right hc.2.2, max_eq_right hc.2.1]

lemma clamp2_mem {a₁ b₁ c₂ d₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : c₂ ≤ d₂) (y : ℝ × ℝ) :
    clamp2 a₁ b₁ c₂ d₂ y ∈ Icc a₁ b₁ ×ˢ Icc c₂ d₂ :=
  ⟨⟨le_max_left _ _, max_le h1 (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le h2 (min_le_left _ _)⟩⟩

lemma continuous_clamp2 (a₁ b₁ c₂ d₂ : ℝ) : Continuous (clamp2 a₁ b₁ c₂ d₂) := by
  unfold clamp2; fun_prop

/-- **Paths that cross a rectangle.** A continuum `C` in
`[a₁, b₁] × [c₂, d₂]` meeting both vertical sides meets every connected set `K` in the strip `a₁ ≤ x ≤ b₁` that
reaches below (`y ≤ c₂`) and above (`y ≥ d₂`). Proof: a path in `strip ∖ C` from below to above (segments), a path
in the `δ`-thickening of `C` between the sides, clamped into the rectangle, and the planar Poincaré–Miranda
theorem (`brouwerBox_two`). -/
theorem crossing {a₁ b₁ c₂ d₂ : ℝ} {C K : Set (ℝ × ℝ)}
    (hCs : C ⊆ Icc a₁ b₁ ×ˢ Icc c₂ d₂) (hCk : IsCompact C) (hCc : IsConnected C)
    (hCl : ∃ c ∈ C, c.1 = a₁) (hCr : ∃ c ∈ C, c.1 = b₁)
    (hKs : ∀ k ∈ K, k.1 ∈ Icc a₁ b₁) (hKc : IsConnected K)
    (hKb : ∃ k ∈ K, k.2 ≤ c₂) (hKt : ∃ k ∈ K, d₂ ≤ k.2) : (K ∩ C).Nonempty := by
  by_contra hdis
  have hKC : ∀ k ∈ K, k ∉ C := fun k hk hkC => hdis ⟨k, hk, hkC⟩
  obtain ⟨k₁, hk₁K, hk₁⟩ := hKb
  obtain ⟨k₂, hk₂K, hk₂⟩ := hKt
  obtain ⟨cL, hcLC, hcL⟩ := hCl
  obtain ⟨cR, hcRC, hcR⟩ := hCr
  have hab : a₁ ≤ b₁ := (hCs hcLC).1.1.trans (hCs hcLC).1.2
  have hcd : c₂ ≤ d₂ := (hCs hcLC).2.1.trans (hCs hcLC).2.2
  set Q : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ univ with hQd
  have hQ : Convex ℝ Q := (convex_Icc a₁ b₁).prod convex_univ
  have hKQ : ∀ k ∈ K, k ∈ Q \ C := fun k hk => ⟨⟨hKs k hk, trivial⟩, hKC k hk⟩
  have hCcl : IsClosed C := hCk.isClosed
  -- a path in `Q ∖ C` from `k₁` to `k₂`
  have hloc : ∀ y ∈ K, ∃ r > 0, ∀ z ∈ K, dist z y < r → JoinedIn (Q \ C) y z := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCcl.isOpen_compl y (hKC y hy)
    refine ⟨r, hr, fun z hz hzy => ?_⟩
    have hseg : segment ℝ y z ⊆ Q \ C := by
      intro x hx
      refine ⟨hQ.segment_subset (hKQ y hy).1 (hKQ z hz).1 hx, fun hxC => hball ?_ hxC⟩
      exact (convex_ball y r).segment_subset (mem_ball_self hr) (by rw [mem_ball]; exact hzy) hx
    exact (((convex_segment y z).isPathConnected ⟨y, left_mem_segment ℝ y z⟩).joinedIn y
      (left_mem_segment ℝ y z) z (right_mem_segment ℝ y z)).mono hseg
  have hj := joined_of_local hKc.isPreconnected hloc hk₁K (hKQ k₁ hk₁K) k₂ hk₂K
  set σ := hj.somePath
  have hσ : ∀ t, σ t ∈ Q \ C := hj.somePath_mem
  have hσe : ∀ t, ∃ u, σ.extend t = σ u := by
    intro t
    have : σ.extend t ∈ range σ := by rw [← Path.extend_range]; exact mem_range_self t
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu.symm⟩
  -- its distance `δ > 0` from `C`
  have hCne : C.Nonempty := ⟨cL, hcLC⟩
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((continuous_infDist_pt C).comp σ.continuous).continuousOn
  set δ := infDist (σ t₀) C with hδd
  have hδ : 0 < δ := (hCcl.notMem_iff_infDist_pos hCne).mp (hσ t₀).2
  have hmin : ∀ t, δ ≤ infDist (σ t) C := fun t => by
    have := isMinOn_iff.mp ht₀ t (mem_univ t); simpa using this
  -- a path in the `δ`-thickening of `C` from `cL` to `cR`
  have hTc : IsConnected (thickening δ C) := by
    refine ⟨⟨cL, self_subset_thickening hδ C hcLC⟩, isPreconnected_of_forall cL fun y hy => ?_⟩
    obtain ⟨c, hcC, hyc⟩ := mem_thickening_iff.mp hy
    refine ⟨C ∪ ball c δ, union_subset (self_subset_thickening hδ C) ?_, Or.inl hcLC,
      Or.inr (by rw [mem_ball]; exact hyc), ?_⟩
    · intro x hx; exact mem_thickening_iff.mpr ⟨c, hcC, hx⟩
    · exact hCc.isPreconnected.union c hcC (mem_ball_self hδ) (convex_ball c δ).isPreconnected
  have hlocT : ∀ y ∈ thickening δ C, ∃ r > 0, ∀ z ∈ thickening δ C, dist z y < r →
      JoinedIn (thickening δ C) y z := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_thickening y hy
    refine ⟨r, hr, fun z _ hzy => ?_⟩
    have hseg : segment ℝ y z ⊆ thickening δ C :=
      ((convex_ball y r).segment_subset (mem_ball_self hr) (by rw [mem_ball]; exact hzy)).trans hball
    exact (((convex_segment y z).isPathConnected ⟨y, left_mem_segment ℝ y z⟩).joinedIn y
      (left_mem_segment ℝ y z) z (right_mem_segment ℝ y z)).mono hseg
  have hjT := joined_of_local hTc.isPreconnected hlocT (self_subset_thickening hδ C hcLC)
    (self_subset_thickening hδ C hcLC) cR (self_subset_thickening hδ C hcRC)
  set γ := hjT.somePath
  have hγ : ∀ t, γ t ∈ thickening δ C := hjT.somePath_mem
  have hγe : ∀ t, γ.extend t ∈ thickening δ C := by
    intro t
    have : γ.extend t ∈ range γ := by rw [← Path.extend_range]; exact mem_range_self t
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact hγ u
  -- the planar Poincaré–Miranda theorem
  set π := clamp2 a₁ b₁ c₂ d₂ with hπd
  have hπc : Continuous π := continuous_clamp2 a₁ b₁ c₂ d₂
  set G1 : ℝ → ℝ → ℝ := fun s t => (π (γ.extend s)).1 - (σ.extend t).1 with hG1
  set G2 : ℝ → ℝ → ℝ := fun s t => (σ.extend t).2 - (π (γ.extend s)).2 with hG2
  have cG1 : Continuous fun x : Fin 2 → ℝ => G1 (x 0) (x 1) :=
    (continuous_fst.comp (hπc.comp (γ.continuous_extend.comp (continuous_apply 0)))).sub
      (continuous_fst.comp (σ.continuous_extend.comp (continuous_apply 1)))
  have cG2 : Continuous fun x : Fin 2 → ℝ => G2 (x 0) (x 1) :=
    (continuous_snd.comp (σ.continuous_extend.comp (continuous_apply 1))).sub
      (continuous_snd.comp (hπc.comp (γ.continuous_extend.comp (continuous_apply 0))))
  have hσQ : ∀ t, (σ.extend t).1 ∈ Icc a₁ b₁ := fun t => by
    obtain ⟨u, hu⟩ := hσe t; rw [hu]; exact (hσ u).1.1
  have hπb : ∀ y, π y ∈ Icc a₁ b₁ ×ˢ Icc c₂ d₂ := clamp2_mem hab hcd
  have g0 : π (γ.extend 0) = cL := by rw [Path.extend_zero]; exact clamp2_fix (hCs hcLC)
  have g1 : π (γ.extend 1) = cR := by rw [Path.extend_one]; exact clamp2_fix (hCs hcRC)
  obtain ⟨x, -, hx0⟩ := poincareMiranda_of_brouwer brouwerBox_two 0 1 (fun _ => zero_le_one)
    (fun x => ![G1 (x 0) (x 1), G2 (x 0) (x 1)])
    (by
      refine (continuous_pi fun i => ?_).continuousOn
      fin_cases i
      · simpa using cG1
      · simpa using cG2)
    (by
      intro x _ i hi
      fin_cases i
      · have hi' : x 0 = 0 := hi
        show (π (γ.extend (x 0))).1 - (σ.extend (x 1)).1 ≤ 0
        rw [hi', g0, hcL]; linarith [(hσQ (x 1)).1]
      · have hi' : x 1 = 0 := hi
        show (σ.extend (x 1)).2 - (π (γ.extend (x 0))).2 ≤ 0
        rw [hi', Path.extend_zero]; linarith [(hπb (γ.extend (x 0))).2.1])
    (by
      intro x _ i hi
      fin_cases i
      · have hi' : x 0 = 1 := hi
        show 0 ≤ (π (γ.extend (x 0))).1 - (σ.extend (x 1)).1
        rw [hi', g1, hcR]; linarith [(hσQ (x 1)).2]
      · have hi' : x 1 = 1 := hi
        show 0 ≤ (σ.extend (x 1)).2 - (π (γ.extend (x 0))).2
        rw [hi', Path.extend_one]; linarith [(hπb (γ.extend (x 0))).2.2])
  have z1 : G1 (x 0) (x 1) = 0 := by simpa using congrFun hx0 0
  have z2 : G2 (x 0) (x 1) = 0 := by simpa using congrFun hx0 1
  have heq : π (γ.extend (x 0)) = σ.extend (x 1) := by
    simp only [hG1, hG2] at z1 z2
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨c, hcC, hdc⟩ := mem_thickening_iff.mp (hγe (x 0))
  have h1 : dist (σ.extend (x 1)) c < δ := by
    rw [← heq]; exact (clamp2_dist (hCs hcC) _).trans_lt hdc
  obtain ⟨u, hu⟩ := hσe (x 1)
  rw [hu] at h1
  have := (infDist_le_dist_of_mem hcC).trans_lt h1
  linarith [hmin u]

end Crossing

end Gap.Round41
