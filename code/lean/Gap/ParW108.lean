import Mathlib
import Gap.ParW105
import Gap.ParW107

/-!
# ParW108: Theorem L (ParW105) for functions whose graphs are near a given set

Not used by the theorems that the papers name; other files here import it.
The numbers and names of statements in the comments ("Lemma 4.5", "Theorem L", "(F1)") only label steps of these files; they do not refer to a paper.

The hypotheses (L1), (L2) are those of `Gap.ParW105` (`HypL1`, `theoremL_exists`) and `Gap.ParW107` (`HypL2`).

* Part A: window envelopes of a set `G ⊆ ℝ²`: `lowE G η x = inf {y : (x', y) ∈ G, |x' − x| ≤ η}` and `upE`. `GraphNear f I G η`: every point of the graph over `I` is within `η` of `G` in the maximum metric; the relation to Mathlib's `hausdorffDist`. `lowE G η x − η ≤ f x ≤ upE G η x + η`.
* Part B, (a): (L1), (L2) for the envelopes with margins `2η`, `4η` pass to every `f` whose graph is `η′`-close to `G`, `η′ ≤ η`; hence to `f_k` for all large `k` under Hausdorff convergence; one interval of `d` and, given `PoincareMiranda 3`, a square for all large `k`. Only one half of the Hausdorff distance is used.
* Part C, (b): `G` the graph of a continuous `F` over a compact interval: strict (L1), (L2) for `F` give the robust ones for small `η`; uniform convergence implies the one-sided closeness.
* Part D, (c): the exact form of the condition at the ends of the windows.
* Part E: examples and cases in which the conclusions fail.
-/

namespace Gap.ParW108

open Set Filter Topology

/-! ## Part A: envelopes, one-sided Hausdorff closeness, the sandwich -/

section PartA

/-- The values of `G` over the window `[x − η, x + η]`. -/
def win (G : Set (ℝ × ℝ)) (η x : ℝ) : Set ℝ := {y | ∃ x', |x' - x| ≤ η ∧ (x', y) ∈ G}

/-- Lower window envelope (`η`-window minimum of `G⁻`). -/
noncomputable def lowE (G : Set (ℝ × ℝ)) (η x : ℝ) : ℝ := sInf (win G η x)

/-- Upper window envelope (`η`-window maximum of `G⁺`). -/
noncomputable def upE (G : Set (ℝ × ℝ)) (η x : ℝ) : ℝ := sSup (win G η x)

/-- Fibre envelopes `G⁻(x) = min of the fibre`, `G⁺(x) = max of the fibre`. -/
noncomputable def Gm (G : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sInf {y | (x, y) ∈ G}
noncomputable def Gp (G : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup {y | (x, y) ∈ G}

theorem win_zero (G : Set (ℝ × ℝ)) (x : ℝ) : win G 0 x = {y | (x, y) ∈ G} := by
  ext y; constructor
  · rintro ⟨x', h, hG⟩
    have : x' = x := by have := abs_nonneg (x' - x); have := abs_eq_zero.1 (le_antisymm h this); linarith
    subst this; exact hG
  · intro h; exact ⟨x, by simp, h⟩

theorem lowE_zero (G : Set (ℝ × ℝ)) (x : ℝ) : lowE G 0 x = Gm G x := by rw [lowE, win_zero]; rfl
theorem upE_zero (G : Set (ℝ × ℝ)) (x : ℝ) : upE G 0 x = Gp G x := by rw [upE, win_zero]; rfl

/-- The window encodes the **length ranges**: points of `G` over the windows at `x` and `x + s` span a chord of
length in `[s − 2η, s + 2η]`. -/
theorem window_length {η s x x' x'' : ℝ} (h1 : |x' - x| ≤ η) (h2 : |x'' - (x + s)| ≤ η) :
    |(x'' - x') - s| ≤ 2 * η := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1; obtain ⟨b1, b2⟩ := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `G` has bounded heights. -/
def BddY (G : Set (ℝ × ℝ)) : Prop := ∃ M, ∀ p ∈ G, |p.2| ≤ M

theorem BddY.of_isCompact {G : Set (ℝ × ℝ)} (hG : IsCompact G) : BddY G := by
  obtain ⟨M, hM⟩ := (hG.image continuous_snd).isBounded.exists_norm_le
  exact ⟨M, fun p hp => by simpa [Real.norm_eq_abs] using hM _ (mem_image_of_mem _ hp)⟩

theorem win_bdd {G : Set (ℝ × ℝ)} {M : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M) (η x : ℝ) :
    BddBelow (win G η x) ∧ BddAbove (win G η x) := by
  refine ⟨⟨-M, ?_⟩, ⟨M, ?_⟩⟩ <;> rintro y ⟨x', -, hG⟩ <;> have := abs_le.1 (hM _ hG) <;>
    simp only at this <;> linarith [this.1, this.2]

theorem lowE_bdd {G : Set (ℝ × ℝ)} {M : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M) (η x : ℝ) :
    -|M| ≤ lowE G η x ∧ lowE G η x ≤ |M| := by
  rcases (win G η x).eq_empty_or_nonempty with he | hne
  · simp [lowE, he]
  · have hb := win_bdd hM η x
    obtain ⟨y, x', hx', hG⟩ := hne
    have hy := abs_le.1 (hM _ hG); simp only at hy
    constructor
    · exact le_csInf ⟨y, x', hx', hG⟩ (by
        rintro z ⟨x'', -, hz⟩; have := abs_le.1 (hM _ hz); simp only at this
        linarith [le_abs_self M, neg_abs_le M])
    · have := csInf_le hb.1 ⟨x', hx', hG⟩; unfold lowE; linarith [le_abs_self M]

theorem upE_bdd {G : Set (ℝ × ℝ)} {M : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M) (η x : ℝ) :
    -|M| ≤ upE G η x ∧ upE G η x ≤ |M| := by
  rcases (win G η x).eq_empty_or_nonempty with he | hne
  · simp [upE, he]
  · have hb := win_bdd hM η x
    obtain ⟨y, x', hx', hG⟩ := hne
    have hy := abs_le.1 (hM _ hG); simp only at hy
    constructor
    · have := le_csSup hb.2 ⟨x', hx', hG⟩; unfold upE; linarith [le_abs_self M, hy.1]
    · exact csSup_le ⟨y, x', hx', hG⟩ (by
        rintro z ⟨x'', -, hz⟩; have := abs_le.1 (hM _ hz); simp only at this
        linarith [le_abs_self M])

/-- **One-sided Hausdorff closeness** of the graph of `f` over `I` to `G` (max metric): every graph point lies within
`η` of a point of `G`. -/
def GraphNear (f : ℝ → ℝ) (I : Set ℝ) (G : Set (ℝ × ℝ)) (η : ℝ) : Prop :=
  ∀ x ∈ I, ∃ x' y', (x', y') ∈ G ∧ |x' - x| ≤ η ∧ |y' - f x| ≤ η

/-- The other half: every point of `G` lies within `η` of the graph. -/
def SetNear (G : Set (ℝ × ℝ)) (f : ℝ → ℝ) (I : Set ℝ) (η : ℝ) : Prop :=
  ∀ p ∈ G, ∃ x ∈ I, |p.1 - x| ≤ η ∧ |p.2 - f x| ≤ η

theorem GraphNear.mono {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {η η' : ℝ} (h : GraphNear f I G η')
    (hle : η' ≤ η) : GraphNear f I G η := fun x hx => by
  obtain ⟨x', y', hG, h1, h2⟩ := h x hx; exact ⟨x', y', hG, h1.trans hle, h2.trans hle⟩

/-- The graph of `f` over `I`. -/
def graphOn (f : ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) := (fun x => (x, f x)) '' I

/-- **Bridge to Mathlib's Hausdorff distance** (product = max metric): `hausdorffDist < η` (finite `hausdorffEdist`)
gives the one-sided closeness used below. -/
theorem graphNear_of_hausdorffDist {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {η : ℝ}
    (hfin : Metric.hausdorffEDist (graphOn f I) G ≠ ⊤) (h : Metric.hausdorffDist (graphOn f I) G < η) :
    GraphNear f I G η := by
  intro x hx
  obtain ⟨p, hp, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (mem_image_of_mem _ hx) h hfin
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  refine ⟨p.1, p.2, hp, ?_, ?_⟩
  · rw [abs_sub_comm]; exact ((le_max_left _ _).trans_lt hd).le
  · rw [abs_sub_comm]; exact ((le_max_right _ _).trans_lt hd).le

theorem setNear_of_hausdorffDist {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {η : ℝ}
    (hfin : Metric.hausdorffEDist (graphOn f I) G ≠ ⊤) (h : Metric.hausdorffDist (graphOn f I) G < η) :
    SetNear G f I η := by
  intro p hp
  rw [Metric.hausdorffDist_comm] at h; rw [Metric.hausdorffEDist_comm] at hfin
  obtain ⟨q, ⟨x, hx, rfl⟩, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hp h hfin
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  exact ⟨x, hx, ((le_max_left _ _).trans_lt hd).le, ((le_max_right _ _).trans_lt hd).le⟩

/-- **The sandwich**. -/
theorem sandwich {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' x : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M)
    (hN : GraphNear f I G η') (hle : η' ≤ η) (hx : x ∈ I) :
    lowE G η x - η ≤ f x ∧ f x ≤ upE G η x + η := by
  obtain ⟨x', y', hG, h1, h2⟩ := hN x hx
  have hw : y' ∈ win G η x := ⟨x', h1.trans hle, hG⟩
  have hb := win_bdd hM η x
  have e1 := csInf_le hb.1 hw; have e2 := le_csSup hb.2 hw
  obtain ⟨c1, c2⟩ := abs_le.1 h2
  exact ⟨by unfold lowE; linarith, by unfold upE; linarith⟩

end PartA

/-! ## Part B: (a) the repaired statement — robust (L1), (L2) for the envelopes transfer to nearby graphs -/

section PartB

/-- **Robust (L1)** for a limit set `G` at slack `η`, with margin `2η`: rim values are replaced by the lower window
envelope (valley rims) or the upper one (hill rims), band values by the opposite window envelope. -/
structure RobL1 (G : Set (ℝ × ℝ)) (a₁ wA b₁ wB s₁ s₂ lam η : ℝ) : Prop where
  A1 : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), upE G η x + 2 * η < lowE G η a₁ - lam
  A2 : ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), upE G η x + 2 * η < lowE G η (a₁ + wA) - lam
  B1 : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), upE G η b₁ + lam + 2 * η < lowE G η x
  B2 : ∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), upE G η (b₁ + wB) + lam + 2 * η < lowE G η x

/-- `lo` of the limit set: min over sliding chords (lengths in `[s − 2η, s + 2η]`, `window_length`) of the larger
lower envelope at the two ends. -/
noncomputable def loG (G : Set (ℝ × ℝ)) (η x₁ x₂ s : ℝ) : ℝ :=
  sInf ((fun x => max (lowE G η x) (lowE G η (x + s))) '' Icc x₁ (x₂ - s))

/-- `hi` of the limit set: max over sliding chords of the smaller upper envelope at the two ends. -/
noncomputable def hiG (G : Set (ℝ × ℝ)) (η x₁ x₂ s : ℝ) : ℝ :=
  sSup ((fun x => min (upE G η x) (upE G η (x + s))) '' Icc x₁ (x₂ - s))

/-- **Robust (L2)** with margin `4η`. -/
def RobL2 (G : Set (ℝ × ℝ)) (a₁ wA b₁ wB s₁ s₂ lam η : ℝ) : Prop :=
  4 * lam + 4 * η < (loG G η a₁ (a₁ + wA) s₂ - hiG G η a₁ (a₁ + wA) s₁) +
    (loG G η b₁ (b₁ + wB) s₁ - hiG G η b₁ (b₁ + wB) s₂) + (s₂ - s₁)

theorem max_sub_le' {a b c d e : ℝ} (h1 : a - e ≤ c) (h2 : b - e ≤ d) : max a b - e ≤ max c d := by
  have := le_max_left c d; have := le_max_right c d
  rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem min_le_add' {a b c d e : ℝ} (h1 : c ≤ a + e) (h2 : d ≤ b + e) : min c d ≤ min a b + e := by
  have := min_le_left c d; have := min_le_right c d
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Pointwise `lo` transfer: every chord of `f` of length `s` in `[x₁, x₂]` has an end `≥ loG − η`. -/
theorem pt_lo {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' x₁ x₂ s : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M)
    (hN : GraphNear f I G η') (hle : η' ≤ η) (hI : Icc x₁ x₂ ⊆ I) (hs : 0 ≤ s) :
    ∀ x ∈ Icc x₁ (x₂ - s), loG G η x₁ x₂ s - η ≤ max (f x) (f (x + s)) := by
  intro x hx
  have h1 := (sandwich hM hN hle (hI ⟨hx.1, by linarith [hx.2]⟩)).1
  have h2 := (sandwich hM hN hle (hI ⟨by linarith [hx.1], by linarith [hx.2]⟩ : x + s ∈ I)).1
  have hb : BddBelow ((fun x => max (lowE G η x) (lowE G η (x + s))) '' Icc x₁ (x₂ - s)) :=
    ⟨-|M|, by rintro _ ⟨z, -, rfl⟩; exact le_max_of_le_left (lowE_bdd hM η z).1⟩
  have := csInf_le hb (mem_image_of_mem _ hx)
  have := max_sub_le' h1 h2
  unfold loG; linarith

/-- Pointwise `hi` transfer: every chord of `f` of length `s` in `[x₁, x₂]` has an end `≤ hiG + η`. -/
theorem pt_hi {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' x₁ x₂ s : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M)
    (hN : GraphNear f I G η') (hle : η' ≤ η) (hI : Icc x₁ x₂ ⊆ I) (hs : 0 ≤ s) :
    ∀ x ∈ Icc x₁ (x₂ - s), min (f x) (f (x + s)) ≤ hiG G η x₁ x₂ s + η := by
  intro x hx
  have h1 := (sandwich hM hN hle (hI ⟨hx.1, by linarith [hx.2]⟩)).2
  have h2 := (sandwich hM hN hle (hI ⟨by linarith [hx.1], by linarith [hx.2]⟩ : x + s ∈ I)).2
  have hb : BddAbove ((fun x => min (upE G η x) (upE G η (x + s))) '' Icc x₁ (x₂ - s)) :=
    ⟨|M|, by rintro _ ⟨z, -, rfl⟩; exact min_le_of_left_le (upE_bdd hM η z).2⟩
  have := le_csSup hb (mem_image_of_mem _ hx)
  have := min_le_add' h1 h2
  unfold hiG; linarith

theorem loX_ge {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' x₁ x₂ s : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M)
    (hN : GraphNear f I G η') (hle : η' ≤ η) (hI : Icc x₁ x₂ ⊆ I) (hs : 0 ≤ s) (hsx : s ≤ x₂ - x₁) :
    loG G η x₁ x₂ s - η ≤ Gap.ParW107.loX f x₁ x₂ s :=
  Gap.ParW107.le_loX hsx (pt_lo hM hN hle hI hs)

theorem hiX_le' {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' x₁ x₂ s : ℝ} (hM : ∀ p ∈ G, |p.2| ≤ M)
    (hN : GraphNear f I G η') (hle : η' ≤ η) (hI : Icc x₁ x₂ ⊆ I) (hs : 0 ≤ s) (hsx : s ≤ x₂ - x₁) :
    Gap.ParW107.hiX f x₁ x₂ s ≤ hiG G η x₁ x₂ s + η :=
  Gap.ParW107.hiX_le hsx (pt_hi hM hN hle hI hs)

/-- Standing geometric assumptions of Theorem L (chord lengths inside both windows, windows inside `I`). -/
structure Geom (I : Set ℝ) (a₁ wA b₁ wB s₁ s₂ : ℝ) : Prop where
  hs0 : 0 ≤ s₁
  hs12 : s₁ ≤ s₂
  hsA : s₂ ≤ wA
  hsB : s₂ ≤ wB
  hA : Icc a₁ (a₁ + wA) ⊆ I
  hB : Icc b₁ (b₁ + wB) ⊆ I

/-- **(a), (L1) part.** -/
theorem robust_L1 {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hM : ∀ p ∈ G, |p.2| ≤ M) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (hR : RobL1 G a₁ wA b₁ wB s₁ s₂ lam η)
    (hN : GraphNear f I G η') (hle : η' ≤ η) : Gap.ParW105.HypL1 f a₁ wA b₁ wB s₁ s₂ lam := by
  obtain ⟨hs0, hs12, hsA, hsB, hA, hB⟩ := hg
  have sA := fun x (h : x ∈ Icc a₁ (a₁ + wA)) => sandwich hM hN hle (hA h)
  have sB := fun x (h : x ∈ Icc b₁ (b₁ + wB)) => sandwich hM hN hle (hB h)
  have ea := sA a₁ ⟨le_rfl, by linarith⟩; have ec := sA (a₁ + wA) ⟨by linarith, le_rfl⟩
  have eb := sB b₁ ⟨le_rfl, by linarith⟩; have ed := sB (b₁ + wB) ⟨by linarith, le_rfl⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := sA x ⟨by linarith [hx.1], by linarith [hx.2]⟩; have := hR.A1 x hx; linarith [this]
  · have := sA x ⟨by linarith [hx.1], by linarith [hx.2]⟩; have := hR.A2 x hx; linarith [this]
  · have := sB x ⟨by linarith [hx.1], by linarith [hx.2]⟩; have := hR.B1 x hx; linarith [this]
  · have := sB x ⟨by linarith [hx.1], by linarith [hx.2]⟩; have := hR.B2 x hx; linarith [this]

/-- **(a), (L2) part.** -/
theorem robust_L2 {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hM : ∀ p ∈ G, |p.2| ≤ M) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (hR : RobL2 G a₁ wA b₁ wB s₁ s₂ lam η)
    (hN : GraphNear f I G η') (hle : η' ≤ η) : Gap.ParW107.HypL2 f a₁ wA b₁ wB s₁ s₂ lam := by
  obtain ⟨hs0, hs12, hsA, hsB, hA, hB⟩ := hg
  have e1 := loX_ge (s := s₂) hM hN hle hA (by linarith) (by linarith)
  have e2 := hiX_le' (s := s₁) hM hN hle hA hs0 (by linarith)
  have e3 := loX_ge (s := s₁) hM hN hle hB hs0 (by linarith)
  have e4 := hiX_le' (s := s₂) hM hN hle hB (by linarith) (by linarith)
  unfold Gap.ParW107.HypL2; unfold RobL2 at hR; linarith

/-- **(a), the repaired Hausdorff-robust Theorem L, hypotheses part**: robust (L1), (L2) of the limit set at slack
`η` give (L1), (L2) of every `f` whose graph over `I` is `η′`-close to `G`, `η′ ≤ η`. -/
theorem robust_hyp {f : ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {M η η' a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hM : ∀ p ∈ G, |p.2| ≤ M) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (h1 : RobL1 G a₁ wA b₁ wB s₁ s₂ lam η)
    (h2 : RobL2 G a₁ wA b₁ wB s₁ s₂ lam η) (hN : GraphNear f I G η') (hle : η' ≤ η) :
    Gap.ParW105.HypL1 f a₁ wA b₁ wB s₁ s₂ lam ∧ Gap.ParW107.HypL2 f a₁ wA b₁ wB s₁ s₂ lam :=
  ⟨robust_L1 hM hg h1 hN hle, robust_L2 hM hg h2 hN hle⟩

/-- **(a) for sequences**: if the graphs of `f_k` over `I` are eventually `η`-close to the bounded set `G` (in
particular under Hausdorff convergence, `robust_seq_hausdorff`), then `f_k` satisfies (L1), (L2) for all large `k`. -/
theorem robust_seq {f : ℕ → ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {η a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hG : BddY G) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (h1 : RobL1 G a₁ wA b₁ wB s₁ s₂ lam η)
    (h2 : RobL2 G a₁ wA b₁ wB s₁ s₂ lam η) (hN : ∀ᶠ k in atTop, GraphNear (f k) I G η) :
    ∀ᶠ k in atTop, Gap.ParW105.HypL1 (f k) a₁ wA b₁ wB s₁ s₂ lam ∧
      Gap.ParW107.HypL2 (f k) a₁ wA b₁ wB s₁ s₂ lam := by
  obtain ⟨M, hM⟩ := hG
  exact hN.mono fun k hk => robust_hyp hM hg h1 h2 hk le_rfl

/-- **(a) under Hausdorff convergence of graphs** (Mathlib's `hausdorffDist`, max metric on `ℝ²`): `η > 0`. -/
theorem robust_seq_hausdorff {f : ℕ → ℝ → ℝ} {I : Set ℝ} {G : Set (ℝ × ℝ)} {η a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hG : IsCompact G) (hη : 0 < η) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (h1 : RobL1 G a₁ wA b₁ wB s₁ s₂ lam η)
    (h2 : RobL2 G a₁ wA b₁ wB s₁ s₂ lam η)
    (hfin : ∀ k, Metric.hausdorffEDist (graphOn (f k) I) G ≠ ⊤)
    (hconv : Tendsto (fun k => Metric.hausdorffDist (graphOn (f k) I) G) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Gap.ParW105.HypL1 (f k) a₁ wA b₁ wB s₁ s₂ lam ∧
      Gap.ParW107.HypL2 (f k) a₁ wA b₁ wB s₁ s₂ lam :=
  robust_seq (BddY.of_isCompact hG) hg h1 h2
    ((hconv.eventually (gt_mem_nhds hη)).mono fun k hk => graphNear_of_hausdorffDist (hfin k) hk)

/-- **(a), the class square**: one `d`-window, read off the limit set, works for every `f` near `G`; given the named
`PoincareMiranda 3` each such continuous `f` has the class square `(0; Y, d)` with tilt in `(s₁, s₂)`. -/
theorem robust_square (hPM : Gap.Round40.PoincareMiranda 3) {f : ℝ → ℝ} (hf : Continuous f) {I : Set ℝ}
    {G : Set (ℝ × ℝ)} {M η η' a₁ wA b₁ wB s₁ s₂ lam d : ℝ}
    (hM : ∀ p ∈ G, |p.2| ≤ M) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (hs12 : s₁ < s₂)
    (hlam : lam = (wA + wB) / 2 - s₁) (h1 : RobL1 G a₁ wA b₁ wB s₁ s₂ lam η)
    (hd1 : hiG G η b₁ (b₁ + wB) s₂ - loG G η a₁ (a₁ + wA) s₂ + 2 * η + 2 * lam - s₂ < d)
    (hd2 : d < loG G η b₁ (b₁ + wB) s₁ - hiG G η a₁ (a₁ + wA) s₁ - 2 * η - 2 * lam - s₁)
    (hN : GraphNear f I G η') (hle : η' ≤ η) :
    ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ (a₁ + wA - s) ∧ b ∈ Ioo b₁ (b₁ + wB - s) ∧
      Gap.ParW105.GG f a b s = ![d, b₁ - a₁ + (wB - wA) / 2, b₁ - a₁ + (wB - wA) / 2] := by
  have hg' := hg
  obtain ⟨hs0, -, hsA, hsB, hA, hB⟩ := hg'
  exact Gap.ParW105.theoremL_exists hPM hf (robust_L1 hM hg h1 hN hle) hlam hs12 hsA hsB
    (pt_hi hM hN hle hA hs0) (pt_lo hM hN hle hB hs0) (pt_lo hM hN hle hA (by linarith))
    (pt_hi hM hN hle hB (by linarith)) (by linarith) (by linarith)

/-- The robust `d`-window is non-empty exactly under robust (L2). -/
theorem robust_window_iff (G : Set (ℝ × ℝ)) (η a₁ wA b₁ wB s₁ s₂ lam : ℝ) :
    (hiG G η b₁ (b₁ + wB) s₂ - loG G η a₁ (a₁ + wA) s₂ + 2 * η + 2 * lam - s₂ <
      loG G η b₁ (b₁ + wB) s₁ - hiG G η a₁ (a₁ + wA) s₁ - 2 * η - 2 * lam - s₁) ↔
      RobL2 G a₁ wA b₁ wB s₁ s₂ lam η := by
  unfold RobL2; constructor <;> intro h <;> linarith

/-- **(a) for sequences, the square**: for all large `k`, `f_k` has the class square `(0; Y, d)`, one `d` for all. -/
theorem robust_seq_square (hPM : Gap.Round40.PoincareMiranda 3) {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    {I : Set ℝ} {G : Set (ℝ × ℝ)} {η a₁ wA b₁ wB s₁ s₂ lam d : ℝ}
    (hG : BddY G) (hg : Geom I a₁ wA b₁ wB s₁ s₂) (hs12 : s₁ < s₂)
    (hlam : lam = (wA + wB) / 2 - s₁) (h1 : RobL1 G a₁ wA b₁ wB s₁ s₂ lam η)
    (hd1 : hiG G η b₁ (b₁ + wB) s₂ - loG G η a₁ (a₁ + wA) s₂ + 2 * η + 2 * lam - s₂ < d)
    (hd2 : d < loG G η b₁ (b₁ + wB) s₁ - hiG G η a₁ (a₁ + wA) s₁ - 2 * η - 2 * lam - s₁)
    (hN : ∀ᶠ k in atTop, GraphNear (f k) I G η) :
    ∀ᶠ k in atTop, ∃ a b s, s ∈ Ioo s₁ s₂ ∧ a ∈ Ioo a₁ (a₁ + wA - s) ∧ b ∈ Ioo b₁ (b₁ + wB - s) ∧
      Gap.ParW105.GG (f k) a b s = ![d, b₁ - a₁ + (wB - wA) / 2, b₁ - a₁ + (wB - wA) / 2] := by
  obtain ⟨M, hM⟩ := hG
  exact hN.mono fun k hk => robust_square hPM (hf k) hM hg hs12 hlam h1 hd1 hd2 hk le_rfl

end PartB

/-! ## Part C: (b) the limit set is the graph of a continuous `F` -/

section PartC

theorem graph_bdd {F : ℝ → ℝ} (hF : Continuous F) (p q : ℝ) : BddY (graphOn F (Icc p q)) :=
  BddY.of_isCompact (isCompact_Icc.image (by fun_prop))

/-- Uniform continuity on `[p, q]` in the `≤` form. -/
theorem uc_le {F : ℝ → ℝ} (hF : Continuous F) (p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc p q, ∀ x' ∈ Icc p q, |x' - x| ≤ δ → |F x' - F x| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc p q) hF.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ / 2, by linarith, fun x hx x' hx' hd => ?_⟩
  have := h x' hx' x hx (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this; exact this.le

/-- For the graph of `F`, the window envelopes are `ε`-close to `F` once `η ≤ δ(ε)`. -/
theorem graph_env {F : ℝ → ℝ} {p q δ ε η x : ℝ}
    (hδ : ∀ x ∈ Icc p q, ∀ x' ∈ Icc p q, |x' - x| ≤ δ → |F x' - F x| ≤ ε) (hη0 : 0 ≤ η) (hηδ : η ≤ δ)
    (hx : x ∈ Icc p q) :
    F x - ε ≤ lowE (graphOn F (Icc p q)) η x ∧ upE (graphOn F (Icc p q)) η x ≤ F x + ε := by
  have hne : F x ∈ win (graphOn F (Icc p q)) η x := ⟨x, by simpa using hη0, x, hx, rfl⟩
  have key : ∀ y ∈ win (graphOn F (Icc p q)) η x, |y - F x| ≤ ε := by
    rintro y ⟨x', h1, z, hz, hzz⟩
    simp only [Prod.mk.injEq] at hzz; obtain ⟨rfl, rfl⟩ := hzz
    exact hδ x hx z hz (h1.trans hηδ)
  constructor
  · exact le_csInf ⟨_, hne⟩ fun y hy => by linarith [(abs_le.1 (key y hy)).1]
  · exact csSup_le ⟨_, hne⟩ fun y hy => by linarith [(abs_le.1 (key y hy)).2]

/-- A strict inequality of a continuous function on a compact interval has a positive margin. -/
theorem margin_of_strict {g : ℝ → ℝ} (hg : Continuous g) {α β c : ℝ} (h : ∀ x ∈ Icc α β, g x < c) :
    ∃ m > 0, ∀ x ∈ Icc α β, g x ≤ c - m := by
  rcases (Icc α β).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
    exact ⟨c - g x₀, by linarith [h x₀ hx₀], fun x hx => by have h' : g x ≤ g x₀ := hmax hx; linarith⟩

theorem margin_of_strict' {g : ℝ → ℝ} (hg : Continuous g) {α β c : ℝ} (h : ∀ x ∈ Icc α β, c < g x) :
    ∃ m > 0, ∀ x ∈ Icc α β, c + m ≤ g x := by
  obtain ⟨m, hm, h'⟩ := margin_of_strict (g := fun x => -g x) (by fun_prop) (c := -c)
    (fun x hx => by linarith [h x hx])
  exact ⟨m, hm, fun x hx => by linarith [h' x hx]⟩

theorem loX107_le {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ s x : ℝ} (hx : x ∈ Icc x₁ (x₂ - s)) :
    Gap.ParW107.loX f x₁ x₂ s ≤ max (f x) (f (x + s)) :=
  csInf_le ((isCompact_Icc.image (by fun_prop)).bddBelow) (mem_image_of_mem _ hx)

theorem le_hiX107 {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ s x : ℝ} (hx : x ∈ Icc x₁ (x₂ - s)) :
    min (f x) (f (x + s)) ≤ Gap.ParW107.hiX f x₁ x₂ s :=
  le_csSup ((isCompact_Icc.image (by fun_prop)).bddAbove) (mem_image_of_mem _ hx)

/-- `loG ≥ lo_X(F) − ε` for the graph. -/
theorem graph_loG {F : ℝ → ℝ} (hF : Continuous F) {p q δ ε η x₁ x₂ s : ℝ}
    (hδ : ∀ x ∈ Icc p q, ∀ x' ∈ Icc p q, |x' - x| ≤ δ → |F x' - F x| ≤ ε) (hη0 : 0 ≤ η) (hηδ : η ≤ δ)
    (hI : Icc x₁ x₂ ⊆ Icc p q) (hs : 0 ≤ s) (hsx : s ≤ x₂ - x₁) :
    Gap.ParW107.loX F x₁ x₂ s - ε ≤ loG (graphOn F (Icc p q)) η x₁ x₂ s := by
  refine le_csInf ((nonempty_Icc.2 (by linarith)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have e1 := (graph_env hδ hη0 hηδ (hI ⟨hx.1, by linarith [hx.2]⟩)).1
  have e2 := (graph_env hδ hη0 hηδ (hI ⟨by linarith [hx.1], by linarith [hx.2]⟩ : x + s ∈ Icc p q)).1
  have := loX107_le hF hx
  have := max_sub_le' e1 e2
  show _ ≤ max _ _
  linarith

/-- `hiG ≤ hi_X(F) + ε` for the graph. -/
theorem graph_hiG {F : ℝ → ℝ} (hF : Continuous F) {p q δ ε η x₁ x₂ s : ℝ}
    (hδ : ∀ x ∈ Icc p q, ∀ x' ∈ Icc p q, |x' - x| ≤ δ → |F x' - F x| ≤ ε) (hη0 : 0 ≤ η) (hηδ : η ≤ δ)
    (hI : Icc x₁ x₂ ⊆ Icc p q) (hs : 0 ≤ s) (hsx : s ≤ x₂ - x₁) :
    hiG (graphOn F (Icc p q)) η x₁ x₂ s ≤ Gap.ParW107.hiX F x₁ x₂ s + ε := by
  refine csSup_le ((nonempty_Icc.2 (by linarith)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have e1 := (graph_env hδ hη0 hηδ (hI ⟨hx.1, by linarith [hx.2]⟩)).2
  have e2 := (graph_env hδ hη0 hηδ (hI ⟨by linarith [hx.1], by linarith [hx.2]⟩ : x + s ∈ Icc p q)).2
  have := le_hiX107 hF hx
  have := min_le_add' (e := ε) (a := F x) (b := F (x + s)) e1 e2
  linarith

/-- **(b)**: strict (L1), (L2) of a continuous `F` give robust (L1), (L2) of its graph over `[p, q]` at some `η > 0`. -/
theorem graph_robust {F : ℝ → ℝ} (hF : Continuous F) {p q a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hg : Geom (Icc p q) a₁ wA b₁ wB s₁ s₂) (h1 : Gap.ParW105.HypL1 F a₁ wA b₁ wB s₁ s₂ lam)
    (h2 : Gap.ParW107.HypL2 F a₁ wA b₁ wB s₁ s₂ lam) :
    ∃ η > 0, RobL1 (graphOn F (Icc p q)) a₁ wA b₁ wB s₁ s₂ lam η ∧
      RobL2 (graphOn F (Icc p q)) a₁ wA b₁ wB s₁ s₂ lam η := by
  obtain ⟨hs0, hs12, hsA, hsB, hA, hB⟩ := hg
  obtain ⟨m1, hm1, k1⟩ := margin_of_strict hF h1.A1
  obtain ⟨m2, hm2, k2⟩ := margin_of_strict hF h1.A2
  obtain ⟨m3, hm3, k3⟩ := margin_of_strict' hF h1.B1
  obtain ⟨m4, hm4, k4⟩ := margin_of_strict' hF h1.B2
  set gap := (Gap.ParW107.loX F a₁ (a₁ + wA) s₂ - Gap.ParW107.hiX F a₁ (a₁ + wA) s₁) +
    (Gap.ParW107.loX F b₁ (b₁ + wB) s₁ - Gap.ParW107.hiX F b₁ (b₁ + wB) s₂) + (s₂ - s₁) - 4 * lam with hgap
  have hgp : 0 < gap := by unfold Gap.ParW107.HypL2 at h2; linarith
  set ε := min (min m1 m2) (min (min m3 m4) gap) / 16 with hε
  have hε0 : 0 < ε := by positivity
  have hεm1 : 16 * ε ≤ m1 := by
    have := min_le_left (min m1 m2) (min (min m3 m4) gap); have := min_le_left m1 m2; linarith
  have hεm2 : 16 * ε ≤ m2 := by
    have := min_le_left (min m1 m2) (min (min m3 m4) gap); have := min_le_right m1 m2; linarith
  have hεm3 : 16 * ε ≤ m3 := by
    have := min_le_right (min m1 m2) (min (min m3 m4) gap); have := min_le_left (min m3 m4) gap
    have := min_le_left m3 m4; linarith
  have hεm4 : 16 * ε ≤ m4 := by
    have := min_le_right (min m1 m2) (min (min m3 m4) gap); have := min_le_left (min m3 m4) gap
    have := min_le_right m3 m4; linarith
  have hεg : 16 * ε ≤ gap := by
    have := min_le_right (min m1 m2) (min (min m3 m4) gap); have := min_le_right (min m3 m4) gap; linarith
  obtain ⟨δ, hδ0, hδ⟩ := uc_le hF p q hε0
  refine ⟨min δ ε, lt_min hδ0 hε0, ?_, ?_⟩
  · have hη0 : 0 ≤ min δ ε := (lt_min hδ0 hε0).le
    have hηδ := min_le_left δ ε; have hηε := min_le_right δ ε
    have env := fun x (hx : x ∈ Icc p q) => graph_env hδ hη0 hηδ hx
    have eA := env a₁ (hA ⟨le_rfl, by linarith⟩); have eC := env (a₁ + wA) (hA ⟨by linarith, le_rfl⟩)
    have eB := env b₁ (hB ⟨le_rfl, by linarith⟩); have eD := env (b₁ + wB) (hB ⟨by linarith, le_rfl⟩)
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := (env x (hA ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2; have := k1 x hx; linarith
    · have := (env x (hA ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2; have := k2 x hx; linarith
    · have := (env x (hB ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1; have := k3 x hx; linarith
    · have := (env x (hB ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1; have := k4 x hx; linarith
  · have hη0 : 0 ≤ min δ ε := (lt_min hδ0 hε0).le
    have hηδ := min_le_left δ ε; have hηε := min_le_right δ ε
    have e1 := graph_loG (s := s₂) hF hδ hη0 hηδ hA (by linarith) (by linarith)
    have e2 := graph_hiG (s := s₁) hF hδ hη0 hηδ hA hs0 (by linarith)
    have e3 := graph_loG (s := s₁) hF hδ hη0 hηδ hB hs0 (by linarith)
    have e4 := graph_hiG (s := s₂) hF hδ hη0 hηδ hB (by linarith) (by linarith)
    unfold RobL2; linarith

/-- Uniform convergence on `[p, q]` gives the one-sided Hausdorff closeness of the graphs, for every `η > 0`. -/
theorem graphNear_of_uniform {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {p q : ℝ}
    (hu : TendstoUniformlyOn f F atTop (Icc p q)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, GraphNear (f k) (Icc p q) (graphOn F (Icc p q)) η := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu η hη] with k hk
  intro x hx
  have := hk x hx; rw [Real.dist_eq] at this
  exact ⟨x, F x, ⟨x, hx, rfl⟩, by simpa using hη.le, this.le⟩

/-- **(b), the hypotheses of Theorem L are open for uniform convergence**: if the graphs of `f_k` over `[p, q]` come
eventually within every `η > 0` of the graph of a continuous `F` (Hausdorff convergence of graphs, or uniform
convergence, `cor_L1_uniform`) and `F` satisfies strict (L1), (L2), then so does `f_k` for all large `k`. -/
theorem cor_L1 {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hF : Continuous F) {p q a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hg : Geom (Icc p q) a₁ wA b₁ wB s₁ s₂) (h1 : Gap.ParW105.HypL1 F a₁ wA b₁ wB s₁ s₂ lam)
    (h2 : Gap.ParW107.HypL2 F a₁ wA b₁ wB s₁ s₂ lam)
    (hN : ∀ η > 0, ∀ᶠ k in atTop, GraphNear (f k) (Icc p q) (graphOn F (Icc p q)) η) :
    ∀ᶠ k in atTop, Gap.ParW105.HypL1 (f k) a₁ wA b₁ wB s₁ s₂ lam ∧
      Gap.ParW107.HypL2 (f k) a₁ wA b₁ wB s₁ s₂ lam := by
  obtain ⟨η, hη, r1, r2⟩ := graph_robust hF hg h1 h2
  exact robust_seq (graph_bdd hF p q) hg r1 r2 (hN η hη)

theorem cor_L1_uniform {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hF : Continuous F) {p q a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hg : Geom (Icc p q) a₁ wA b₁ wB s₁ s₂) (h1 : Gap.ParW105.HypL1 F a₁ wA b₁ wB s₁ s₂ lam)
    (h2 : Gap.ParW107.HypL2 F a₁ wA b₁ wB s₁ s₂ lam) (hu : TendstoUniformlyOn f F atTop (Icc p q)) :
    ∀ᶠ k in atTop, Gap.ParW105.HypL1 (f k) a₁ wA b₁ wB s₁ s₂ lam ∧
      Gap.ParW107.HypL2 (f k) a₁ wA b₁ wB s₁ s₂ lam :=
  cor_L1 hF hg h1 h2 fun _ hη => graphNear_of_uniform hu hη

theorem cor_L1_hausdorff {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hF : Continuous F) {p q a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hg : Geom (Icc p q) a₁ wA b₁ wB s₁ s₂) (h1 : Gap.ParW105.HypL1 F a₁ wA b₁ wB s₁ s₂ lam)
    (h2 : Gap.ParW107.HypL2 F a₁ wA b₁ wB s₁ s₂ lam)
    (hfin : ∀ k, Metric.hausdorffEDist (graphOn (f k) (Icc p q)) (graphOn F (Icc p q)) ≠ ⊤)
    (hconv : Tendsto (fun k => Metric.hausdorffDist (graphOn (f k) (Icc p q)) (graphOn F (Icc p q))) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Gap.ParW105.HypL1 (f k) a₁ wA b₁ wB s₁ s₂ lam ∧
      Gap.ParW107.HypL2 (f k) a₁ wA b₁ wB s₁ s₂ lam :=
  cor_L1 hF hg h1 h2 fun _ hη =>
    (hconv.eventually (gt_mem_nhds hη)).mono fun k hk => graphNear_of_hausdorffDist (hfin k) hk

end PartC

/-! ## Part D: (c) the rim condition inside `A` (and `B`) is one-sided

Each band of (L1) is compared with the OPPOSITE rim: the band `[c₁ − s₂, c₁ − s₁] = [a₁ + t₂, a₁ + t₁]` next to `a₁` with
`f(c₁)`, the band `[a₁ + s₁, a₁ + s₂]` next to `c₁` with `f(a₁)`. So with the higher rim at `a₁` and `D = f(a₁) − f(c₁) ≥ 0`:
the high rim must fall by more than `D + λ` within `t₂` (below the LOWER rim minus `λ`), the low rim's band only by
more than `λ − D`. What suffices, whatever `D`: lower rim minus the low-zone maximum `> λ`. -/

section PartD

/-- **(c), valley, exact form** (higher rim at `a₁`, `D = f a₁ − f c₁ ≥ 0`): (L1) for `A` holds iff the fall from the
high rim on its band exceeds `D + λ` and the fall from the low rim on its band exceeds `λ − D`. -/
theorem rim_one_sided_A {f : ℝ → ℝ} {a₁ wA s₁ s₂ lam : ℝ} :
    ((∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), f x < f a₁ - lam) ∧
      (∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x < f (a₁ + wA) - lam)) ↔
    ((∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), (f a₁ - f (a₁ + wA)) + lam < f a₁ - f x) ∧
      (∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), lam - (f a₁ - f (a₁ + wA)) < f (a₁ + wA) - f x)) := by
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨fun x hx => by linarith [h2 x hx], fun x hx => by linarith [h1 x hx]⟩

/-- **(c), valley, sufficiency**: lower rim minus the maximum over both bands `> λ` gives (L1) for `A`, for every rim
mismatch `D` (a higher rim costs nothing). -/
theorem rim_lower_suffices_A {f : ℝ → ℝ} {a₁ wA s₁ s₂ lam : ℝ}
    (h : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂) ∪ Icc (a₁ + wA - s₂) (a₁ + wA - s₁),
      f x < min (f a₁) (f (a₁ + wA)) - lam) :
    (∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), f x < f a₁ - lam) ∧
      (∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x < f (a₁ + wA) - lam) :=
  ⟨fun x hx => by linarith [h x (Or.inl hx), min_le_left (f a₁) (f (a₁ + wA))],
    fun x hx => by linarith [h x (Or.inr hx), min_le_right (f a₁) (f (a₁ + wA))]⟩

/-- **(c), valley, necessity of the one-sided part**: (L1) forces the band next to the HIGHER rim below the LOWER rim
minus `λ` (here the higher rim is `a₁`). -/
theorem rim_high_band_A {f : ℝ → ℝ} {a₁ wA s₁ s₂ lam : ℝ} (hle : f (a₁ + wA) ≤ f a₁)
    (h2 : ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x < f (a₁ + wA) - lam) :
    ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x < min (f a₁) (f (a₁ + wA)) - lam := by
  intro x hx; rw [min_eq_right hle]; exact h2 x hx

/-- **(c), hill, exact form** (higher rim at `c₂ = b₁ + w_B`, `D = f c₂ − f b₁ ≥ 0`): the rise from the low rim `b₁`
on its band exceeds `D + λ`, the rise from the high rim on its band exceeds `λ − D`. -/
theorem rim_one_sided_B {f : ℝ → ℝ} {b₁ wB s₁ s₂ lam : ℝ} :
    ((∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), f b₁ + lam < f x) ∧
      (∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), f (b₁ + wB) + lam < f x)) ↔
    ((∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), (f (b₁ + wB) - f b₁) + lam < f x - f b₁) ∧
      (∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), lam - (f (b₁ + wB) - f b₁) < f x - f (b₁ + wB))) := by
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨fun x hx => by linarith [h2 x hx], fun x hx => by linarith [h1 x hx]⟩

/-- **(c), hill, sufficiency**: the minimum over both bands minus the HIGHER rim `> λ`. -/
theorem rim_upper_suffices_B {f : ℝ → ℝ} {b₁ wB s₁ s₂ lam : ℝ}
    (h : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂) ∪ Icc (b₁ + wB - s₂) (b₁ + wB - s₁),
      max (f b₁) (f (b₁ + wB)) + lam < f x) :
    (∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), f b₁ + lam < f x) ∧
      (∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), f (b₁ + wB) + lam < f x) :=
  ⟨fun x hx => by linarith [h x (Or.inl hx), le_max_left (f b₁) (f (b₁ + wB))],
    fun x hx => by linarith [h x (Or.inr hx), le_max_right (f b₁) (f (b₁ + wB))]⟩

/-- **(c), the whole (L1)** from the one-sided conditions. -/
theorem rim_one_sided_L1 {f : ℝ → ℝ} {a₁ wA b₁ wB s₁ s₂ lam : ℝ}
    (hA : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂) ∪ Icc (a₁ + wA - s₂) (a₁ + wA - s₁),
      f x < min (f a₁) (f (a₁ + wA)) - lam)
    (hB : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂) ∪ Icc (b₁ + wB - s₂) (b₁ + wB - s₁),
      max (f b₁) (f (b₁ + wB)) + lam < f x) :
    Gap.ParW105.HypL1 f a₁ wA b₁ wB s₁ s₂ lam :=
  ⟨(rim_lower_suffices_A hA).1, (rim_lower_suffices_A hA).2, (rim_upper_suffices_B hB).1,
    (rim_upper_suffices_B hB).2⟩

/-- The sufficient condition is not necessary: a valley with rims `10` (at `0`) and `8` (at `1`), `s₁ = 1/2`,
`s₂ = 3/4`, `λ = 1/2` (`= (w_A + w_B)/2 − s₁` for `w_A = w_B = 1`). -/
noncomputable def fV (x : ℝ) : ℝ := max (10 - 40 * x) (min (32 * x - 16) 8)

theorem fV_rims : fV 0 = 10 ∧ fV 1 = 8 ∧ fV (3 / 4) = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [fV]

/-- **(c), negative**: `fV` satisfies (L1) for `A = [0, 1]` although the low rim's band reaches the lower rim (`fV(3/4) = 8`):
lower rim minus band maximum is `0 ≤ λ`; what (L1) needs there is only `< 10 − λ`. -/
theorem fV_one_sided :
    ((∀ x ∈ Icc ((0 : ℝ) + 1 / 2) (0 + 3 / 4), fV x < fV 0 - 1 / 2) ∧
      (∀ x ∈ Icc ((0 : ℝ) + 1 - 3 / 4) (0 + 1 - 1 / 2), fV x < fV (0 + 1) - 1 / 2)) ∧
    ¬ (∀ x ∈ Icc ((0 : ℝ) + 1 / 2) (0 + 3 / 4), fV x < min (fV 0) (fV (0 + 1)) - 1 / 2) := by
  obtain ⟨e0, e1, e34⟩ := fV_rims
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := hx
    have : fV x ≤ 8 := max_le (by linarith) (min_le_right _ _)
    linarith
  · obtain ⟨h1, h2⟩ := hx
    rw [show (0 : ℝ) + 1 = 1 by norm_num, e1]
    have : fV x ≤ 0 := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith
  · have := h (3 / 4) ⟨by norm_num, by norm_num⟩
    rw [show (0 : ℝ) + 1 = 1 by norm_num, e0, e1, e34] at this; norm_num at this

end PartD

/-! ## Part E: known answers and negative cases -/

section PartE

open Gap.ParW105 in
theorem fM_abs_le {x : ℝ} (h1 : -1 ≤ x) (h3 : x ≤ 3) : |fM x| ≤ 20 := by
  rcases le_total x 0 with h0 | h0
  · rw [fM_neg h0, abs_le]; constructor <;> linarith
  · rcases le_total x 2 with h2 | h2
    · rw [fM_pos h0 h2, abs_le]; constructor <;> linarith
    · rw [fM_hill h2, abs_le]; constructor <;> linarith

/-- Scaling: `c_k → c` gives `c_k · fM → c · fM` uniformly on `[−1, 3]`. -/
theorem scaled_uniform {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    TendstoUniformlyOn (fun k x => c k * Gap.ParW105.fM x) (fun x => c₀ * Gap.ParW105.fM x) atTop
      (Icc (-1) 3) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hc) (ε / 40) (by positivity)] with k hk
  intro x hx
  rw [Real.dist_eq] at hk ⊢
  have hb := fM_abs_le hx.1 hx.2
  rw [show c₀ * Gap.ParW105.fM x - c k * Gap.ParW105.fM x = -((c k - c₀) * Gap.ParW105.fM x) by ring, abs_neg,
    abs_mul]
  calc |c k - c₀| * |Gap.ParW105.fM x| ≤ (ε / 40) * 20 :=
        mul_le_mul hk.le hb (abs_nonneg _) (by positivity)
    _ < ε := by linarith

/-- **Known answer and exact threshold**: for the model `c · fM` (valley `[−1, 1]`, hill `[1, 3]`, `s₁ = 8/5`,
`s₂ = 49/25`, `λ = 2/5`), (L1) holds iff `c > 1`. At `c = 1` all four inequalities are equalities somewhere. -/
theorem scaled_L1_iff {c : ℝ} (hc : 0 < c) :
    Gap.ParW105.HypL1 (fun x => c * Gap.ParW105.fM x) (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) ↔ 1 < c := by
  open Gap.ParW105 in
  constructor
  · intro h
    have := h.A1 (24 / 25) ⟨by norm_num, by norm_num⟩
    rw [fM_pos (by norm_num) (by norm_num), fM_neg (by norm_num)] at this
    linarith
  · intro h1
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨l, u⟩ := hx
    · rw [fM_pos (by linarith) (by linarith), fM_neg (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show 10 * x ≤ 48 / 5 by linarith) hc.le; linarith
    · rw [fM_neg (by linarith), show (-1 : ℝ) + 2 = 1 by norm_num, fM_pos (by norm_num) (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show -10 * x ≤ 48 / 5 by linarith) hc.le; linarith
    · rw [fM_hill (x := x) (by linarith), fM_pos (x := 1) (by norm_num) (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show 52 / 5 ≤ 40 - 10 * x by linarith) hc.le; linarith
    · rw [fM_pos (x := x) (by linarith) (by linarith), show (1 : ℝ) + 2 = 3 by norm_num, fM_hill (x := 3) (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show 52 / 5 ≤ 10 * x by linarith) hc.le; linarith

/-- (L1) with `≤` (non-strict). -/
structure HypL1le (f : ℝ → ℝ) (a₁ wA b₁ wB s₁ s₂ lam : ℝ) : Prop where
  A1 : ∀ x ∈ Icc (a₁ + s₁) (a₁ + s₂), f x ≤ f a₁ - lam
  A2 : ∀ x ∈ Icc (a₁ + wA - s₂) (a₁ + wA - s₁), f x ≤ f (a₁ + wA) - lam
  B1 : ∀ x ∈ Icc (b₁ + s₁) (b₁ + s₂), f b₁ + lam ≤ f x
  B2 : ∀ x ∈ Icc (b₁ + wB - s₂) (b₁ + wB - s₁), f (b₁ + wB) + lam ≤ f x

open Gap.ParW105 in
theorem fM_L1le : HypL1le fM (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨l, u⟩ := hx
  · rw [fM_pos (by linarith) (by linarith), fM_neg (by norm_num)]; linarith
  · rw [fM_neg (by linarith), show (-1 : ℝ) + 2 = 1 by norm_num, fM_pos (by norm_num) (by norm_num)]; linarith
  · rw [fM_hill (x := x) (by linarith), fM_pos (x := 1) (by norm_num) (by norm_num)]; linarith
  · rw [fM_pos (x := x) (by linarith) (by linarith), show (1 : ℝ) + 2 = 3 by norm_num, fM_hill (x := 3) (by norm_num)]; linarith

theorem geom_fM : Geom (Icc (-1) 3) (-1) 2 1 2 (8 / 5) (49 / 25) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, Icc_subset_Icc (by norm_num) (by norm_num),
    Icc_subset_Icc (by norm_num) (by norm_num)⟩

/-- **Negative 1 (strictness is needed)**: `f_k = (1 − 1/(2(k+1))) · fM → fM` uniformly on `[−1, 3]` (hence in the
Hausdorff sense of graphs), the limit satisfies (L1) with `≤`, and NO `f_k` satisfies (L1). -/
theorem neg_strict_needed :
    TendstoUniformlyOn (fun (k : ℕ) x => (1 - (1 / ((k : ℝ) + 1)) / 2) * Gap.ParW105.fM x)
      (fun x => 1 * Gap.ParW105.fM x) atTop (Icc (-1) 3) ∧
    HypL1le Gap.ParW105.fM (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) ∧
    ∀ k : ℕ, ¬ Gap.ParW105.HypL1 (fun x => (1 - (1 / ((k : ℝ) + 1)) / 2) * Gap.ParW105.fM x)
      (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) := by
  refine ⟨scaled_uniform ?_, fM_L1le, fun k h => ?_⟩
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  · have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := (scaled_L1_iff (c := 1 - (1 / ((k : ℝ) + 1)) / 2) (by linarith)).1 h
    linarith

/-- **Negative 2 (the limit fails by an arbitrarily small amount, some `f_k` satisfy)**: for `0 < δ < 1`, the limit
`(1 − δ) · fM` fails (L1) (at `x = 24/25` its A1-gap is `λ − (2/5)δ`... i.e. short by `(2/5)δ`), while
`f_k = (1 − δ + 1/(k+1)) · fM → (1 − δ) fM` uniformly, `f_0` satisfies (L1), and `f_k` fails for all large `k`
(the theorem's conclusion "for all large `k`" cannot be "for all `k`", and the limit condition is not necessary
for a given `f_k`). -/
theorem neg_some_satisfy {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    TendstoUniformlyOn (fun (k : ℕ) x => (1 - δ + 1 / ((k : ℝ) + 1)) * Gap.ParW105.fM x)
      (fun x => (1 - δ) * Gap.ParW105.fM x) atTop (Icc (-1) 3) ∧
    ¬ Gap.ParW105.HypL1 (fun x => (1 - δ) * Gap.ParW105.fM x) (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) ∧
    (1 - δ) * Gap.ParW105.fM (24 / 25) - ((1 - δ) * Gap.ParW105.fM (-1) - 2 / 5) = 2 / 5 * δ ∧
    Gap.ParW105.HypL1 (fun x => (1 - δ + 1 / (((0 : ℕ) : ℝ) + 1)) * Gap.ParW105.fM x)
      (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) ∧
    ∀ᶠ k : ℕ in atTop, ¬ Gap.ParW105.HypL1 (fun x => (1 - δ + 1 / ((k : ℝ) + 1)) * Gap.ParW105.fM x)
      (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) := by
  refine ⟨scaled_uniform ?_, fun h => ?_, ?_, ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := 1 - δ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  · have := (scaled_L1_iff (c := 1 - δ) (by linarith)).1 h; linarith
  · rw [Gap.ParW105.fM_pos (by norm_num) (by norm_num), Gap.ParW105.fM_neg (by norm_num)]; ring
  · exact (scaled_L1_iff (by norm_num; linarith)).2 (by norm_num; linarith)
  · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ0))] with k hk h
    have := (scaled_L1_iff (c := 1 - δ + 1 / ((k : ℝ) + 1)) (by positivity)).1 h
    linarith

/-- The limit `fM` itself: `f_k = (1 + 1/(k+1)) fM` all satisfy (L1), the limit fails strict (L1) by exactly `0`. -/
theorem neg_limit_fails :
    (∀ k : ℕ, Gap.ParW105.HypL1 (fun x => (1 + 1 / ((k : ℝ) + 1)) * Gap.ParW105.fM x)
      (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5)) ∧
    ¬ Gap.ParW105.HypL1 (fun x => 1 * Gap.ParW105.fM x) (-1) 2 1 2 (8 / 5) (49 / 25) (2 / 5) :=
  ⟨fun k => (scaled_L1_iff (by positivity)).2 (by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                                                  linarith),
    fun h => by have := (scaled_L1_iff one_pos).1 h; linarith⟩


/-! ### Known answer for (a) via (b): the model `fM` at `s₂ = 19/10` -/

section KnownAnswer

open Gap.ParW105

theorem fM_L2 : Gap.ParW107.HypL2 fM (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) := by
  obtain ⟨b1, b2, b3, b4⟩ := fM_bounds
  have e1 := Gap.ParW107.hiX_le (f := fM) (x₁ := -1) (x₂ := -1 + 2) (s := 8 / 5) (by norm_num) b1
  have e2 := Gap.ParW107.le_loX (f := fM) (x₁ := 1) (x₂ := 1 + 2) (s := 8 / 5) (by norm_num) b2
  have e3 := Gap.ParW107.le_loX (f := fM) (x₁ := -1) (x₂ := -1 + 2) (s := 19 / 10) (by norm_num) b3
  have e4 := Gap.ParW107.hiX_le (f := fM) (x₁ := 1) (x₂ := 1 + 2) (s := 19 / 10) (by norm_num) b4
  unfold Gap.ParW107.HypL2; linarith

/-- **Known answer**: the graph of `fM` over `[−1, 3]` satisfies robust (L1), (L2) at some `η > 0`. -/
theorem fM_robust : ∃ η > 0, RobL1 (graphOn fM (Icc (-1) 3)) (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) η ∧
    RobL2 (graphOn fM (Icc (-1) 3)) (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) η :=
  graph_robust fM_continuous ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    Icc_subset_Icc (by norm_num) (by norm_num), Icc_subset_Icc (by norm_num) (by norm_num)⟩ fM_L1 fM_L2

/-- **Known answer, sequences**: every sequence of leaves converging uniformly to `fM` on `[−1, 3]` satisfies (L1),
(L2) of the model configuration for all large `k`. -/
theorem fM_seq {f : ℕ → ℝ → ℝ} (hu : TendstoUniformlyOn f fM atTop (Icc (-1) 3)) :
    ∀ᶠ k in atTop, Gap.ParW105.HypL1 (f k) (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) ∧
      Gap.ParW107.HypL2 (f k) (-1) 2 1 2 (8 / 5) (19 / 10) (2 / 5) :=
  cor_L1_uniform fM_continuous ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    Icc_subset_Icc (by norm_num) (by norm_num), Icc_subset_Icc (by norm_num) (by norm_num)⟩ fM_L1 fM_L2 hu

end KnownAnswer

/-! ### Negative 3: Hausdorff convergence without uniform convergence (where (a) applies and (b) does not)

Ramps `r_k(x) = max(−1, min(1, (k+1)x))` on `[−1, 1]` converge in the Hausdorff sense of graphs to the step set
`G_step` (two horizontal segments joined by the vertical segment `{0} × [−1, 1]`), but not uniformly to any function.
Conversely, on a fixed compact interval uniform convergence to a continuous `F` implies both halves of the Hausdorff
closeness (`graphNear_of_uniform`, `setNear_of_uniform`), so there is no "uniform but not Hausdorff" example there. -/

section Ramp

noncomputable def ramp (k : ℕ) (x : ℝ) : ℝ := max (-1) (min 1 (((k : ℝ) + 1) * x))

def Gstep : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-1) 1 ∧ ((p.1 < 0 ∧ p.2 = -1) ∨ (p.1 = 0 ∧ p.2 ∈ Icc (-1) 1) ∨ (0 < p.1 ∧ p.2 = 1))}

theorem Gstep_bdd : ∀ p ∈ Gstep, |p.2| ≤ 1 := by
  rintro p ⟨-, h | h | h⟩
  · rw [h.2]; norm_num
  · exact abs_le.2 h.2
  · rw [h.2]; norm_num

theorem ramp_near (k : ℕ) : GraphNear (ramp k) (Icc (-1) 1) Gstep (1 / ((k : ℝ) + 1)) := by
  intro x hx
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rcases lt_or_ge (((k : ℝ) + 1) * x) (-1) with h | h
  · have hx0 : x < 0 := by nlinarith
    refine ⟨x, -1, ⟨hx, Or.inl ⟨hx0, rfl⟩⟩, by simp; positivity, ?_⟩
    have : ramp k x = -1 := by unfold ramp; rw [min_eq_right (by linarith)]; exact max_eq_left h.le
    rw [this]; simp; positivity
  rcases le_or_gt (((k : ℝ) + 1) * x) 1 with h' | h'
  · have hr : ramp k x = ((k : ℝ) + 1) * x := by unfold ramp; rw [min_eq_right h']; exact max_eq_right h
    refine ⟨0, ((k : ℝ) + 1) * x, ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inl ⟨rfl, h, h'⟩)⟩, ?_, by rw [hr]; simp; positivity⟩
    have e : x = (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) := by field_simp
    rw [zero_sub, abs_neg, abs_le]
    constructor
    · have := div_le_div_of_nonneg_right h hk.le; rw [← e, neg_div] at this; exact this
    · have := div_le_div_of_nonneg_right h' hk.le; rwa [← e] at this
  · have hx0 : 0 < x := by nlinarith
    refine ⟨x, 1, ⟨hx, Or.inr (Or.inr ⟨hx0, rfl⟩)⟩, by simp; positivity, ?_⟩
    have : ramp k x = 1 := by unfold ramp; rw [min_eq_left h'.le]; exact max_eq_right (by norm_num)
    rw [this]; simp; positivity

/-- (a) applies along the ramps: they are eventually `η`-close to `G_step` for every `η > 0`. -/
theorem ramp_eventually {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, GraphNear (ramp k) (Icc (-1) 1) Gstep η :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)).mono fun k hk =>
    (ramp_near k).mono hk.le

theorem ramp_val (N : ℕ) : ramp N (1 / (2 * ((N : ℝ) + 1))) = 1 / 2 ∧
    ramp (2 * N + 1) (1 / (2 * ((N : ℝ) + 1))) = 1 := by
  have hk : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e1 : ((N : ℝ) + 1) * (1 / (2 * ((N : ℝ) + 1))) = 1 / 2 := by field_simp
  have e2 : (((2 * N + 1 : ℕ) : ℝ) + 1) * (1 / (2 * ((N : ℝ) + 1))) = 1 := by push_cast; field_simp; ring
  unfold ramp; rw [e1, e2]; norm_num

/-- **Negative 3**: the ramps do not converge uniformly on `[−1, 1]` to any function, so Cor L1 (b) cannot be used
for them; (a) can. -/
theorem ramp_not_uniform : ¬ ∃ F : ℝ → ℝ, TendstoUniformlyOn ramp F atTop (Icc (-1) 1) := by
  rintro ⟨F, hF⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hF (1 / 4) (by norm_num))
  have hk : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set x : ℝ := 1 / (2 * ((N : ℝ) + 1)) with hx
  have hxI : x ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 < x := by positivity
      linarith
    · rw [hx, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h1 := hN N le_rfl x hxI
  have h2 := hN (2 * N + 1) (by omega) x hxI
  obtain ⟨v1, v2⟩ := ramp_val N
  rw [← hx] at v1 v2; rw [Real.dist_eq, v1] at h1; rw [Real.dist_eq, v2] at h2
  have := abs_lt.1 h1; have := abs_lt.1 h2
  linarith

theorem setNear_of_uniform {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {p q : ℝ}
    (hu : TendstoUniformlyOn f F atTop (Icc p q)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, SetNear (graphOn F (Icc p q)) (f k) (Icc p q) η := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu η hη] with k hk
  rintro _ ⟨x, hx, rfl⟩
  have := hk x hx; rw [Real.dist_eq] at this
  exact ⟨x, hx, by simpa using hη.le, this.le⟩

/-- **Only one half of the Hausdorff distance is used**: `f = 0` is `0`-close to `G = graph 0 ∪ {(0, 1)}` in the sense
`GraphNear`, though `G` is not within `η < 1` of the graph (`SetNear` fails); (a) still transfers. -/
theorem one_half_only {η : ℝ} (hη : η < 1) :
    GraphNear (fun _ => 0) (Icc (-1) 1) (graphOn (fun _ => 0) (Icc (-1) 1) ∪ {((0 : ℝ), (1 : ℝ))}) 0 ∧
      ¬ SetNear (graphOn (fun _ => 0) (Icc (-1) 1) ∪ {((0 : ℝ), (1 : ℝ))}) (fun _ => 0) (Icc (-1) 1) η := by
  refine ⟨fun x hx => ⟨x, 0, Or.inl ⟨x, hx, rfl⟩, by simp, by simp⟩, fun h => ?_⟩
  obtain ⟨x, -, -, h2⟩ := h (0, 1) (Or.inr rfl)
  norm_num at h2; linarith

end Ramp

end PartE

/-! ## Axioms -/

#print axioms win_zero
#print axioms lowE_zero
#print axioms upE_zero
#print axioms window_length
#print axioms BddY.of_isCompact
#print axioms win_bdd
#print axioms lowE_bdd
#print axioms upE_bdd
#print axioms GraphNear.mono
#print axioms graphNear_of_hausdorffDist
#print axioms setNear_of_hausdorffDist
#print axioms sandwich
#print axioms max_sub_le'
#print axioms min_le_add'
#print axioms pt_lo
#print axioms pt_hi
#print axioms loX_ge
#print axioms hiX_le'
#print axioms robust_L1
#print axioms robust_L2
#print axioms robust_hyp
#print axioms robust_seq
#print axioms robust_seq_hausdorff
#print axioms robust_square
#print axioms robust_window_iff
#print axioms robust_seq_square
#print axioms graph_bdd
#print axioms uc_le
#print axioms graph_env
#print axioms margin_of_strict
#print axioms margin_of_strict'
#print axioms loX107_le
#print axioms le_hiX107
#print axioms graph_loG
#print axioms graph_hiG
#print axioms graph_robust
#print axioms graphNear_of_uniform
#print axioms cor_L1
#print axioms cor_L1_uniform
#print axioms cor_L1_hausdorff
#print axioms rim_one_sided_A
#print axioms rim_lower_suffices_A
#print axioms rim_high_band_A
#print axioms rim_one_sided_B
#print axioms rim_upper_suffices_B
#print axioms rim_one_sided_L1
#print axioms fV_rims
#print axioms fV_one_sided
#print axioms fM_abs_le
#print axioms scaled_uniform
#print axioms scaled_L1_iff
#print axioms fM_L1le
#print axioms geom_fM
#print axioms neg_strict_needed
#print axioms neg_some_satisfy
#print axioms neg_limit_fails
#print axioms fM_L2
#print axioms fM_robust
#print axioms fM_seq
#print axioms Gstep_bdd
#print axioms ramp_near
#print axioms ramp_eventually
#print axioms ramp_val
#print axioms ramp_not_uniform
#print axioms setNear_of_uniform
#print axioms one_half_only

end Gap.ParW108
