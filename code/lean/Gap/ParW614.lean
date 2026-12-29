import Gap.ParW611
import Gap.ParW613

/-!
# ParW614: the label folds along one direction (Case B), (8.1)

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `Fold F p`: there are a disc about `p`, a line through `p` (normal `N`) and a direction `E` such that `F` does not fall along `E` on the side `⟨x - p, N⟩ > 0` and does not rise along `E` on the other side. This is (8.1).
* `generic`: in every open set of small vectors `w` there is one that is a period of none of the three functions on any small disc (Baire).
* **`caseB`**: (★) for all small `w`, and both signs mixed for arbitrarily small `w` on arbitrarily small discs ⟹ `Fold F₀ 0`.

**Used:** continuity and no local extremum for all three functions; `Chords` is not used.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW614

open Set Filter Topology Metric Complex TopologicalSpace
open Gap.ParW610 Gap.ParW611 Gap.ParW613
open scoped RealInnerProductSpace

/-- (8.1). -/
def FoldOn (F : ℂ → ℝ) (p E N : ℂ) (r : ℝ) : Prop := ∀ x ∈ ball p r, ∀ τ : ℝ, 0 ≤ τ → x + τ • E ∈ ball p r →
  (0 < ⟪x - p, N⟫ → 0 < ⟪x + τ • E - p, N⟫ → F x ≤ F (x + τ • E)) ∧ (⟪x - p, N⟫ < 0 → ⟪x + τ • E - p, N⟫ < 0 → F (x + τ • E) ≤ F x)

def Fold (F : ℂ → ℝ) (p : ℂ) : Prop := ∃ E N : ℂ, E ≠ 0 ∧ N ≠ 0 ∧ ∃ r > 0, FoldOn F p E N r

/-- Vectors that are a period on no disc of a given basis are dense. -/
lemma dense_nonper {F : ℂ → ℝ} {R : ℝ} (e : NoExt F 0 (2 * R)) {B : Set ℂ} (_oB : IsOpen B) (nB : B.Nonempty) (BR : B ⊆ ball 0 R) :
    Dense ({w | ∃ x ∈ B, Df F w x ≠ 0} ∪ (closedBall 0 R)ᶜ) := by
  refine dense_iff_inter_open.2 fun O oO nO => ?_
  by_contra hc
  have h1 : ∀ w ∈ O, w ∈ closedBall (0 : ℂ) R ∧ ∀ x ∈ B, F (x + w) = F x := fun w hw => by
    by_contra h
    apply hc
    by_cases hw' : w ∈ closedBall (0 : ℂ) R
    · push Not at h
      obtain ⟨x, hx, hx'⟩ := h hw'
      exact ⟨w, hw, .inl ⟨x, hx, sub_ne_zero.2 hx'⟩⟩
    · exact ⟨w, hw, .inr hw'⟩
  obtain ⟨w, hw⟩ := nO
  obtain ⟨x, hx⟩ := nB
  have w1 := (h1 w hw).1
  have x1 := BR hx
  rw [mem_closedBall_zero_iff] at w1
  rw [mem_ball_zero_iff] at x1
  refine e (x + w) (by rw [mem_ball_zero_iff]; linarith [norm_add_le x w]) (.inl ?_)
  have : ∀ᶠ y in 𝓝 (x + w), y - x ∈ O := by
    have : Tendsto (fun y => y - x) (𝓝 (x + w)) (𝓝 w) := (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
    exact this.eventually (oO.mem_nhds hw)
  filter_upwards [this] with y hy
  rw [(h1 w hw).2 x hx, ← (h1 _ hy).2 x hx, add_sub_cancel]

/-- **Periods are meagre.** -/
theorem generic {F : Fin 3 → ℂ → ℝ} (hF : ∀ j, Continuous (F j)) {R : ℝ} (e : ∀ j, NoExt (F j) 0 (2 * R)) {W : Set ℂ} (oW : IsOpen W) (nW : W.Nonempty)
    (WR : W ⊆ ball 0 R) : ∃ w ∈ W, ∀ j, NoZ (Df (F j) w) R := by
  let I : Set (Fin 3 × Set ℂ) := univ ×ˢ {B ∈ countableBasis ℂ | B ⊆ ball 0 R}
  have cI : I.Countable := countable_univ.prod ((countable_countableBasis ℂ).mono (sep_subset _ _))
  have D := dense_biInter_of_isOpen (S := I) (f := fun i => {w | ∃ x ∈ i.2, Df (F i.1) w x ≠ 0} ∪ (closedBall 0 R)ᶜ) (fun i _ => by
      refine IsOpen.union ?_ isClosed_closedBall.isOpen_compl
      have : {w | ∃ x ∈ i.2, Df (F i.1) w x ≠ 0} = ⋃ x ∈ i.2, {w | Df (F i.1) w x ≠ 0} := by ext; simp
      rw [this]
      exact isOpen_biUnion fun x _ => isOpen_ne_fun (Df_cont (hF i.1) x) continuous_const) cI
    fun i hi => dense_nonper (e i.1) (isOpen_of_mem_countableBasis hi.2.1) (nonempty_of_mem_countableBasis hi.2.1) hi.2.2
  obtain ⟨w, wW, hw⟩ := D.inter_open_nonempty W oW nW
  refine ⟨w, wW, fun j V oV nV VR => ?_⟩
  obtain ⟨x, hx⟩ := nV
  obtain ⟨B, hB, xB, BV⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open hx oV
  have := mem_iInter₂.1 hw (j, B) ⟨mem_univ _, hB, BV.trans VR⟩
  rcases this with ⟨y, hy, hy'⟩ | h
  · exact ⟨y, BV hy, hy'⟩
  · exact absurd (ball_subset_closedBall (WR wW)) h

/-- The limit of the pictures of `ParW611.lemma5`, on one side. -/
lemma side {F : ℂ → ℝ} (hF : Continuous F) {r : ℝ} (_r0 : 0 < r) {v n : ℕ → ℂ} {u : ℕ → ℝ} (v0 : ∀ k, v k ≠ 0) (vl : Tendsto v atTop (𝓝 0)) {E N : ℂ}
    (vh : Tendsto (fun k => (‖v k‖⁻¹ : ℝ) • v k) atTop (𝓝 E)) (nl : Tendsto n atTop (𝓝 N)) (ul : Tendsto u atTop (𝓝 0))
    (H : ∀ k x, ‖x‖ < r → u k ≤ ⟪x, n k⟫ → F x ≤ F (x + v k)) {x : ℂ} {τ : ℝ} (hx : ‖x‖ < r) (t0 : 0 ≤ τ) (hy : ‖x + τ • E‖ < r)
    (sx : 0 < ⟪x, N⟫) (sy : 0 < ⟪x + τ • E, N⟫) : F x ≤ F (x + τ • E) := by
  obtain ⟨c, c0, c1, c2⟩ : ∃ c > 0, c < ⟪x, N⟫ ∧ c < ⟪x + τ • E, N⟫ :=
    ⟨min ⟪x, N⟫ ⟪x + τ • E, N⟫ / 2, by positivity, by linarith [min_le_left ⟪x, N⟫ ⟪x + τ • E, N⟫, lt_min sx sy], by linarith [min_le_right ⟪x, N⟫ ⟪x + τ • E, N⟫, lt_min sx sy]⟩
  have cv : Convex ℝ (ball (0 : ℂ) r ∩ {z | c < ⟪z, N⟫}) := (convex_ball _ _).inter (by
    have : {z : ℂ | c < ⟪z, N⟫} = (InnerProductSpace.toDual ℝ ℂ N) ⁻¹' Ioi c := by ext z; simp only [mem_preimage, InnerProductSpace.toDual_apply_apply, real_inner_comm]; rfl
    rw [this]
    exact (convex_Ioi c).is_linear_preimage (InnerProductSpace.toDual ℝ ℂ N).toLinearMap.isLinear)
  refine glide_mono (U := ball 0 r ∩ {z | c < ⟪z, N⟫}) (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))) cv v0 vl vh t0
    ⟨by simpa using hx, c1⟩ ⟨mem_ball_zero_iff.2 hy, c2⟩ hF ?_
  have l1 : Tendsto (fun k => r * ‖n k - N‖ + u k) atTop (𝓝 0) := by
    have : Tendsto (fun k => ‖n k - N‖) atTop (𝓝 0) := by simpa using (nl.sub_const N).norm
    simpa using (this.const_mul r).add ul
  filter_upwards [l1.eventually (gt_mem_nhds c0)] with k hk z hz _
  have zr : ‖z‖ < r := by simpa using hz.1
  have zc : c < ⟪z, N⟫ := hz.2
  refine H k z zr ?_
  have h1 : ⟪z, n k⟫ = ⟪z, N⟫ + ⟪z, n k - N⟫ := by rw [inner_sub_right]; ring
  have h2 := (abs_le.1 (abs_real_inner_le_norm z (n k - N))).1
  have h3 : ‖z‖ * ‖n k - N‖ ≤ r * ‖n k - N‖ := by gcongr
  linarith

/-- **Case B, (8.1).** -/
theorem caseB {F : Fin 3 → ℂ → ℝ} (hF : ∀ j, Continuous (F j)) {R : ℝ} (R0 : 0 < R) (e : ∀ j, NoExt (F j) 0 (2 * R))
    (S : ∀ w, ‖w‖ < R → Star (Df (F 0) w) (Df (F 1) w) (Df (F 2) w) R)
    (H : ∀ δ > 0, ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < δ ∧ Mixed (Df (F 0) w) δ ∧ Mixed (Df (F 1) w) δ) : Fold (F 0) 0 := by
  let d : ℕ → ℝ := fun k => R / 18 * (1 / ((k : ℝ) + 1))
  have d0 : ∀ k, 0 < d k := fun k => by positivity
  have dR : ∀ k, 18 * d k ≤ R := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [d]; nlinarith
  have dl : Tendsto d atTop (𝓝 0) := by simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 18)
  have ex : ∀ k, ∃ w n : ℂ, ∃ u : ℝ, w ≠ 0 ∧ ‖w‖ ≤ d k ∧ ‖n‖ = 1 ∧ |u| ≤ d k ∧
      ∀ x, ‖x‖ < R / 4 → (u ≤ ⟪x, n⟫ → 0 ≤ Df (F 0) w x) ∧ (⟪x, n⟫ ≤ u → Df (F 0) w x ≤ 0) := by
    intro k
    obtain ⟨w', w0', w1', ⟨p, q, hp, hq, gp, gq⟩, p', q', hp', hq', gp', gq'⟩ := H (d k) (d0 k)
    obtain ⟨w, ⟨⟨⟨w0, w1⟩, a1, a2⟩, a3, a4⟩, nz⟩ := generic hF e
      (W := (({w | 0 < ‖w‖} ∩ {w | ‖w‖ < d k}) ∩ ({w | 0 < Df (F 0) w p} ∩ {w | Df (F 0) w q < 0})) ∩ ({w | 0 < Df (F 1) w p'} ∩ {w | Df (F 1) w q' < 0}))
      ((((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter
        ((isOpen_lt continuous_const (Df_cont (hF 0) p)).inter (isOpen_lt (Df_cont (hF 0) q) continuous_const))).inter
        ((isOpen_lt continuous_const (Df_cont (hF 1) p')).inter (isOpen_lt (Df_cont (hF 1) q') continuous_const)))
      ⟨w', ⟨⟨w0', w1'⟩, gp, gq⟩, gp', gq'⟩ (fun w hw => by
        have h1 : ‖w‖ < d k := hw.1.1.2
        rw [mem_ball_zero_iff]; linarith [dR k, d0 k])
    have w1 : ‖w‖ < d k := w1
    have cD : ∀ j, Continuous (Df (F j) w) := fun j => by have := hF j; unfold Df; fun_prop
    obtain ⟨n, hn, u, hu⟩ := lemma5 (cD 0) (cD 1) (cD 2) (dR k) (S w (by linarith [dR k, d0 k])) (nz 0) (nz 1) (nz 2) hp hq a1 a2 hp' hq' a3 a4
    have cs : ∀ x : ℂ, |⟪x, n⟫| ≤ ‖x‖ := fun x => by have := abs_real_inner_le_norm x n; rwa [hn, mul_one] at this
    have a1 : 0 < Df (F 0) w p := a1
    have a2 : Df (F 0) w q < 0 := a2
    refine ⟨w, n, u, norm_pos_iff.1 w0, w1.le, hn, abs_le.2 ⟨?_, ?_⟩, hu⟩
    · by_contra! hc
      linarith [(hu q (by linarith [dR k])).1 (by linarith [(abs_le.1 (cs q)).1])]
    · by_contra! hc
      linarith [(hu p (by linarith [dR k])).2 (by linarith [(abs_le.1 (cs p)).2])]
  choose w n u w0 wd n1 ud hu using ex
  obtain ⟨E, hE, φ, φm, hφ⟩ := dir_sub w0
  obtain ⟨N, hN, ψ, ψm, hψ⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq (x := fun k => n (φ k)) fun k => by simpa using n1 (φ k)
  have hN1 : ‖N‖ = 1 := by simpa using hN
  have wl : Tendsto w atTop (𝓝 0) := squeeze_zero_norm wd dl
  have ul : Tendsto u atTop (𝓝 0) := squeeze_zero_norm ud dl
  have t1 : Tendsto (fun k => φ (ψ k)) atTop atTop := φm.tendsto_atTop.comp ψm.tendsto_atTop
  refine ⟨E, N, norm_pos_iff.1 (by rw [hE]; norm_num), norm_pos_iff.1 (by rw [hN1]; norm_num), R / 4, by positivity, fun x hx τ t0 hy => ?_⟩
  rw [mem_ball_zero_iff] at hx hy
  simp only [sub_zero]
  constructor
  · intro sx sy
    exact side (hF 0) (by positivity) (v := fun k => w (φ (ψ k))) (n := fun k => n (φ (ψ k))) (u := fun k => u (φ (ψ k))) (fun k => w0 _) (wl.comp t1)
      (hφ.comp ψm.tendsto_atTop) hψ (ul.comp t1) (fun k x hx h => sub_nonneg.1 ((hu _ x hx).1 h)) hx t0 hy sx sy
  · intro sx sy
    have := side (F := -F 0) (hF 0).neg (r := R / 4) (by positivity) (v := fun k => w (φ (ψ k))) (n := fun k => -n (φ (ψ k))) (u := fun k => -u (φ (ψ k)))
      (N := -N) (fun k => w0 _) (wl.comp t1) (hφ.comp ψm.tendsto_atTop) hψ.neg (by simpa using (ul.comp t1).neg)
      (fun k x hx h => neg_le_neg (sub_nonpos.1 ((hu _ x hx).2 (by rw [inner_neg_right] at h; linarith)))) hx t0 hy
      (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
    exact neg_le_neg_iff.1 this

#print axioms generic
#print axioms caseB

end Gap.ParW614
