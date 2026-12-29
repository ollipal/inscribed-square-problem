import Gap.ParW610
import Gap.ParW637

/-!
# ParW638: the direction is the same for all vectors, and the leaves are translates

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `OneCh F w S`: a line divides `S` into a part with `F(x + w) ≥ F(x)` and a part with `F(x + w) ≤ F(x)`.
* `slide`: the statement about four open sets of the line behind step (2) of `lemma4`.
* `star`: step (1) of `lemma4`.
* **`lemma4`**: `w₁` changes `F` in both senses, its direction is `n₁`. On a fixed disc about a point `x₀ + w₁` every small vector `w'` whose direction is at a fixed angle to `n₁` has one change of sign.

* **`lemma5`**: one direction `n` serves for almost all small vectors that change both `A` and `B` in both senses.
* **`lemma6`**: near some point of the disc at `j` the shifts along `h = i n` carry leaves of `A` to leaves (`Shift`).


`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW638

open Set Filter Topology Metric Complex
open Gap.ParW615 (UpAlong cr cr_le cr_dec cr_cont cr_cont')
open Gap.ParW635 Gap.ParW636 Gap.ParW637
open scoped RealInnerProductSpace Pointwise

variable {F A B : ℂ → ℝ} {w w₁ n m ν : ℂ} {K S : Set ℂ}


/-! ## One change of sign -/

def OneCh (F : ℂ → ℝ) (w : ℂ) (S : Set ℂ) : Prop := ∃ ν : ℂ, ‖ν‖ = 1 ∧ ∃ τ : ℝ, ∀ x ∈ S, (⟪x, ν⟫ < τ → F (x + w) ≤ F x) ∧ (τ < ⟪x, ν⟫ → F x ≤ F (x + w))


/-- If all points with `-` lie before all points with `+`. -/
lemma of_order {M : ℝ} (bS : ∀ x ∈ S, ‖x‖ ≤ M) (h1 : ‖ν‖ = 1) (h : ∀ z₁ ∈ S, ∀ z₂ ∈ S, F z₁ < F (z₁ + w) → F (z₂ + w) < F z₂ → ⟪z₂, ν⟫ ≤ ⟪z₁, ν⟫) : OneCh F w S := by
  let N : Set ℝ := insert (-M) {t | ∃ z ∈ S, F (z + w) < F z ∧ ⟪z, ν⟫ = t}
  have bN : BddAbove N := ⟨max (-M) M, by
    rintro t (rfl | ⟨z, hz, -, rfl⟩)
    · exact le_max_left _ _
    · exact (le_abs_self _).trans ((le_unit h1).trans ((bS z hz).trans (le_max_right _ _)))⟩
  refine ⟨ν, h1, sSup N, fun x hx => ⟨fun lt => ?_, fun lt => ?_⟩⟩
  · by_contra hc
    refine absurd lt (not_lt.2 (csSup_le ⟨-M, .inl rfl⟩ ?_))
    rintro t (rfl | ⟨z, hz, hz', rfl⟩)
    · linarith [(abs_le.1 ((le_unit (x := x) h1).trans (bS x hx))).1]
    · exact h x hx z hz (not_le.1 hc) hz'
  · by_contra hc
    exact absurd lt (not_lt.2 (le_csSup bN (.inr ⟨x, hx, not_le.1 hc, rfl⟩)))

lemma OneCh.clip {M : ℝ} (bS : ∀ x ∈ S, ‖x‖ ≤ M) (M0 : 0 ≤ M) (h : OneCh F w S) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ ∃ τ ∈ Icc (-M) M, ∀ x ∈ S, (⟪x, ν⟫ < τ → F (x + w) ≤ F x) ∧ (τ < ⟪x, ν⟫ → F x ≤ F (x + w)) := by
  obtain ⟨ν, h1, τ, H⟩ := h
  refine ⟨ν, h1, max (-M) (min M τ), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun x hx => ?_⟩
  have b := abs_le.1 ((le_unit (x := x) h1).trans (bS x hx))
  refine ⟨fun lt => (H x hx).1 ?_, fun lt => (H x hx).2 ?_⟩
  · rcases lt_max_iff.1 lt with h | h
    · linarith
    · exact h.trans_le (min_le_right _ _)
  · rcases min_lt_iff.1 ((le_max_right _ _).trans_lt lt) with h | h
    · linarith
    · exact h

/-- One change of sign for vectors `v k → w`, with a condition `R`: a common line in the limit. -/
lemma OneCh.seq {M : ℝ} (bS : ∀ x ∈ S, ‖x‖ ≤ M) (M0 : 0 ≤ M) {v : ℕ → ℂ} (h : ∀ k, OneCh F (v k) S) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ ∃ τ : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : ℂ, (⟪x, ν⟫ < τ → ∀ᶠ k in atTop, ∀ z ∈ S, dist z x < (τ - ⟪x, ν⟫) / 2 → F (z + v (φ k)) ≤ F z) ∧
      (τ < ⟪x, ν⟫ → ∀ᶠ k in atTop, ∀ z ∈ S, dist z x < (⟪x, ν⟫ - τ) / 2 → F z ≤ F (z + v (φ k))) := by
  choose e e1 t t1 H using fun k => (h k).clip bS M0
  obtain ⟨⟨ν, τ⟩, hν, φ, φm, φl⟩ := ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_Icc (a := -M) (b := M))).tendsto_subseq (x := fun k => (e k, t k)) fun k => ⟨mem_sphere_zero_iff_norm.2 (e1 k), t1 k⟩
  have l1 : Tendsto (fun k => e (φ k)) atTop (𝓝 ν) := (continuous_fst.tendsto _).comp φl
  have l2 : Tendsto (fun k => t (φ k)) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp φl
  refine ⟨ν, mem_sphere_zero_iff_norm.1 hν.1, τ, φ, φm, fun x => ?_⟩
  have l3 : Tendsto (fun k => ⟪x, e (φ k)⟫ - t (φ k)) atTop (𝓝 (⟪x, ν⟫ - τ)) := (tendsto_const_nhds.inner l1).sub l2
  have near : ∀ {z} k, |⟪z, e (φ k)⟫ - ⟪x, e (φ k)⟫| ≤ dist z x := fun {z} k => by rw [← inner_sub_left, dist_eq_norm]; exact le_unit (e1 _)
  refine ⟨fun lt => ?_, fun lt => ?_⟩
  · filter_upwards [l3.eventually (gt_mem_nhds (show ⟪x, ν⟫ - τ < (⟪x, ν⟫ - τ) / 2 by linarith))] with k hk z hz dz
    exact (H _ z hz).1 (by linarith [(abs_le.1 (near (z := z) k)).2])
  · filter_upwards [l3.eventually (lt_mem_nhds (show (⟪x, ν⟫ - τ) / 2 < ⟪x, ν⟫ - τ by linarith))] with k hk z hz dz
    exact (H _ z hz).2 (by linarith [(abs_le.1 (near (z := z) k)).1])

lemma OneCh.limit (cF : Continuous F) {M : ℝ} (bS : ∀ x ∈ S, ‖x‖ ≤ M) (M0 : 0 ≤ M) (h : ∃ᶠ v in 𝓝 w, OneCh F v S) : OneCh F w S := by
  obtain ⟨v, vl, hv⟩ := exists_seq_forall_of_frequently h
  obtain ⟨ν, h1, τ, φ, φm, H⟩ := OneCh.seq bS M0 hv
  have lim : ∀ x, Tendsto (fun k => F (x + v (φ k))) atTop (𝓝 (F (x + w))) := fun x => (cF.tendsto _).comp ((vl.comp φm.tendsto_atTop).const_add x)
  refine ⟨ν, h1, τ, fun x hx => ⟨fun lt => ?_, fun lt => ?_⟩⟩
  · exact le_of_tendsto (lim x) (((H x).1 lt).mono fun k hk => hk x hx (by rw [dist_self]; linarith))
  · exact ge_of_tendsto (lim x) (((H x).2 lt).mono fun k hk => hk x hx (by rw [dist_self]; linarith))

/-! ## Types of lines -/

/-- The lines `⟪x, n⟫ = u` that carry a point with `+`. -/
def TP (F : ℂ → ℝ) (w : ℂ) (K : Set ℂ) (n : ℂ) : Set ℝ := (fun x => ⟪x, n⟫) '' {x | x ∈ K ∧ F x < F (x + w)}
def TN (F : ℂ → ℝ) (w : ℂ) (K : Set ℂ) (n : ℂ) : Set ℝ := (fun x => ⟪x, n⟫) '' {x | x ∈ K ∧ F (x + w) < F x}

lemma TP_neg : TP (fun x => -F x) w K n = TN F w K n := by simp [TP, TN]
lemma TN_neg : TN (fun x => -F x) w K n = TP F w K n := by simp [TP, TN]

lemma open_inner (n0 : n ≠ 0) : IsOpenMap fun x : ℂ => ⟪x, n⟫ := by
  have : (fun x : ℂ => ⟪x, n⟫) = innerSL ℝ n := by funext x; rw [innerSL_apply_apply, real_inner_comm]
  rw [this]
  refine (innerSL ℝ n).isOpenMap fun t => ⟨(t / ‖n‖ ^ 2) • n, ?_⟩
  have : ‖n‖ ^ 2 ≠ 0 := by simpa using n0
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

lemma open_TP (cF : Continuous F) (oK : IsOpen K) (n0 : n ≠ 0) : IsOpen (TP F w K n) := open_inner n0 _ (oK.inter (op_pos cF w))
lemma open_TN (cF : Continuous F) (oK : IsOpen K) (n0 : n ≠ 0) : IsOpen (TN F w K n) := open_inner n0 _ (oK.inter (op_neg cF w))

lemma dense_T (oK : IsOpen K) (np : NP F w K) {x : ℂ} (hx : x ∈ K) (n : ℂ) : ⟪x, n⟫ ∈ closure (TP F w K n ∪ TN F w K n) := by
  have c : Tendsto (fun z : ℂ => ⟪z, n⟫) (𝓝 x) (𝓝 ⟪x, n⟫) := Continuous.tendsto (by fun_prop) x
  refine mem_closure_iff_frequently.2 (c.frequently ?_)
  have ev : ∀ᶠ z in 𝓝 x, z ∈ K := oK.mem_nhds hx
  exact ((np x hx).and_eventually ev).mono fun z hz => (ne_cases hz.1).imp (fun h => ⟨z, ⟨hz.2, h⟩, rfl⟩) fun h => ⟨z, ⟨hz.2, h⟩, rfl⟩

lemma _root_.Gap.ParW637.Dir.pos (h : Dir F w K n) {x : ℂ} (hx : x ∈ K) (h' : ⟪x, n⟫ ∈ TP F w K n) : F x ≤ F (x + w) := by
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := h'; exact not_lt.1 fun lt => h a a1 x hx a3 a2 lt
lemma _root_.Gap.ParW637.Dir.negg (h : Dir F w K n) {x : ℂ} (hx : x ∈ K) (h' : ⟪x, n⟫ ∈ TN F w K n) : F (x + w) ≤ F x := by
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := h'; exact not_lt.1 fun lt => h x hx a a1 a3.symm lt a2

/-- **Step (1) of `lemma4`.** -/
lemma star (cF : Continuous F) (oK : IsOpen K) (n0 : n ≠ 0) (m0 : m ≠ 0) (ν0 : ν ≠ 0) (np : NP F w₁ K) (d₁ : Dir F w₁ K n) (d₂ : Dir F (w₁ + w) K m) (d₃ : Dir F w K ν) {x : ℂ} (hx : x ∈ K) (hx' : x + w₁ ∈ K)
    (h₁ : ⟪x, n⟫ ∈ TP F w₁ K n) (h₂ : ⟪x, m⟫ ∈ TN F (w₁ + w) K m) (h₃ : ⟪x + w₁, ν⟫ ∈ TP F w K ν) : False := by
  have c : ∀ n : ℂ, Continuous fun z : ℂ => ⟪z, n⟫ := fun n => by fun_prop
  have e1 : ∀ᶠ z in 𝓝 x, ⟪z, n⟫ ∈ TP F w₁ K n := (c n).tendsto x ((open_TP cF oK n0).mem_nhds h₁)
  have e2 : ∀ᶠ z in 𝓝 x, ⟪z, m⟫ ∈ TN F (w₁ + w) K m := (c m).tendsto x ((open_TN cF oK m0).mem_nhds h₂)
  have c3 : Continuous fun z : ℂ => ⟪z + w₁, ν⟫ := by fun_prop
  have e3 : ∀ᶠ z in 𝓝 x, ⟪z + w₁, ν⟫ ∈ TP F w K ν := c3.tendsto x ((open_TP cF oK ν0).mem_nhds h₃)
  have e4 : ∀ᶠ z in 𝓝 x, z ∈ K := oK.mem_nhds hx
  have c5 : Continuous fun z : ℂ => z + w₁ := by fun_prop
  have e5 : ∀ᶠ z in 𝓝 x, z + w₁ ∈ K := c5.tendsto x (oK.mem_nhds hx')
  obtain ⟨z, h, z1, z2, z3, z4, z5⟩ := ((np x hx).and_eventually (e1.and (e2.and (e3.and (e4.and e5))))).exists
  have a1 := d₁.pos z4 z1
  have a2 := d₂.negg z4 z2
  have a3 := d₃.pos z5 z3
  rw [← add_assoc] at a2
  exact h (by linarith)

lemma star' (cF : Continuous F) (oK : IsOpen K) (n0 : n ≠ 0) (m0 : m ≠ 0) (ν0 : ν ≠ 0) (np : NP F w₁ K) (d₁ : Dir F w₁ K n) (d₂ : Dir F (w₁ + w) K m) (d₃ : Dir F w K ν) {x : ℂ} (hx : x ∈ K) (hx' : x + w₁ ∈ K)
    (h₁ : ⟪x, n⟫ ∈ TN F w₁ K n) (h₂ : ⟪x, m⟫ ∈ TP F (w₁ + w) K m) (h₃ : ⟪x + w₁, ν⟫ ∈ TN F w K ν) : False :=
  star (F := fun x => -F x) cF.neg oK n0 m0 ν0 np.neg d₁.neg d₂.neg d₃.neg hx hx' (by rwa [TP_neg]) (by rwa [TN_neg]) (by rwa [TP_neg])

/-- **Step (2) of `lemma4`**, on the line. -/
lemma slide {P N P₁ N₁ : Set ℝ} {c α β lo hi a b ρ : ℝ} (c0 : 0 < c) (oN : IsOpen N) (oN₁ : IsOpen N₁) (dis : ∀ t ∈ P₁, t ∉ N₁) (dn : ∀ u ∈ Ioo lo hi, u ∈ closure (P ∪ N)) (dn₁ : ∀ u ∈ Ioo lo hi, c * u + β ∈ closure (P₁ ∪ N₁))
    (h1 : ∀ u ∈ Ioo lo hi, u ∈ P → c * u + α ∉ N₁) (h2 : ∀ u ∈ Ioo lo hi, u ∈ N → c * u + β ∉ P₁) (lob : lo < b) (ahi : a < hi) (ba : b < a) (hb : c * b + α ∈ N₁) (ha : ∀ u, a - ρ < u → u ≤ a → c * u + α ∈ P₁)
    (pos : 0 < β - α) (lt : β - α < c * ρ) : False := by
  set δ := (β - α) / c with hδ
  have δ0 : 0 < δ := by positivity
  have δρ : δ < ρ := by rw [hδ, div_lt_iff₀ c0]; linarith
  have cδ : c * δ = β - α := by rw [hδ]; field_simp
  let Q : Set ℝ := {u | b ≤ u ∧ u ≤ a ∧ c * u + α ∈ N₁}
  have bQ : b ∈ Q := ⟨le_rfl, ba.le, hb⟩
  have up : ∀ u ∈ Q, u ≤ a - ρ := fun u hu => not_lt.1 fun h => dis _ (ha u h hu.2.1) hu.2.2
  have bd : BddAbove Q := ⟨a - ρ, up⟩
  obtain ⟨u, hu, lu⟩ := exists_lt_of_lt_csSup ⟨b, bQ⟩ (show sSup Q - δ / 2 < sSup Q by linarith)
  have uρ := up u hu
  have ct : ∀ γ x : ℝ, Tendsto (fun v : ℝ => c * v + γ) (𝓝 x) (𝓝 (c * x + γ)) := fun γ x => Continuous.tendsto (by fun_prop) x
  have e0 : ∀ᶠ v in 𝓝 u, v ∈ Ioo lo hi := isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2.1]⟩
  have e01 : ∀ᶠ v in 𝓝 u, v ∈ Ioo (sSup Q - δ / 2) (a - δ) := isOpen_Ioo.mem_nhds ⟨lu, by linarith⟩
  have e02 : ∀ᶠ v in 𝓝 u, c * v + α ∈ N₁ := ct α u (oN₁.mem_nhds hu.2.2)
  have e1 : ∀ᶠ v in 𝓝 u, v ∈ Ioo lo hi ∧ c * v + α ∈ N₁ ∧ v ∈ Ioo (sSup Q - δ / 2) (a - δ) :=
    e0.and (e02.and e01)
  obtain ⟨v, hv, v1, v2, v3⟩ := ((mem_closure_iff_frequently.1 (dn u ⟨by linarith [hu.1], by linarith [hu.2.1]⟩)).and_eventually e1).exists
  have vN : v ∈ N := hv.resolve_left fun h => h1 v v1 h v2
  have back : Tendsto (fun t => (t - β) / c) (𝓝 (c * v + β)) (𝓝 v) := Continuous.tendsto' (by fun_prop) _ _ (by field_simp; ring)
  have e2 : ∀ᶠ t in 𝓝 (c * v + β), (t - β) / c ∈ N ∩ (Ioo lo hi ∩ Ioo (sSup Q - δ / 2) (a - δ)) := back (inter_mem (oN.mem_nhds vN) (inter_mem (isOpen_Ioo.mem_nhds v1) (isOpen_Ioo.mem_nhds v3)))
  obtain ⟨t, ht, t1, t2, t3⟩ := ((mem_closure_iff_frequently.1 (dn₁ v v1)).and_eventually e2).exists
  have et : c * ((t - β) / c) + β = t := by field_simp; ring
  have tN : t ∈ N₁ := ht.resolve_left fun h => h2 _ t2 t1 (by rwa [et])
  have : (t - β) / c + δ ∈ Q := ⟨by linarith [le_csSup bd bQ, t3.1], by linarith [t3.2], by rw [mul_add, cδ, show c * ((t - β) / c) + (β - α) + α = c * ((t - β) / c) + β by ring, et]; exact tN⟩
  linarith [le_csSup bd this, t3.1]

/-- A closed condition that holds on a residual set near `w`. -/
lemma of_resid {p : ℂ → Prop} (cl : IsClosed {w | p w}) (h : ∀ᶠ v in 𝓝 w ⊓ residual ℂ, p v) : ∀ᶠ v in 𝓝 w, p v := by
  obtain ⟨U, hU, R, hR, e⟩ := mem_inf_iff_superset.1 h
  obtain ⟨O, OU, oO, wO⟩ := _root_.mem_nhds_iff.1 hU
  filter_upwards [oO.mem_nhds wO] with v hv
  by_contra hc
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := (dense_of_mem_residual hR).inter_open_nonempty _ (oO.inter cl.isOpen_compl) ⟨v, hv, hc⟩
  exact z2 (e ⟨OU z1, z3⟩)

/-! ## One change of sign on a fixed disc -/

/-- The steps with one vector `w`: `m = c n + κ ν` is the direction of `w₁ + w`, `ν` that of `w`. -/
lemma core (cF : Continuous F) (oK : IsOpen K) {x₀ a b : ℂ} {η θ ε₁ : ℝ} (η0 : 0 < η) (θ0 : 0 < θ) (ε0 : 0 < ε₁) (h1 : ball x₀ η ⊆ K) (h2 : ball (x₀ + w₁) η ⊆ K) (n1 : ‖n‖ = 1) (m1 : ‖m‖ = 1) (ν1 : ‖ν‖ = 1)
    (np : NP F w₁ K) (np' : NP F (w₁ + w) K) (d₁ : Dir F w₁ K n) (d₂ : Dir F (w₁ + w) K m) (d₃ : Dir F w K ν) (θν : θ ≤ |cr n ν|) (mn : ‖m - n‖ ≤ θ / 5) (mn' : 8 * η * ‖m - n‖ ≤ ε₁)
    (ha : a ∈ ball x₀ (θ * η / 3)) (hb : b ∈ ball x₀ (θ * η / 3)) (ab : ⟪b, n⟫ < ⟪a, n⟫) (pa : ∀ x ∈ ball a ε₁, x ∈ K ∧ F x < F (x + (w₁ + w))) (pb : ∀ x ∈ ball b ε₁, x ∈ K ∧ F (x + (w₁ + w)) < F x)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (x₀ + w₁) (θ * η / 3)) (hz₂ : z₂ ∈ ball (x₀ + w₁) (θ * η / 3)) (p₁ : F z₁ < F (z₁ + w)) (p₂ : F (z₂ + w) < F z₂) :
    m = (cr m ν / cr n ν) • n + (cr n m / cr n ν) • ν ∧ 1 / 2 ≤ cr m ν / cr n ν ∧ cr n m / cr n ν * (⟪z₂, ν⟫ - ⟪z₁, ν⟫) ≤ 0 ∧
      (cr n m = 0 → ∀ x : ℂ, |⟪x, n⟫ - ⟪x₀, n⟫| < 2 * (θ * η / 3) → x ∈ K → (F x < F (x + w₁) → F x ≤ F (x + (w₁ + w))) ∧ (F (x + w₁) < F x → F (x + (w₁ + w)) ≤ F x)) := by
  set r := θ * η / 3 with hr
  have r0 : 0 < r := by positivity
  have cr0 : 0 < |cr n ν| := θ0.trans_le θν
  have cne : cr n ν ≠ 0 := abs_pos.1 cr0
  have n0 : n ≠ 0 := norm_pos_iff.1 (by rw [n1]; exact one_pos)
  have m0 : m ≠ 0 := norm_pos_iff.1 (by rw [m1]; exact one_pos)
  have ν0 : ν ≠ 0 := norm_pos_iff.1 (by rw [ν1]; exact one_pos)
  set c := cr m ν / cr n ν with hc
  set κ := cr n m / cr n ν with hκ
  have dec : m = c • n + κ • ν := cr_dec cne m
  have d0 : 0 ≤ ‖m - n‖ := norm_nonneg _
  have c1 : |c - 1| ≤ ‖m - n‖ / θ := by
    rw [show c - 1 = cr (m - n) ν / cr n ν by rw [hc, sub_eq_add_neg m n, show -n = ((-1 : ℝ) : ℂ) * n by push_cast; ring, cr_add, cr_smul]; field_simp; ring, abs_div]
    have := cr_le (m - n) ν; rw [ν1, mul_one] at this
    exact div_le_div₀ d0 this θ0 θν
  have κ1 : |κ| ≤ ‖m - n‖ / θ := by
    rw [hκ, abs_div, show cr n m = cr n (m - n) by rw [sub_eq_add_neg m n, show -n = ((-1 : ℝ) : ℂ) * n by push_cast; ring, cr_add', cr_smul', cr_self]; ring]
    have := cr_le n (m - n); rw [n1, one_mul] at this
    exact div_le_div₀ d0 this θ0 θν
  have half : ‖m - n‖ / θ ≤ 1 / 5 := by rw [div_le_iff₀ θ0]; linarith
  have c2 : 1 / 2 ≤ c := by linarith [(abs_le.1 (c1.trans half)).1]
  have c0 : 0 < c := by linarith
  have nl : ∀ {z x : ℂ} {ρ : ℝ} {ν : ℂ}, ‖ν‖ = 1 → z ∈ ball x ρ → |⟪z, ν⟫ - ⟪x, ν⟫| < ρ := fun {z x ρ ν} h hz => by
    rw [← inner_sub_left]; exact (le_unit h).trans_lt (mem_ball_iff_norm.1 hz)
  have im : ∀ x : ℂ, ⟪x, m⟫ = c * ⟪x, n⟫ + κ * ⟪x, ν⟫ := fun x => by
    conv_lhs => rw [dec]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- the points of the window
  have win : ∀ z ∈ ball (x₀ + w₁) r, ∀ u : ℝ, |u - ⟪x₀, n⟫| < 2 * r → ∃ q : ℂ, ⟪q, n⟫ = u ∧ ⟪q + w₁, ν⟫ = ⟪z, ν⟫ ∧ ‖q - x₀‖ < η := by
    intro z hz u hu
    obtain ⟨v, v1, v2, v3⟩ := two_coord cne (u - ⟪x₀, n⟫) (⟪z, ν⟫ - ⟪x₀ + w₁, ν⟫)
    refine ⟨x₀ + v, by rw [inner_add_left, v1]; ring, by rw [show x₀ + v + w₁ = x₀ + w₁ + v by ring, inner_add_left, v2]; ring, ?_⟩
    rw [add_sub_cancel_left]
    refine v3.trans_lt ?_
    rw [n1, ν1, mul_one, mul_one, div_lt_iff₀ cr0]
    have := nl ν1 hz
    nlinarith [mul_le_mul_of_nonneg_left θν η0.le]
  have inK : ∀ q : ℂ, ‖q - x₀‖ < η → q ∈ K ∧ q + w₁ ∈ K := fun q hq => ⟨h1 (mem_ball_iff_norm.2 hq), h2 (mem_ball_iff_norm.2 (by rwa [add_sub_add_right_eq_sub]))⟩
  have y₁ : ⟪z₁, ν⟫ ∈ TP F w K ν := ⟨z₁, ⟨h2 (ball_subset_ball (by have : θ ≤ 1 := θν.trans ((cr_le n ν).trans (by rw [n1, ν1, one_mul])); rw [hr]; nlinarith) hz₁), p₁⟩, rfl⟩
  have y₂ : ⟪z₂, ν⟫ ∈ TN F w K ν := ⟨z₂, ⟨h2 (ball_subset_ball (by have : θ ≤ 1 := θν.trans ((cr_le n ν).trans (by rw [n1, ν1, one_mul])); rw [hr]; nlinarith) hz₂), p₂⟩, rfl⟩
  have a1 := abs_lt.1 (nl n1 ha)
  have b1 := abs_lt.1 (nl n1 hb)
  have shift : ∀ q : ℂ, ⟪q, m⟫ = c * ⟪q, n⟫ + (κ * ⟪q + w₁, ν⟫ - κ * ⟪w₁, ν⟫) := fun q => by rw [im, inner_add_left]; ring
  have i1 : ∀ u, |u - ⟪x₀, n⟫| < 2 * r → u ∈ TP F w₁ K n → c * u + (κ * ⟪z₁, ν⟫ - κ * ⟪w₁, ν⟫) ∉ TN F (w₁ + w) K m := fun u hu h h' => by
    obtain ⟨q, q1, q2, q3⟩ := win z₁ hz₁ u hu
    refine star cF oK n0 m0 ν0 np d₁ d₂ d₃ (inK q q3).1 (inK q q3).2 (by rwa [q1]) ?_ (by rwa [q2])
    rw [shift, q1, q2]; exact h'
  have i2 : ∀ u, |u - ⟪x₀, n⟫| < 2 * r → u ∈ TN F w₁ K n → c * u + (κ * ⟪z₂, ν⟫ - κ * ⟪w₁, ν⟫) ∉ TP F (w₁ + w) K m := fun u hu h h' => by
    obtain ⟨q, q1, q2, q3⟩ := win z₂ hz₂ u hu
    refine star' cF oK n0 m0 ν0 np d₁ d₂ d₃ (inK q q3).1 (inK q q3).2 (by rwa [q1]) ?_ (by rwa [q2])
    rw [shift, q1, q2]; exact h'
  -- strict signs near `a` and `b`
  have ends : ∀ e ∈ ball x₀ r, ∀ u, |u - ⟪x₀, n⟫| < 2 * r → |u - ⟪e, n⟫| < ε₁ / 2 → ∃ x ∈ ball e ε₁, ⟪x, m⟫ = c * u + (κ * ⟪z₁, ν⟫ - κ * ⟪w₁, ν⟫) := by
    intro e he u hu hu'
    obtain ⟨q, q1, q2, q3⟩ := win z₁ hz₁ u hu
    refine ⟨e + ⟪q - e, m⟫ • m, ?_, by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, m1, inner_sub_left, shift q, q1, q2]; ring⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, m1, mul_one, Real.norm_eq_abs, show m = n + (m - n) by ring, inner_add_right, inner_sub_left (𝕜 := ℝ) q e n, q1]
    have k1 := abs_real_inner_le_norm (q - e) (m - n)
    have k2 : ‖q - e‖ ≤ 2 * η := by
      have := norm_sub_le (q - x₀) (e - x₀); rw [sub_sub_sub_cancel_right] at this
      have h3 : ‖e - x₀‖ < r := mem_ball_iff_norm.1 he
      have : θ ≤ 1 := θν.trans ((cr_le n ν).trans (by rw [n1, ν1, one_mul]))
      nlinarith
    have k3 := mul_le_mul_of_nonneg_right k2 d0
    linarith [abs_add_le (u - ⟪e, n⟫) ⟪q - e, m - n⟫]
  refine ⟨dec, c2, ?_, fun κ0 x hx xK => ?_⟩
  · by_contra! pos
    refine slide (P := TP F w₁ K n) (N := TN F w₁ K n) (P₁ := TP F (w₁ + w) K m) (N₁ := TN F (w₁ + w) K m) (c := c) (α := κ * ⟪z₁, ν⟫ - κ * ⟪w₁, ν⟫) (β := κ * ⟪z₂, ν⟫ - κ * ⟪w₁, ν⟫)
      (lo := ⟪x₀, n⟫ - 2 * r) (hi := ⟪x₀, n⟫ + 2 * r) (a := ⟪a, n⟫) (b := ⟪b, n⟫) (ρ := min (ε₁ / 2) r) c0 (open_TN cF oK n0) (open_TN cF oK m0) ?_ ?_ ?_ ?_ ?_ (by linarith) (by linarith) ab ?_ ?_ (by linarith) ?_
    · rintro t ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
      exact d₂ x hx.1 y hy.1 (hx'.trans hy'.symm) hx.2 hy.2
    · intro u hu
      obtain ⟨q, q1, -, q3⟩ := win z₁ hz₁ u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      rw [← q1]; exact dense_T oK np (inK q q3).1 n
    · intro u hu
      obtain ⟨q, q1, q2, q3⟩ := win z₂ hz₂ u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      rw [← q1, ← q2, ← shift]; exact dense_T oK np' (inK q q3).1 m
    · exact fun u hu => i1 u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    · exact fun u hu => i2 u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    · obtain ⟨x, hx, e⟩ := ends b hb ⟪b, n⟫ (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [sub_self, abs_zero]; positivity)
      rw [← e]; exact ⟨x, pb x hx, rfl⟩
    · intro u hu hu'
      have t1 := min_le_left (ε₁ / 2) r
      have t2 := min_le_right (ε₁ / 2) r
      obtain ⟨x, hx, e⟩ := ends a ha u (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [← e]; exact ⟨x, pa x hx, rfl⟩
    · have s1 : |⟪z₂, ν⟫ - ⟪z₁, ν⟫| ≤ 2 * r := by
        have t1 := abs_lt.1 (nl ν1 hz₁); have t2 := abs_lt.1 (nl ν1 hz₂)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have s2 : κ * (⟪z₂, ν⟫ - ⟪z₁, ν⟫) ≤ ‖m - n‖ / θ * (2 * r) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul κ1 s1 (abs_nonneg _) (by positivity))
      have s3 : ‖m - n‖ / θ * (2 * r) = 2 / 3 * (η * ‖m - n‖) := by rw [hr]; field_simp
      have s4 := mul_le_mul_of_nonneg_right half (show 0 ≤ 2 * r by positivity)
      have s5 : κ * (⟪z₂, ν⟫ - ⟪z₁, ν⟫) < 1 / 2 * min (ε₁ / 2) r := by
        rw [mul_min_of_nonneg _ _ (by norm_num), lt_min_iff]; constructor <;> linarith
      have s6 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ min (ε₁ / 2) r by positivity)
      linarith
  · have κ' : κ = 0 := by rw [hκ, κ0, zero_div]
    refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => not_lt.1 fun h' => ?_⟩
    · refine i1 _ hx ⟨x, ⟨xK, h⟩, rfl⟩ ⟨x, ⟨xK, h'⟩, ?_⟩
      simp only [im, κ']; ring
    · refine i2 _ hx ⟨x, ⟨xK, h⟩, rfl⟩ ⟨x, ⟨xK, h'⟩, ?_⟩
      simp only [im, κ']; ring

/-- **One change of sign.** `w₁` changes `F` near `x₀` in both senses, `n₁` is its direction on `K`. On a disc about `x₀ + w₁` each small vector `w'` such that near `w'` almost all vectors have a direction at an angle `≥ θ` to `n₁` has one change of sign. -/
theorem lemma4 (cF : Continuous F) (oK : IsOpen K) (nF : ∀ x ∈ K, ¬ IsLocalExtr F x) {x₀ n₁ : ℂ} {η θ r₀ : ℝ} (η0 : 0 < η) (θ0 : 0 < θ) (r0 : 0 < r₀) (h1 : ball x₀ η ⊆ K) (h2 : ball (x₀ + w₁) η ⊆ K) (bo : Both F w₁ x₀)
    (n11 : ‖n₁‖ = 1) (d₁ : Dir F w₁ K n₁) (np : NP F w₁ K) (co : ∀ ε > 0, ∀ᶠ w in 𝓝 w₁, ∀ m : ℂ, ‖m‖ = 1 → Dir F w K m → ‖m - n₁‖ < ε ∨ ‖m + n₁‖ < ε)
    (gen : ∀ᶠ w in residual ℂ, ‖w‖ < r₀ → NP F (w₁ + w) K ∧ ∃ m : ℂ, ‖m‖ = 1 ∧ Dir F (w₁ + w) K m) :
    ∃ ρ > 0, ∃ r > 0, ∀ w', ‖w'‖ < r → (∀ᶠ w in 𝓝 w' ⊓ residual ℂ, ∃ ν : ℂ, ‖ν‖ = 1 ∧ θ ≤ |cr n₁ ν| ∧ Dir F w K ν) → OneCh F w' (ball (x₀ + w₁) ρ) := by
  have ρ0 : 0 < θ * η / 3 := by positivity
  have evb : ∀ᶠ x in 𝓝 x₀, x ∈ ball x₀ (θ * η / 3) ∧ x ∈ K := (evo isOpen_ball (mem_ball_self ρ0)).and (evo oK (h1 (mem_ball_self η0)))
  obtain ⟨a, pa, ha, aK⟩ := (bo.1.and_eventually evb).exists
  obtain ⟨b, pb, hb, bK⟩ := (bo.2.and_eventually evb).exists
  -- orientation
  obtain ⟨n, hn, ab⟩ : ∃ n : ℂ, (n = n₁ ∨ n = -n₁) ∧ ⟪b, n⟫ < ⟪a, n⟫ := by
    rcases lt_trichotomy ⟪a, n₁⟫ ⟪b, n₁⟫ with h | h | h
    · exact ⟨-n₁, .inr rfl, by rw [inner_neg_right, inner_neg_right]; linarith⟩
    · exact (d₁ a aK b bK h pa pb).elim
    · exact ⟨n₁, .inl rfl, h⟩
  have n1 : ‖n‖ = 1 := by rcases hn with rfl | rfl <;> simp [n11]
  have dn : Dir F w₁ K n := by rcases hn with rfl | rfl; exacts [d₁, d₁.flip]
  have cn : ∀ ν, |cr n ν| = |cr n₁ ν| := fun ν => by
    rcases hn with rfl | rfl
    · rfl
    · rw [show cr (-n₁) ν = -cr n₁ ν by simp [cr]; ring, abs_neg]
  have co' : ∀ ε > 0, ∀ᶠ w in 𝓝 w₁, ∀ m : ℂ, ‖m‖ = 1 → Dir F w K m → ‖m - n‖ < ε ∨ ‖m + n‖ < ε := fun ε ε0 => (co ε ε0).mono fun w h m m1 dm => by
    rcases hn with rfl | rfl
    · exact h m m1 dm
    · rw [sub_neg_eq_add, ← sub_eq_add_neg]; exact (h m m1 dm).symm
  -- strict signs near `a`, `b`
  have cs : Continuous fun p : ℂ × ℂ => F (p.1 + (w₁ + p.2)) := cF.comp (by fun_prop)
  have eva : ∀ᶠ p : ℂ × ℂ in 𝓝 (a, 0), p.1 ∈ K ∧ F p.1 < F (p.1 + (w₁ + p.2)) :=
    (evo (oK.preimage continuous_fst) (show (a, (0 : ℂ)) ∈ _ from aK)).and (evlt (cF.comp continuous_fst) cs (by simpa using pa))
  have evb' : ∀ᶠ p : ℂ × ℂ in 𝓝 (b, 0), p.1 ∈ K ∧ F (p.1 + (w₁ + p.2)) < F p.1 :=
    (evo (oK.preimage continuous_fst) (show (b, (0 : ℂ)) ∈ _ from bK)).and (evlt cs (cF.comp continuous_fst) (by simpa using pb))
  obtain ⟨e₁, e10, he₁⟩ := Metric.eventually_nhds_iff.1 eva
  obtain ⟨e₂, e20, he₂⟩ := Metric.eventually_nhds_iff.1 evb'
  set ε₁ := min e₁ e₂ with hε₁
  have ε0 : 0 < ε₁ := lt_min e10 e20
  have ε0' : 0 < min (θ / 5) (ε₁ / (8 * η)) := by positivity
  have t0 : Tendsto (fun w => w₁ + w) (𝓝 0) (𝓝 w₁) := Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
  obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff.1 (t0.eventually (co' _ ε0'))
  refine ⟨θ * η / 3, ρ0, min (min s ε₁) (min r₀ η), by positivity, fun w' hw' H => ?_⟩
  by_contra no
  have bdd : ∀ x ∈ ball (x₀ + w₁) (θ * η / 3), ‖x‖ ≤ ‖x₀ + w₁‖ + θ * η / 3 := fun x hx => by
    have := norm_sub_norm_le x (x₀ + w₁); linarith [mem_ball_iff_norm.1 hx]
  have no' : ∀ᶠ w in 𝓝 w', ¬ OneCh F w (ball (x₀ + w₁) (θ * η / 3)) := by
    by_contra h; rw [not_eventually] at h
    exact no (OneCh.limit cF bdd (by positivity) (h.mono fun _ h => not_not.1 h))
  have sm : ∀ᶠ w in 𝓝 w', ‖w‖ < min (min s ε₁) (min r₀ η) := (isOpen_lt continuous_norm continuous_const).mem_nhds hw'
  have key : ∀ᶠ w in 𝓝 w' ⊓ residual ℂ, F (x₀ + (w₁ + w)) = F x₀ := by
    filter_upwards [H, (no'.and sm).filter_mono inf_le_left, gen.filter_mono inf_le_right] with w ⟨ν, ν1, θν, dν⟩ ⟨nw, ws⟩ gw
    obtain ⟨⟨ws1, ws2⟩, ws3, -⟩ : (‖w‖ < s ∧ ‖w‖ < ε₁) ∧ ‖w‖ < r₀ ∧ ‖w‖ < η := ⟨lt_min_iff.1 (lt_min_iff.1 ws).1, lt_min_iff.1 (lt_min_iff.1 ws).2⟩
    obtain ⟨np', m₀, m₀1, dm₀⟩ := gw ws3
    obtain ⟨m, m1, dm, mn⟩ : ∃ m : ℂ, ‖m‖ = 1 ∧ Dir F (w₁ + w) K m ∧ ‖m - n‖ < min (θ / 5) (ε₁ / (8 * η)) := by
      rcases hs (y := w) (by simpa using ws1) m₀ m₀1 dm₀ with h | h
      · exact ⟨m₀, m₀1, dm₀, h⟩
      · exact ⟨-m₀, by simpa using m₀1, dm₀.flip, by rwa [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]⟩
    rw [lt_min_iff, lt_div_iff₀ (show 0 < 8 * η by positivity)] at mn
    have θν' : θ ≤ |cr n ν| := by rwa [cn]
    have cne : cr n ν ≠ 0 := abs_pos.1 (θ0.trans_le θν')
    have C := fun {z₁ z₂ : ℂ} => core (z₁ := z₁) (z₂ := z₂) cF oK (ε₁ := ε₁) η0 θ0 ε0 h1 h2 n1 m1 ν1 np np' dn dm dν θν' mn.1.le (by linarith) ha hb ab
      (fun x hx => he₁ (y := (x, w)) (by
        rw [Prod.dist_eq, dist_zero_right]; exact max_lt (lt_of_lt_of_le hx (min_le_left _ _)) (ws2.trans_le (min_le_left _ _))))
      (fun x hx => he₂ (y := (x, w)) (by
        rw [Prod.dist_eq, dist_zero_right]; exact max_lt (lt_of_lt_of_le hx (min_le_right _ _)) (ws2.trans_le (min_le_right _ _))))
    obtain ⟨z₁, hz₁, z₂, hz₂, p₁, p₂, l⟩ : ∃ z₁ ∈ ball (x₀ + w₁) (θ * η / 3), ∃ z₂ ∈ ball (x₀ + w₁) (θ * η / 3), F z₁ < F (z₁ + w) ∧ F (z₂ + w) < F z₂ ∧ ⟪z₁, ν⟫ < ⟪z₂, ν⟫ := by
      by_contra! h; exact nw (of_order bdd ν1 h)
    obtain ⟨z₃, hz₃, z₄, hz₄, p₃, p₄, l'⟩ : ∃ z₁ ∈ ball (x₀ + w₁) (θ * η / 3), ∃ z₂ ∈ ball (x₀ + w₁) (θ * η / 3), F z₁ < F (z₁ + w) ∧ F (z₂ + w) < F z₂ ∧ ⟪z₂, ν⟫ < ⟪z₁, ν⟫ := by
      by_contra! h
      exact nw (of_order (ν := -ν) bdd (by simpa using ν1) fun z₁ h1 z₂ h2 h3 h4 => by rw [inner_neg_right, inner_neg_right]; linarith [h z₁ h1 z₂ h2 h3 h4])
    obtain ⟨-, -, c1, c2⟩ := C hz₁ hz₂ p₁ p₂
    obtain ⟨-, -, c3, -⟩ := C hz₃ hz₄ p₃ p₄
    have κ0 : cr n m = 0 := by
      have : cr n m / cr n ν = 0 := le_antisymm (not_lt.1 fun h => absurd c1 (not_le.2 (mul_pos h (sub_pos.2 l)))) (not_lt.1 fun h => absurd c3 (not_le.2 (mul_pos_of_neg_of_neg h (sub_neg.2 l'))))
      exact (div_eq_zero_iff.1 this).resolve_right cne
    have c2 := c2 κ0
    have near : ∀ᶠ x in 𝓝 x₀, |⟪x, n⟫ - ⟪x₀, n⟫| < 2 * (θ * η / 3) ∧ x ∈ K := by
      filter_upwards [evb] with x hx
      refine ⟨?_, hx.2⟩
      rw [← inner_sub_left]; exact ((le_unit n1).trans_lt (mem_ball_iff_norm.1 hx.1)).trans (by linarith)
    have cw : Continuous fun x => F (x + (w₁ + w)) := by fun_prop
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · obtain ⟨x, x1, ⟨x2, x3⟩, x4⟩ := (bo.2.and_eventually (near.and (evlt cF cw h))).exists
      exact absurd ((c2 x x2 x3).2 x1) (not_le.2 x4)
    · obtain ⟨x, x1, ⟨x2, x3⟩, x4⟩ := (bo.1.and_eventually (near.and (evlt cw cF h))).exists
      exact absurd ((c2 x x2 x3).1 x1) (not_le.2 x4)
  have all := of_resid (isClosed_eq (by fun_prop) continuous_const) key
  have wK : x₀ + (w₁ + w') ∈ K := h2 (by
    rw [mem_ball_iff_norm, show x₀ + (w₁ + w') - (x₀ + w₁) = w' by ring]; exact hw'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine nF _ wK (.inl ?_)
  have t : Tendsto (fun z => z - x₀ - w₁) (𝓝 (x₀ + (w₁ + w'))) (𝓝 w') := Continuous.tendsto' (by fun_prop) _ _ (by ring)
  filter_upwards [t.eventually all] with z hz
  rw [all.self_of_nhds, ← hz]; exact le_of_eq (congrArg F (by ring))

/-! ## One direction for all vectors -/

/-- `F` is monotone along `e` or along `-e` near each point of `S` off one line. -/
def Half (F : ℂ → ℝ) (e : ℂ) (S : Set ℂ) : Prop := ∃ ν : ℂ, ‖ν‖ = 1 ∧ ∃ τ : ℝ, ∀ x ∈ S, ⟪x, ν⟫ ≠ τ → ∃ ρ > 0, UpAlong F (ball x ρ) e ∨ UpAlong F (ball x ρ) (-e)

lemma half_of_seq (cF : Continuous F) (oS : IsOpen S) {M : ℝ} (bS : ∀ x ∈ S, ‖x‖ ≤ M) (M0 : 0 ≤ M) {v : ℕ → ℂ} {e : ℂ} (v0 : ∀ k, v k ≠ 0) (vl : Tendsto v atTop (𝓝 0)) (vh : Tendsto (fun k => (‖v k‖⁻¹ : ℝ) • v k) atTop (𝓝 e))
    (h : ∃ᶠ k in atTop, OneCh F (v k) S) : Half F e S := by
  obtain ⟨ψ, ψm, hψ⟩ := extraction_of_frequently_atTop h
  obtain ⟨ν, ν1, τ, φ, φm, H⟩ := OneCh.seq bS M0 hψ
  have χ : Tendsto (fun k => ψ (φ k)) atTop atTop := ψm.tendsto_atTop.comp φm.tendsto_atTop
  refine ⟨ν, ν1, τ, fun x hx ne => ?_⟩
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 oS x hx
  rcases lt_or_gt_of_ne ne with lt | lt
  · have ρ0 : 0 < min r ((τ - ⟪x, ν⟫) / 2) := lt_min r0 (by linarith)
    refine ⟨_, ρ0, .inr fun z hz t t0 hy => ?_⟩
    have := ParW610.glide_mono (F := fun x => -F x) isOpen_ball (convex_ball x _) (fun k => v0 _) (vl.comp χ) (vh.comp χ) t0 hy (show z + t • -e + t • e ∈ _ by rwa [add_assoc, ← smul_add, neg_add_cancel, smul_zero, add_zero]) cF.neg
      (((H x).1 lt).mono fun k hk y hy _ => neg_le_neg (hk y (hr (ball_subset_ball (min_le_left _ _) hy)) (lt_of_lt_of_le hy (min_le_right _ _))))
    rw [add_assoc, ← smul_add, neg_add_cancel, smul_zero, add_zero] at this
    exact neg_le_neg_iff.1 this
  · have ρ0 : 0 < min r ((⟪x, ν⟫ - τ) / 2) := lt_min r0 (by linarith)
    refine ⟨_, ρ0, .inl fun z hz t t0 hy => ?_⟩
    exact ParW610.glide_mono isOpen_ball (convex_ball x _) (fun k => v0 _) (vl.comp χ) (vh.comp χ) t0 hz hy cF
      (((H x).2 lt).mono fun k hk y hy _ => hk y (hr (ball_subset_ball (min_le_left _ _) hy)) (lt_of_lt_of_le hy (min_le_right _ _)))

lemma off_line (ν1 : ‖ν‖ = 1) (τ : ℝ) : Dense {x : ℂ | ⟪x, ν⟫ ≠ τ} := by
  refine dense_iff_inter_open.2 fun O oO ⟨x, hx⟩ => ?_
  by_contra h
  have h' : ∀ z ∈ O, ⟪z, ν⟫ = τ := fun z hz => by_contra fun h1 => h ⟨z, hz, h1⟩
  have t : Tendsto (fun s : ℝ => x + s • ν) (𝓝[≠] 0) (𝓝 x) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, s1, s2⟩ := ((t.eventually (evo oO hx)).and self_mem_nhdsWithin).exists
  have := h' _ s1
  rw [inner_add_left, h' x hx, real_inner_smul_left, real_inner_self_eq_norm_sq, ν1] at this
  exact s2 (by simpa using this)

lemma two_half (oS : IsOpen S) (nS : S.Nonempty) (nF : ∀ x ∈ S, ¬ IsLocalExtr F x) {e e' : ℂ} (ne : cr e e' ≠ 0) (h : Half F e S) (h' : Half F e' S) : ∃ x ∈ S, ParW613.LipAt F x := by
  obtain ⟨ν, ν1, τ, H⟩ := h
  obtain ⟨ν', ν1', τ', H'⟩ := h'
  obtain ⟨x, xS, hx, hx'⟩ := ((off_line ν1 τ).inter_of_isOpen_left (off_line ν1' τ') (isOpen_ne_fun (by fun_prop) continuous_const)).inter_open_nonempty S oS nS
  obtain ⟨ρ, ρ0, h⟩ := H x xS hx
  obtain ⟨ρ', ρ0', h'⟩ := H' x xS hx'
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 oS x xS
  refine ⟨x, xS, ?_⟩
  have b0 : 0 < min r (min ρ ρ') := by positivity
  have m1 : ∀ {E}, UpAlong F (ball x ρ) E → UpAlong F (ball x (min r (min ρ ρ'))) E := fun h y hy t t0 hy' => h y (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy) t t0 (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy')
  have m2 : ∀ {E}, UpAlong F (ball x ρ') E → UpAlong F (ball x (min r (min ρ ρ'))) E := fun h y hy t t0 hy' => h y (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy) t t0 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy')
  have nx : ParW613.NoExt F x (min r (min ρ ρ')) := fun y hy => nF y (hr (ball_subset_ball (min_le_left _ _) hy))
  rcases h with h | h <;> rcases h' with h' | h'
  · exact ParW615.two_dir b0 nx (m1 h) (m2 h') ne
  · exact ParW615.two_dir b0 nx (m1 h) (m2 h') (by simpa [cr, sub_eq_add_neg, neg_add_eq_zero, add_comm] using fun h => ne (by simp only [cr]; linarith))
  · exact ParW615.two_dir b0 nx (m1 h) (m2 h') (by simpa [cr, sub_eq_add_neg, neg_add_eq_zero, add_comm] using fun h => ne (by simp only [cr]; linarith))
  · exact ParW615.two_dir b0 nx (m1 h) (m2 h') (by simpa [cr] using ne)

/-- **Five directions, at most four places.** -/
lemma colours {ι : Type*} [Fintype ι] (hι : Fintype.card ι < 5) {G : ι → ℂ → ℝ} {S : ι → Set ℂ} (oS : ∀ i, IsOpen (S i)) (nS : ∀ i, (S i).Nonempty) (nG : ∀ i, ∀ x ∈ S i, ¬ IsLocalExtr (G i) x)
    (h : ∀ e : ℂ, ‖e‖ = 1 → ∃ i, Half (G i) e (S i)) : ∃ i, ∃ x ∈ S i, ParW613.LipAt (G i) x := by
  let u : Fin 5 → ℂ := fun j => 1 + ((j : ℕ) : ℝ) * I
  have u0 : ∀ j, 0 < ‖u j‖ := fun j => norm_pos_iff.2 fun h => by have := congrArg Complex.re h; simp [u] at this
  let e : Fin 5 → ℂ := fun j => ((‖u j‖⁻¹ : ℝ) : ℂ) * u j
  have e1 : ∀ j, ‖e j‖ = 1 := fun j => by simp only [e]; rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (u0 j).ne']
  choose g hg using fun j => h (e j) (e1 j)
  obtain ⟨i, j, ij, gij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hι)
  have h2 := hg j
  rw [← gij] at h2
  refine ⟨g i, two_half (oS _) (nS _) (nG _) ?_ (hg i) h2⟩
  simp only [e]; rw [cr_smul, cr_smul']
  refine mul_ne_zero (inv_pos.2 (u0 i)).ne' (mul_ne_zero (inv_pos.2 (u0 j)).ne' ?_)
  have : cr (u i) (u j) = (j : ℕ) - (i : ℕ) := by simp [u, cr]
  rw [this, sub_ne_zero]
  exact fun h => ij (Fin.ext (by exact_mod_cast h.symm))

/-- Small vectors of a residual set in a given direction. -/
lemma dir_seq {P : ℂ → Prop} (hP : ∀ᶠ w in residual ℂ, P w) {e : ℂ} (e1 : ‖e‖ = 1) :
    ∃ v : ℕ → ℂ, (∀ k, P (v k)) ∧ (∀ k, v k ≠ 0) ∧ Tendsto v atTop (𝓝 0) ∧ Tendsto (fun k => (‖v k‖⁻¹ : ℝ) • v k) atTop (𝓝 e) := by
  let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have s0 : ∀ k, 0 < s k := fun k => by positivity
  have s1 : ∀ k, s k ≤ 1 := fun k => by simp only [s]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have sl : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have : ∀ k, ∃ w ∈ ball (s k • e) (s k * s k), P w := fun k => by
    obtain ⟨w, h1, h2⟩ := (dense_of_mem_residual hP).inter_open_nonempty (ball (s k • e) (s k * s k)) isOpen_ball ⟨_, mem_ball_self (mul_pos (s0 k) (s0 k))⟩
    exact ⟨w, h1, h2⟩
  choose v v1 v2 using this
  have ul : Tendsto (fun k => (s k)⁻¹ • v k) atTop (𝓝 e) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) sl)
    have h := mem_ball_iff_norm.1 (v1 k)
    have : (s k)⁻¹ • v k - e = (s k)⁻¹ • (v k - s k • e) := by rw [smul_sub, smul_smul, inv_mul_cancel₀ (s0 k).ne', one_smul]
    rw [this, norm_smul, norm_inv, Real.norm_of_nonneg (s0 k).le, inv_mul_le_iff₀ (s0 k)]
    exact h.le
  have v0 : ∀ k, v k ≠ 0 := fun k h => by
    have := mem_ball_iff_norm.1 (v1 k)
    rw [h, zero_sub, norm_neg, norm_smul, e1, mul_one, Real.norm_of_nonneg (s0 k).le] at this
    nlinarith [s0 k, s1 k]
  refine ⟨v, v2, v0, ?_, ?_⟩
  · have := sl.smul ul
    rw [zero_smul] at this
    exact this.congr fun k => by rw [smul_smul, mul_inv_cancel₀ (s0 k).ne', one_smul]
  · have : Tendsto (fun k => (‖(s k)⁻¹ • v k‖⁻¹ : ℝ) • ((s k)⁻¹ • v k)) atTop (𝓝 ((‖e‖⁻¹ : ℝ) • e)) := (ul.norm.inv₀ (by rw [e1]; exact one_ne_zero)).smul ul
    rw [e1, inv_one, one_smul] at this
    refine this.congr fun k => ?_
    rw [smul_smul, norm_smul, norm_inv, Real.norm_of_nonneg (s0 k).le]
    congr 1
    have := (s0 k).ne'; have := norm_ne_zero_iff.2 (v0 k); field_simp

lemma mix_open (cF : Continuous F) : IsOpen {w | Mix F w S} := by
  have h1 : {w | Mix F w S} = (⋃ x ∈ S, {w | F x < F (x + w)}) ∩ ⋃ x ∈ S, {w | F (x + w) < F x} := by ext w; simp [Mix]
  rw [h1]
  exact (isOpen_biUnion fun x _ => isOpen_lt continuous_const (by fun_prop)).inter (isOpen_biUnion fun x _ => isOpen_lt (by fun_prop) continuous_const)

lemma of_not_mix {M : ℝ} (bS : ∀ x ∈ S, ‖x‖ ≤ M) (h : ¬ Mix F w S) : OneCh F w S :=
  of_order (ν := 1) bS (by simp) fun z₁ h1 z₂ h2 h3 h4 => (h ⟨⟨z₁, h1, h3⟩, z₂, h2, h4⟩).elim

lemma both_exists {p : ℂ} {R : ℝ} (cF : Continuous F) (np : NP F w (ball p R)) (mx : Mix F w (ball p R)) : ∃ x ∈ ball p R, Both F w x := by
  by_contra! h
  obtain ⟨⟨a, ha, a1⟩, b, hb, b1⟩ := mx
  let P := {x | ∀ᶠ z in 𝓝 x, F z ≤ F (z + w)}
  let N := {x | ∀ᶠ z in 𝓝 x, F (z + w) ≤ F z}
  have oP : IsOpen P := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have oN : IsOpen N := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  obtain ⟨x, xb, xP, xN⟩ := (convex_ball p R).isPreconnected P N oP oN (fun x hx => by
    by_contra hc
    simp only [P, N, mem_union, mem_ofPred_eq, not_or, not_eventually, not_le] at hc
    exact h x hx ⟨hc.2, hc.1⟩) ⟨a, ha, (evlt cF (by fun_prop) a1).mono fun z hz => le_of_lt hz⟩ ⟨b, hb, (evlt (by fun_prop) cF b1).mono fun z hz => le_of_lt hz⟩
  have xP : ∀ᶠ z in 𝓝 x, F z ≤ F (z + w) := xP
  have xN : ∀ᶠ z in 𝓝 x, F (z + w) ≤ F z := xN
  obtain ⟨z, z1, z2, z3⟩ := ((np x xb).and_eventually (xP.and xN)).exists
  exact z1 (le_antisymm z3 z2)

lemma ball_bdd {p : ℂ} {R : ℝ} : ∀ x ∈ ball p R, ‖x‖ ≤ ‖p‖ + |R| := fun x hx => by
  have := norm_sub_norm_le x p; linarith [mem_ball_iff_norm.1 hx, le_abs_self R]

lemma par_unit {n n' : ℂ} (h : ‖n‖ = 1) (c : cr n n' = 0) (d : Dir F w K n') : Dir F w K n := by
  have e : n' = (⟪n, n'⟫ : ℝ) • n := by
    have h2 : n.re * n.re + n.im * n.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, h]; norm_num
    simp only [cr] at c
    apply Complex.ext <;> simp [Complex.inner]
    · linear_combination (-n'.re) * h2 - n.im * c
    · linear_combination (-n'.im) * h2 + n.re * c
  intro x hx y hy exy
  refine d x hx y hy ?_
  rw [e, real_inner_smul_right, real_inner_smul_right, exy]

/-- **One direction** serves for all vectors that change `A` and `B` in both senses. -/
theorem lemma5 (cA : Continuous A) (cB : Continuous B) {a b : ℂ} {R R' r₀ : ℝ} (R0 : 0 < R) (R0' : 0 < R') (r0 : 0 < r₀)
    (nA : ∀ x ∈ ball a (R + r₀), ¬ IsLocalExtr A x) (nB : ∀ x ∈ ball b R', ¬ IsLocalExtr B x) (RA : ∀ x ∈ ball a (R + r₀), ¬ ParW613.LipAt A x) (RB : ∀ x ∈ ball b R', ¬ ParW613.LipAt B x)
    (gen : ∀ᶠ w in residual ℂ, ‖w‖ < r₀ → NP A w (ball a (R + r₀)) ∧ (Mix A w (ball a R) → Mix B w (ball b R') → ∃ n : ℂ, ‖n‖ = 1 ∧ Dir A w (ball a (R + r₀)) n ∧ Dir B w (ball b R') n)) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ∀ᶠ w in residual ℂ, ‖w‖ < r₀ → Mix A w (ball a R) → Mix B w (ball b R') → Dir A w (ball a (R + r₀)) n ∧ Dir B w (ball b R') n := by
  set K := ball a (R + r₀) with hK
  have DK : ball a R ⊆ K := ball_subset_ball (by linarith)
  have o1 := mix_open (S := ball a R) cA
  have o2 := mix_open (S := ball b R') cB
  -- `lemma4` for a vector `w₁`
  have L4 : ∀ w₁ n₁ : ℂ, ∀ θ > 0, ‖w₁‖ < r₀ → NP A w₁ K → Mix A w₁ (ball a R) → Mix B w₁ (ball b R') → ‖n₁‖ = 1 → Dir A w₁ K n₁ → ∃ x ρ, 0 < ρ ∧ ball x ρ ⊆ K ∧ ∃ r > 0, ∀ w', ‖w'‖ < r →
      (∀ᶠ w in 𝓝 w' ⊓ residual ℂ, ∃ ν : ℂ, ‖ν‖ = 1 ∧ θ ≤ |cr n₁ ν| ∧ Dir A w K ν) → OneCh A w' (ball x ρ) := by
    intro w₁ n₁ θ θ0 hw np mA mB n1 d
    obtain ⟨x₀, hx₀, bo⟩ := both_exists cA (np.mono DK) mA
    have x1 : x₀ + w₁ ∈ K := by
      rw [hK, mem_ball_iff_norm, show x₀ + w₁ - a = x₀ - a + w₁ by ring]
      linarith [norm_add_le (x₀ - a) w₁, mem_ball_iff_norm.1 hx₀]
    obtain ⟨η₁, η10, h1⟩ := Metric.isOpen_iff.1 isOpen_ball x₀ (DK hx₀)
    obtain ⟨η₂, η20, h2⟩ := Metric.isOpen_iff.1 isOpen_ball _ x1
    have t0 : Tendsto (fun w => w₁ + w) (𝓝 0) (𝓝 w₁) := Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
    obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff.1 (t0.eventually ((evo o1 mA).and ((evo o2 mB).and (evlt continuous_norm continuous_const hw))))
    have g' : ∀ᶠ w in residual ℂ, ‖w‖ < s → NP A (w₁ + w) K ∧ ∃ m : ℂ, ‖m‖ = 1 ∧ Dir A (w₁ + w) K m := by
      have := (tendsto_residual_of_isOpenMap (continuous_const.add continuous_id) (isOpenMap_add_left w₁)).eventually gen
      filter_upwards [this] with w hw' ws
      obtain ⟨c1, c2, c3⟩ := hs (y := w) (by simpa using ws)
      obtain ⟨d1, d2⟩ := hw' c3
      obtain ⟨m, m1, m2, -⟩ := d2 c1 c2
      exact ⟨d1, m, m1, m2⟩
    obtain ⟨ρ, ρ0, r, rr, H⟩ := lemma4 cA isOpen_ball nA (lt_min η10 η20) θ0 s0 ((ball_subset_ball (min_le_left _ _)).trans h1) ((ball_subset_ball (min_le_right _ _)).trans h2) bo n1 d np
      (fun ε ε0 => cont cA np (mA.mono DK) n1 d ε0) g'
    refine ⟨x₀ + w₁, min ρ η₂, lt_min ρ0 η20, (ball_subset_ball (min_le_right _ _)).trans h2, r, rr, fun w' h h' => ?_⟩
    obtain ⟨ν, ν1, τ, hτ⟩ := H w' h h'
    exact ⟨ν, ν1, τ, fun x hx => hτ x (ball_subset_ball (min_le_left _ _) hx)⟩
  have gen' : ∀ w, ‖w‖ < r₀ → Mix A w (ball a R) → Mix B w (ball b R') → ∀ᶠ v in 𝓝 w ⊓ residual ℂ, NP A v K ∧ ∃ n : ℂ, ‖n‖ = 1 ∧ Dir A v K n ∧ Dir B v (ball b R') n := by
    intro w hw mA mB
    filter_upwards [((evo o1 mA).and ((evo o2 mB).and (evlt continuous_norm continuous_const hw))).filter_mono inf_le_left, gen.filter_mono inf_le_right] with v ⟨v1, v2, v3⟩ hv
    exact ⟨(hv v3).1, (hv v3).2 v1 v2⟩
  -- two directions are parallel
  let Gd : ℂ → Prop := fun w => ‖w‖ < r₀ → NP A w K ∧ (Mix A w (ball a R) → Mix B w (ball b R') → ∃ n : ℂ, ‖n‖ = 1 ∧ Dir A w K n ∧ Dir B w (ball b R') n)
  have par : ∀ w₁ w₂, Gd w₁ → Gd w₂ → ‖w₁‖ < r₀ → ‖w₂‖ < r₀ → Mix A w₁ (ball a R) → Mix B w₁ (ball b R') → Mix A w₂ (ball a R) → Mix B w₂ (ball b R') →
      ∀ n₁ n₂ : ℂ, ‖n₁‖ = 1 → ‖n₂‖ = 1 → Dir A w₁ K n₁ → Dir A w₂ K n₂ → cr n₁ n₂ = 0 := by
    intro w₁ w₂ g₁ g₂ b₁ b₂ m₁ m₁' m₂ m₂' n₁ n₂ n₁1 n₂1 d₁ d₂
    by_contra ne
    set θ := |cr n₁ n₂| / 4 with hθ
    have θ0 : 0 < θ := by have := abs_pos.2 ne; positivity
    obtain ⟨x₁, ρ₁, ρ10, s₁, r₁, r10, H₁⟩ := L4 w₁ n₁ θ θ0 b₁ (g₁ b₁).1 m₁ m₁' n₁1 d₁
    obtain ⟨x₂, ρ₂, ρ20, s₂, r₂, r20, H₂⟩ := L4 w₂ n₂ θ θ0 b₂ (g₂ b₂).1 m₂ m₂' n₂1 d₂
    let G : Fin 4 → ℂ → ℝ := ![A, B, A, A]
    let S : Fin 4 → Set ℂ := ![ball a R, ball b R', ball x₁ ρ₁, ball x₂ ρ₂]
    obtain ⟨i, x, hx, hL⟩ := colours (G := G) (S := S) (by simp) (by intro i; fin_cases i <;> exact isOpen_ball) (by intro i; fin_cases i <;> exact nonempty_ball.2 (by assumption))
      (by intro i; fin_cases i; exacts [fun x hx => nA x (DK hx), nB, fun x hx => nA x (s₁ hx), fun x hx => nA x (s₂ hx)]) (by
      intro e e1
      obtain ⟨v, v1, v0, vl, vh⟩ := dir_seq gen e1
      by_contra! no
      have cG : ∀ i, Continuous (G i) := by intro i; fin_cases i <;> assumption
      have no' : ∀ i, ∀ᶠ k in atTop, ¬ OneCh (G i) (v k) (S i) := fun i => by
        by_contra h; rw [not_eventually] at h
        refine no i ?_
        obtain ⟨M, M0, oS, bS⟩ : ∃ M : ℝ, 0 ≤ M ∧ IsOpen (S i) ∧ ∀ x ∈ S i, ‖x‖ ≤ M := by
          fin_cases i <;> exact ⟨_, by positivity, isOpen_ball, ball_bdd⟩
        exact half_of_seq (cG i) oS bS M0 v0 vl vh (h.mono fun _ h => not_not.1 h)
      have nl : Tendsto (fun k => ‖v k‖) atTop (𝓝 0) := by simpa using vl.norm
      obtain ⟨k, k0, k1, k2, k3, k4⟩ := ((no' 0).and ((no' 1).and ((no' 2).and ((no' 3).and (nl.eventually (gt_mem_nhds (show 0 < min r₀ (min r₁ r₂) by positivity))))))).exists
      rw [lt_min_iff, lt_min_iff] at k4
      have mA : Mix A (v k) (ball a R) := by_contra fun h => k0 (of_not_mix ball_bdd h)
      have mB : Mix B (v k) (ball b R') := by_contra fun h => k1 (of_not_mix ball_bdd h)
      obtain ⟨np, g⟩ := v1 k k4.1
      obtain ⟨ν', ν1, dν, -⟩ := g mA mB
      have co := (cont cA np (mA.mono DK) ν1 dν θ0).filter_mono (inf_le_left (b := residual ℂ))
      have each : ∀ n : ℂ, ‖n‖ = 1 → 2 * θ ≤ |cr n ν'| → ∀ᶠ w in 𝓝 (v k) ⊓ residual ℂ, ∃ ν : ℂ, ‖ν‖ = 1 ∧ θ ≤ |cr n ν| ∧ Dir A w K ν := by
        intro n n1 hn
        filter_upwards [co, gen' (v k) k4.1 mA mB] with w hw ⟨_, ν, h1, h2, _⟩
        refine ⟨ν, h1, ?_, h2⟩
        have q : ∀ z : ℂ, ‖z‖ < θ → |cr n z| ≤ θ := fun z hz => by have := cr_le n z; rw [n1, one_mul] at this; linarith
        rcases hw ν h1 h2 with h | h
        · have e : cr n ν' = cr n ν - cr n (ν - ν') := by simp [cr]; ring
          have := abs_sub (cr n ν) (cr n (ν - ν')); rw [← e] at this; linarith [q _ h]
        · have e : cr n ν' = cr n (ν + ν') - cr n ν := by simp [cr]; ring
          have := abs_sub (cr n (ν + ν')) (cr n ν); rw [← e] at this; linarith [q _ h]
      have alt : 2 * θ ≤ |cr n₁ ν'| ∨ 2 * θ ≤ |cr n₂ ν'| := by
        by_contra! h
        have id : ((cr n₁ n₂ : ℝ) : ℂ) * ν' = ((cr ν' n₂ : ℝ) : ℂ) * n₁ + ((cr n₁ ν' : ℝ) : ℂ) * n₂ := by
          apply Complex.ext <;> simp [cr] <;> ring
        have := norm_add_le (((cr ν' n₂ : ℝ) : ℂ) * n₁) (((cr n₁ ν' : ℝ) : ℂ) * n₂)
        rw [← id, norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_real, ν1, n₁1, n₂1, cr_symm ν' n₂] at this
        simp only [Real.norm_eq_abs, abs_neg, mul_one] at this
        linarith
      rcases alt with h | h
      · exact k2 (H₁ (v k) k4.2.1 (each n₁ n₁1 h))
      · exact k3 (H₂ (v k) k4.2.2 (each n₂ n₂1 h)))
    fin_cases i
    exacts [RA x (DK hx) hL, RB x hx hL, RA x (s₁ hx) hL, RA x (s₂ hx) hL]
  by_cases ex : ∃ w₁, Gd w₁ ∧ ‖w₁‖ < r₀ ∧ Mix A w₁ (ball a R) ∧ Mix B w₁ (ball b R')
  · obtain ⟨w₁, g₁, b₁, m₁, m₁'⟩ := ex
    obtain ⟨n₁, n₁1, d₁, -⟩ := (g₁ b₁).2 m₁ m₁'
    refine ⟨n₁, n₁1, ?_⟩
    filter_upwards [gen] with w g b m m'
    obtain ⟨n₂, n₂1, d₂, d₂'⟩ := (g b).2 m m'
    have c := par w₁ w g₁ g b₁ b m₁ m₁' m m' n₁ n₂ n₁1 n₂1 d₁ d₂
    exact ⟨par_unit n₁1 c d₂, par_unit n₁1 c d₂'⟩
  · refine ⟨1, by simp, ?_⟩
    filter_upwards [gen] with w g b m m'
    exact (ex ⟨w, g, b, m, m'⟩).elim

/-! ## Leaves are carried to leaves -/

/-- Vectors that do not change `B` in both senses lie, near `0`, in one double sector. -/
lemma sector (cB : Continuous B) {b : ℂ} {R' : ℝ} (R0' : 0 < R') (nB : ∀ x ∈ ball b R', ¬ IsLocalExtr B x) (RB : ∀ x ∈ ball b R', ¬ ParW613.LipAt B x) :
    ∃ e : ℂ, ∃ r > 0, ∀ w, ‖w‖ < r → ¬ Mix B w (ball b R') → ‖w‖ ≤ |⟪w, e⟫| := by
  by_contra! H
  have get : ∀ e : ℂ, ∃ h : ℂ, ‖h‖ = 1 ∧ |⟪h, e⟫| ≤ 1 ∧ Half B h (ball b R') := fun e => by
    choose v v1 v2 v3 using fun k : ℕ => H e (1 / ((k : ℝ) + 1)) (by positivity)
    have v0 : ∀ k, v k ≠ 0 := fun k h => by have := v3 k; rw [h, norm_zero] at this; exact absurd this (not_lt.2 (abs_nonneg _))
    have vl : Tendsto v atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (v1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨h, h1, φ, φm, hφ⟩ := ParW610.dir_sub v0
    refine ⟨h, h1, ?_, half_of_seq cB isOpen_ball ball_bdd (by positivity) (fun k => v0 (φ k)) (vl.comp φm.tendsto_atTop) hφ (.of_forall fun k => of_not_mix ball_bdd (v2 (φ k)))⟩
    refine le_of_tendsto ((hφ.inner tendsto_const_nhds).abs) (.of_forall fun k => ?_)
    have n0 : 0 < ‖v (φ k)‖ := norm_pos_iff.2 (v0 _)
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 n0), inv_mul_le_iff₀ n0, mul_one]
    exact (v3 _).le
  obtain ⟨h, h1, -, H1⟩ := get 0
  obtain ⟨h', h1', h2, H2⟩ := get ((2 : ℝ) • h)
  by_cases c : cr h h' = 0
  · have := inner_cr c
    rw [h1, h1'] at this
    rw [real_inner_smul_right, real_inner_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 := sq_abs ⟪h, h'⟫
    nlinarith [abs_nonneg ⟪h, h'⟫]
  · obtain ⟨x, hx, hL⟩ := two_half isOpen_ball (nonempty_ball.2 R0') nB c H1 H2
    exact RB x hx hL

/-- Without local extremum the values near `x` fill a neighbourhood. -/
lemma values (cF : Continuous F) {x : ℂ} (nF : ¬ IsLocalExtr F x) {U : Set ℂ} (hU : U ∈ 𝓝 x) : F '' U ∈ 𝓝 (F x) := by
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hU
  have h : ¬ IsLocalMin F x ∧ ¬ IsLocalMax F x := not_or.1 nF
  have h1 : ∃ᶠ z in 𝓝 x, F z < F x := by simpa [IsLocalMin, IsMinFilter, not_eventually] using h.1
  have h2 : ∃ᶠ z in 𝓝 x, F x < F z := by simpa [IsLocalMax, IsMaxFilter, not_eventually] using h.2
  obtain ⟨p, p1, p2⟩ := (h1.and_eventually (evo isOpen_ball (mem_ball_self r0))).exists
  obtain ⟨q, q1, q2⟩ := (h2.and_eventually (evo isOpen_ball (mem_ball_self r0))).exists
  refine mem_of_superset (Icc_mem_nhds p1 q1) ?_
  exact ((convex_ball x r).isPreconnected.intermediate_value p2 q2 cF.continuousOn).trans (image_mono hr)


/-- **Leaves are carried to leaves.** The leaves of `A` near a point of the disc are carried to leaves by the shifts orthogonal to the common direction. -/
theorem lemma6 (cA : Continuous A) (cB : Continuous B) {a b n : ℂ} {R R' r₀ : ℝ} (R0 : 0 < R) (R0' : 0 < R') (r0 : 0 < r₀) (n1 : ‖n‖ = 1)
    (nA : ∀ x ∈ ball a R, ¬ IsLocalExtr A x) (nB : ∀ x ∈ ball b R', ¬ IsLocalExtr B x) (RA : ∀ x ∈ ball a R, ¬ ParW613.LipAt A x) (RB : ∀ x ∈ ball b R', ¬ ParW613.LipAt B x)
    (h5 : ∀ᶠ w in residual ℂ, ‖w‖ < r₀ → Mix A w (ball a R) → Mix B w (ball b R') → Dir A w (ball a R) n) :
    ∃ x₀ ∈ ball a R, ∃ ε > 0, Shift A (I * n) (ball x₀ ε) (R / 4) := by
  -- all small vectors
  have L : ∀ w, ‖w‖ < r₀ → Mix B w (ball b R') → Dir A w (ball a R) n := by
    intro w hw mB
    by_cases mA : Mix A w (ball a R)
    · intro x hx y hy e h1 h2
      have ev : ∀ᶠ v in 𝓝 w, ‖v‖ < r₀ ∧ Mix A v (ball a R) ∧ Mix B v (ball b R') ∧ A x < A (x + v) ∧ A (y + v) < A y :=
        (evlt continuous_norm continuous_const hw).and ((evo (mix_open cA) mA).and ((evo (mix_open cB) mB).and ((evlt (f := fun _ => A x) (g := fun v => A (x + v)) continuous_const (by fun_prop) h1).and (evlt (f := fun v => A (y + v)) (g := fun _ => A y) (by fun_prop) continuous_const h2))))
      obtain ⟨O, hO, oO, wO⟩ := _root_.mem_nhds_iff.1 ev
      obtain ⟨v, v1, v2⟩ := (dense_of_mem_residual h5).inter_open_nonempty O oO ⟨w, wO⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := hO v1
      exact v2 c1 c2 c3 x hx y hy e c4 c5
    · intro x hx y hy _ h1 h2; exact mA ⟨⟨x, hx, h1⟩, y, hy, h2⟩
  obtain ⟨e, r₁, r10, sec⟩ := sector cB R0' nB RB
  by_contra! no
  set ρ := min (R / 4) (min r₀ r₁ / 4) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ R / 4 := min_le_left _ _
  have ρ2 : ρ ≤ min r₀ r₁ / 4 := min_le_right _ _
  have h1 : ‖I * n‖ = 1 := by rw [norm_mul, norm_I, n1, one_mul]
  refine RA a (mem_ball_self R0) ⟨e, ρ, ρ0, fun x hx z hz exz => ?_⟩
  by_contra! bad
  -- vectors near `z - x` change `B` in both senses
  have cv : Continuous fun p : ℂ × ℂ => |⟪p.2 - p.1, e⟫| := by fun_prop
  have cn : Continuous fun p : ℂ × ℂ => ‖p.2 - p.1‖ := by fun_prop
  have small : ‖z - x‖ < min r₀ r₁ := by
    have := norm_sub_le (z - a) (x - a); rw [sub_sub_sub_cancel_right] at this
    have := mem_ball_iff_norm.1 hx; have := mem_ball_iff_norm.1 hz
    have : 0 < min r₀ r₁ := lt_min r0 r10
    linarith
  obtain ⟨U, hU, V, hV, UV⟩ := mem_nhds_prod_iff.1 (((evlt (x := (x, z)) cv cn bad).and (evlt (x := (x, z)) cn continuous_const small)) : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, z), _)
  have far : ∀ p ∈ ball a (R / 4), ∀ σ : ℝ, |σ| < R / 4 → p + σ • (I * n) ∈ ball a R := fun p hp σ hσ => by
    rw [mem_ball_iff_norm, show p + σ • (I * n) - a = p - a + σ • (I * n) by ring]
    have := norm_add_le (p - a) (σ • (I * n)); rw [norm_smul, h1, mul_one, Real.norm_eq_abs] at this
    linarith [mem_ball_iff_norm.1 hp]
  have xa : x ∈ ball a (R / 4) := ball_subset_ball ρ1 hx
  have za : z ∈ ball a (R / 4) := ball_subset_ball ρ1 hz
  have sub : ball a (R / 4) ⊆ ball a R := ball_subset_ball (by linarith)
  have Vn := values cA (nA z (sub za)) (inter_mem hV (isOpen_ball.mem_nhds za))
  rw [← exz] at Vn
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hU (isOpen_ball.mem_nhds xa)) (cA.continuousAt Vn))
  obtain ⟨p, hp, q, hq, epq, σ, hσ, ne⟩ : ∃ p ∈ ball x ε, ∃ q ∈ ball x ε, A p = A q ∧ ∃ σ : ℝ, |σ| < R / 4 ∧ A (p + σ • (I * n)) ≠ A (q + σ • (I * n)) := by
    have := no x (sub xa) ε ε0
    simp only [Shift] at this
    push Not at this
    exact this
  wlog lt : A (p + σ • (I * n)) < A (q + σ • (I * n)) generalizing p q
  · exact this q hq p hp epq.symm ne.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
  obtain ⟨z', ⟨z1, z2⟩, z3⟩ := (hε hp).2
  -- `p'` near `p` higher, `q'` near `q` lower
  have c1 : Continuous fun p => A (p + σ • (I * n)) := by fun_prop
  obtain ⟨m, m1, m2⟩ := exists_between lt
  have fp : ∃ᶠ v in 𝓝 p, A p < A v := by
    have := (not_or.1 (nA p (sub (hε hp).1.2))).2; simpa [IsLocalMax, IsMaxFilter, not_eventually] using this
  have fq : ∃ᶠ v in 𝓝 q, A v < A q := by
    have := (not_or.1 (nA q (sub (hε hq).1.2))).1; simpa [IsLocalMin, IsMinFilter, not_eventually] using this
  obtain ⟨p', p1, p2, p3⟩ := (fp.and_eventually ((evo isOpen_ball hp).and (evlt c1 continuous_const m1))).exists
  obtain ⟨q', q1, q2, q3⟩ := (fq.and_eventually ((evo isOpen_ball hq).and (evlt continuous_const c1 m2))).exists
  obtain ⟨⟨pU, pa⟩, -⟩ := hε p2
  obtain ⟨⟨qU, qa⟩, -⟩ := hε q2
  have s1 := UV (mk_mem_prod pU z1)
  have s2 := UV (mk_mem_prod qU z1)
  simp only [mem_ofPred_eq, lt_min_iff] at s1 s2
  have ortho : ∀ v : ℂ, ⟪v + σ • (I * n), n⟫ = ⟪v, n⟫ := fun v => by
    rw [inner_add_left, real_inner_smul_left, inner_I, cr_self, mul_zero, add_zero]
  have D1 := L (z' - p') s1.2.1 (by_contra fun h => absurd (sec _ s1.2.2 h) (not_le.2 s1.1))
  have D2 := L (q' - z') (by rw [norm_sub_rev]; exact s2.2.1) (by_contra fun h => absurd (sec _ (by rw [norm_sub_rev]; exact s2.2.2) h) (not_le.2 (by
    rw [norm_sub_rev, ← neg_sub z' q', inner_neg_left, abs_neg]; exact s2.1)))
  have t1 : A (z' + σ • (I * n)) ≤ A (p' + σ • (I * n)) := not_lt.1 fun h =>
    D1 _ (far p' pa σ hσ) p' (sub pa) (ortho p') (by rwa [show p' + σ • (I * n) + (z' - p') = z' + σ • (I * n) by ring]) (by rw [add_sub_cancel, z3]; exact p1)
  have t2 : A (q' + σ • (I * n)) ≤ A (z' + σ • (I * n)) := not_lt.1 fun h =>
    D2 _ (far z' z2 σ hσ) z' (sub z2) (ortho z') (by rwa [show z' + σ • (I * n) + (q' - z') = q' + σ • (I * n) by ring]) (by rw [add_sub_cancel, z3, epq]; exact q1)
  linarith

#print axioms lemma4
#print axioms lemma5
#print axioms lemma6

end Gap.ParW638
