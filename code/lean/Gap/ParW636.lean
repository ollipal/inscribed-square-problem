import Gap.ParW617
import Gap.ParW635

/-!
# ParW636: bad pairs, and equal at three corners ⟹ equal at the fourth

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

**The setting.** Squares near a given one are pairs `(x, y)` of points of the plane near `0` (the corners `j`, `k`), the corner `l` is `x - y`, the corner `m` is `μx + νy`, `μ + ν = 1`. `A, B, D, C` are the labels at `j, k, l, m`. All four are continuous functions on the plane. "No crossed rectangle" is
  `NC`: `A x = A x'`, `B y = B y'` ⟹ `0 ≤ σ ΔD ΔC`.

* `OneSidedAt F p`: near `p` the leaves are graphs over one direction, with chord slopes bounded on one side. `of_lip`: Lipschitz graphs are.
* `Chart F q k U c₀ ρ`: `(s, c) ↦ q s c` parametrises the open set `U`, `c` the label, `s ∈ (-1, 1)` the place on the plaque; `q` is continuous on the whole plane. `IsLabel.chart`: it exists.
* `straight_lip`: if a piece of each plaque near one is straight, the leaves are Lipschitz graphs near a point.
* `bad`: two pairs on the same plaques, equal at `l`, different at `m` ⟹ both plaques contain parallel segments.
* `bad_set`: if the plaques of an interval of labels contain segments parallel to segments of ONE arc, the leaves are Lipschitz graphs near a point.
* **`lemma1`**: a vector that changes `A` and `B` in both senses does not change the label at the fourth corner.

**The proof.** In `bad_set` the place of the segment is given by two rational values of the parameter `s`, and Baire is applied once. In `lemma1` only the intermediate value theorem on each plaque near a given one is used.

`#print axioms` at the end: only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Gap.ParW636

open Set Filter Topology Metric Complex
open Gap.ParW613 (LipAt)
open Gap.ParW615 (cr cr_le cr_dec cr_cont cr_cont')
open Gap.ParW617 (IsLabel box mem_pball label_symm)
open Gap.ParW635
open scoped RealInnerProductSpace Pointwise

/-- **Graphs over one direction `e`, chord slopes bounded on one side, near `p`.** `e'` is orthogonal to `e` (either orientation, so the bound may be an upper or a lower one): `(y - x)·e' ≤ C (y - x)·e` for points `x`, `y` of one leaf with `(y - x)·e ≥ 0`; for `(y - x)·e = 0` this gives `x = y`. -/
def OneSidedAt (F : ℂ → ℝ) (p : ℂ) : Prop := ∃ e e' : ℂ, e ≠ 0 ∧ e' ≠ 0 ∧ ⟪e, e'⟫ = 0 ∧ ∃ C : ℝ, ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r, F x = F y → 0 ≤ ⟪y - x, e⟫ → ⟪y - x, e'⟫ ≤ C * ⟪y - x, e⟫

theorem of_lip {F : ℂ → ℝ} {p : ℂ} (h : LipAt F p) : OneSidedAt F p := by
  obtain ⟨e, r, r0, H⟩ := h
  by_cases e0 : e = 0
  · refine ⟨1, I, one_ne_zero, I_ne_zero, by simp [Complex.inner], 0, r, r0, fun x hx y hy hxy _ => ?_⟩
    have := H x hx y hy hxy
    rw [e0, inner_zero_right, abs_zero, norm_le_zero_iff] at this
    rw [this]; simp
  · refine ⟨e, I * e, e0, mul_ne_zero I_ne_zero e0, by simp [Complex.inner]; ring, ‖e‖, r, r0, fun x hx y hy hxy h => ?_⟩
    have h1 := H x hx y hy hxy
    rw [abs_of_nonneg h] at h1
    have h2 := real_inner_le_norm (y - x) (I * e)
    rw [norm_mul, norm_I, one_mul] at h2
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
    linarith

/-! ## Charts -/

/-- A parametrised chart box. -/
structure Chart (F : ℂ → ℝ) (q : ℝ → ℝ → ℂ) (k : ℂ → ℝ) (U : Set ℂ) (c₀ ρ : ℝ) : Prop where
  pos : 0 < ρ
  op : IsOpen U
  cont : Continuous fun p : ℝ × ℝ => q p.1 p.2
  ck : ContinuousOn k U
  lab : ∀ s c, |s| < 1 → |c - c₀| < ρ → F (q s c) = c ∧ k (q s c) = s ∧ q s c ∈ U
  inv : ∀ x ∈ U, |k x| < 1 ∧ |F x - c₀| < ρ ∧ q (k x) (F x) = x

theorem _root_.Gap.ParW617.IsLabel.chart {F : ℂ → ℝ} {p : ℂ} (h : IsLabel F p) {V : Set ℂ} (hV : V ∈ 𝓝 p) :
    ∃ q k U ρ, Chart F q k U (F p) ρ ∧ p ∈ U ∧ U ⊆ V := by
  obtain ⟨e, hp, he⟩ := h
  obtain ⟨r, r0, h1, h2⟩ := box hp hV
  let κ : ℝ × ℝ → ℝ × ℝ := fun z => ((e p).1 + r / 2 * max (-1) (min 1 z.1), (e p).2 + max (-(r / 2)) (min (r / 2) (z.2 - (e p).2)))
  have mc : ∀ {b x : ℝ}, 0 ≤ b → |max (-b) (min b x)| ≤ b := fun {b x} hb => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ic : ∀ {b x : ℝ}, |x| < b → max (-b) (min b x) = x := fun {b x} hx => by rw [min_eq_right (abs_lt.1 hx).2.le, max_eq_right (abs_lt.1 hx).1.le]
  have mκ : ∀ z, κ z ∈ ball (e p) r := fun z => mem_pball.2 ⟨by
    simp only [κ, add_sub_cancel_left]; rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (mc (x := z.1) zero_le_one) (show 0 ≤ r / 2 by positivity); linarith, by
    simp only [κ, add_sub_cancel_left]; linarith [mc (x := z.2 - (e p).2) (show 0 ≤ r / 2 by positivity)]⟩
  have cκ : Continuous κ := by simp only [κ]; fun_prop
  refine ⟨fun s c => e.symm (κ (s, c)), fun x => ((e x).1 - (e p).1) / (r / 2), {x ∈ e.source | |(e x).1 - (e p).1| < r / 2 ∧ |(e x).2 - (e p).2| < r / 2}, r / 2, ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩, ⟨hp, by simpa using r0, by simpa using r0⟩, ?_⟩
  · have oo : IsOpen {z : ℝ × ℝ | |z.1 - (e p).1| < r / 2 ∧ |z.2 - (e p).2| < r / 2} :=
      (isOpen_lt (f := fun z : ℝ × ℝ => |z.1 - (e p).1|) (by fun_prop) continuous_const).inter (isOpen_lt (f := fun z : ℝ × ℝ => |z.2 - (e p).2|) (by fun_prop) continuous_const)
    exact e.isOpen_inter_preimage oo
  · exact (e.continuousOn_symm.comp_continuous cκ fun z => h1 (mκ z)).comp (by fun_prop)
  · exact ((continuous_fst.comp_continuousOn (e.continuousOn.mono fun x hx => hx.1)).sub continuousOn_const).div_const _
  · intro s c hs hc
    rw [he p hp] at hc
    have k1 : κ (s, c) = ((e p).1 + r / 2 * s, c) := by simp only [κ]; rw [ic hs, ic hc]; simp
    have e1 : e (e.symm (κ (s, c))) = ((e p).1 + r / 2 * s, c) := by rw [e.right_inv (h1 (mκ _)), k1]
    refine ⟨by rw [label_symm he (h1 (mκ _)), k1], by simp only [e1]; field_simp; ring, e.map_target (h1 (mκ _)), ?_, by rw [e1]; exact hc⟩
    rw [e1]; simp only [add_sub_cancel_left]; rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_lt_mul_of_pos_left hs (show 0 < r / 2 by positivity); linarith
  · rintro x ⟨x1, x2, x3⟩
    have hs : |((e x).1 - (e p).1) / (r / 2)| < 1 := by rw [abs_div, abs_of_pos (show 0 < r / 2 by positivity), div_lt_one (by positivity)]; exact x2
    refine ⟨hs, by rw [he x x1, he p hp]; exact x3, ?_⟩
    have : κ (((e x).1 - (e p).1) / (r / 2), F x) = e x := by
      simp only [κ]; rw [ic hs, he x x1, ic x3]
      exact Prod.ext (by simp only; field_simp; ring) (by simp)
    simp only [this]; exact e.left_inv x1
  · rintro x ⟨x1, x2, x3⟩
    have := h2 (e x) (mem_pball.2 ⟨by linarith, by linarith⟩)
    rwa [e.left_inv x1] at this

section
variable {F : ℂ → ℝ} {q : ℝ → ℝ → ℂ} {k : ℂ → ℝ} {U : Set ℂ} {c₀ ρ : ℝ}

lemma Chart.inj (h : Chart F q k U c₀ ρ) {s s' c : ℝ} (hs : |s| < 1) (hs' : |s'| < 1) (hc : |c - c₀| < ρ) (e : q s c = q s' c) : s = s' := by
  rw [← (h.lab s c hs hc).2.1, e, (h.lab s' c hs' hc).2.1]

/-- Near `q s c` all points are `q s' c'` with `s'`, `c'` near `s`, `c`. -/
lemma Chart.near (h : Chart F q k U c₀ ρ) (cF : Continuous F) {s c : ℝ} (hs : |s| < 1) (hc : |c - c₀| < ρ) {I J : Set ℝ} (hI : I ∈ 𝓝 s) (hJ : J ∈ 𝓝 c) :
    ∀ᶠ x in 𝓝 (q s c), x ∈ U ∧ k x ∈ I ∧ F x ∈ J := by
  obtain ⟨l1, l2, l3⟩ := h.lab s c hs hc
  have a := (h.ck _ l3).continuousAt (h.op.mem_nhds l3)
  rw [ContinuousAt, l2] at a
  have b := cF.tendsto (q s c); rw [l1] at b
  filter_upwards [h.op.mem_nhds l3, a hI, b hJ] with x x1 x2 x3 using ⟨x1, x2, x3⟩

/-- A piece of the plaque `c` is straight. -/
def Straight (q : ℝ → ℝ → ℂ) (I : Set ℝ) (c : ℝ) : Prop := ∃ v : ℂ, v ≠ 0 ∧ ∀ s ∈ I, ∀ s' ∈ I, cr (q s' c - q s c) v = 0

lemma inner_cr {v V : ℂ} (h : cr v V = 0) : ⟪v, V⟫ ^ 2 = (‖v‖ * ‖V‖) ^ 2 := by
  have : ⟪v, V⟫ ^ 2 + cr v V ^ 2 = (‖v‖ * ‖V‖) ^ 2 := by
    rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]; simp [Complex.inner, cr, normSq_apply]; ring
  rw [h] at this; linarith

lemma par_trans {a b v : ℂ} (v0 : v ≠ 0) (ha : cr a v = 0) (hb : cr b v = 0) : cr a b = 0 := by
  by_contra h
  have := cr_dec h v
  rw [cr_symm v b, hb, ha] at this; simp at this; exact v0 this

/-- **Straight pieces of all plaques near one.** -/
theorem straight_lip (h : Chart F q k U c₀ ρ) (cF : Continuous F) {s₁ s₂ c : ℝ} (h1 : |s₁| < 1) (h2 : |s₂| < 1) (l : s₁ < s₂) (hc : |c - c₀| < ρ) {J : Set ℝ} (hJ : J ∈ 𝓝 c)
    (H : ∀ c' ∈ J, Straight q (Icc s₁ s₂) c') : ∃ x ∈ U, LipAt F x := by
  have hm : |(s₁ + s₂) / 2| < 1 := by rw [abs_lt] at *; constructor <;> linarith
  refine ⟨q ((s₁ + s₂) / 2) c, (h.lab _ _ hm hc).2.2, ?_⟩
  let V : ℝ → ℂ := fun c' => q s₂ c' - q s₁ c'
  have cV : Continuous V := (h.cont.comp (by fun_prop : Continuous fun c' : ℝ => (s₂, c'))).sub (h.cont.comp (by fun_prop : Continuous fun c' : ℝ => (s₁, c')))
  have V0 : V c ≠ 0 := sub_ne_zero.2 fun e => l.ne' (h.inj h2 h1 hc e)
  have n0 : 0 < ‖V c‖ := norm_pos_iff.2 V0
  -- the directions stay near that of `V c`
  have ev : ∀ᶠ c' in 𝓝 c, ‖V c'‖ * ‖V c‖ < 2 * ⟪V c', V c⟫ := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    rw [real_inner_self_eq_norm_sq]; nlinarith
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (h.near cF hm hc (Icc_mem_nhds (show s₁ < (s₁ + s₂) / 2 by linarith) (show (s₁ + s₂) / 2 < s₂ by linarith)) (inter_mem hJ ev))
  refine ⟨((2 / ‖V c‖ : ℝ) : ℂ) * V c, r, r0, fun x hx y hy hxy => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := hr hx
  obtain ⟨y1, y2, -, -⟩ := hr hy
  obtain ⟨v, v0, hv⟩ := H _ x3
  have p1 : cr (y - x) v = 0 := by
    have := hv _ x2 _ y2
    rwa [(h.inv x x1).2.2, hxy, (h.inv y y1).2.2] at this
  have p2 : cr (V (F x)) v = 0 := hv _ ⟨le_rfl, l.le⟩ _ ⟨l.le, le_rfl⟩
  have V1 : V (F x) ≠ 0 := fun e => by rw [mem_ofPred, e] at x4; simp at x4
  -- `y - x` is a multiple of `V (F x)`
  have p3 := inner_cr (par_trans v0 p1 p2)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, y - x = (τ : ℂ) * V (F x) := by
    have p4 : cr (y - x) (V (F x)) = 0 := par_trans v0 p1 p2
    have ne : cr (V (F x)) (I * V (F x)) ≠ 0 := by
      have : cr (V (F x)) (I * V (F x)) = normSq (V (F x)) := by simp [cr, normSq_apply]
      rw [this]; exact (normSq_pos.2 V1).ne'
    have := cr_dec ne (y - x)
    rw [cr_symm (V (F x)) (y - x), p4] at this
    simp only [neg_zero, zero_div, zero_smul, add_zero] at this
    exact ⟨_, this.trans (real_smul)⟩
  rw [hτ, ← real_smul, ← real_smul, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < 2 / ‖V c‖ by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have x4 : ‖V (F x)‖ * ‖V c‖ < 2 * ⟪V (F x), V c⟫ := x4
  rw [div_mul_eq_mul_div, le_div_iff₀ n0]
  linarith [le_abs_self ⟪V (F x), V c⟫]
end

/-! ## Bad pairs -/

/-- No crossed rectangle: the corners are `x`, `y`, `αx + βy`, `μx + νy`. -/
def NC (A B D C : ℂ → ℝ) (α β μ ν σ : ℝ) (U V : Set ℂ) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ V, ∀ y' ∈ V, A x = A x' → B y = B y' →
  0 ≤ σ * ((D (α * x' + β * y') - D (α * x + β * y)) * (C (μ * x' + ν * y') - C (μ * x + ν * y)))

lemma NC.symm {A B D C : ℂ → ℝ} {α β μ ν σ : ℝ} {U V : Set ℂ} (h : NC A B D C α β μ ν σ U V) : NC A B C D μ ν α β σ U V := fun x hx x' hx' y hy y' hy' a b => by
  have := h x hx x' hx' y hy y' hy' a b; rwa [mul_comm (D _ - D _)] at this

/-- Pieces of two arcs with all chords parallel. -/
def ParArcs (f g : ℝ → ℂ) : Prop := ∃ s₁ s₂ t₁ t₂ : ℝ, |s₁| < 1 ∧ |s₂| < 1 ∧ s₁ < s₂ ∧ |t₁| < 1 ∧ |t₂| < 1 ∧ t₁ < t₂ ∧
  ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂, ∀ t' ∈ Icc t₁ t₂, cr (f s' - f s) (g t' - g t) = 0

section
variable {A B D C : ℂ → ℝ} {α β μ ν σ : ℝ} {qA qB : ℝ → ℝ → ℂ} {kA kB : ℂ → ℝ} {U V : Set ℂ} {a₀ b₀ ρ ρ' : ℝ}

/-- **Bad pairs.** -/
theorem bad (hA : Chart A qA kA U a₀ ρ) (hB : Chart B qB kB V b₀ ρ') (cC : Continuous C) (α0 : α ≠ 0) (β0 : β ≠ 0) (σ0 : σ ≠ 0)
    (nD : ∀ x ∈ U, ∀ y ∈ V, ¬ IsLocalExtr D (α * x + β * y)) (H : NC A B D C α β μ ν σ U V) {x x' y y' : ℂ} (hx : x ∈ U) (hx' : x' ∈ U) (hy : y ∈ V) (hy' : y' ∈ V)
    (ea : A x = A x') (eb : B y = B y') (ed : D (α * x + β * y) = D (α * x' + β * y')) (ne : C (μ * x + ν * y) ≠ C (μ * x' + ν * y')) :
    ParArcs (fun s => qA s (A x)) (fun t => qB t (B y)) := by
  wlog lt : C (μ * x + ν * y) < C (μ * x' + ν * y') generalizing x x' y y'
  · have := this hx' hx hy' hy ea.symm eb.symm ed.symm ne.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
    rwa [← ea, ← eb] at this
  obtain ⟨kx, ax, ix⟩ := hA.inv x hx
  obtain ⟨kx', -, ix'⟩ := hA.inv x' hx'
  obtain ⟨ky, by', iy⟩ := hB.inv y hy
  obtain ⟨ky', -, iy'⟩ := hB.inv y' hy'
  rw [← ea] at ix'; rw [← eb] at iy'
  have cA : Continuous fun s => qA s (A x) := hA.cont.comp (by fun_prop : Continuous fun s : ℝ => (s, A x))
  have cB : Continuous fun s => qB s (B y) := hB.cont.comp (by fun_prop : Continuous fun s : ℝ => (s, B y))
  let g : ℝ × ℝ → ℝ := fun p => C (μ * qA p.1 (A x) + ν * qB p.2 (B y))
  have cg : Continuous g := cC.comp (by fun_prop)
  have cS : IsPreconnected (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isPreconnected_Ioo.prod isPreconnected_Ioo
  obtain ⟨γ, γ1, γ2⟩ := exists_between lt
  obtain ⟨⟨s₀, t₀⟩, ⟨hs, ht⟩, e0⟩ := cS.intermediate_value (a := (kA x, kB y)) (b := (kA x', kB y')) ⟨abs_lt.1 kx, abs_lt.1 ky⟩ ⟨abs_lt.1 kx', abs_lt.1 ky'⟩ cg.continuousOn
    (show γ ∈ Icc _ _ by simp only [g]; rw [ix, iy, ix', iy']; exact ⟨γ1.le, γ2.le⟩)
  have op : {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧ g p ∈ Ioo (C (μ * x + ν * y)) (C (μ * x' + ν * y'))} ∈ 𝓝 (s₀, t₀) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hs, (isOpen_Ioo.preimage continuous_snd).mem_nhds ht, (isOpen_Ioo.preimage cg).mem_nhds (by rw [mem_preimage, e0]; exact ⟨γ1, γ2⟩)] with p a b c using ⟨a, b, c⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 op
  have inb : ∀ s ∈ Icc s₀ (s₀ + δ / 2), ∀ t ∈ Icc t₀ (t₀ + δ / 2), |s| < 1 ∧ |t| < 1 ∧ g (s, t) ∈ Ioo (C (μ * x + ν * y)) (C (μ * x' + ν * y')) := fun s hs t ht => by
    have := hδ (show (s, t) ∈ ball (s₀, t₀) δ by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]) (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))
    exact ⟨abs_lt.2 this.1, abs_lt.2 this.2.1, this.2.2⟩
  have m0 : s₀ ∈ Icc s₀ (s₀ + δ / 2) := ⟨le_rfl, by linarith⟩
  have m1 : s₀ + δ / 2 ∈ Icc s₀ (s₀ + δ / 2) := ⟨by linarith, le_rfl⟩
  have n0 : t₀ ∈ Icc t₀ (t₀ + δ / 2) := ⟨le_rfl, by linarith⟩
  have n1 : t₀ + δ / 2 ∈ Icc t₀ (t₀ + δ / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨s₀, s₀ + δ / 2, t₀, t₀ + δ / 2, (inb _ m0 _ n0).1, (inb _ m1 _ n0).1, by linarith, (inb _ m0 _ n0).2.1, (inb _ m0 _ n1).2.1, by linarith, ?_⟩
  -- `D` is constant on the sum of the two pieces
  have con : ∀ s ∈ Icc s₀ (s₀ + δ / 2), ∀ t ∈ Icc t₀ (t₀ + δ / 2), D (α * qA s (A x) + β * qB t (B y)) = D (α * x + β * y) := by
    intro s hs t ht
    obtain ⟨i1, i2, i3⟩ := inb s hs t ht
    obtain ⟨a1, -, a3⟩ := hA.lab s (A x) i1 ax
    obtain ⟨b1, -, b3⟩ := hB.lab t (B y) i2 by'
    have h1 := H x hx _ a3 y hy _ b3 a1.symm b1.symm
    have h2 := H x' hx' _ a3 y' hy' _ b3 (ea.symm.trans a1.symm) (eb.symm.trans b1.symm)
    rw [← ed] at h2
    simp only [g] at i3
    set Δ := D (α * qA s (A x) + β * qB t (B y)) - D (α * x + β * y)
    have p1 : 0 ≤ σ * Δ := by
      by_contra! hn; linarith [mul_neg_of_neg_of_pos hn (sub_pos.2 i3.1), mul_assoc σ Δ (C (μ * qA s (A x) + ν * qB t (B y)) - C (μ * x + ν * y))]
    have p2 : σ * Δ ≤ 0 := by
      by_contra! hn; linarith [mul_neg_of_pos_of_neg hn (sub_neg.2 i3.2), mul_assoc σ Δ (C (μ * qA s (A x) + ν * qB t (B y)) - C (μ * x' + ν * y'))]
    exact sub_eq_zero.1 ((mul_eq_zero.1 (le_antisymm p2 p1)).resolve_left σ0)
  let K := (fun s => (α : ℂ) * qA s (A x)) '' Icc s₀ (s₀ + δ / 2)
  let K' := (fun t => (β : ℂ) * qB t (B y)) '' Icc t₀ (t₀ + δ / 2)
  have em : interior (K + K') = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, e⟩ := interior_subset hz
    obtain ⟨i1, i2, -⟩ := inb s hs t ht
    refine nD _ (hA.lab s (A x) i1 ax).2.2 _ (hB.lab t (B y) i2 by').2.2 (.inl ?_)
    simp only at e; rw [e]
    filter_upwards [mem_interior_iff_mem_nhds.1 hz] with z' hz'
    obtain ⟨_, ⟨s', hs', rfl⟩, _, ⟨t', ht', rfl⟩, e'⟩ := hz'
    simp only at e'; rw [← e, ← e', con s hs t ht, con s' hs' t' ht']
  intro s hs s' hs' t ht t' ht'
  have := lemma2 (isCompact_Icc.image (by fun_prop)) (isCompact_Icc.image (by fun_prop)) (isPreconnected_Icc.image _ (by fun_prop)) (isPreconnected_Icc.image _ (by fun_prop)) em
    ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩ ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩
  simp only at this
  rw [← mul_sub, ← mul_sub, cr_smul, cr_smul'] at this
  exact ((mul_eq_zero.1 this).resolve_left α0 |> mul_eq_zero.1).resolve_left β0

/-- **Many bad pairs.** The plaques with labels in an interval contain segments parallel to segments of one arc ⟹ Lipschitz graphs near a point. -/
theorem bad_set (hA : Chart A qA kA U a₀ ρ) (cA : Continuous A) (hB : Chart B qB kB V b₀ ρ') {b c₁ c₂ : ℝ} (hb : |b - b₀| < ρ') (h1 : |c₁ - a₀| < ρ) (h2 : |c₂ - a₀| < ρ) (l : c₁ < c₂)
    (H : ∀ c ∈ Ioo c₁ c₂, ParArcs (fun s => qA s c) fun t => qB t b) : ∃ x ∈ U, LipAt A x := by
  let T : Option (ℚ × ℚ × ℚ × ℚ) → Set ℝ := fun o => match o with
    | none => Iic c₁ ∪ Ici c₂
    | some v => {c | |(v.1 : ℝ)| < 1 ∧ |(v.2.1 : ℝ)| < 1 ∧ (v.1 : ℝ) < v.2.1 ∧ |(v.2.2.1 : ℝ)| < 1 ∧ |(v.2.2.2 : ℝ)| < 1 ∧ (v.2.2.1 : ℝ) < v.2.2.2 ∧
        ∀ s ∈ Icc (v.1 : ℝ) v.2.1, ∀ s' ∈ Icc (v.1 : ℝ) v.2.1, cr (qA s' c - qA s c) (qB v.2.2.2 b - qB v.2.2.1 b) = 0}
  have cT : ∀ o, IsClosed (T o) := by
    rintro (_ | v)
    · exact isClosed_Iic.union isClosed_Ici
    · have cl : IsClosed {c | ∀ s ∈ Icc (v.1 : ℝ) v.2.1, ∀ s' ∈ Icc (v.1 : ℝ) v.2.1, cr (qA s' c - qA s c) (qB v.2.2.2 b - qB v.2.2.1 b) = 0} := by
        simp only [ofPred_forall]
        refine isClosed_biInter fun s _ => isClosed_biInter fun s' _ => isClosed_eq ((cr_cont _).comp ?_) continuous_const
        exact (hA.cont.comp (by fun_prop : Continuous fun c : ℝ => (s', c))).sub (hA.cont.comp (by fun_prop : Continuous fun c : ℝ => (s, c)))
      by_cases hv : |(v.1 : ℝ)| < 1 ∧ |(v.2.1 : ℝ)| < 1 ∧ (v.1 : ℝ) < v.2.1 ∧ |(v.2.2.1 : ℝ)| < 1 ∧ |(v.2.2.2 : ℝ)| < 1 ∧ (v.2.2.1 : ℝ) < v.2.2.2
      · convert cl using 1; ext c; simp only [T, mem_ofPred_eq]; tauto
      · convert isClosed_empty using 1; ext c; simp only [T, mem_ofPred_eq, mem_empty_iff_false, iff_false]; tauto
  have uT : ⋃ o, T o = univ := eq_univ_of_forall fun c => by
    by_cases hc : c ∈ Ioo c₁ c₂
    · obtain ⟨s₁, s₂, t₁, t₂, i1, i2, i3, i4, i5, i6, h⟩ := H c hc
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn i3
      obtain ⟨p', p3, p4⟩ := exists_rat_btwn p2
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn i6
      obtain ⟨r', r3, r4⟩ := exists_rat_btwn r2
      rw [abs_lt] at i1 i2 i4 i5
      refine mem_iUnion.2 ⟨some (p, p', r, r'), abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, p3,
        abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, r3, fun s hs s' hs' => ?_⟩
      exact h s ⟨p1.le.trans hs.1, hs.2.trans p4.le⟩ s' ⟨p1.le.trans hs'.1, hs'.2.trans p4.le⟩ r ⟨r1.le, by linarith⟩ r' ⟨by linarith, r4.le⟩
    · refine mem_iUnion.2 ⟨none, ?_⟩
      by_contra h; simp only [T, mem_union, not_or, mem_Iic, mem_Ici, not_le] at h; exact hc h
  obtain ⟨c, hc, hc'⟩ := (dense_iUnion_interior_of_closed cT uT).exists_between l
  obtain ⟨o, ho⟩ := mem_iUnion.1 hc
  rcases o with _ | ⟨p, p', r, r'⟩
  · rcases interior_subset ho with h | h
    · exact absurd hc'.1 (not_lt.2 h)
    · exact absurd hc'.2 (not_lt.2 h)
  · obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := interior_subset ho
    refine straight_lip hA cA i1 i2 i3 (by rw [abs_lt] at *; constructor <;> linarith [hc'.1, hc'.2]) (mem_interior_iff_mem_nhds.1 ho) fun c' hc'' => ⟨_, ?_, hc''.2.2.2.2.2.2⟩
    exact sub_ne_zero.2 fun e => i6.ne' (hB.inj i5 i4 hb e)
end

/-! ## Equal at three corners -/

section
variable {A B D C : ℂ → ℝ} {μ ν σ : ℝ} {qA qB : ℝ → ℝ → ℂ} {kA kB : ℂ → ℝ} {U V : Set ℂ} {a₀ b₀ ρ ρ' : ℝ}

/-- `w` changes `F` in both senses near `x`. -/
def Both (F : ℂ → ℝ) (w x : ℂ) : Prop := (∃ᶠ z in 𝓝 x, F z < F (z + w)) ∧ ∃ᶠ z in 𝓝 x, F (z + w) < F z

/-- **Equal at three corners.** The vector `w` changes `A` near `x₀` and `B` near `y₀` in both senses ⟹ the label at the fourth corner is not changed by `w`. -/
theorem lemma1 (hA : Chart A qA kA U a₀ ρ) (hB : Chart B qB kB V b₀ ρ') (cA : Continuous A) (cB : Continuous B) (cC : Continuous C) (μν : μ + ν = 1) (σ0 : σ ≠ 0)
    (nA : ∀ x ∈ U, ¬ IsLocalExtr A x) (nD : ∀ x ∈ U, ∀ y ∈ V, ¬ IsLocalExtr D (x - y)) (RA : ∀ x ∈ U, ¬ LipAt A x) (H : NC A B D C 1 (-1) μ ν σ U V)
    {x₀ y₀ w₀ : ℂ} (hx : x₀ ∈ U) (hx' : x₀ + w₀ ∈ U) (hy : y₀ ∈ V) (hy' : y₀ + w₀ ∈ V) (bA : Both A w₀ x₀) (bB : Both B w₀ y₀) :
    C (μ * x₀ + ν * y₀ + w₀) = C (μ * x₀ + ν * y₀) := by
  by_contra ne
  have μν' : (μ : ℂ) + ν = 1 := by exact_mod_cast μν
  -- all conditions are stable
  have ev : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (x₀, y₀, w₀), p.1 ∈ U ∧ p.1 + p.2.2 ∈ U ∧ p.2.1 ∈ V ∧ p.2.1 + p.2.2 ∈ V ∧ C (μ * p.1 + ν * p.2.1) ≠ C (μ * (p.1 + p.2.2) + ν * (p.2.1 + p.2.2)) := by
    have t1 : Continuous fun p : ℂ × ℂ × ℂ => p.1 := by fun_prop
    have t2 : Continuous fun p : ℂ × ℂ × ℂ => p.1 + p.2.2 := by fun_prop
    have t3 : Continuous fun p : ℂ × ℂ × ℂ => p.2.1 := by fun_prop
    have t4 : Continuous fun p : ℂ × ℂ × ℂ => p.2.1 + p.2.2 := by fun_prop
    have t5 : IsOpen {p : ℂ × ℂ × ℂ | C (μ * p.1 + ν * p.2.1) ≠ C (μ * (p.1 + p.2.2) + ν * (p.2.1 + p.2.2))} := isOpen_ne_fun (cC.comp (by fun_prop)) (cC.comp (by fun_prop))
    filter_upwards [(hA.op.preimage t1).mem_nhds hx, (hA.op.preimage t2).mem_nhds hx', (hB.op.preimage t3).mem_nhds hy, (hB.op.preimage t4).mem_nhds hy',
      t5.mem_nhds (by
        rw [mem_ofPred, show (μ : ℂ) * (x₀ + w₀) + ν * (y₀ + w₀) = μ * x₀ + ν * y₀ + w₀ by linear_combination w₀ * μν']; exact Ne.symm ne)] with p a b c d e using ⟨a, b, c, d, e⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have good : ∀ {x y w : ℂ}, x ∈ ball x₀ δ → y ∈ ball y₀ δ → w ∈ ball w₀ δ → x ∈ U ∧ x + w ∈ U ∧ y ∈ V ∧ y + w ∈ V ∧ C (μ * x + ν * y) ≠ C (μ * (x + w) + ν * (y + w)) := fun {x y w} h1 h2 h3 =>
    hδ (y := (x, y, w)) (by rw [Prod.dist_eq, Prod.dist_eq]; exact max_lt h1 (max_lt h2 h3))
  -- a box of plaques in the ball about `x₀`
  obtain ⟨kx, lx, ix⟩ := hA.inv x₀ hx
  have q0 : Tendsto (fun p : ℝ × ℝ => qA p.1 p.2) (𝓝 (kA x₀, A x₀)) (𝓝 x₀) := hA.cont.tendsto' _ _ ix
  have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (kA x₀, A x₀), |p.1| < 1 := (isOpen_lt (f := fun p : ℝ × ℝ => |p.1|) (by fun_prop) continuous_const).mem_nhds kx
  have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (kA x₀, A x₀), |p.2 - a₀| < ρ := (isOpen_lt (f := fun p : ℝ × ℝ => |p.2 - a₀|) (by fun_prop) continuous_const).mem_nhds lx
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((q0.eventually (ball_mem_nhds x₀ δ0)).and (e1.and e2))
  set I := Ioo (kA x₀ - r) (kA x₀ + r) with hI
  set J := Ioo (A x₀ - r) (A x₀ + r) with hJ
  have pl : ∀ {s c : ℝ}, s ∈ I → c ∈ J → qA s c ∈ ball x₀ δ ∧ |s| < 1 ∧ |c - a₀| < ρ := fun {s c} hs hc => hr (y := (s, c)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩))
  have nr := hA.near cA kx lx (Ioo_mem_nhds (show kA x₀ - r < kA x₀ by linarith) (show kA x₀ < kA x₀ + r by linarith)) (Ioo_mem_nhds (show A x₀ - r < A x₀ by linarith) (show A x₀ < A x₀ + r by linarith))
  rw [ix] at nr
  -- strict signs at four points
  obtain ⟨xp, xp1, xp2, xp3, xp4⟩ := (bA.1.and_eventually nr).exists
  obtain ⟨xn, xn1, xn2, xn3, xn4⟩ := (bA.2.and_eventually nr).exists
  obtain ⟨yp, yp1, yp2⟩ := (bB.1.and_eventually (ball_mem_nhds y₀ δ0)).exists
  obtain ⟨yn, yn1, yn2⟩ := (bB.2.and_eventually (ball_mem_nhds y₀ δ0)).exists
  have evw : ∀ᶠ w in 𝓝 w₀, w ∈ ball w₀ δ ∧ B yp < B (yp + w) ∧ B (yn + w) < B yn := by
    filter_upwards [ball_mem_nhds w₀ δ0, (isOpen_lt continuous_const (cB.comp (by fun_prop : Continuous fun w => yp + w))).mem_nhds yp1,
      (isOpen_lt (cB.comp (by fun_prop : Continuous fun w => yn + w)) continuous_const).mem_nhds yn1] with w a b c using ⟨a, b, c⟩
  obtain ⟨η, η0, hη⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 evw
  set W := closedBall w₀ η with hW
  have w0W : w₀ ∈ W := mem_closedBall_self η0.le
  have cq : ∀ s, Continuous fun c => qA s c := fun s => hA.cont.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have cq' : ∀ c, Continuous fun s => qA s c := fun c => hA.cont.comp (by fun_prop : Continuous fun s : ℝ => (s, c))
  -- (c): no plaque carries both signs
  have one : ∀ w ∈ W, ∀ c ∈ J, ∀ s ∈ I, ∀ s' ∈ I, ¬ (A (qA s c) < A (qA s c + w) ∧ A (qA s' c + w) < A (qA s' c)) := by
    rintro w hw c hc s hs s' hs' ⟨h1, h2⟩
    obtain ⟨w1, w2, w3⟩ := hη hw
    obtain ⟨y, hy1, hy2⟩ := (convex_ball y₀ δ).isPreconnected.intermediate_value (f := fun y => B (y + w) - B y) yn2 yp2 (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    have op : ∀ᶠ c' in 𝓝 c, c' ∈ J ∧ A (qA s c') < A (qA s c' + w) ∧ A (qA s' c' + w) < A (qA s' c') := by
      filter_upwards [isOpen_Ioo.mem_nhds hc, (isOpen_lt (cA.comp (cq s)) (cA.comp ((cq s).add continuous_const))).mem_nhds h1, (isOpen_lt (cA.comp ((cq s').add continuous_const)) (cA.comp (cq s'))).mem_nhds h2] with c' a b d using ⟨a, b, d⟩
    obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.1 op
    have inJ : ∀ c', c - e / 2 ≤ c' → c' ≤ c + e / 2 → c' ∈ J ∧ A (qA s c') < A (qA s c' + w) ∧ A (qA s' c' + w) < A (qA s' c') := fun c' a b => he (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have b1 := inJ (c - e / 2) le_rfl (by linarith)
    have b2 := inJ (c + e / 2) (by linarith) le_rfl
    have hyV := (good (mem_ball_self δ0) hy1 w1)
    obtain ⟨x, xU, hx⟩ := bad_set hA cA hB (hB.inv y hyV.2.2.1).2.1 (pl hs b1.1).2.2 (pl hs b2.1).2.2 (show c - e / 2 < c + e / 2 by linarith) (fun c' hc' => by
      obtain ⟨m1, m2, m3⟩ := inJ c' hc'.1.le hc'.2.le
      obtain ⟨τ, hτ, hτ'⟩ := (convex_Ioo (kA x₀ - r) (kA x₀ + r)).isPreconnected.intermediate_value (f := fun s => A (qA s c' + w) - A (qA s c')) hs' hs
        ((cA.comp ((cq' c').add continuous_const)).sub (cA.comp (cq' c'))).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      obtain ⟨p1, p2, p3⟩ := pl hτ m1
      obtain ⟨g1, g2, g3, g4, g5⟩ := good p1 hy1 w1
      have := bad hA hB cC one_ne_zero (neg_ne_zero.2 one_ne_zero) σ0 (fun x hx y hy => by simpa [sub_eq_add_neg] using nD x hx y hy) H g1 g2 g3 g4 (sub_eq_zero.1 hτ').symm (sub_eq_zero.1 hy2).symm
        (by congr 1; push_cast; ring) g5
      rwa [(hA.lab τ c' p2 p3).1] at this)
    exact RA x xU hx
  -- a plaque with both signs, for different vectors, is straight
  have str : ∀ c ∈ J, (∃ w ∈ W, ∃ s ∈ I, A (qA s c) < A (qA s c + w)) → (∃ w ∈ W, ∃ s ∈ I, A (qA s c + w) < A (qA s c)) → Straight qA I c := by
    rintro c hc ⟨w₁, hw₁, s₁, hs₁, h1⟩ ⟨w₂, hw₂, s₂, hs₂, h2⟩
    have oP : IsOpen {w | ∃ s ∈ I, A (qA s c) < A (qA s c + w)} := by
      have : {w | ∃ s ∈ I, A (qA s c) < A (qA s c + w)} = ⋃ s ∈ I, {w | A (qA s c) < A (qA s c + w)} := by ext; simp
      rw [this]; exact isOpen_biUnion fun s _ => isOpen_lt continuous_const (by fun_prop)
    have oN : IsOpen {w | ∃ s ∈ I, A (qA s c + w) < A (qA s c)} := by
      have : {w | ∃ s ∈ I, A (qA s c + w) < A (qA s c)} = ⋃ s ∈ I, {w | A (qA s c + w) < A (qA s c)} := by ext; simp
      rw [this]; exact isOpen_biUnion fun s _ => isOpen_lt (by fun_prop) continuous_const
    obtain ⟨S, S1, S2, S3, S4, S5⟩ := separate (isCompact_closedBall w₀ η) (convex_closedBall w₀ η) oP oN (fun w hw ⟨s, hs, a⟩ ⟨s', hs', b⟩ => one w hw c hc s hs s' hs' ⟨a, b⟩)
      hw₁ hw₂ ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
    have zero : ∀ w ∈ S, ∀ s ∈ I, A (qA s c + w) = c := fun w hw s hs => by
      obtain ⟨a, b⟩ := S4 w hw
      have h3 : A (qA s c + w) = A (qA s c) := le_antisymm (not_lt.1 fun h => a ⟨s, hs, h⟩) (not_lt.1 fun h => b ⟨s, hs, h⟩)
      rw [h3, (hA.lab s c (pl hs hc).2.1 (pl hs hc).2.2).1]
    have nS : S.Nontrivial := by
      by_contra ns
      rw [not_nontrivial_iff] at ns
      obtain ⟨z, -, hz⟩ := S5 _ Subset.rfl (convex_closedBall w₀ η).isPreconnected hw₁ hw₂
      have w12 : w₁ - w₂ ≠ 0 := fun e => by
        rw [sub_eq_zero] at e; subst e; exact one w₁ hw₁ c hc s₁ hs₁ s₂ hs₂ ⟨h1, h2⟩
      have := (chord (n := Complex.I * (w₁ - w₂)) η0 (mul_ne_zero I_ne_zero w12) (fun x hx => by rw [ns hx hz]) hw₁ hw₂ (fun h => (S4 _ h).1 ⟨s₁, hs₁, h1⟩) (fun h => (S4 _ h).2 ⟨s₂, hs₂, h2⟩) S5).2
      have e : ⟪w₁, Complex.I * (w₁ - w₂)⟫ = ⟪w₂, Complex.I * (w₁ - w₂)⟫ := by
        rw [← sub_eq_zero, ← inner_sub_left]; simp [Complex.inner]; ring
      rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    obtain ⟨z, hz, z', hz', zz⟩ := nS
    refine ⟨z' - z, sub_ne_zero.2 zz.symm, fun s hs s' hs' => ?_⟩
    wlog l : s ≤ s' generalizing s s'
    · have := this s' hs' s hs (le_of_not_ge l)
      rw [← neg_sub, show -(qA s c - qA s' c) = ((-1 : ℝ) : ℂ) * (qA s c - qA s' c) by push_cast; ring, cr_smul, this, mul_zero]
    have sub : Icc s s' ⊆ I := Icc_subset_Ioo hs.1 hs'.2
    refine lemma2 (K := (fun s => qA s c) '' Icc s s') (isCompact_Icc.image (cq' c)) S2 (isPreconnected_Icc.image _ (cq' c).continuousOn) S3 ?_ ⟨s, ⟨le_rfl, l⟩, rfl⟩ ⟨s', ⟨l, le_rfl⟩, rfl⟩ hz hz'
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    have all : ∀ v ∈ (fun s => qA s c) '' Icc s s' + S, v ∈ U ∧ A v = c := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, w, hw, rfl⟩
      exact ⟨(good (pl (sub ht) hc).1 (mem_ball_self δ0) (hη (S1 hw)).1).2.1, zero w hw t (sub ht)⟩
    refine nA v (all v (interior_subset hv)).1 (.inl ?_)
    filter_upwards [mem_interior_iff_mem_nhds.1 hv] with v' hv'
    rw [(all v (interior_subset hv)).2, (all v' hv').2]
  -- the two closed sets of labels
  let Sp : Set ℝ := {c | ∀ w ∈ W, ∀ s ∈ I, A (qA s c) ≤ A (qA s c + w)}
  let Sn : Set ℝ := {c | ∀ w ∈ W, ∀ s ∈ I, A (qA s c + w) ≤ A (qA s c)}
  have cSp : IsClosed Sp := by
    simp only [Sp, ofPred_forall]; exact isClosed_biInter fun w _ => isClosed_biInter fun s _ => isClosed_le (cA.comp (cq s)) (cA.comp ((cq s).add continuous_const))
  have cSn : IsClosed Sn := by
    simp only [Sn, ofPred_forall]; exact isClosed_biInter fun w _ => isClosed_biInter fun s _ => isClosed_le (cA.comp ((cq s).add continuous_const)) (cA.comp (cq s))
  have cov : J ⊆ Sp ∪ Sn := by
    intro c hc
    by_contra h
    simp only [Sp, Sn, mem_union, mem_ofPred_eq, not_or] at h
    push Not at h
    obtain ⟨⟨w, hw, s, hs, h1⟩, w', hw', s', hs', h2⟩ := h
    have op : ∀ᶠ c' in 𝓝 c, Straight qA I c' := by
      filter_upwards [isOpen_Ioo.mem_nhds hc, (isOpen_lt (cA.comp ((cq s).add continuous_const)) (cA.comp (cq s))).mem_nhds h1, (isOpen_lt (cA.comp (cq s')) (cA.comp ((cq s').add continuous_const))).mem_nhds h2] with c' a b d
      exact str c' a ⟨w', hw', s', hs', d⟩ ⟨w, hw, s, hs, b⟩
    have j1 : kA x₀ - r / 2 ∈ I := ⟨by linarith, by linarith⟩
    have j2 : kA x₀ + r / 2 ∈ I := ⟨by linarith, by linarith⟩
    obtain ⟨x, xU, hx⟩ := straight_lip hA cA (pl j1 hc).2.1 (pl j2 hc).2.1 (by linarith) (pl j1 hc).2.2 op fun c' ⟨v, v0, hv⟩ =>
      ⟨v, v0, fun s hs s' hs' => hv s (Icc_subset_Ioo j1.1 j2.2 hs) s' (Icc_subset_Ioo j1.1 j2.2 hs')⟩
    exact RA x xU hx
  have back : ∀ {x}, x ∈ U → qA (kA x) (A x) = x := fun hx => (hA.inv _ hx).2.2
  have ne1 : (J ∩ Sp).Nonempty := ⟨A xp, xp4, (cov xp4).resolve_right fun h => by have := h w₀ w0W _ xp3; rw [back xp2] at this; linarith⟩
  have ne2 : (J ∩ Sn).Nonempty := ⟨A xn, xn4, (cov xn4).resolve_left fun h => by have := h w₀ w0W _ xn3; rw [back xn2] at this; linarith⟩
  obtain ⟨c, hc, c1, c2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ioo (a := A x₀ - r) (b := A x₀ + r)) Sp Sn cSp cSn cov ne1 ne2
  have sI : kA x₀ ∈ I := ⟨by linarith, by linarith⟩
  have con : ∀ w ∈ W, A (qA (kA x₀) c + w) = A (qA (kA x₀) c) := fun w hw => le_antisymm (c2 w hw _ sI) (c1 w hw _ sI)
  refine nA (qA (kA x₀) c + w₀) (good (pl sI hc).1 (mem_ball_self δ0) (mem_ball_self δ0)).2.1 (.inl ?_)
  have t : Tendsto (fun z => z - qA (kA x₀) c) (𝓝 (qA (kA x₀) c + w₀)) (𝓝 w₀) := Continuous.tendsto' (by fun_prop) _ _ (by ring)
  filter_upwards [t (closedBall_mem_nhds w₀ η0)] with z hz
  have := con _ hz
  rw [con w₀ w0W, ← this, add_sub_cancel]
end

#print axioms Gap.ParW617.IsLabel.chart
#print axioms straight_lip
#print axioms bad
#print axioms bad_set
#print axioms lemma1

end Gap.ParW636
