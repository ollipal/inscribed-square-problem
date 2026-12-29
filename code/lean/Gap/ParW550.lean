import Mathlib
import Gap.ParW523

/-!
# ParW550: robust squares, and families whose chords have slope at most `Λ`

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

`Rob` (ParW520) is about four points at one height. The corners of a square have four heights, so a second notion is defined here.

**`RobSq Y`**: a stable zero of the four sides at the corners of a square, on a compact set of squares of positive size. `RobSq.square`: it is a square. `RobSq.near`: quadruples of members near `Y` have a square of positive size, so the property "no square" excludes robust squares in all limits. `sq_of_cell`: a triangular cell with four unknowns gives one.

**`FamS Λ F`**: closed, ordered, covering, and all chords of members have slope `≤ Λ` (`Slope`). Vertical pieces downwards are allowed. (M) is not assumed.
*The form of `Slope`*: `y` on or ABOVE `Y` at `x`, `y'` on or BELOW `Y` at `x' > x` give `y' - y ≤ Λ (x' - x)`. For real fibres this is the bound for chords; it also excludes a finite value to the right of the value `-∞`, as for limits of graphs with this bound.

**Proved.** `FamS.fam`: the slope bound gives (M), so `Fam F`. `cross_line`: a member from above to below a line meets it. `curve`: a member between two of its points is a continuous curve with the parameter `u = (Λ + 1) x - y`. `separate`: two points without a common member are separated strictly by a member (uses (1.1)).

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473 Gap.ParW520 Gap.ParW521 Gap.ParW522 Gap.ParW523
namespace Gap.ParW550

/-! ## Robust squares -/

/-- The corners of the square with first corner `(z₀, z₁)` and first side `(z₂, z₃)`, counterclockwise. -/
def Sq (z : Fin 4 → ℝ) : Fin 4 → ℝ × ℝ := ![(z 0, z 1), (z 0 + z 2, z 1 + z 3), (z 0 + z 2 - z 3, z 1 + z 3 + z 2), (z 0 - z 3, z 1 + z 2)]

lemma Sq_cont (j : Fin 4) : Continuous fun z => Sq z j := by
  fin_cases j
  · show Continuous fun z : Fin 4 → ℝ => (z 0, z 1); fun_prop
  · show Continuous fun z : Fin 4 → ℝ => (z 0 + z 2, z 1 + z 3); fun_prop
  · show Continuous fun z : Fin 4 → ℝ => (z 0 + z 2 - z 3, z 1 + z 3 + z 2); fun_prop
  · show Continuous fun z : Fin 4 → ℝ => (z 0 - z 3, z 1 + z 2); fun_prop

/-- The four sides at the four corners. -/
def Psi (s : Fin 4 → ℝ × ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ := fun j => s j (Sq z j)

lemma Psi_cont {s : Fin 4 → ℝ × ℝ → ℝ} (h : ∀ j, Continuous (s j)) : Continuous (Psi s) := continuous_pi fun j => (h j).comp (Sq_cont j)

/-- **A robust square** with corner `j` on `Y j`: a stable zero of the four sides on a compact set of squares of positive size. -/
def RobSq (Y : Fin 4 → Mem) : Prop :=
  ∃ s : Fin 4 → ℝ × ℝ → ℝ, (∀ j, IsSide (Y j) (s j)) ∧ ∃ K : Set (Fin 4 → ℝ), IsCompact K ∧ (∀ z ∈ K, ¬ (z 2 = 0 ∧ z 3 = 0)) ∧
    ∃ ε > 0, ∀ G : (Fin 4 → ℝ) → (Fin 4 → ℝ), ContinuousOn G K → (∀ z ∈ K, ∀ i, |G z i - Psi s z i| ≤ ε) → ∃ z ∈ K, G z = 0

/-- **Stability**: all quadruples of members near the given ones have a square of positive size. -/
theorem RobSq.near {Y : Fin 4 → Mem} (h : RobSq Y) {ι : Type*} {l : Filter ι} {Z : ι → Fin 4 → Mem}
    (up : ∀ j x (y : ℝ), (Y j).hi x < y → ∀ᶠ p in l ×ˢ 𝓝 (x, y), (Z p.1 j).hi p.2.1 < p.2.2)
    (dn : ∀ j x (y : ℝ), (y : EReal) < (Y j).lo x → ∀ᶠ p in l ×ˢ 𝓝 (x, y), (p.2.2 : EReal) < (Z p.1 j).lo p.2.1) :
    ∀ᶠ n in l, ∃ z : Fin 4 → ℝ, (∀ j, (Z n j).On (Sq z j).1 (Sq z j).2) ∧ ¬ (z 2 = 0 ∧ z 3 = 0) := by
  obtain ⟨s, hs, K, cK, ne, ε, ε0, H⟩ := h
  have key : ∀ j, ∀ᶠ n in l, ∀ p ∈ (fun z => Sq z j) '' K, (ε / 2 ≤ s j p → (Z n j).hi p.1 < p.2) ∧ (s j p ≤ -(ε / 2) → (p.2 : EReal) < (Z n j).lo p.1) := fun j => by
    have cp : IsCompact ((fun z => Sq z j) '' K) := cK.image (Sq_cont j)
    have e1 : ∀ᶠ n in l, ∀ p ∈ (fun z => Sq z j) '' K ∩ {p | ε / 2 ≤ s j p}, (Z n j).hi p.1 < p.2 :=
      ev_compact (cp.inter_right (isClosed_le continuous_const (hs j).cont)) fun p hp => up j p.1 p.2 (((hs j).pos _ _).1 (lt_of_lt_of_le (by positivity) hp.2))
    have e2 : ∀ᶠ n in l, ∀ p ∈ (fun z => Sq z j) '' K ∩ {p | s j p ≤ -(ε / 2)}, (p.2 : EReal) < (Z n j).lo p.1 :=
      ev_compact (cp.inter_right (isClosed_le (hs j).cont continuous_const)) fun p hp => dn j p.1 p.2 (((hs j).neg _ _).1 (lt_of_le_of_lt hp.2 (by linarith)))
    filter_upwards [e1, e2] with n h1 h2 p hp
    exact ⟨fun h => h1 p ⟨hp, h⟩, fun h => h2 p ⟨hp, h⟩⟩
  filter_upwards [eventually_all.2 key] with n hn
  choose t ht using fun j => (Z n j).side
  let r : Fin 4 → ℝ × ℝ → ℝ := fun j p => max (s j p - ε / 2) (min (s j p + ε / 2) (t j p))
  have cr : ∀ j, Continuous (r j) := fun j => ((hs j).cont.sub continuous_const).max (((hs j).cont.add continuous_const).min (ht j).cont)
  obtain ⟨z, hz, ez⟩ := H (Psi r) (Psi_cont cr).continuousOn fun z hz j => by
    show |r j (Sq z j) - s j (Sq z j)| ≤ ε
    have a : s j (Sq z j) - ε / 2 ≤ r j (Sq z j) := le_max_left _ _
    have b : r j (Sq z j) ≤ s j (Sq z j) + ε / 2 := max_le (by linarith) (min_le_left _ _)
    rw [abs_le]; constructor <;> linarith
  refine ⟨z, fun j => ((ht j).zero _ _).1 ?_, ne z hz⟩
  have e : r j (Sq z j) = 0 := congrFun ez j
  show t j (Sq z j) = 0
  obtain ⟨n1, n2⟩ := hn j (Sq z j) (mem_image_of_mem _ hz)
  have q1 : ε / 2 ≤ s j (Sq z j) → 0 < t j (Sq z j) := fun h => ((ht j).pos _ _).2 (n1 h)
  have q2 : s j (Sq z j) ≤ -(ε / 2) → t j (Sq z j) < 0 := fun h => ((ht j).neg _ _).2 (n2 h)
  have m1 : min (s j (Sq z j) + ε / 2) (t j (Sq z j)) ≤ 0 := e ▸ le_max_right _ _
  have m2 : s j (Sq z j) - ε / 2 ≤ 0 := e ▸ le_max_left _ _
  rcases lt_trichotomy (t j (Sq z j)) 0 with h | h | h
  · exfalso
    have : s j (Sq z j) < ε / 2 := not_le.1 fun k => by linarith [q1 k]
    have : r j (Sq z j) < 0 := max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) h)
    linarith
  · exact h
  · exfalso
    have : -(ε / 2) < s j (Sq z j) := not_le.1 fun k => by linarith [q2 k]
    have : 0 < min (s j (Sq z j) + ε / 2) (t j (Sq z j)) := lt_min (by linarith) h
    linarith

/-- A robust square is a square. -/
theorem RobSq.square {Y : Fin 4 → Mem} (h : RobSq Y) : ∃ z : Fin 4 → ℝ, (∀ j, (Y j).On (Sq z j).1 (Sq z j).2) ∧ ¬ (z 2 = 0 ∧ z 3 = 0) := by
  obtain ⟨s, hs, K, cK, ne, ε, ε0, H⟩ := h
  obtain ⟨z, hz, ez⟩ := H (Psi s) (Psi_cont fun j => (hs j).cont).continuousOn (fun z _ i => by simp [ε0.le])
  exact ⟨z, fun j => ((hs j).zero _ _).1 (congrFun ez j), ne z hz⟩

/-- A triangular cell gives a robust square. -/
theorem sq_of_cell {Y : Fin 4 → Mem} {s : Fin 4 → ℝ × ℝ → ℝ} (hs : ∀ j, IsSide (Y j) (s j)) {h : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (ch : Continuous h) {T : Fin 4 → ℝ} (hT : ∀ i, T i = 1 ∨ T i = -1)
    (σ : Equiv.Perm (Fin 4)) (cell : TCell (fun x i => T i * Psi s (h x) (σ i)) (fun _ => 0)) (ne : ∀ x ∈ Q 4, ¬ (h x 2 = 0 ∧ h x 3 = 0)) : RobSq Y := by
  have Tne : ∀ i, T i ≠ 0 := fun i => by rcases hT i with h | h <;> rw [h] <;> norm_num
  have Tab : ∀ i, |T i| = 1 := fun i => by rcases hT i with h | h <;> rw [h] <;> norm_num
  obtain ⟨ε, ε0, op⟩ := tcell_near cell
  refine ⟨s, hs, h '' Q 4, isCompact_Icc.image ch, ?_, ε, ε0, fun G cG hG => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ne x hx
  obtain ⟨x, hx, ex⟩ := tcell_zero (op (fun x i => T i * G (h x) (σ i)) (continuousOn_pi.2 fun i => continuousOn_const.mul ((continuous_apply (σ i)).comp_continuousOn (cG.comp ch.continuousOn (mapsTo_image _ _)))) (fun x hx i => by
    rw [← mul_sub, abs_mul, Tab, one_mul]; exact hG _ (mem_image_of_mem _ hx) (σ i)))
  refine ⟨h x, mem_image_of_mem _ hx, funext fun i => ?_⟩
  have := (mul_eq_zero.1 (congrFun ex (σ.symm i))).resolve_left (Tne _)
  simpa using this

/-! ## Families with chord slopes at most `Λ` -/

/-- **All chords of `Y` have slope `≤ Λ`** (as for a limit of graphs: `y` on or above `Y` at `x`, `y'` on or below `Y` at `x' > x`). -/
def Slope (Λ : ℝ) (Y : Mem) : Prop := ∀ x x' : ℝ, x < x' → ∀ y y' : ℝ, Y.lo x ≤ y → (y' : EReal) ≤ Y.hi x' → y' - y ≤ Λ * (x' - x)

/-- A closed ordered covering family with chord slopes `≤ Λ`. -/
structure FamS (Λ : ℝ) (F : Set Mem) : Prop where
  tot : ∀ Y ∈ F, ∀ Z ∈ F, Y ≤ Z ∨ Z ≤ Y
  cov : ∀ x y : ℝ, ∃ Y ∈ F, Y.On x y
  sup : ∀ S ⊆ F, S.Nonempty → ∃ U ∈ F, (∀ Y ∈ S, Y ≤ U) ∧ ∀ x y : ℝ, (y : EReal) < U.lo x → ∃ Y ∈ S, (y : EReal) < Y.lo x
  inf : ∀ S ⊆ F, S.Nonempty → ∃ U ∈ F, (∀ Y ∈ S, U ≤ Y) ∧ ∀ x y : ℝ, U.hi x < y → ∃ Y ∈ S, Y.hi x < y
  slope : ∀ Y ∈ F, Slope Λ Y

variable {Λ β : ℝ} {F : Set Mem} {Y : Mem}

/-- The slope bound gives (M). -/
theorem FamS.fam (h : FamS Λ F) : Fam F := ⟨h.tot, h.cov, h.sup, h.inf, fun L M LM => by
  have a := abs_nonneg Λ
  have b := le_abs_self Λ
  have key : ∀ d d' : ℝ, 0 < d → d ≤ d' → M - L ≤ Λ * d → (M - L) / (|Λ| + 1) ≤ d' := fun d d' d0 dd k => by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right b d0.le, mul_nonneg a (sub_nonneg.2 dd)]
  exact ⟨(M - L) / (|Λ| + 1), div_pos (by linarith) (by linarith), fun Y hY p m q pm mq =>
    ⟨fun h1 h2 _ => key (m - p) _ (by linarith) (by linarith) (h.slope Y hY p m pm L M h1 h2), fun _ h2 h3 => key (q - m) _ (by linarith) (by linarith) (h.slope Y hY m q mq L M h2 h3)⟩⟩⟩

/-- **Crossing a line**: on or above it at `z`, on or below it at `z' ≥ z`: a common point between. -/
lemma cross_line (Y : Mem) {z z' μ v : ℝ} (zz : z ≤ z') (h1 : ((μ * z + v : ℝ) : EReal) ≤ Y.hi z) (h2 : Y.lo z' ≤ ((μ * z' + v : ℝ) : EReal)) : ∃ x ∈ Icc z z', Y.On x (μ * x + v) := by
  have cm : Continuous fun x : ℝ => (x, μ * x + v) := by fun_prop
  have o1 : IsOpen {x : ℝ | Y.hi x < ((μ * x + v : ℝ) : EReal)} := Y.open_above.preimage cm
  have o2 : IsOpen {x : ℝ | ((μ * x + v : ℝ) : EReal) < Y.lo x} := Y.open_below.preimage cm
  have cA : IsCompact (Icc z z' ∩ {x | ((μ * x + v : ℝ) : EReal) ≤ Y.hi x}) := isCompact_Icc.inter_right (by
    have e : {x : ℝ | ((μ * x + v : ℝ) : EReal) ≤ Y.hi x} = {x : ℝ | Y.hi x < ((μ * x + v : ℝ) : EReal)}ᶜ := by ext x; simp
    rw [e]; exact o1.isClosed_compl)
  obtain ⟨x, hx, mx⟩ := cA.exists_isGreatest ⟨z, ⟨le_rfl, zz⟩, h1⟩
  refine ⟨x, hx.1, not_lt.1 fun k => ?_, hx.2⟩
  rcases hx.1.2.eq_or_lt with e | e
  · rw [e] at k; exact absurd k (not_lt.2 h2)
  · obtain ⟨x', k', hx'⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds (o2.mem_nhds k) : ∀ᶠ x' in 𝓝[>] x, x' ∈ {x : ℝ | ((μ * x + v : ℝ) : EReal) < Y.lo x}).and (Ioo_mem_nhdsGT e)).exists
    have := mx ⟨⟨hx.1.1.trans hx'.1.le, hx'.2.le⟩, (show ((μ * x' + v : ℝ) : EReal) < Y.lo x' from k').le.trans (Y.le x')⟩
    linarith [hx'.1]

/-- Points of `Y`, ordered by `u = (Λ + 1) x - y`: `x` is nondecreasing and 1-Lipschitz in `u`. -/
lemma par_mono (sl : Slope Λ Y) {x x' u u' : ℝ} (o : Y.On x ((Λ + 1) * x - u)) (o' : Y.On x' ((Λ + 1) * x' - u')) (uu : u ≤ u') : x ≤ x' ∧ x' - x ≤ u' - u := by
  rcases lt_trichotomy x x' with j | j | j
  · have := sl x x' j _ _ o.1 o'.2
    exact ⟨j.le, by linarith⟩
  · exact ⟨j.le, by linarith⟩
  · have := sl x' x j _ _ o'.1 o.2
    exfalso; linarith

/-- **Parametrisation** of a member between two of its points. -/
theorem curve (sl : Slope Λ Y) {x₁ x₂ u₁ u₂ : ℝ} (o₁ : Y.On x₁ ((Λ + 1) * x₁ - u₁)) (o₂ : Y.On x₂ ((Λ + 1) * x₂ - u₂)) (uu : u₁ ≤ u₂) :
    ∃ X : ℝ → ℝ, Continuous X ∧ X u₁ = x₁ ∧ X u₂ = x₂ ∧ ∀ u ∈ Icc u₁ u₂, Y.On (X u) ((Λ + 1) * X u - u) := by
  have xx := (par_mono sl o₁ o₂ uu).1
  have ex : ∀ u, ∃ x, u ∈ Icc u₁ u₂ → Y.On x ((Λ + 1) * x - u) := fun u => by
    by_cases hu : u ∈ Icc u₁ u₂
    · obtain ⟨x, -, o⟩ := cross_line Y (μ := Λ + 1) (v := -u) xx ((EReal.coe_le_coe_iff.2 (by linarith [hu.1])).trans o₁.2) (o₂.1.trans (EReal.coe_le_coe_iff.2 (by linarith [hu.2])))
      exact ⟨x, fun _ => by simpa [sub_eq_add_neg] using o⟩
    · exact ⟨0, fun j => absurd j hu⟩
  choose X hX using ex
  have cX : ContinuousOn X (Icc u₁ u₂) := (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu u' hu' => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total u u' with j | j
    · have := par_mono sl (hX u hu) (hX u' hu') j
      rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this.2
    · have := par_mono sl (hX u' hu') (hX u hu) j
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this.2).continuousOn
  have hc : ∀ u, max u₁ (min u₂ u) ∈ Icc u₁ u₂ := fun u => ⟨le_max_left _ _, max_le uu (min_le_left _ _)⟩
  have ec : ∀ u ∈ Icc u₁ u₂, max u₁ (min u₂ u) = u := fun u hu => by rw [min_eq_right hu.2, max_eq_right hu.1]
  have m1 : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, uu⟩
  have m2 : u₂ ∈ Icc u₁ u₂ := ⟨uu, le_rfl⟩
  refine ⟨fun u => X (max u₁ (min u₂ u)), cX.comp_continuous (by fun_prop) hc, ?_, ?_, fun u hu => ?_⟩
  · show X (max u₁ (min u₂ u₁)) = x₁
    rw [ec _ m1]; exact le_antisymm (par_mono sl (hX _ m1) o₁ le_rfl).1 (par_mono sl o₁ (hX _ m1) le_rfl).1
  · show X (max u₁ (min u₂ u₂)) = x₂
    rw [ec _ m2]; exact le_antisymm (par_mono sl (hX _ m2) o₂ le_rfl).1 (par_mono sl o₂ (hX _ m2) le_rfl).1
  · show Y.On (X (max u₁ (min u₂ u))) ((Λ + 1) * X (max u₁ (min u₂ u)) - u)
    rw [ec u hu]; exact hX u hu

/-- The diagonal shift of a point of `Y` is strictly above, and strictly below. -/
lemma shift_above (sl : Slope Λ Y) {x y δ : ℝ} (o : Y.On x y) (δ0 : 0 < δ) : Y.hi (x + δ) < ((y + δ * (Λ + 1) : ℝ) : EReal) := not_le.1 fun k => by
  have := sl x (x + δ) (by linarith) _ _ o.1 k; linarith
lemma shift_below (sl : Slope Λ Y) {x y δ : ℝ} (o : Y.On x y) (δ0 : 0 < δ) : ((y - δ * (Λ + 1) : ℝ) : EReal) < Y.lo (x - δ) := not_le.1 fun k => by
  have := sl (x - δ) x (by linarith) _ _ k o.2; linarith

/-- **Two points without a common member are separated by a member**, strictly on both sides. -/
theorem separate (h : Fam F) (x₁ y₁ x₂ y₂ : ℝ) : (∃ V ∈ F, V.On x₁ y₁ ∧ V.On x₂ y₂) ∨ (∃ V ∈ F, V.hi x₁ < y₁ ∧ (y₂ : EReal) < V.lo x₂) ∨ ∃ V ∈ F, (y₁ : EReal) < V.lo x₁ ∧ V.hi x₂ < y₂ := by
  -- the ordered case
  have key : ∀ x₁ y₁ x₂ y₂ : ℝ, (¬ ∃ V ∈ F, V.On x₁ y₁ ∧ V.On x₂ y₂) → ∀ V₁ ∈ F, ∀ V₂ ∈ F, V₁.On x₁ y₁ → V₂.On x₂ y₂ → V₁ ≤ V₂ → ∃ V ∈ F, (y₁ : EReal) < V.lo x₁ ∧ V.hi x₂ < y₂ := by
    intro x₁ y₁ x₂ y₂ no V₁ h₁ V₂ h₂ o₁ o₂ le
    obtain ⟨T, hT, up, cl⟩ := h.sup {V ∈ F | V.On x₁ y₁} (fun V hV => hV.1) ⟨V₁, h₁, o₁⟩
    have oT : T.On x₁ y₁ := ⟨not_lt.1 fun k => by
      obtain ⟨V, hV, j⟩ := cl _ _ k
      exact absurd hV.2.1 (not_le.2 j), o₁.2.trans ((up V₁ ⟨h₁, o₁⟩).2 _)⟩
    have TV : T ≤ V₂ := (h.tot T hT V₂ h₂).resolve_right fun k => no ⟨V₂, h₂, ⟨(k.1 _).trans oT.1, o₁.2.trans (le.2 _)⟩, o₂⟩
    have lt : T.hi x₂ < y₂ := not_le.1 fun k => no ⟨T, hT, oT, (TV.1 _).trans o₂.1, k⟩
    obtain ⟨V, hV, TV', k⟩ := h.above hT lt
    exact ⟨V, hV, not_le.1 fun j => absurd (up V ⟨hV, j, oT.2.trans (TV'.le.2 _)⟩) (not_le_of_gt TV'), k⟩
  by_cases no : ∃ V ∈ F, V.On x₁ y₁ ∧ V.On x₂ y₂
  · exact Or.inl no
  obtain ⟨V₁, h₁, o₁⟩ := h.cov x₁ y₁
  obtain ⟨V₂, h₂, o₂⟩ := h.cov x₂ y₂
  rcases h.tot V₁ h₁ V₂ h₂ with j | j
  · exact Or.inr (Or.inr (key _ _ _ _ no V₁ h₁ V₂ h₂ o₁ o₂ j))
  · obtain ⟨V, hV, a, b⟩ := key _ _ _ _ (fun ⟨V, hV, a, b⟩ => no ⟨V, hV, b, a⟩) V₂ h₂ V₁ h₁ o₂ o₁ j
    exact Or.inr (Or.inl ⟨V, hV, b, a⟩)

#print axioms RobSq.near
#print axioms sq_of_cell
#print axioms curve
#print axioms separate
end Gap.ParW550
