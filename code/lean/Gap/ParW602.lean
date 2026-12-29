import Mathlib
import Gap.ParW554
import Gap.ParW601


/-!
# ParW602: a family with chord slopes bounded on one side and no robust square consists of parallel lines

Paper: "Foliations of the plane without stable squares", Section 10, theorem `parallel`; compare Theorem B (b). `flat_boxes` (ParW554) gives the first flat box.

**`parallel`.** `F`: a set of members (limit graphs, `Mem`) with `FamS Λ F`: totally ordered, covering the plane, closed under suprema and infima, all chords of slope `≤ Λ`. `NoSq F`: no robust square with its corners on four members. Then either there is `m ≤ Λ` such that every member is a line of slope `m`, or every member is a vertical line; in both cases the only other members are the improper ones `≡ ∞` and `≡ -∞`.

* No lower bound for the slopes, no Lipschitz or Hölder modulus, no line in `F` is assumed. `flat` (ParW551) needs a line of the largest slope in `F`.
* `sys`: in the coordinates `t` along the slope `m`, `s` across, the side functions of the members form a `Sys`; `m` is the supremum of the chord slopes. `boxes`: the flat boxes there. Then `rigid` (ParW601).
* `vert`: if no member has points over two abscissae, the members are vertical lines or improper.

**Relation to the paper.** Theorem B (b) is about continuous functions with one Lipschitz constant; here vertical pieces are allowed and the slopes are bounded on one side only. "Robust" (ParW550) takes the place of "stable". Theorem A, about foliations of any connected open set, is not in Lean.
**Assumed:** nothing beyond `FamS Λ F` and `NoSq F`. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW520 Gap.ParW522 Gap.ParW550 Gap.ParW551 Gap.ParW561 Gap.ParW565
namespace Gap.ParW602

variable {F : Set Mem} {Y Z : Mem} {Λ m : ℝ}

/-- `Y` is the vertical line over `x₀`. -/
def IsVert (Y : Mem) (x₀ : ℝ) : Prop := (∀ x < x₀, Y.lo x = ⊤ ∧ Y.hi x = ⊤) ∧ (Y.lo x₀ = ⊥ ∧ Y.hi x₀ = ⊤) ∧ ∀ x > x₀, Y.lo x = ⊥ ∧ Y.hi x = ⊥

/-- The two improper members. -/
def Improper (Y : Mem) : Prop := (∀ x, Y.lo x = ⊤ ∧ Y.hi x = ⊤) ∨ ∀ x, Y.lo x = ⊥ ∧ Y.hi x = ⊥

/-! ## Members with few points -/

/-- No point over `x`: the value is `±∞`. -/
lemma none {x : ℝ} (h : ∀ y : ℝ, ¬ Y.On x y) : (Y.lo x = ⊤ ∧ Y.hi x = ⊤) ∨ (Y.lo x = ⊥ ∧ Y.hi x = ⊥) := by
  have le := Y.le x
  by_cases h1 : Y.lo x = ⊤
  · left; exact ⟨h1, top_le_iff.1 (h1 ▸ le)⟩
  by_cases h2 : Y.hi x = ⊥
  · right; exact ⟨le_bot_iff.1 (h2 ▸ le), h2⟩
  exfalso
  by_cases h3 : Y.lo x = ⊥
  · by_cases h4 : Y.hi x = ⊤
    · exact h 0 ⟨by rw [h3]; exact bot_le, by rw [h4]; exact le_top⟩
    · exact h (Y.hi x).toReal ⟨by rw [h3]; exact bot_le, (EReal.coe_toReal h4 h2).le⟩
  · exact h (Y.lo x).toReal ⟨(EReal.coe_toReal h1 h3).ge, by rw [EReal.coe_toReal h1 h3]; exact le⟩

lemma no_up (sl : Slope Λ Y) {x x' : ℝ} (xx : x < x') (h : Y.lo x = ⊥) {y : ℝ} (hy : (y : EReal) ≤ Y.hi x') : False := by
  have := sl x x' xx (y - Λ * (x' - x) - 1) y (by rw [h]; exact bot_le) hy
  linarith

lemma no_dn (sl : Slope Λ Y) {x x' : ℝ} (xx : x < x') (h : Y.hi x' = ⊤) {y : ℝ} (hy : Y.lo x ≤ y) : False := by
  have := sl x x' xx y (y + Λ * (x' - x) + 1) hy (by rw [h]; exact le_top)
  linarith

/-- A member with points over at most one abscissa is a vertical line or improper. -/
theorem vert (sl : Slope Λ Y) (h : ∀ x x' y y' : ℝ, Y.On x y → Y.On x' y' → x = x') : (∃ x₀, IsVert Y x₀) ∨ Improper Y := by
  by_cases ex : ∃ x₀ y₀ : ℝ, Y.On x₀ y₀
  · obtain ⟨x₀, y₀, o⟩ := ex
    left
    have L : ∀ x < x₀, Y.lo x = ⊤ ∧ Y.hi x = ⊤ := fun x hx => (none fun y hy => hx.ne (h _ _ _ _ hy o)).resolve_right fun k => no_up sl hx k.1 o.2
    have R : ∀ x > x₀, Y.lo x = ⊥ ∧ Y.hi x = ⊥ := fun x hx => (none fun y hy => hx.ne' (h _ _ _ _ hy o)).resolve_left fun k => no_dn sl hx k.2 o.1
    refine ⟨x₀, L, ⟨?_, ?_⟩, R⟩
    · by_contra k
      have := Y.lsc x₀ ⊥ (bot_lt_iff_ne_bot.2 k)
      obtain ⟨x, hx, h2⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi x₀))).exists
      rw [(R x h2).1] at hx; exact lt_irrefl _ hx
    · by_contra k
      have := Y.usc x₀ ⊤ (lt_top_iff_ne_top.2 k)
      obtain ⟨x, hx, h2⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio x₀))).exists
      rw [(L x h2).2] at hx; exact lt_irrefl _ hx
  · right
    push Not at ex
    have N := fun x => none (ex x)
    by_contra k
    unfold Improper at k; push Not at k
    obtain ⟨⟨a, ha⟩, b, hb⟩ := k
    have ha : Y.lo a = ⊥ ∧ Y.hi a = ⊥ := (N a).resolve_left fun q => ha q.1 q.2
    have hb : Y.lo b = ⊤ ∧ Y.hi b = ⊤ := (N b).resolve_right fun q => hb q.1 q.2
    -- the set of abscissae with value `⊤` is open and closed
    have o1 : IsOpen {x | Y.lo x = ⊤} := by
      have : {x | Y.lo x = ⊤} = Y.lo ⁻¹' Ioi ⊥ := by
        ext x; rcases N x with q | q <;> simp [q.1]
      rw [this]; exact Y.lsc.isOpen_preimage ⊥
    have o2 : IsOpen {x | Y.lo x = ⊤}ᶜ := by
      have : {x | Y.lo x = ⊤}ᶜ = Y.hi ⁻¹' Iio ⊤ := by
        ext x; rcases N x with q | q <;> simp [q.1, q.2]
      rw [this]; exact Y.usc.isOpen_preimage ⊤
    have : {x | Y.lo x = ⊤} = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.1 o2, o1⟩ ⟨b, hb.1⟩
    have := this.ge (mem_univ a)
    rw [mem_setOf_eq, ha.1] at this
    exact bot_ne_top this

/-- A member that contains all points of a line of the largest slope is this line. -/
lemma line (sl : Slope m Y) {β : ℝ} (h : ∀ x, Y.On x (m * x + β)) : IsLine Y m β := fun x => by
  constructor
  · refine le_antisymm (h x).1 (EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_)
    have := sl x (x + 1) (by linarith) y _ hy.le (h (x + 1)).2
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · refine le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 fun y hy => ?_) (h x).2
    have := sl (x - 1) x (by linarith) _ y (h (x - 1)).1 hy.le
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- The slope bound for chords between points gives `Slope`. -/
lemma sharper (sl : Slope Λ Y) (h : ∀ x x' y y' : ℝ, x < x' → Y.On x y → Y.On x' y' → y' - y ≤ m * (x' - x)) : Slope m Y := fun x x' xx y y' h1 h2 => by
  have a1 : Y.lo x ≠ ⊥ := fun k => no_up sl xx k h2
  have a2 : Y.lo x ≠ ⊤ := fun k => by rw [k] at h1; exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
  have b1 : Y.hi x' ≠ ⊤ := fun k => no_dn sl xx k h1
  have b2 : Y.hi x' ≠ ⊥ := fun k => by rw [k] at h2; exact absurd h2 (not_le.2 (EReal.bot_lt_coe _))
  have e1 := EReal.coe_toReal a2 a1
  have e2 := EReal.coe_toReal b1 b2
  have := h x x' _ _ xx ⟨e1.ge, by rw [e1]; exact Y.le x⟩ ⟨by rw [e2]; exact Y.le x', e2.le⟩
  rw [← e1, EReal.coe_le_coe_iff] at h1
  rw [← e2, EReal.coe_le_coe_iff] at h2
  linarith

/-! ## The turned coordinates -/

/-- `t` along the slope `m`, `s` across. -/
def T (m : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - m * p.2, m * p.1 + p.2)

/-- The same map for squares. -/
def M (m : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 0 - m * z 1, m * z 0 + z 1, z 2 - m * z 3, m * z 2 + z 3]

lemma T_sq (z : Fin 4 → ℝ) (j : Fin 4) : T m (Sq z j) = Sq (M m z) j := by
  fin_cases j <;> simp [T, Sq, M] <;> constructor <;> ring

lemma M_cont : Continuous (M m) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · show Continuous fun z : Fin 4 → ℝ => z 0 - m * z 1; fun_prop
  · show Continuous fun z : Fin 4 → ℝ => m * z 0 + z 1; fun_prop
  · show Continuous fun z : Fin 4 → ℝ => z 2 - m * z 3; fun_prop
  · show Continuous fun z : Fin 4 → ℝ => m * z 2 + z 3; fun_prop

lemma T_cont : Continuous (T m) := by unfold T; fun_prop

/-- The side functions of the members in the turned coordinates. -/
def Si (m : ℝ) (F : Set Mem) : Set (ℝ × ℝ → ℝ) := {σ | ∃ Y ∈ F, ∃ s, IsSide Y s ∧ σ = s ∘ T m}

theorem sys (h : FamS m F) (ns : NoSq F) : Sys (max m 0) (Si m F) where
  K0 := le_max_right _ _
  cont := by rintro _ ⟨Y, hY, s, hs, rfl⟩; exact hs.cont.comp T_cont
  up := by
    rintro _ ⟨Y, hY, s, hs, rfl⟩ p v h0 h2 h1
    have lo : Y.lo (T m p).1 ≤ ((T m p).2 : ℝ) := not_lt.1 fun k => by have := (hs.neg (T m p).1 (T m p).2).2 k; exact absurd h0 (not_le.2 this)
    have mv : m * v.2 ≤ max m 0 * v.2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le
    refine (hs.pos (T m (p + v)).1 (T m (p + v)).2).2 (not_le.1 fun k => ?_)
    have := h.slope Y hY (T m p).1 (T m (p + v)).1 (by simp only [T, Prod.fst_add, Prod.snd_add]; linarith) _ _ lo k
    simp only [T, Prod.fst_add, Prod.snd_add] at this
    nlinarith [mul_pos h2 (show 0 < 1 + m ^ 2 by positivity)]
  cov p := by
    obtain ⟨Y, hY, o⟩ := h.cov (T m p).1 (T m p).2
    obtain ⟨s, hs⟩ := Y.side
    exact ⟨_, ⟨Y, hY, s, hs, rfl⟩, (hs.zero _ _).2 o⟩
  sep p q := by
    rcases separate h.fam (T m p).1 (T m p).2 (T m q).1 (T m q).2 with ⟨V, hV, a, b⟩ | ⟨V, hV, a, b⟩ | ⟨V, hV, a, b⟩ <;> obtain ⟨s, hs⟩ := V.side
    · exact Or.inl ⟨_, ⟨V, hV, s, hs, rfl⟩, (hs.zero _ _).2 a, (hs.zero _ _).2 b⟩
    · exact Or.inr (Or.inr ⟨_, ⟨V, hV, s, hs, rfl⟩, (hs.pos _ _).2 a, (hs.neg _ _).2 b⟩)
    · exact Or.inr (Or.inl ⟨_, ⟨V, hV, s, hs, rfl⟩, (hs.neg _ _).2 a, (hs.pos _ _).2 b⟩)
  tot := by
    rintro _ ⟨Y, hY, s, hs, rfl⟩ _ ⟨Z, hZ, r, hr, rfl⟩
    have key : ∀ {Y Z : Mem} {s r : ℝ × ℝ → ℝ}, IsSide Y s → IsSide Z r → Y ≤ Z → ∀ p, (0 < r (T m p) → 0 < s (T m p)) ∧ (s (T m p) < 0 → r (T m p) < 0) := fun hs hr le p =>
      ⟨fun k => (hs.pos _ _).2 ((le.2 _).trans_lt ((hr.pos (T m p).1 (T m p).2).1 k)), fun k => (hr.neg _ _).2 (((hs.neg (T m p).1 (T m p).2).1 k).trans_le (le.1 _))⟩
    rcases h.tot Y hY Z hZ with le | le
    · exact Or.inl (key hs hr le)
    · exact Or.inr (key hr hs le)
  nosq := by
    intro σ hσ g cg τ hτ π cell ne
    choose Y hY s hs e using hσ
    refine ns Y hY (sq_of_cell hs (h := M m ∘ g) (M_cont.comp cg) hτ π ?_ fun x hx (k : M m (g x) 2 = 0 ∧ M m (g x) 3 = 0) => ne x hx ?_)
    · convert cell using 3 with x i
      rw [e, ParW550.Psi, Function.comp, Function.comp, T_sq]
    · obtain ⟨k1, k2⟩ := k
      have k1 : g x 2 - m * g x 3 = 0 := k1
      have k2 : m * g x 2 + g x 3 = 0 := k2
      have : (1 + m ^ 2) * g x 3 = 0 := by linear_combination k2 - m * k1
      have z3 : g x 3 = 0 := (mul_eq_zero.1 this).resolve_left (by positivity)
      exact ⟨by rw [z3] at k1; linarith, z3⟩

/-- The flat boxes in the turned coordinates. -/
theorem boxes (B : ∀ ε > 0, ∃ x₀ y₀ R : ℝ, 0 < R ∧ ∀ Y ∈ F, ∀ x y x' y' : ℝ, Y.On x y → Y.On x' y' → |x - x₀| ≤ R → |y - y₀| ≤ R → |x' - x₀| ≤ R → |y' - y₀| ≤ R → |(y - m * x) - (y' - m * x')| ≤ ε * R) :
    ∀ ε > 0, ∃ c : ℝ × ℝ, ∃ R : ℝ, 0 < R ∧ BoxFlat (Si m F) c R ε := fun ε ε0 => by
  have m0 := abs_nonneg m
  have κ0 : 0 < 1 + m ^ 2 := by positivity
  obtain ⟨x₀, y₀, R, R0, h⟩ := B (ε / (1 + |m|)) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = R / (1 + |m|) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have rR : (1 + |m|) * r = R := by rw [hr]; field_simp
  refine ⟨((x₀ + m * y₀) / (1 + m ^ 2), (y₀ - m * x₀) / (1 + m ^ 2)), r, r0, ?_⟩
  rintro _ ⟨Y, hY, s, hs, rfl⟩ p q hp hq p1 p2 q1 q2
  have near : ∀ p : ℝ × ℝ, |p.1 - (x₀ + m * y₀) / (1 + m ^ 2)| ≤ r → |p.2 - (y₀ - m * x₀) / (1 + m ^ 2)| ≤ r → |(T m p).1 - x₀| ≤ R ∧ |(T m p).2 - y₀| ≤ R := fun p h1 h2 => by
    have e1 : (T m p).1 - x₀ = (p.1 - (x₀ + m * y₀) / (1 + m ^ 2)) - m * (p.2 - (y₀ - m * x₀) / (1 + m ^ 2)) := by simp only [T]; field_simp; ring
    have e2 : (T m p).2 - y₀ = m * (p.1 - (x₀ + m * y₀) / (1 + m ^ 2)) + (p.2 - (y₀ - m * x₀) / (1 + m ^ 2)) := by simp only [T]; field_simp; ring
    have i1 := mul_le_mul_of_nonneg_left h1 m0
    have i2 := mul_le_mul_of_nonneg_left h2 m0
    rw [← abs_mul] at i1 i2
    rw [e1, e2]
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  obtain ⟨a1, a2⟩ := near p p1 p2
  obtain ⟨b1, b2⟩ := near q q1 q2
  have := h Y hY _ _ _ _ ((hs.zero (T m p).1 (T m p).2).1 hp) ((hs.zero (T m q).1 (T m q).2).1 hq) a1 a2 b1 b2
  rw [show ((T m p).2 - m * (T m p).1) - ((T m q).2 - m * (T m q).1) = (1 + m ^ 2) * (p.2 - q.2) by simp only [T]; ring, abs_mul, abs_of_pos κ0, div_mul_eq_mul_div, mul_div_assoc, ← hr] at this
  nlinarith [mul_nonneg (sq_nonneg m) (abs_nonneg (p.2 - q.2))]

/-! ## The theorem -/

/-- **Rigidity in the plane.** A closed ordered covering family whose chords all have slope `≤ Λ` and which has no robust square consists of parallel lines, all of one slope or all vertical; the only other members are the two improper ones `≡ ∞`, `≡ -∞`. -/
theorem parallel (h : FamS Λ F) (ns : NoSq F) : (∃ m, m ≤ Λ ∧ ∀ Y ∈ F, (∃ β, IsLine Y m β) ∨ Improper Y) ∨ ∀ Y ∈ F, (∃ x₀, IsVert Y x₀) ∨ Improper Y := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {a | ∃ Y ∈ F, ∃ x x' y y' : ℝ, x < x' ∧ Y.On x y ∧ Y.On x' y' ∧ a = (y' - y) / (x' - x)} := ⟨_, rfl⟩
  rcases S.eq_empty_or_nonempty with e | ne
  · right
    intro Y hY
    have key : ∀ x x' y y' : ℝ, Y.On x y → Y.On x' y' → ¬ x < x' := fun x x' y y' o o' lt => by
      have : (y' - y) / (x' - x) ∈ S := by rw [hS]; exact ⟨Y, hY, x, x', y, y', lt, o, o', rfl⟩
      rw [e] at this; exact this
    exact vert (h.slope Y hY) fun x x' y y' o o' => le_antisymm (not_lt.1 (key _ _ _ _ o' o)) (not_lt.1 (key _ _ _ _ o o'))
  · left
    have up : ∀ a ∈ S, a ≤ Λ := fun a ha => by
      rw [hS] at ha
      obtain ⟨Y, hY, x, x', y, y', lt, o, o', rfl⟩ := ha
      rw [div_le_iff₀ (by linarith)]
      exact h.slope Y hY x x' lt _ _ o.1 o'.2
    have bd : BddAbove S := ⟨Λ, up⟩
    obtain ⟨m, hm⟩ : ∃ m, m = sSup S := ⟨_, rfl⟩
    have H : FamS m F := ⟨h.tot, h.cov, h.sup, h.inf, fun Y hY => sharper (h.slope Y hY) fun x x' y y' lt o o' => by
      rw [← div_le_iff₀ (by linarith), hm]
      exact le_csSup bd (by rw [hS]; exact ⟨Y, hY, x, x', y, y', lt, o, o', rfl⟩)⟩
    have B := ParW554.flat_boxes H ns fun δ δ0 => by
      obtain ⟨a, ha, lt⟩ := exists_lt_of_lt_csSup ne (show sSup S - δ < sSup S by linarith)
      rw [hS] at ha
      obtain ⟨Y, hY, x, x', y, y', xx, o, o', rfl⟩ := ha
      rw [← hm, lt_div_iff₀ (by linarith)] at lt
      exact ⟨Y, hY, x, x', y, y', xx, o, o', lt⟩
    have R := ParW601.rigid (sys H ns) (boxes B)
    have κ0 : 0 < 1 + m ^ 2 := by positivity
    refine ⟨m, hm ▸ csSup_le ne up, fun Y hY => ?_⟩
    by_cases ex : ∃ x y : ℝ, Y.On x y
    · obtain ⟨x, y, o⟩ := ex
      left
      obtain ⟨s, hs⟩ := Y.side
      refine ⟨y - m * x, line (H.slope Y hY) fun x' => ?_⟩
      have back : ∀ x y : ℝ, T m ((x + m * y) / (1 + m ^ 2), (y - m * x) / (1 + m ^ 2)) = (x, y) := fun x y => by
        ext <;> simp only [T] <;> field_simp <;> ring
      have z := R _ ⟨Y, hY, s, hs, rfl⟩ ((x + m * y) / (1 + m ^ 2)) ((y - m * x) / (1 + m ^ 2)) ((x' + m * (m * x' + (y - m * x))) / (1 + m ^ 2)) (by rw [Function.comp, back]; exact (hs.zero x y).2 o)
      rw [show (y - m * x) / (1 + m ^ 2) = ((m * x' + (y - m * x)) - m * x') / (1 + m ^ 2) by ring, Function.comp, back] at z
      exact (hs.zero _ _).1 z
    · right
      push Not at ex
      exact (vert (H.slope Y hY) fun x x' y y' o _ => absurd o (ex x y)).resolve_left fun ⟨x₀, v⟩ => ex x₀ 0 ⟨by rw [v.2.1.1]; exact bot_le, by rw [v.2.1.2]; exact le_top⟩

#print axioms sys
#print axioms parallel
end Gap.ParW602
