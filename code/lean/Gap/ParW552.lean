import Mathlib
import Gap.ParW551

/-!
# ParW552: limits of ordered families along an ultrafilter

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). A limit family is closed, ordered and covers the plane, and the slope bound passes to the limit; compare Lemma 2.6.

**`ulim 𝒰 Z`**: the limit of a sequence of members: a point is strictly below (above) it if a neighbourhood is strictly below (above) `Z n` for almost all `n` (`bel_iff`, `abv_iff`). It is again a member (`Mem`), with no hypothesis. **`Lim 𝒰 𝓕`**: all limits of sequences `Z n ∈ 𝓕 n`.

**Proved.**
* `ulim_le`, `ulim_on`; `Lim_tot`, `Lim_cov`: the limit family is ordered, and covers what almost all `𝓕 n` cover.
* **`satur`, `Lim_sup`, `Lim_inf`**: the limit family is closed, although nothing is assumed about closedness of `𝓕 n` (countable saturation on the rational boxes).
* `ulim_slope`: chord slopes `≤ lam n → Λ` in boxes of radius `R n → ∞` give slopes `≤ Λ`.
* **`Lim_famS`**: together, `FamS Λ (Lim 𝒰 𝓕)`.

The paper takes a convergent subsequence; an ultrafilter does the same without a topology on members.
**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW520 Gap.ParW521 Gap.ParW522 Gap.ParW550 Gap.ParW551
namespace Gap.ParW552

variable (𝒰 : Ultrafilter ℕ)

/-- `p` has a neighbourhood strictly below `Z n` for almost all `n`. -/
def Bel (Z : ℕ → Mem) (p : ℝ × ℝ) : Prop := ∀ᶠ q in (𝒰 : Filter ℕ) ×ˢ 𝓝 p, (q.2.2 : EReal) < (Z q.1).lo q.2.1
/-- `p` has a neighbourhood strictly above `Z n` for almost all `n`. -/
def Abv (Z : ℕ → Mem) (p : ℝ × ℝ) : Prop := ∀ᶠ q in (𝒰 : Filter ℕ) ×ˢ 𝓝 p, (Z q.1).hi q.2.1 < (q.2.2 : EReal)

/-- The open box with centre `(a, b)` and radius `r`. -/
def Bx (a b r : ℝ) : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo (b - r) (b + r)

lemma Bx_nhds {a b r : ℝ} {p : ℝ × ℝ} (h : p ∈ Bx a b r) : Bx a b r ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds h

/-- Rational boxes form a base. -/
lemma Bx_base {p : ℝ × ℝ} {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 p) : ∃ i : ℚ × ℚ × ℚ, p ∈ Bx i.1 i.2.1 i.2.2 ∧ Bx i.1 i.2.1 i.2.2 ⊆ N := by
  obtain ⟨ε, ε0, H⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨r, r0, r1⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨a, a0, a1⟩ := exists_rat_btwn (show p.1 - r < p.1 by linarith)
  obtain ⟨b, b0, b1⟩ := exists_rat_btwn (show p.2 - r < p.2 by linarith)
  refine ⟨(a, b, r), ⟨⟨by show (a : ℝ) - r < p.1; linarith, by show p.1 < (a : ℝ) + r; linarith⟩, ⟨by show (b : ℝ) - r < p.2; linarith, by show p.2 < (b : ℝ) + r; linarith⟩⟩, fun q hq => H ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  simp only at h1 h2 h3 h4
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {𝒰} {Z W : ℕ → Mem}

lemma Bel_iff {p : ℝ × ℝ} : Bel 𝒰 Z p ↔ ∃ i : ℚ × ℚ × ℚ, p ∈ Bx i.1 i.2.1 i.2.2 ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∀ q ∈ Bx i.1 i.2.1 i.2.2, (q.2 : EReal) < (Z n).lo q.1 := by
  constructor
  · intro h
    obtain ⟨pa, ha, pb, hb, H⟩ := eventually_prod_iff.1 h
    obtain ⟨i, pi, hi⟩ := Bx_base hb
    exact ⟨i, pi, ha.mono fun n hn q hq => H hn (hi hq)⟩
  · rintro ⟨i, pi, h⟩
    exact eventually_prod_iff.2 ⟨_, h, _, Bx_nhds pi, fun hn _ hq => hn _ hq⟩

lemma Abv_iff {p : ℝ × ℝ} : Abv 𝒰 Z p ↔ ∃ i : ℚ × ℚ × ℚ, p ∈ Bx i.1 i.2.1 i.2.2 ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∀ q ∈ Bx i.1 i.2.1 i.2.2, (Z n).hi q.1 < (q.2 : EReal) := by
  constructor
  · intro h
    obtain ⟨pa, ha, pb, hb, H⟩ := eventually_prod_iff.1 h
    obtain ⟨i, pi, hi⟩ := Bx_base hb
    exact ⟨i, pi, ha.mono fun n hn q hq => H hn (hi hq)⟩
  · rintro ⟨i, pi, h⟩
    exact eventually_prod_iff.2 ⟨_, h, _, Bx_nhds pi, fun hn _ hq => hn _ hq⟩

lemma Bel_open : IsOpen {p | Bel 𝒰 Z p} := isOpen_iff_mem_nhds.2 fun p hp => by
  obtain ⟨i, pi, h⟩ := Bel_iff.1 hp
  filter_upwards [Bx_nhds pi] with q hq using Bel_iff.2 ⟨i, hq, h⟩
lemma Abv_open : IsOpen {p | Abv 𝒰 Z p} := isOpen_iff_mem_nhds.2 fun p hp => by
  obtain ⟨i, pi, h⟩ := Abv_iff.1 hp
  filter_upwards [Bx_nhds pi] with q hq using Abv_iff.2 ⟨i, hq, h⟩

lemma Bel_down {x y y' : ℝ} (h : Bel 𝒰 Z (x, y)) (hy : y' ≤ y) : Bel 𝒰 Z (x, y') := by
  have t : Tendsto (fun q : ℕ × ℝ × ℝ => (q.1, (q.2.1, q.2.2 + (y - y')))) ((𝒰 : Filter ℕ) ×ˢ 𝓝 (x, y')) ((𝒰 : Filter ℕ) ×ˢ 𝓝 (x, y)) := by
    refine tendsto_fst.prodMk (Tendsto.comp (g := fun q : ℝ × ℝ => (q.1, q.2 + (y - y'))) (y := 𝓝 (x, y')) ?_ tendsto_snd)
    have : Continuous fun q : ℝ × ℝ => (q.1, q.2 + (y - y')) := by fun_prop
    simpa using this.tendsto (x, y')
  filter_upwards [t.eventually h] with q hq
  exact (EReal.coe_le_coe_iff.2 (by linarith : q.2.2 ≤ q.2.2 + (y - y'))).trans_lt hq
lemma Abv_up {x y y' : ℝ} (h : Abv 𝒰 Z (x, y)) (hy : y ≤ y') : Abv 𝒰 Z (x, y') := by
  have t : Tendsto (fun q : ℕ × ℝ × ℝ => (q.1, (q.2.1, q.2.2 + (y - y')))) ((𝒰 : Filter ℕ) ×ˢ 𝓝 (x, y')) ((𝒰 : Filter ℕ) ×ˢ 𝓝 (x, y)) := by
    refine tendsto_fst.prodMk (Tendsto.comp (g := fun q : ℝ × ℝ => (q.1, q.2 + (y - y'))) (y := 𝓝 (x, y')) ?_ tendsto_snd)
    have : Continuous fun q : ℝ × ℝ => (q.1, q.2 + (y - y')) := by fun_prop
    simpa using this.tendsto (x, y')
  filter_upwards [t.eventually h] with q hq
  exact lt_of_lt_of_le hq (EReal.coe_le_coe_iff.2 (by linarith : q.2.2 + (y - y') ≤ q.2.2))

lemma Bel_at {x y : ℝ} (h : Bel 𝒰 Z (x, y)) : ∀ᶠ n in (𝒰 : Filter ℕ), (y : EReal) < (Z n).lo x := by
  obtain ⟨i, pi, h⟩ := Bel_iff.1 h
  exact h.mono fun n hn => hn _ pi
lemma Abv_at {x y : ℝ} (h : Abv 𝒰 Z (x, y)) : ∀ᶠ n in (𝒰 : Filter ℕ), (Z n).hi x < y := by
  obtain ⟨i, pi, h⟩ := Abv_iff.1 h
  exact h.mono fun n hn => hn _ pi

lemma lt_sup_iff {x y : ℝ} : (y : EReal) < sSup ((fun t : ℝ => (t : EReal)) '' {y | Bel 𝒰 Z (x, y)}) ↔ Bel 𝒰 Z (x, y) := by
  constructor
  · intro h
    obtain ⟨_, ⟨y', h', rfl⟩, k⟩ := lt_sSup_iff.1 h
    exact Bel_down h' (EReal.coe_lt_coe_iff.1 k).le
  · intro h
    have c : Continuous fun t : ℝ => (x, t) := by fun_prop
    obtain ⟨t, ht, k⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds (c.continuousAt.eventually (Bel_open.mem_nhds h)) : ∀ᶠ t in 𝓝[>] y, Bel 𝒰 Z (x, t)).and self_mem_nhdsWithin).exists
    exact (EReal.coe_lt_coe_iff.2 k).trans_le (le_sSup (mem_image_of_mem (fun t : ℝ => (t : EReal)) ht))
lemma inf_lt_iff' {x y : ℝ} : sInf ((fun t : ℝ => (t : EReal)) '' {y | Abv 𝒰 Z (x, y)}) < (y : EReal) ↔ Abv 𝒰 Z (x, y) := by
  constructor
  · intro h
    obtain ⟨_, ⟨y', h', rfl⟩, k⟩ := sInf_lt_iff.1 h
    exact Abv_up h' (EReal.coe_lt_coe_iff.1 k).le
  · intro h
    have c : Continuous fun t : ℝ => (x, t) := by fun_prop
    obtain ⟨t, ht, k⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds (c.continuousAt.eventually (Abv_open.mem_nhds h)) : ∀ᶠ t in 𝓝[<] y, Abv 𝒰 Z (x, t)).and self_mem_nhdsWithin).exists
    exact (sInf_le (mem_image_of_mem (fun t : ℝ => (t : EReal)) ht)).trans_lt (EReal.coe_lt_coe_iff.2 k)

/-- **The limit of a sequence of members** along the ultrafilter. -/
noncomputable def ulim (𝒰 : Ultrafilter ℕ) (Z : ℕ → Mem) : Mem where
  lo x := sSup ((fun t : ℝ => (t : EReal)) '' {y | Bel 𝒰 Z (x, y)})
  hi x := sInf ((fun t : ℝ => (t : EReal)) '' {y | Abv 𝒰 Z (x, y)})
  le x := not_lt.1 fun k => by
    obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 k
    obtain ⟨n, a, b⟩ := ((Bel_at (lt_sup_iff.1 h2)).and (Abv_at (inf_lt_iff'.1 h1))).exists
    exact absurd ((a.trans_le ((Z n).le x)).trans b) (lt_irrefl _)
  lsc x c hc := by
    obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have c' : Continuous fun t : ℝ => (t, y) := by fun_prop
    exact (c'.continuousAt.eventually (Bel_open.mem_nhds (lt_sup_iff.1 h2))).mono fun x' h => h1.trans (lt_sup_iff.2 h)
  usc x c hc := by
    obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have c' : Continuous fun t : ℝ => (t, y) := by fun_prop
    exact (c'.continuousAt.eventually (Abv_open.mem_nhds (inf_lt_iff'.1 h1))).mono fun x' h => (inf_lt_iff'.2 h).trans h2

lemma bel_iff {x y : ℝ} : (y : EReal) < (ulim 𝒰 Z).lo x ↔ Bel 𝒰 Z (x, y) := lt_sup_iff
lemma abv_iff {x y : ℝ} : (ulim 𝒰 Z).hi x < (y : EReal) ↔ Abv 𝒰 Z (x, y) := inf_lt_iff'

lemma le_of_real {a b : EReal} (h : ∀ y : ℝ, (y : EReal) < a → (y : EReal) < b) : a ≤ b := not_lt.1 fun k => by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 k
  exact absurd (h y h2) (not_lt.2 h1.le)
lemma le_of_real' {a b : EReal} (h : ∀ y : ℝ, b < (y : EReal) → a < (y : EReal)) : a ≤ b := not_lt.1 fun k => by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 k
  exact absurd (h y h1) (not_lt.2 h2.le)

lemma ulim_le (h : ∀ᶠ n in (𝒰 : Filter ℕ), Z n ≤ W n) : ulim 𝒰 Z ≤ ulim 𝒰 W := by
  refine ⟨fun x => le_of_real fun y hy => ?_, fun x => le_of_real' fun y hy => ?_⟩
  · rw [bel_iff, Bel_iff] at hy ⊢
    obtain ⟨i, pi, k⟩ := hy
    exact ⟨i, pi, by filter_upwards [k, h] with n a b q hq using (a q hq).trans_le (b.1 _)⟩
  · rw [abv_iff, Abv_iff] at hy ⊢
    obtain ⟨i, pi, k⟩ := hy
    exact ⟨i, pi, by filter_upwards [k, h] with n a b q hq using (b.2 _).trans_lt (a q hq)⟩

/-- A point on `Z n` for almost all `n` is on the limit. -/
lemma ulim_on {x y : ℝ} (h : ∀ᶠ n in (𝒰 : Filter ℕ), (Z n).On x y) : (ulim 𝒰 Z).On x y := by
  refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
  · obtain ⟨n, a, b⟩ := (h.and (Bel_at (bel_iff.1 k))).exists; exact absurd a.1 (not_le.2 b)
  · obtain ⟨n, a, b⟩ := (h.and (Abv_at (abv_iff.1 k))).exists; exact absurd a.2 (not_le.2 b)

/-! ## The limit family -/

/-- **Countable saturation**: `𝒵` a set of sequences of members of `𝓕 n`, ordered by `r`; countably many properties that pass to `r`-larger members. One sequence has all properties that some sequence of `𝒵` has, and none that no sequence of `𝒵` has. -/
lemma satur (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {𝓕 : ℕ → Set Mem} {r : Mem → Mem → Prop} (tot : ∀ n, ∀ Y ∈ 𝓕 n, ∀ Y' ∈ 𝓕 n, r Y Y' ∨ r Y' Y) {ι : Type*} [Countable ι] [Nonempty ι] (P : ι → Mem → Prop)
    (up : ∀ i Y Y', r Y Y' → P i Y → P i Y') {𝒵 : Set (ℕ → Mem)} (h𝒵 : ∀ Z ∈ 𝒵, ∀ n, Z n ∈ 𝓕 n) (ne : 𝒵.Nonempty) :
    ∃ U : ℕ → Mem, (∀ n, U n ∈ 𝓕 n) ∧ ∀ i, ((∃ Z ∈ 𝒵, ∀ᶠ n in (𝒰 : Filter ℕ), P i (Z n)) → ∀ᶠ n in (𝒰 : Filter ℕ), P i (U n)) ∧ ((∀ Z ∈ 𝒵, ∀ᶠ n in (𝒰 : Filter ℕ), ¬ P i (Z n)) → ∀ᶠ n in (𝒰 : Filter ℕ), ¬ P i (U n)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  let I : Set ℕ := {k | ∃ Z ∈ 𝒵, ∀ᶠ n in (𝒰 : Filter ℕ), P (f k) (Z n)}
  have step : ∀ k : ℕ, ∃ Z ∈ 𝒵, ∀ j < k, j ∈ I → ∀ᶠ n in (𝒰 : Filter ℕ), P (f j) (Z n) := fun k => by
    induction k with
    | zero => obtain ⟨Z, hZ⟩ := ne; exact ⟨Z, hZ, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨Z, hZ, H⟩ := ih
      by_cases hk : k ∈ I
      swap; · exact ⟨Z, hZ, fun j hj hI => H j (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun e => hk (e ▸ hI)) hI⟩
      obtain ⟨Z', hZ', H'⟩ := hk
      have dich : ∀ᶠ n in (𝒰 : Filter ℕ), r (Z n) (Z' n) ∨ r (Z' n) (Z n) := Eventually.of_forall fun n => tot n (Z n) (h𝒵 Z hZ n) (Z' n) (h𝒵 Z' hZ' n)
      rcases Ultrafilter.eventually_or.1 dich with l | l
      · refine ⟨Z', hZ', fun j hj hI => ?_⟩
        rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with e | e
        · rw [e]; exact H'
        · filter_upwards [H j e hI, l] with n a b using up _ _ _ b a
      · refine ⟨Z, hZ, fun j hj hI => ?_⟩
        rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with e | e
        · rw [e]; filter_upwards [H', l] with n a b using up _ _ _ b a
        · exact H j e hI
  choose W hW HW using fun k => step (k + 1)
  classical
  let E : ℕ → ℕ → Prop := fun n k => ∀ j ≤ k, (j ∈ I → P (f j) (W k n)) ∧ (j ∉ I → ¬ P (f j) (W k n))
  have hE : ∀ k, ∀ᶠ n in (𝒰 : Filter ℕ), E n k := fun k => by
    refine (Set.finite_Iic k).eventually_all.2 fun j hj => ?_
    by_cases hI : j ∈ I
    · filter_upwards [HW k j (Nat.lt_succ_iff.2 hj) hI] with n a using ⟨fun _ => a, fun q => absurd hI q⟩
    · have : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ P (f j) (W k n) := Ultrafilter.eventually_not.2 fun q => hI ⟨W k, hW k, q⟩
      filter_upwards [this] with n a using ⟨fun q => absurd q hI, fun _ => a⟩
  refine ⟨fun n => W (Nat.findGreatest (E n) n) n, fun n => h𝒵 _ (hW _) n, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := hf i
  have big : ∀ᶠ n in (𝒰 : Filter ℕ), j ≤ Nat.findGreatest (E n) n ∧ E n (Nat.findGreatest (E n) n) := by
    filter_upwards [hE j, h𝒰 (eventually_ge_atTop j)] with n a b
    exact ⟨Nat.le_findGreatest b a, Nat.findGreatest_spec b a⟩
  constructor
  · intro hI; filter_upwards [big] with n hn using (hn.2 j hn.1).1 hI
  · intro hI
    have : j ∉ I := by
      rintro ⟨Z, hZ, q⟩
      obtain ⟨n, a, b⟩ := (q.and (hI Z hZ)).exists; exact b a
    filter_upwards [big] with n hn using (hn.2 j hn.1).2 this

/-- All limits of sequences of members of `𝓕 n`. -/
def Lim (𝒰 : Ultrafilter ℕ) (𝓕 : ℕ → Set Mem) : Set Mem := {Y | ∃ Z : ℕ → Mem, (∀ n, Z n ∈ 𝓕 n) ∧ ulim 𝒰 Z = Y}

variable {𝓕 : ℕ → Set Mem}

lemma Lim_tot (tot : ∀ n, ∀ Y ∈ 𝓕 n, ∀ Y' ∈ 𝓕 n, Y ≤ Y' ∨ Y' ≤ Y) : ∀ Y ∈ Lim 𝒰 𝓕, ∀ Y' ∈ Lim 𝒰 𝓕, Y ≤ Y' ∨ Y' ≤ Y := by
  rintro _ ⟨Z, hZ, rfl⟩ _ ⟨W, hW, rfl⟩
  exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => tot n _ (hZ n) _ (hW n))).imp ulim_le ulim_le

lemma Lim_cov (ne : ∀ n, (𝓕 n).Nonempty) (cov : ∀ x y : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), ∃ Y ∈ 𝓕 n, Y.On x y) (x y : ℝ) : ∃ Y ∈ Lim 𝒰 𝓕, Y.On x y := by
  have : ∀ n, ∃ Y ∈ 𝓕 n, (∃ Y ∈ 𝓕 n, Y.On x y) → Y.On x y := fun n => by
    by_cases h : ∃ Y ∈ 𝓕 n, Y.On x y
    · obtain ⟨Y, hY, o⟩ := h; exact ⟨Y, hY, fun _ => o⟩
    · obtain ⟨Y, hY⟩ := ne n; exact ⟨Y, hY, fun k => absurd k h⟩
  choose Z hZ H using this
  exact ⟨_, ⟨Z, hZ, rfl⟩, ulim_on ((cov x y).mono H)⟩

/-- Properties of a member with respect to the rational boxes. -/
def Pb (i : (ℚ × ℚ × ℚ) × Bool) (Y : Mem) : Prop := if i.2 then ∀ q ∈ Bx i.1.1 i.1.2.1 i.1.2.2, (q.2 : EReal) < Y.lo q.1 else ¬ ∀ q ∈ Bx i.1.1 i.1.2.1 i.1.2.2, Y.hi q.1 < (q.2 : EReal)
def Pa (i : (ℚ × ℚ × ℚ) × Bool) (Y : Mem) : Prop := if i.2 then ∀ q ∈ Bx i.1.1 i.1.2.1 i.1.2.2, Y.hi q.1 < (q.2 : EReal) else ¬ ∀ q ∈ Bx i.1.1 i.1.2.1 i.1.2.2, (q.2 : EReal) < Y.lo q.1

lemma Lim_sup (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (tot : ∀ n, ∀ Y ∈ 𝓕 n, ∀ Y' ∈ 𝓕 n, Y ≤ Y' ∨ Y' ≤ Y) (S : Set Mem) (hS : S ⊆ Lim 𝒰 𝓕) (ne : S.Nonempty) :
    ∃ U ∈ Lim 𝒰 𝓕, (∀ Y ∈ S, Y ≤ U) ∧ ∀ x y : ℝ, (y : EReal) < U.lo x → ∃ Y ∈ S, (y : EReal) < Y.lo x := by
  let 𝒵 : Set (ℕ → Mem) := {Z | (∀ n, Z n ∈ 𝓕 n) ∧ ulim 𝒰 Z ∈ S}
  have rep : ∀ Y ∈ S, ∃ Z ∈ 𝒵, ulim 𝒰 Z = Y := fun Y hY => by
    obtain ⟨Z, hZ, e⟩ := hS hY; exact ⟨Z, ⟨hZ, e ▸ hY⟩, e⟩
  obtain ⟨U, hU, H⟩ := satur h𝒰 (r := fun Y Y' => Y ≤ Y') tot Pb (fun i Y Y' l => by
      unfold Pb; split_ifs
      · exact fun h q hq => (h q hq).trans_le (l.1 _)
      · exact fun h k => h fun q hq => (l.2 _).trans_lt (k q hq)) (𝒵 := 𝒵) (fun Z hZ => hZ.1) (by obtain ⟨Y, hY⟩ := ne; obtain ⟨Z, hZ, -⟩ := rep Y hY; exact ⟨Z, hZ⟩)
  refine ⟨_, ⟨U, hU, rfl⟩, fun Y hY => ?_, fun x y hy => ?_⟩
  · obtain ⟨Z, hZ, rfl⟩ := rep Y hY
    refine ⟨fun x => le_of_real fun y hy => ?_, fun x => le_of_real' fun y hy => ?_⟩
    · rw [bel_iff, Bel_iff] at hy ⊢
      obtain ⟨i, pi, k⟩ := hy
      have := (H (i, true)).1 ⟨Z, hZ, by simpa [Pb] using k⟩
      exact ⟨i, pi, by simpa [Pb] using this⟩
    · rw [abv_iff, Abv_iff] at hy ⊢
      obtain ⟨i, pi, k⟩ := hy
      refine ⟨i, pi, ?_⟩
      by_contra c
      have c' := Ultrafilter.eventually_not.2 c
      have := (H (i, false)).1 ⟨Z, hZ, by simpa only [Pb, Bool.false_eq_true, if_false] using c'⟩
      obtain ⟨n, a, b⟩ := (this.and k).exists
      simp only [Pb, Bool.false_eq_true, if_false] at a
      exact a b
  · obtain ⟨i, pi, k⟩ := Bel_iff.1 (bel_iff.1 hy)
    by_contra c
    push Not at c
    have := (H (i, true)).2 fun Z hZ => Ultrafilter.eventually_not.2 fun q => absurd (bel_iff.2 (Bel_iff.2 ⟨i, pi, by simpa [Pb] using q⟩)) (not_lt.2 (c _ hZ.2))
    obtain ⟨n, a, b⟩ := (this.and k).exists
    simp only [Pb, if_true] at a
    exact a b

lemma Lim_inf (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (tot : ∀ n, ∀ Y ∈ 𝓕 n, ∀ Y' ∈ 𝓕 n, Y ≤ Y' ∨ Y' ≤ Y) (S : Set Mem) (hS : S ⊆ Lim 𝒰 𝓕) (ne : S.Nonempty) :
    ∃ U ∈ Lim 𝒰 𝓕, (∀ Y ∈ S, U ≤ Y) ∧ ∀ x y : ℝ, U.hi x < (y : EReal) → ∃ Y ∈ S, Y.hi x < (y : EReal) := by
  let 𝒵 : Set (ℕ → Mem) := {Z | (∀ n, Z n ∈ 𝓕 n) ∧ ulim 𝒰 Z ∈ S}
  have rep : ∀ Y ∈ S, ∃ Z ∈ 𝒵, ulim 𝒰 Z = Y := fun Y hY => by
    obtain ⟨Z, hZ, e⟩ := hS hY; exact ⟨Z, ⟨hZ, e ▸ hY⟩, e⟩
  obtain ⟨U, hU, H⟩ := satur h𝒰 (r := fun Y Y' => Y' ≤ Y) (fun n Y hY Y' hY' => (tot n Y hY Y' hY').symm) Pa (fun i Y Y' l => by
      unfold Pa; split_ifs
      · exact fun h q hq => (l.2 _).trans_lt (h q hq)
      · exact fun h k => h fun q hq => (k q hq).trans_le (l.1 _)) (𝒵 := 𝒵) (fun Z hZ => hZ.1) (by obtain ⟨Y, hY⟩ := ne; obtain ⟨Z, hZ, -⟩ := rep Y hY; exact ⟨Z, hZ⟩)
  refine ⟨_, ⟨U, hU, rfl⟩, fun Y hY => ?_, fun x y hy => ?_⟩
  · obtain ⟨Z, hZ, rfl⟩ := rep Y hY
    refine ⟨fun x => le_of_real fun y hy => ?_, fun x => le_of_real' fun y hy => ?_⟩
    · rw [bel_iff, Bel_iff] at hy ⊢
      obtain ⟨i, pi, k⟩ := hy
      refine ⟨i, pi, ?_⟩
      by_contra c
      have c' := Ultrafilter.eventually_not.2 c
      have := (H (i, false)).1 ⟨Z, hZ, by simpa only [Pa, Bool.false_eq_true, if_false] using c'⟩
      obtain ⟨n, a, b⟩ := (this.and k).exists
      simp only [Pa, Bool.false_eq_true, if_false] at a
      exact a b
    · rw [abv_iff, Abv_iff] at hy ⊢
      obtain ⟨i, pi, k⟩ := hy
      have := (H (i, true)).1 ⟨Z, hZ, by simpa [Pa] using k⟩
      exact ⟨i, pi, by simpa [Pa] using this⟩
  · obtain ⟨i, pi, k⟩ := Abv_iff.1 (abv_iff.1 hy)
    by_contra c
    push Not at c
    have := (H (i, true)).2 fun Z hZ => Ultrafilter.eventually_not.2 fun q => absurd (abv_iff.2 (Abv_iff.2 ⟨i, pi, by simpa [Pa] using q⟩)) (not_lt.2 (c _ hZ.2))
    obtain ⟨n, a, b⟩ := (this.and k).exists
    simp only [Pa, if_true] at a
    exact a b

/-! ## Slopes in the limit -/

/-- Chord slopes `≤ Λ` in the box of radius `R` about `0`. -/
def SlopeB (Λ R : ℝ) (Y : Mem) : Prop := ∀ x x' y y' : ℝ, x < x' → |x| ≤ R → |x'| ≤ R → |y| ≤ R → |y'| ≤ R → Y.lo x ≤ y → (y' : EReal) ≤ Y.hi x' → y' - y ≤ Λ * (x' - x)

lemma near_lo {x y y₁ η : ℝ} (h : (ulim 𝒰 Z).lo x ≤ y) (hy : y < y₁) (η0 : 0 < η) : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ q ∈ Bx x y₁ η, (Z n).lo q.1 ≤ (q.2 : EReal) := by
  have k : ¬ Bel 𝒰 Z (x, y₁) := fun k => absurd (bel_iff.2 k) (not_lt.2 (h.trans (EReal.coe_le_coe_iff.2 hy.le)))
  have m : (x, y₁) ∈ Bx x y₁ η := ⟨⟨by show x - η < x; linarith, by show x < x + η; linarith⟩, by show y₁ - η < y₁; linarith, by show y₁ < y₁ + η; linarith⟩
  have := Ultrafilter.eventually_not.2 (fun q : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ q ∈ Bx x y₁ η, (q.2 : EReal) < (Z n).lo q.1 => k (eventually_prod_iff.2 ⟨_, q, _, Bx_nhds m, fun hn _ hq => hn _ hq⟩))
  exact this.mono fun n hn => by push Not at hn; exact hn
lemma near_hi {x y y₁ η : ℝ} (h : (y : EReal) ≤ (ulim 𝒰 Z).hi x) (hy : y₁ < y) (η0 : 0 < η) : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ q ∈ Bx x y₁ η, (q.2 : EReal) ≤ (Z n).hi q.1 := by
  have k : ¬ Abv 𝒰 Z (x, y₁) := fun k => absurd (abv_iff.2 k) (not_lt.2 ((EReal.coe_le_coe_iff.2 hy.le).trans h))
  have m : (x, y₁) ∈ Bx x y₁ η := ⟨⟨by show x - η < x; linarith, by show x < x + η; linarith⟩, by show y₁ - η < y₁; linarith, by show y₁ < y₁ + η; linarith⟩
  have := Ultrafilter.eventually_not.2 (fun q : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ q ∈ Bx x y₁ η, (Z n).hi q.1 < (q.2 : EReal) => k (eventually_prod_iff.2 ⟨_, q, _, Bx_nhds m, fun hn _ hq => hn _ hq⟩))
  exact this.mono fun n hn => by push Not at hn; exact hn

theorem ulim_slope {Λ : ℝ} {lam R : ℕ → ℝ} (hl : Tendsto lam (𝒰 : Filter ℕ) (𝓝 Λ)) (hR : Tendsto R (𝒰 : Filter ℕ) atTop) (h : ∀ᶠ n in (𝒰 : Filter ℕ), SlopeB (lam n) (R n) (Z n)) : Slope Λ (ulim 𝒰 Z) := by
  intro x x' xx y y' a b
  by_contra k
  push Not at k
  set g := y' - y - Λ * (x' - x) with hg
  set D := x' - x with hD
  have g0 : 0 < g := by linarith
  have D0 : 0 < D := by linarith
  have L0 := abs_nonneg Λ
  set η := min (min (D / 4) 1) (g / (4 * (4 + 2 * |Λ|))) with hη
  have η0 : 0 < η := lt_min (lt_min (by linarith) one_pos) (by positivity)
  have η1 : η ≤ D / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have η2 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have η3 : η * (4 + 2 * |Λ|) ≤ g / 4 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (min (D / 4) 1) (g / (4 * (4 + 2 * |Λ|)))); linarith
  have el : ∀ᶠ n in (𝒰 : Filter ℕ), |lam n - Λ| < g / (4 * D) := by
    have := (Metric.tendsto_nhds.1 hl) (g / (4 * D)) (by positivity); simpa [Real.dist_eq] using this
  obtain ⟨n, ⟨p, hp, lp⟩, ⟨q, hq, lq⟩, sl, l1, R1⟩ := ((near_lo a (show y < y + η by linarith) η0).and ((near_hi b (show y' - η < y' by linarith) η0).and (h.and (el.and (hR.eventually_ge_atTop (|x| + |x'| + |y| + |y'| + 2)))))).exists
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
  have ax := abs_le.1 (le_refl |x|); have ax' := abs_le.1 (le_refl |x'|); have ay := abs_le.1 (le_refl |y|); have ay' := abs_le.1 (le_refl |y'|)
  have bx := abs_nonneg x; have bx' := abs_nonneg x'; have bY := abs_nonneg y; have bY' := abs_nonneg y'
  have := sl p.1 q.1 p.2 q.2 (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) lp lq
  have w1 : 0 ≤ q.1 - p.1 := by linarith
  have w2 : q.1 - p.1 ≤ 2 * D := by linarith
  have e1 : (lam n - Λ) * (q.1 - p.1) ≤ g / 2 := by
    calc (lam n - Λ) * (q.1 - p.1) ≤ |lam n - Λ| * (q.1 - p.1) := mul_le_mul_of_nonneg_right (le_abs_self _) w1
      _ ≤ g / (4 * D) * (2 * D) := mul_le_mul l1.le w2 w1 (by positivity)
      _ = g / 2 := by field_simp; ring
  have e2 : Λ * (q.1 - p.1 - D) ≤ |Λ| * (2 * η) := by
    calc Λ * (q.1 - p.1 - D) ≤ |Λ * (q.1 - p.1 - D)| := le_abs_self _
      _ = |Λ| * |q.1 - p.1 - D| := abs_mul _ _
      _ ≤ |Λ| * (2 * η) := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) L0
  nlinarith

/-- **The limit family**: ordered families that cover larger and larger parts of the plane, with chord slopes at most `lam n → Λ` in boxes of radius `R n → ∞`, have a closed ordered covering limit family with chord slopes `≤ Λ`. -/
theorem Lim_famS (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (tot : ∀ n, ∀ Y ∈ 𝓕 n, ∀ Y' ∈ 𝓕 n, Y ≤ Y' ∨ Y' ≤ Y) (ne : ∀ n, (𝓕 n).Nonempty) (cov : ∀ x y : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), ∃ Y ∈ 𝓕 n, Y.On x y)
    {Λ : ℝ} {lam R : ℕ → ℝ} (hl : Tendsto lam (𝒰 : Filter ℕ) (𝓝 Λ)) (hR : Tendsto R (𝒰 : Filter ℕ) atTop) (h : ∀ n, ∀ Y ∈ 𝓕 n, SlopeB (lam n) (R n) Y) : FamS Λ (Lim 𝒰 𝓕) :=
  ⟨Lim_tot tot, Lim_cov ne cov, Lim_sup h𝒰 tot, Lim_inf h𝒰 tot, by rintro _ ⟨Z, hZ, rfl⟩; exact ulim_slope hl hR (Eventually.of_forall fun n => h n _ (hZ n))⟩

#print axioms Lim_famS
end Gap.ParW552
