import Mathlib
import Gap.ParW568


/-!
# ParW600: the oscillation of the slopes decays from scale to scale

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Compare Lemma 4.3.

* `range`: slopes lie in `[-η, 0]`. `L p u j k`: the lattice point `p + (j + i k) u`; `small`: the alternating sums of slopes over one length are `≤ 96 ω²` on all its unit and diagonal squares (`eq_all`, ParW568).
* `one`: slopes at `p` and `p + u` over one length differ by at most `3 ω / 16 + 96000 ω²` (`decay`, ParW560). `refine`: a slope over one length is nearly a slope over every much smaller length, so different lengths can be compared.
* **`half`**: in the disc that is smaller by the factor `200` the oscillation is at most `ω / 2`, if `ω ≤ 1 / 2000000`.
* **`unif`**: for every `ε > 0` there is ONE scale at which the slopes near each point of the disc of radius `R / 2` vary by at most `ε`.

So the members are differentiable with continuous slope; this is not stated, only `unif` is used.
**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW561 Gap.ParW562 Gap.ParW563 Gap.ParW566 Gap.ParW567 Gap.ParW568 Gap.ParW560
namespace Gap.ParW600

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ' : ℝ × ℝ → ℝ} {c z p q u : ℝ × ℝ} {η R R₁ U w m ω ρ δ a b : ℝ} {f : ℝ → ℝ}

lemma InD.mono {p : ℝ × ℝ} {R' : ℝ} (h : InD c R p) (R0 : 0 ≤ R) (hR : R ≤ R') : InD c R' p := h.near R0 (u := 0) (by simp) (by simp) (by linarith)

lemma InD.box (h : InD c R p) (R0 : 0 ≤ R) : |p.1 - c.1| ≤ R ∧ |p.2 - c.2| ≤ R := by
  unfold InD at h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.2 - c.2)]) R0, abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 - c.1)]) R0⟩

lemma _root_.Gap.ParW567.Gra.mono {R' w' : ℝ} (G : Gra 𝒮 c R η w) (R0 : 0 ≤ R') (hR : R' ≤ R) (hw : w' ≤ w) : Gra 𝒮 c R' η w' := fun p hp σ hσ h => by
  obtain ⟨f, g⟩ := G p (InD.mono hp R0 hR) σ hσ h
  exact ⟨f, g.mono hw⟩

lemma _root_.Gap.ParW567.Osc.mono {R' w' : ℝ} (O : Osc 𝒮 c R w m ω) (R0 : 0 ≤ R') (hR : R' ≤ R) (hw : w' ≤ w) : Osc 𝒮 c R' w' m ω := fun p hp σ hσ ρ a h1 h2 => O p (InD.mono hp R0 hR) σ hσ ρ a h1 (h2.trans hw)

/-- Slopes lie in `[-η, 0]`. -/
lemma range (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (η1 : 16 * (K + 1) * η ≤ 1) (η0 : 0 < η) (hp : InD c R p) (hσ : σ ∈ 𝒮) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w) (v : Val σ p ρ a) : -η ≤ a ∧ a ≤ 0 := by
  have K0 := H.K0
  obtain ⟨f, g⟩ := G p hp σ hσ v.1
  have s := abs_le.1 (g.sl ρ0 ρ1 v)
  refine ⟨s.1, not_lt.1 fun j => ?_⟩
  have aρ : 0 < a * ρ := mul_pos j ρ0
  have k : K * a < 1 := by nlinarith [mul_le_mul_of_nonneg_left s.2 K0]
  have := H.up' hσ (p := p) (q := (p.1 + ρ, p.2 + a * ρ)) v.1.ge (by simp only []; linarith) (by simp only []; nlinarith)
  linarith [v.2.2]

/-- Every point of the disc has a slope. -/
lemma exv (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (η1 : η ≤ 1) (hp : InD c R p) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w) : ∃ a, ∃ σ ∈ 𝒮, Val σ p ρ a := by
  obtain ⟨σ, hσ, h⟩ := H.cov p
  obtain ⟨f, g⟩ := G p hp σ hσ h
  exact ⟨_, σ, hσ, g.ex η1 ρ0 ρ1⟩

/-! ## The lattice -/

/-- The point `p + (j + i k) u`. -/
def L (p u : ℝ × ℝ) (j k : ℤ) : ℝ × ℝ := (p.1 + j * u.1 - k * u.2, p.2 + j * u.2 + k * u.1)

lemma L_squ (big : w < |u.1| ∨ w < |u.2|) (m n : ℤ) {e f : ℤ} (hef : (e = 1 ∧ f = 0) ∨ (e = 1 ∧ f = 1)) : Squ w (L p u m n) (L p u (m + e) (n + f)) (L p u (m + e - f) (n + f + e)) (L p u (m - f) (n + e)) := by
  refine ⟨⟨by simp only [L]; push_cast; ring, by simp only [L]; push_cast; ring⟩, by simp only [L]; push_cast; ring, by simp only [L]; push_cast; ring, ?_⟩
  have e1 : (L p u (m + e) (n + f)).2 - (L p u m n).2 = e * u.2 + f * u.1 := by simp only [L]; push_cast; ring
  have e2 : (L p u (m + e) (n + f)).2 - (L p u (m + e - f) (n + f + e)).2 = -(e * u.1 - f * u.2) := by simp only [L]; push_cast; ring
  rw [e1, e2, abs_neg]
  rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [or_comm] using big
  · by_contra k
    push Not at k
    simp only [Int.cast_one, one_mul, abs_le] at k
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := k
    rcases big with j | j
    · exact absurd (abs_le.2 ⟨by linarith, by linarith⟩ : |u.1| ≤ w) (not_le.2 j)
    · exact absurd (abs_le.2 ⟨by linarith, by linarith⟩ : |u.2| ≤ w) (not_le.2 j)

lemma L_in (hp : InD c R₁ p) (R1 : 0 ≤ R₁) (u1 : |u.1| ≤ U) (u2 : |u.2| ≤ U) (hR : R₁ + 24 * U ≤ R) {j k : ℤ} (hj : |j| ≤ 6) (hk : |k| ≤ 6) : InD c R (L p u j k) := by
  have j' : |(j : ℝ)| ≤ 6 := by exact_mod_cast hj
  have k' : |(k : ℝ)| ≤ 6 := by exact_mod_cast hk
  have m : ∀ {x y : ℝ}, |x| ≤ 6 → |y| ≤ U → |x * y| ≤ 6 * U := fun hx hy => by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  refine hp.near R1 (u := 12 * U) ?_ ?_ (by linarith)
  · rw [show (L p u j k).1 - p.1 = j * u.1 - k * u.2 by simp only [L]; ring]
    exact (abs_sub _ _).trans (by linarith [m j' u1, m k' u2])
  · rw [show (L p u j k).2 - p.2 = j * u.2 + k * u.1 by simp only [L]; ring]
    exact (abs_add_le _ _).trans (by linarith [m j' u2, m k' u1])

/-- Slopes at the lattice points, three of them prescribed. -/
lemma fam (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (η1 : η ≤ 1) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w) (hL : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → InD c R (L p u j k)) {a₀ a₁ a₂ : ℝ}
    (h0 : ∃ σ ∈ 𝒮, Val σ (L p u 0 0) ρ a₀) (h1 : ∃ σ ∈ 𝒮, Val σ (L p u 1 0) ρ a₁) (h2 : ∃ σ ∈ 𝒮, Val σ (L p u 2 0) ρ a₂) :
    ∃ v : ℤ → ℤ → ℝ, (∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → ∃ σ ∈ 𝒮, Val σ (L p u j k) ρ (v j k)) ∧ v 0 0 = a₀ ∧ v 1 0 = a₁ ∧ v 2 0 = a₂ := by
  have : ∀ j k : ℤ, ∃ a, |j| ≤ 6 → |k| ≤ 6 → ∃ σ ∈ 𝒮, Val σ (L p u j k) ρ a := fun j k => by
    by_cases h : |j| ≤ 6 ∧ |k| ≤ 6
    · obtain ⟨a, ha⟩ := exv H G η1 (hL j k h.1 h.2) ρ0 ρ1
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose g hg using this
  refine ⟨fun j k => if j = 0 ∧ k = 0 then a₀ else if j = 1 ∧ k = 0 then a₁ else if j = 2 ∧ k = 0 then a₂ else g j k, fun j k hj hk => ?_, by simp, by simp, by simp⟩
  dsimp only
  split_ifs with i1 i2 i3
  · rw [i1.1, i1.2]; exact h0
  · rw [i2.1, i2.2]; exact h1
  · rw [i3.1, i3.2]; exact h2
  · exact hg j k hj hk

/-- Alternating sums on the lattice are small. -/
lemma small (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (O : Osc 𝒮 c R w m ω) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (m0 : -(1 / 16) ≤ m) (m1 : m ≤ 0) (ω0 : 0 ≤ ω) {R' : ℝ} (R0 : 0 ≤ R') (hR : R' + w ≤ R)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4) (big : w < |u.1| ∨ w < |u.2|) (hL : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → InD c R' (L p u j k)) {v : ℤ → ℤ → ℝ} (hv : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → ∃ σ ∈ 𝒮, Val σ (L p u j k) ρ (v j k)) : Small v 4 (96 * ω ^ 2) := by
  have key : ∀ m n e f : ℤ, |m| ≤ 4 → |n| ≤ 4 → ((e = 1 ∧ f = 0) ∨ (e = 1 ∧ f = 1)) → |Alt v m n e f| ≤ 96 * ω ^ 2 := fun m n e f hm hn hef => by
    rw [abs_le] at hm hn
    have ef : 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ f ∧ f ≤ 1 := by omega
    have b0 : |m| ≤ 6 ∧ |n| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    have b1 : |m + e| ≤ 6 ∧ |n + f| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    have b2 : |m + e - f| ≤ 6 ∧ |n + f + e| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    have b3 : |m - f| ≤ 6 ∧ |n + e| ≤ 6 := ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    exact eq_all H G O η0 η1 w0 m0 m1 ω0 (L_squ big m n hef) R0 hR (hL _ _ b0.1 b0.2) (hL _ _ b1.1 b1.2) (hL _ _ b2.1 b2.2) (hL _ _ b3.1 b3.2) ρ0 ρ1 (hv _ _ b0.1 b0.2) (hv _ _ b1.1 b1.2) (hv _ _ b2.1 b2.2) (hv _ _ b3.1 b3.2)
  exact fun m n hm hn => ⟨key m n 1 0 hm hn (by simp), key m n 1 1 hm hn (by simp)⟩

/-- **One step of the lattice**: slopes at `p` and `p + u` over the same length. -/
lemma one (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (O : Osc 𝒮 c R w m ω) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (m0 : -(1 / 16) ≤ m) (m1 : m ≤ 0) (ω0 : 0 ≤ ω) (hp : InD c R₁ p) (R1 : 0 ≤ R₁) (u1 : |u.1| ≤ U) (u2 : |u.2| ≤ U) (hR : R₁ + 24 * U + w ≤ R)
    (big : w < |u.1| ∨ w < |u.2|) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ w / 4) (ha : ∃ σ ∈ 𝒮, Val σ p ρ a) (hb : ∃ σ ∈ 𝒮, Val σ (p.1 + u.1, p.2 + u.2) ρ b) : |b - a| ≤ 3 / 16 * ω + 96000 * ω ^ 2 := by
  have K0 := H.K0
  have U0 := (abs_nonneg _).trans u1
  have hL : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → InD c (R₁ + 24 * U) (L p u j k) := fun j k => L_in hp R1 u1 u2 le_rfl
  have hL' : ∀ j k : ℤ, |j| ≤ 6 → |k| ≤ 6 → InD c R (L p u j k) := fun j k hj hk => InD.mono (hL j k hj hk) (by positivity) (by linarith)
  have η2 : η ≤ 1 := by nlinarith
  obtain ⟨a₂, h2⟩ := exv H G η2 (hL' 2 0 (by norm_num) (by norm_num)) ρ0 (by linarith)
  obtain ⟨v, hv, v0, v1, -⟩ := fam H G η2 ρ0 (by linarith) hL' (a₀ := a) (a₁ := b) (by simpa [L] using ha) (by simpa [L] using hb) h2
  have := decay (small H G O η0 η1 w0 m0 m1 ω0 (by positivity) hR ρ0 ρ1 big hL hv) (a := m) (ω := ω) fun j hj => by
    have hj' : |j| ≤ 6 := hj.trans (by norm_num)
    obtain ⟨σ, hσ, x⟩ := hv j 0 hj' (by norm_num)
    exact O _ (hL' j 0 hj' (by norm_num)) σ hσ ρ _ ρ0 (by linarith) x
  rw [v0, v1] at this
  linarith

/-! ## Slopes over different lengths -/

/-- A Lipschitz function with slope `a` over the length `ρ` has a slope `≥ a - ε` over every small length `δ`. -/
lemma sub_slope {f : ℝ → ℝ} (lf : ∀ t t', |f t - f t'| ≤ |t - t'|) {t₀ ε : ℝ} (ρ0 : 0 < ρ) (δ0 : 0 < δ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hδ : 3 * δ < ε * ρ) (h : f (t₀ + ρ) = f t₀ + a * ρ) :
    ∃ t, t₀ ≤ t ∧ t + δ ≤ t₀ + ρ ∧ (a - ε) * δ ≤ f (t + δ) - f t := by
  by_contra k; push Not at k
  have a1 : |a| ≤ 1 := by
    have := lf (t₀ + ρ) t₀
    rw [h, add_sub_cancel_left, add_sub_cancel_left, abs_mul] at this
    exact le_of_mul_le_mul_right (by linarith) (abs_pos.2 ρ0.ne')
  rw [abs_le] at a1
  have ind : ∀ n : ℕ, n * δ ≤ ρ → f (t₀ + n * δ) ≤ f t₀ + n * δ * (a - ε) := fun n => by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have := k (t₀ + n * δ) (by linarith [show 0 ≤ (n : ℝ) * δ by positivity]) (by linarith)
      have := ih (by linarith)
      rw [show t₀ + (n + 1) * δ = t₀ + n * δ + δ by ring]
      linarith
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊ρ / δ⌋₊ := ⟨_, rfl⟩
  have n1 : n * δ ≤ ρ := by rw [← le_div_iff₀ δ0, hn]; exact Nat.floor_le (by positivity)
  have n2 : ρ < (n + 1) * δ := by rw [← div_lt_iff₀ δ0, hn]; exact Nat.lt_floor_add_one _
  have i := ind n n1
  have l := lf (t₀ + ρ) (t₀ + n * δ)
  rw [h, show t₀ + ρ - (t₀ + n * δ) = ρ - n * δ by ring, abs_of_nonneg (by linarith : 0 ≤ ρ - n * δ)] at l
  have l := (abs_le.1 l).2
  nlinarith [mul_nonneg (show 0 ≤ ρ - n * δ by linarith) (show 0 ≤ 1 + a by linarith), mul_nonneg (show 0 ≤ ρ - n * δ by linarith) (show 0 ≤ 1 - ε by linarith)]

/-- The same for members. -/
lemma refine (g : Gr σ p f η w) (η0 : 0 ≤ η) (η1 : η ≤ 1) (ρ0 : 0 < ρ) (ρ1 : 2 * ρ ≤ w) (v : Val σ p ρ a) {ε : ℝ} (δ0 : 0 < δ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (hδ : 3 * δ < ε * ρ) :
    (∃ q : ℝ × ℝ, |q.1 - p.1| ≤ ρ ∧ |q.2 - p.2| ≤ ρ ∧ ∃ b, Val σ q δ b ∧ a - ε ≤ b) ∧ ∃ q : ℝ × ℝ, |q.1 - p.1| ≤ ρ ∧ |q.2 - p.2| ≤ ρ ∧ ∃ b, Val σ q δ b ∧ b ≤ a + ε := by
  have lf : ∀ t t', |f t - f t'| ≤ |t - t'| := fun t t' => (g.lip t t').trans (mul_le_of_le_one_left (abs_nonneg _) η1)
  have e := g.eq ρ0 (by linarith) v
  have at' : ∀ t, p.1 ≤ t → t + δ ≤ p.1 + ρ → |t - p.1| ≤ ρ ∧ |f t - p.2| ≤ ρ ∧ Val σ (t, f t) δ ((f (t + δ) - f t) / δ) := fun t h1 h2 => by
    have x : |t - p.1| ≤ ρ := by rw [abs_le]; constructor <;> linarith
    refine ⟨x, by have := lf t p.1; rw [g.val] at this; exact this.trans x, g.zero t (x.trans (by linarith)), ?_, ?_⟩
    · rw [abs_div, div_le_one (abs_pos.2 δ0.ne')]
      have := lf (t + δ) t; rwa [add_sub_cancel_left] at this
    · simp only []
      rw [div_mul_cancel₀ _ δ0.ne', add_sub_cancel]
      exact g.zero _ (by rw [abs_le]; constructor <;> linarith)
  constructor
  · obtain ⟨t, t1, t2, t3⟩ := sub_slope lf (t₀ := p.1) (a := a) ρ0 δ0 ε0 ε1 hδ (by rw [e, g.val])
    obtain ⟨x, y, z⟩ := at' t t1 t2
    exact ⟨(t, f t), x, y, _, z, by rwa [le_div_iff₀ δ0]⟩
  · obtain ⟨t, t1, t2, t3⟩ := sub_slope (f := fun t => -f t) (fun t t' => by rw [neg_sub_neg, abs_sub_comm]; exact lf t t') (t₀ := p.1) (a := -a) ρ0 δ0 ε0 ε1 hδ (by rw [e, g.val]; ring)
    obtain ⟨x, y, z⟩ := at' t t1 t2
    exact ⟨(t, f t), x, y, _, z, by rw [div_le_iff₀ δ0]; linarith⟩

/-! ## Decay -/

/-- **The oscillation of the slopes halves** when the disc shrinks by the factor `200`. -/
theorem half (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (O : Osc 𝒮 c R w m ω) (R0 : 0 < R) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (w0 : 0 < w) (m0 : -η ≤ m) (m1 : m ≤ 0) (ω0 : 0 ≤ ω) (ω1 : 2000000 * ω ≤ 1) :
    ∃ m', -η ≤ m' ∧ m' ≤ 0 ∧ Osc 𝒮 c (R / 200) (min w (R / 200) / 8) m' (ω / 2) := by
  have K0 := H.K0
  have η2 : η ≤ 1 / 16 := by nlinarith
  obtain ⟨w₁, hw⟩ : ∃ w₁, w₁ = min w (R / 200) := ⟨_, rfl⟩
  rw [← hw]
  have w1 : 0 < w₁ := by rw [hw]; exact lt_min w0 (by linarith)
  have ww : w₁ ≤ w := by rw [hw]; exact min_le_left _ _
  have wR : w₁ ≤ R / 200 := by rw [hw]; exact min_le_right _ _
  have G' := G.mono R0.le le_rfl ww
  have O' := O.mono R0.le le_rfl ww
  -- two points, the same length
  have same : ∀ q q', InD c (R / 160) q → InD c (R / 160) q' → ∀ δ b b', 0 < δ → δ ≤ w₁ / 4 → (∃ σ ∈ 𝒮, Val σ q δ b) → (∃ σ ∈ 𝒮, Val σ q' δ b') → b - b' ≤ 3 / 8 * ω + 192000 * ω ^ 2 := fun q q' hq hq' δ b b' δ0 δ1 vb vb' => by
    obtain ⟨x1, x2⟩ := InD.box hq (by linarith)
    obtain ⟨y1, y2⟩ := InD.box hq' (by linarith)
    rw [abs_le] at x1 x2 y1 y2
    obtain ⟨s, s1, s2, s3⟩ : ∃ s : ℝ, |s| = R / 80 ∧ R / 80 ≤ |q'.1 - q.1 - s| ∧ |q'.1 - q.1 - s| ≤ R / 40 := by
      rcases le_total 0 (q'.1 - q.1) with j | j
      · exact ⟨-(R / 80), by rw [abs_neg, abs_of_pos (by linarith)], by rw [abs_of_nonneg (by linarith)]; linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩
      · exact ⟨R / 80, abs_of_pos (by linarith), by rw [abs_of_nonpos (by linarith)]; linarith, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    have hm : InD c (R / 160 + R / 40) (q.1 + s, q.2) := hq.near (by linarith) (u := R / 80) (by simp [s1]) (by simp; linarith) (by linarith)
    obtain ⟨d, vd⟩ := exv H G' (by linarith) (InD.mono hm (by linarith) (by linarith)) δ0 (by linarith)
    have A := one H G' O' η0 η1 w1 (by linarith) m1 ω0 hq (by linarith) (u := (s, 0)) (U := R / 40) (by simp only []; linarith) (by simp; linarith) (by linarith) (Or.inl (by simp only []; linarith)) δ0 δ1 vb (by simpa using vd)
    have B := one H G' O' η0 η1 w1 (by linarith) m1 ω0 hm (by linarith) (u := (q'.1 - q.1 - s, q'.2 - q.2)) (U := R / 40) s3 (by simp only []; rw [abs_le]; constructor <;> linarith) (by linarith) (Or.inl (by simp only []; linarith)) δ0 δ1 vd (by
      rw [show ((q.1 + s, q.2).1 + (q'.1 - q.1 - s, q'.2 - q.2).1, (q.1 + s, q.2).2 + (q'.1 - q.1 - s, q'.2 - q.2).2) = q' by ext <;> simp only [] <;> ring]; exact vb')
    linarith [(abs_le.1 A).1, (abs_le.1 B).1]
  -- different lengths
  have pair : ∀ p p', InD c (R / 200) p → InD c (R / 200) p' → ∀ ρ ρ' a a', 0 < ρ → ρ ≤ w₁ / 8 → 0 < ρ' → ρ' ≤ w₁ / 8 → (∃ σ ∈ 𝒮, Val σ p ρ a) → (∃ σ ∈ 𝒮, Val σ p' ρ' a') → a - a' ≤ ω / 2 := fun p p' hp hp' ρ ρ' a a' r0 r1 r0' r1' ⟨σ, hσ, va⟩ ⟨σ', hσ', va'⟩ => by
    refine le_of_forall_pos_le_add fun e e0 => ?_
    obtain ⟨ε, ε0, ε1, εe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * ε ≤ e := ⟨min 1 (e / 2), lt_min one_pos (by linarith), min_le_left _ _, by linarith [min_le_right 1 (e / 2)]⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε * ρ) (ε * ρ') / 4 := ⟨_, rfl⟩
    have δ0 : 0 < δ := by rw [hδ]; have := lt_min (mul_pos ε0 r0) (mul_pos ε0 r0'); linarith
    have d1 : 4 * δ ≤ ε * ρ := by rw [hδ]; linarith [min_le_left (ε * ρ) (ε * ρ')]
    have d2 : 4 * δ ≤ ε * ρ' := by rw [hδ]; linarith [min_le_right (ε * ρ) (ε * ρ')]
    obtain ⟨f, g⟩ := G' p (InD.mono hp (by linarith) (by linarith)) σ hσ va.1
    obtain ⟨f', g'⟩ := G' p' (InD.mono hp' (by linarith) (by linarith)) σ' hσ' va'.1
    obtain ⟨⟨q, q1, q2, b, vb, hb⟩, -⟩ := refine g η0.le (by linarith) r0 (by linarith) va δ0 ε0 ε1 (by linarith)
    obtain ⟨-, ⟨q', q1', q2', b', vb', hb'⟩⟩ := refine g' η0.le (by linarith) r0' (by linarith) va' δ0 ε0 ε1 (by linarith)
    have := same q q' (hp.near (by linarith) q1 q2 (by linarith)) (hp'.near (by linarith) q1' q2' (by linarith)) δ b b' δ0 (by nlinarith) ⟨σ, hσ, vb⟩ ⟨σ', hσ', vb'⟩
    nlinarith
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {a | ∃ p, InD c (R / 200) p ∧ ∃ σ ∈ 𝒮, ∃ ρ, 0 < ρ ∧ ρ ≤ w₁ / 8 ∧ Val σ p ρ a} := ⟨_, rfl⟩
  have rg : ∀ a ∈ S, -η ≤ a ∧ a ≤ 0 := fun a ha => by
    rw [hS] at ha
    obtain ⟨p, hp, σ, hσ, ρ, r0, r1, v⟩ := ha
    exact range H G' η1 η0 (InD.mono hp (by linarith) (by linarith)) hσ r0 (by linarith) v
  have cS : InD c (R / 200) c := by simp [InD]; positivity
  have ne : S.Nonempty := by
    obtain ⟨a, σ, hσ, v⟩ := exv H G' (by linarith) (InD.mono cS (by linarith) (by linarith)) (ρ := w₁ / 8) (by linarith) (by linarith)
    exact ⟨a, by rw [hS]; exact ⟨c, cS, σ, hσ, _, by linarith, le_rfl, v⟩⟩
  have bd : BddBelow S := ⟨-η, fun a ha => (rg a ha).1⟩
  refine ⟨sInf S, le_csInf ne fun a ha => (rg a ha).1, ?_, fun p hp σ hσ ρ a r0 r1 v => ?_⟩
  · obtain ⟨a, ha⟩ := ne
    exact (csInf_le bd ha).trans (rg a ha).2
  · have ha : a ∈ S := by rw [hS]; exact ⟨p, hp, σ, hσ, ρ, r0, r1, v⟩
    refine ⟨csInf_le bd ha, ?_⟩
    have : a - ω / 2 ≤ sInf S := le_csInf ne fun a' ha' => by
      rw [hS] at ha'
      obtain ⟨p', hp', σ', hσ', ρ', r0', r1', v'⟩ := ha'
      linarith [pair p p' hp hp' ρ ρ' a a' r0 r1 r0' r1' ⟨σ, hσ, v⟩ ⟨σ', hσ', v'⟩]
    linarith

/-- Halving again and again; the scale depends on `R`, `w` and the number of steps only. -/
theorem iter (H : Sys K 𝒮) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) : ∀ n : ℕ, ∀ R w : ℝ, 0 < R → 0 < w → ∃ R' > 0, ∃ w' > 0, ∀ c m ω, Gra 𝒮 c R η w → Osc 𝒮 c R w m ω → -η ≤ m → m ≤ 0 → 0 ≤ ω → 2000000 * ω ≤ 1 →
    ∃ m', Osc 𝒮 c R' w' m' (ω / 2 ^ n) := fun n => by
  induction n with
  | zero => exact fun R w R0 w0 => ⟨R, R0, w, w0, fun c m ω _ O _ _ _ _ => ⟨m, by simpa using O⟩⟩
  | succ n ih =>
    intro R w R0 w0
    have w1 : 0 < min w (R / 200) := lt_min w0 (by linarith)
    obtain ⟨R', hR', w', hw', h⟩ := ih (R / 200) (min w (R / 200) / 8) (by linarith) (by linarith)
    refine ⟨R', hR', w', hw', fun c m ω G O a b d e => ?_⟩
    obtain ⟨m', a', b', O'⟩ := half H G O R0 η0 η1 w0 a b d e
    obtain ⟨m'', O''⟩ := h c m' (ω / 2) (G.mono (by linarith) (by linarith) (by linarith [min_le_left w (R / 200)])) O' a' b' (by linarith) (by linarith)
    exact ⟨m'', by rwa [div_div, ← pow_succ'] at O''⟩

/-- **Slopes near each point of the smaller disc vary by at most `ε`, at a scale that does not depend on the point.** -/
theorem unif (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (R0 : 0 < R) (w0 : 0 < w) (η0 : 0 < η) (η1 : 16 * (K + 1) * η ≤ 1) (η2 : 2000000 * η ≤ 1) {ε : ℝ} (ε0 : 0 < ε) : ∃ r > 0, ∀ z, InD c (R / 2) z → ∃ m, Osc 𝒮 z r r m ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (η / ε) (one_lt_two)
  obtain ⟨R', hR', w', hw', h⟩ := iter H η0 η1 n (R / 4) w (by linarith) w0
  refine ⟨min R' w', lt_min hR' hw', fun z hz => ?_⟩
  have sub : ∀ p, InD z (R / 4) p → InD c R p := fun p hp => by
    obtain ⟨a, b⟩ := InD.box hp (by linarith)
    exact hz.near (by linarith) a b (by linarith)
  have G' : Gra 𝒮 z (R / 4) η w := fun p hp => G p (sub p hp)
  obtain ⟨m, O⟩ := h z (-η) η G' (fun p hp σ hσ ρ a r0 r1 v => by have := range H G η1 η0 (sub p hp) hσ r0 r1 v; exact ⟨this.1, by linarith⟩) le_rfl (by linarith) η0.le η2
  rw [div_lt_iff₀ ε0] at hn
  have e : η / 2 ^ n ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨m, fun p hp σ hσ ρ a r0 r1 v => ?_⟩
  have := O p (InD.mono hp (le_min hR'.le hw'.le) (min_le_left _ _)) σ hσ ρ a r0 (r1.trans (min_le_right _ _)) v
  exact ⟨this.1, by linarith⟩

#print axioms half
#print axioms unif
end Gap.ParW600
