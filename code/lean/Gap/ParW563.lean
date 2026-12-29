import Mathlib
import Gap.ParW562


/-!
# ParW563: calm at all scales

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602). Compare Definition 3.4 and Lemma 3.5.

**`Calm σ z η r`**: `z` lies on the member `σ`, which stays within `η ρ` of the height of `z` over every window of half length `ρ ≤ r`. **`Cor z₀ z₁ z₂`**: `z₁` is a corner of the square with diagonal `z₀ z₂`.

**Proved.** `z₀`, `z₂` are `(η, r)`-calm, the square is larger than `r`, `512 (K + 1)² η ≤ 1`.
* `Sys.steep`: a member near `z₁` that falls by more than `32 (K + 1) η ρ` within distance `ρ` is steep there (mirror lemma).
* **`Sys.scales`**: if the member through `z₁` is flat at ONE scale `ρ₀`, `8 (K + 1) ρ₀ ≤ r`, it is `(96 (K + 1) η, ρ₀ / 2)`-calm.
* **`Sys.near`**: the flat scale is not needed if a calm member passes at distance `≤ ρ₀ / (16 (K + 1))` (`≤ ρ₀` along `t`). The constant of the neighbour does not enter the result, so calmness can be carried on step by step without loss.
* `Sys.rev`: the half turn.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW470 Gap.ParW473 Gap.ParW520 Gap.ParW550 Gap.ParW561 Gap.ParW562
namespace Gap.ParW563

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ₀ σ₁ σ₂ : ℝ × ℝ → ℝ} {z z₀ z₁ z₂ : ℝ × ℝ} {η r : ℝ}

/-- The half turn. -/
def rev (σ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => -σ (-p)

lemma rev_rev (σ : ℝ × ℝ → ℝ) : rev (rev σ) = σ := by funext p; simp [rev]

lemma Sq_neg (z : Fin 4 → ℝ) (j : Fin 4) : Sq (-z) j = -Sq z j := by
  fin_cases j <;> simp [Sq] <;> constructor <;> ring

theorem _root_.Gap.ParW561.Sys.rev (H : Sys K 𝒮) : Sys K (rev '' 𝒮) where
  K0 := H.K0
  cont := by rintro _ ⟨σ, h, rfl⟩; exact ((H.cont σ h).comp continuous_neg).neg
  up := by
    rintro _ ⟨σ, h, rfl⟩ p v hp h2 h1
    have : σ (-p + -v) < 0 := H.dn h (by simpa [ParW563.rev] using hp) (by simpa using h2) (by simpa using h1)
    simpa [ParW563.rev, add_comm] using this
  cov p := by
    obtain ⟨σ, h, e⟩ := H.cov (-p)
    exact ⟨_, ⟨σ, h, rfl⟩, by simp [ParW563.rev, e]⟩
  sep p q := by
    rcases H.sep (-p) (-q) with ⟨σ, h, a, b⟩ | ⟨σ, h, a, b⟩ | ⟨σ, h, a, b⟩
    · exact Or.inl ⟨_, ⟨σ, h, rfl⟩, by simp [ParW563.rev, a], by simp [ParW563.rev, b]⟩
    · exact Or.inr (Or.inr ⟨_, ⟨σ, h, rfl⟩, by simpa [ParW563.rev] using a, by simpa [ParW563.rev] using b⟩)
    · exact Or.inr (Or.inl ⟨_, ⟨σ, h, rfl⟩, by simpa [ParW563.rev] using a, by simpa [ParW563.rev] using b⟩)
  tot := by
    rintro _ ⟨σ, h, rfl⟩ _ ⟨τ, h', rfl⟩
    rcases H.tot σ h τ h' with k | k
    · exact Or.inr fun p => ⟨fun a => by have := (k (-p)).2; simp only [ParW563.rev] at *; linarith [this (by linarith)], fun a => by have := (k (-p)).1; simp only [ParW563.rev] at *; linarith [this (by linarith)]⟩
    · exact Or.inl fun p => ⟨fun a => by have := (k (-p)).2; simp only [ParW563.rev] at *; linarith [this (by linarith)], fun a => by have := (k (-p)).1; simp only [ParW563.rev] at *; linarith [this (by linarith)]⟩
  nosq := by
    intro σ hσ h ch T hT π cell ne
    choose τ hτ e using hσ
    refine H.nosq τ hτ (fun x => -h x) ch.neg (fun i => -T i) (fun i => by rcases hT i with k | k <;> simp [k]) π ?_ fun x hx k => ne x hx (by simpa using k)
    have : (fun x i => -T i * τ (π i) (Sq (-h x) (π i))) = fun x i => T i * σ (π i) (Sq (h x) (π i)) := by
      funext x i; rw [← e, Sq_neg]; simp [ParW563.rev]
    rw [this]; exact cell

/-- `z` lies on `σ`, which stays within `η ρ` of the height of `z` over every window of half length `ρ ≤ r`. -/
def Calm (σ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (η r : ℝ) : Prop := σ z = 0 ∧ ∀ ρ, 0 < ρ → ρ ≤ r → ∀ x, |x| ≤ ρ → 0 < σ (z.1 + x, z.2 + η * ρ) ∧ σ (z.1 + x, z.2 - η * ρ) < 0

lemma Calm.rev (h : Calm σ z η r) : Calm (rev σ) (-z) η r := ⟨by simp [ParW563.rev, h.1], fun ρ a b x hx => by
  have := h.2 ρ a b (-x) (by simpa using hx)
  constructor
  · have e : -((-z).1 + x, (-z).2 + η * ρ) = (z.1 + -x, z.2 - η * ρ) := by ext <;> simp <;> ring
    simp only [ParW563.rev]; rw [e]; linarith [this.2]
  · have e : -((-z).1 + x, (-z).2 - η * ρ) = (z.1 + -x, z.2 + η * ρ) := by ext <;> simp <;> ring
    simp only [ParW563.rev]; rw [e]; linarith [this.1]⟩

lemma Calm.mono {r' : ℝ} (h : Calm σ z η r) (hr : r' ≤ r) : Calm σ z η r' := ⟨h.1, fun ρ a b => h.2 ρ a (b.trans hr)⟩

/-- `z₁` is the corner before `z₂` and after `z₀` (counterclockwise) of the square with diagonal `z₀ z₂`. -/
def Cor (z₀ z₁ z₂ : ℝ × ℝ) : Prop := z₀.1 = z₁.1 + z₁.2 - z₂.2 ∧ z₂.1 = z₁.1 - z₁.2 + z₀.2

lemma Cor.rev (h : Cor z₀ z₁ z₂) : Cor (-z₀) (-z₁) (-z₂) := ⟨by have := h.1; simp only [Prod.fst_neg, Prod.snd_neg]; linarith, by have := h.2; simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩

/-- **The mirror lemma at one scale** `ρ`, both diagonal corners calm. -/
theorem _root_.Gap.ParW561.Sys.steep (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : η ≤ 1 / 4) {ρ' : ℝ} (ρ0 : 0 < ρ') (ρr : 8 * (K + 1) * ρ' ≤ r) {A B : ℝ × ℝ} (hA : σ₁ A = 0) (hB : σ₁ B = 0) (AB : uu K A ≤ uu K B)
    (A1 : |A.1 - z₁.1| ≤ ρ') (A2 : |A.2 - z₁.2| ≤ ρ') (B1 : |B.1 - z₁.1| ≤ ρ') (B2 : |B.2 - z₁.2| ≤ ρ') (fall : 32 * (K + 1) * (η * ρ') < A.2 - B.2) : B.1 - A.1 ≤ (2 * K + 1) * (A.2 - B.2) := by
  have K0 := H.K0
  set ρ := 8 * (K + 1) * ρ' with hρ
  have ρ1 : 0 < ρ := by positivity
  have ηρ : η * ρ ≤ ρ / 4 := by nlinarith
  have ηρ0 : 0 < η * ρ := by positivity
  have ρ8 : ρ' ≤ ρ / 8 := by rw [hρ]; nlinarith
  have Kρ : K * ρ' = ρ / 8 - ρ' := by rw [hρ]; ring
  rw [abs_le] at A1 A2 B1 B2
  -- the arc stays in the box
  have arc : ∀ p, σ₁ p = 0 → uu K A ≤ uu K p → uu K p ≤ uu K B → |p.1 - z₁.1| ≤ ρ / 4 ∧ |p.2 - z₁.2| ≤ ρ / 8 := fun p hp a b => by
    have c := H.chain h₁ hA hp a
    have d := H.chain h₁ hp hB b
    have k1 : K * (A.2 - p.2) ≤ K * (2 * ρ') := mul_le_mul_of_nonneg_left (by linarith [d.1]) K0
    have k2 : K * (p.2 - B.2) ≤ K * (2 * ρ') := mul_le_mul_of_nonneg_left (by linarith [c.1]) K0
    exact ⟨abs_le.2 ⟨by linarith [c.2], by linarith [d.2]⟩, abs_le.2 ⟨by linarith [d.1], by linarith [c.1]⟩⟩
  have key := H.mirror h₀ h₁ h₂ hA hB AB (l₀ := z₀.2 - η * ρ) (r₀ := z₀.2 + η * ρ) (l₂ := z₂.2 - η * ρ) (r₂ := z₂.2 + η * ρ) (μ := ρ / 8) (e := 2 * (η * ρ)) (by linarith) (by linarith) (by linarith) (by linarith) (by positivity)
    (fun p hp a b s₂ i₂ x hx => by
      obtain ⟨p1, p2⟩ := arc p hp a b
      rw [abs_le] at p1 p2 hx
      have := c₀.2 ρ ρ1 ρr (p.1 + p.2 - s₂ + x - z₀.1) (by rw [co.1, abs_le]; constructor <;> linarith [i₂.1, i₂.2])
      rw [show z₀.1 + (p.1 + p.2 - s₂ + x - z₀.1) = p.1 + p.2 - s₂ + x by ring] at this
      exact ⟨this.2, this.1⟩)
    (fun p hp a b s₀ i₀ x hx => by
      obtain ⟨p1, p2⟩ := arc p hp a b
      rw [abs_le] at p1 p2 hx
      have := c₂.2 ρ ρ1 ρr (p.1 - p.2 + s₀ + x - z₂.1) (by rw [co.2, abs_le]; constructor <;> linarith [i₀.1, i₀.2])
      rw [show z₂.1 + (p.1 - p.2 + s₀ + x - z₂.1) = p.1 - p.2 + s₀ + x by ring] at this
      exact ⟨this.2, this.1⟩)
    (fun p hp a b s₀ i₀ s₂ i₂ y hy k => by
      obtain ⟨p1, p2⟩ := arc p hp a b
      rw [abs_le] at p2 hy
      have b0 : |z₁.2 - z₀.2| ≤ r := by rw [abs_le]; constructor <;> linarith [i₀.1, i₀.2, k.1]
      have b2 : |z₁.2 - z₂.2| ≤ r := by rw [abs_le]; constructor <;> linarith [i₂.1, i₂.2, k.2]
      rcases big with j | j <;> linarith)
    (by have : 2 * (2 * (η * ρ)) = 32 * (K + 1) * (η * ρ') := by rw [hρ]; ring
        linarith)
  have : 2 * (2 * (η * ρ)) = 32 * (K + 1) * (η * ρ') := by rw [hρ]; ring
  nlinarith

/-- **From one scale to all smaller scales**, to the right. -/
theorem _root_.Gap.ParW561.Sys.scales_right (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 128 * (K + 1) ^ 2 * η ≤ 1) {ρ₀ : ℝ} (ρr : 8 * (K + 1) * ρ₀ ≤ r) (hz : σ₁ z₁ = 0)
    (start : ∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ₀ ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ₀)) :
    ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ) := by
  have K0 := H.K0
  have half : ∀ ρ ρ', 0 < ρ → ρ ≤ ρ' → ρ' ≤ 2 * ρ → ρ' ≤ ρ₀ → (∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ' ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ')) →
      ∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ) := by
    rintro ρ ρ' ρ0 ρ1 ρ2 ρ3 ⟨q, hq, uq, q1, q2⟩
    obtain ⟨P, cP, P1, P2, hP⟩ := H.curve h₁ hz hq uq
    obtain ⟨u, hu, eu⟩ := intermediate_value_Icc uq (continuous_fst.comp cP).continuousOn (show z₁.1 + ρ ∈ Icc _ _ from ⟨by simp only [Function.comp, P1]; linarith, by simp only [Function.comp, P2, q1]; linarith⟩)
    have eu : (P u).1 = z₁.1 + ρ := eu
    have a := H.chain h₁ hz (hP u hu).1 (by rw [(hP u hu).2]; exact hu.1)
    have b := H.chain h₁ (hP u hu).1 hq (by rw [(hP u hu).2]; exact hu.2)
    have q3 : 32 * (K + 1) * (η * ρ') ≤ 32 * (K + 1) * (η * (2 * ρ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ρ2 η0.le) (by linarith)
    refine ⟨P u, (hP u hu).1, by rw [(hP u hu).2]; exact hu.1, eu, not_lt.1 fun k => ?_⟩
    have X : 32 * (K + 1) * (η * (2 * ρ)) * (2 * K + 1) < ρ := by
      have : 32 * (K + 1) * (η * (2 * ρ)) * (2 * (K + 1)) ≤ ρ := by
        have := mul_le_mul_of_nonneg_right η1 ρ0.le; nlinarith
      have : 0 < 32 * (K + 1) * (η * (2 * ρ)) := by positivity
      nlinarith
    have Y : 32 * (K + 1) * (η * (2 * ρ)) ≤ ρ := by
      have : 0 ≤ 32 * (K + 1) * (η * (2 * ρ)) := by positivity
      nlinarith
    have η4 : η ≤ 1 / 4 := by nlinarith [mul_nonneg (mul_nonneg K0 K0) η0.le, mul_nonneg K0 η0.le]
    have := H.steep h₀ h₁ h₂ c₀ c₂ co big η0 η4 ρ0 (by nlinarith) hz (hP u hu).1 (by rw [(hP u hu).2]; exact hu.1) (by simp [ρ0.le]) (by simp [ρ0.le]) (by rw [eu]; simp [abs_of_pos ρ0]) (by rw [abs_le]; constructor <;> linarith [a.1, b.1]) k
    have : (2 * K + 1) * (z₁.2 - (P u).2) ≤ (2 * K + 1) * (32 * (K + 1) * (η * (2 * ρ))) := mul_le_mul_of_nonneg_left (by linarith [b.1]) (by linarith)
    linarith
  have ind : ∀ n : ℕ, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ρ₀ ≤ 2 ^ n * ρ → ∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ) := by
    intro n
    induction n with
    | zero => intro ρ a b c; rw [pow_zero, one_mul] at c; rwa [le_antisymm b c]
    | succ n ih =>
      intro ρ a b c
      exact half ρ (min (2 * ρ) ρ₀) a (le_min (by linarith) b) (min_le_left _ _) (min_le_right _ _) (ih _ (lt_min (by linarith) (a.trans_le b)) (min_le_right _ _) (by
        rw [mul_min_of_nonneg _ _ (by positivity)]; rw [pow_succ] at c
        exact le_min (by linarith) (le_mul_of_one_le_left (a.trans_le b).le (one_le_pow₀ (by norm_num)))))
  intro ρ a b
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ₀ / ρ) (one_lt_two)
  exact ind n ρ a b (by rw [div_lt_iff₀ a] at hn; exact hn.le)

/-- **All scales, both sides**: the corner `z₁` is calm. -/
theorem _root_.Gap.ParW561.Sys.scales (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 128 * (K + 1) ^ 2 * η ≤ 1) {ρ₀ : ℝ} (ρr : 8 * (K + 1) * ρ₀ ≤ r) (hz : σ₁ z₁ = 0)
    (right : ∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ₀ ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ₀))
    (left : ∃ q, σ₁ q = 0 ∧ uu K q ≤ uu K z₁ ∧ q.1 = z₁.1 - ρ₀ ∧ q.2 - z₁.2 ≤ 32 * (K + 1) * (η * ρ₀)) : Calm σ₁ z₁ (96 * (K + 1) * η) (ρ₀ / 2) := by
  have K0 := H.K0
  have R := H.scales_right h₀ h₁ h₂ c₀ c₂ co big η0 η1 ρr hz right
  have L := H.rev.scales_right (σ₀ := rev σ₀) (σ₁ := rev σ₁) (σ₂ := rev σ₂) ⟨_, h₀, rfl⟩ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ c₀.rev c₂.rev co.rev (by
    rcases big with j | j
    · left; rwa [Prod.snd_neg, Prod.snd_neg, show -z₁.2 - -z₀.2 = -(z₁.2 - z₀.2) by ring, abs_neg]
    · right; rwa [Prod.snd_neg, Prod.snd_neg, show -z₁.2 - -z₂.2 = -(z₁.2 - z₂.2) by ring, abs_neg]) η0 η1 ρr (by simp [rev, hz]) (by
    obtain ⟨q, a, b, c, d⟩ := left
    exact ⟨-q, by simp [rev, a], by simp only [uu, Prod.fst_neg, Prod.snd_neg] at *; linarith, by simp [c]; ring, by simp only [Prod.snd_neg]; linarith⟩)
  have small : ∀ ρ, 0 < ρ → K * (96 * (K + 1) * η * ρ) < ρ := fun ρ ρ0 => by
    have : 128 * (K + 1) ^ 2 * η * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right η1 ρ0.le
    have : K * (96 * (K + 1) * η * ρ) ≤ (K + 1) * (96 * (K + 1) * η * ρ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  refine ⟨hz, fun ρ ρ1 ρ2 x hx => ?_⟩
  rw [abs_le] at hx
  have sm := small ρ ρ1
  have pp : 0 < (K + 1) * (η * ρ) := by positivity
  constructor
  · obtain ⟨q, a, b, c, d⟩ := L (2 * ρ) (by linarith) (by linarith)
    have a' : σ₁ (-q) = 0 := by simpa [rev] using a
    have q1 : (-q).1 = z₁.1 - 2 * ρ := by simp only [Prod.fst_neg] at *; linarith
    have q2 : (-q).2 - z₁.2 ≤ 64 * ((K + 1) * (η * ρ)) := by simp only [Prod.snd_neg] at *; linarith
    have q3 : z₁.2 ≤ (-q).2 := (H.chain h₁ a' hz (by simp only [uu, Prod.fst_neg, Prod.snd_neg] at *; linarith)).1
    refine H.up' h₁ a'.ge (by simp only []; nlinarith) ?_
    have : K * (z₁.2 + 96 * (K + 1) * η * ρ - (-q).2) ≤ K * (96 * (K + 1) * η * ρ) := mul_le_mul_of_nonneg_left (by linarith) K0
    simp only []; linarith
  · obtain ⟨q, a, b, c, d⟩ := R (2 * ρ) (by linarith) (by linarith)
    have q3 : q.2 ≤ z₁.2 := (H.chain h₁ hz a b).1
    refine H.dn' h₁ a.le (by simp only []; nlinarith) ?_
    have : K * (q.2 - (z₁.2 - 96 * (K + 1) * η * ρ)) ≤ K * (96 * (K + 1) * η * ρ) := mul_le_mul_of_nonneg_left (by linarith) K0
    simp only []; linarith

/-- Start next to a calm member that lies below. -/
lemma start_above (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 512 * (K + 1) ^ 2 * η ≤ 1) {ρ₀ : ℝ} (ρ0 : 0 < ρ₀) (ρr : 8 * (K + 1) * ρ₀ ≤ r) (hz : σ₁ z₁ = 0)
    {a : ℝ × ℝ} {η' r' : ℝ} (ca : Calm σ a η' r') (η'0 : 0 < η') (η'1 : 64 * (K + 1) * η' ≤ 1) (r2 : 2 * ρ₀ ≤ r') (a1 : |z₁.1 - a.1| ≤ ρ₀) (a2 : 16 * (K + 1) * |z₁.2 - a.2| ≤ ρ₀)
    (ord : ∀ p, σ p < 0 → σ₁ p < 0) :
    (∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ₀ ∧ z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ₀)) ∧
    (∃ q, σ₁ q = 0 ∧ uu K q ≤ uu K z₁ ∧ q.1 = z₁.1 - ρ₀ ∧ q.2 - z₁.2 ≤ 32 * (K + 1) * (η * ρ₀)) := by
  have K0 := H.K0
  set κ := ρ₀ / (8 * (K + 1)) with hκ
  have κ0 : 0 < κ := by positivity
  have κρ : 8 * (K + 1) * κ = ρ₀ := mul_div_cancel₀ _ (by positivity)
  have Kκ : 0 ≤ K * κ := by positivity
  have η4 : η ≤ 1 / 4 := by nlinarith [mul_nonneg (mul_nonneg K0 K0) η0.le, mul_nonneg K0 η0.le]
  have T : 32 * (K + 1) * (η * ρ₀) < κ := by
    have : 512 * (K + 1) ^ 2 * η * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right η1 κ0.le
    rw [← κρ]; nlinarith
  have a2 : |z₁.2 - a.2| ≤ κ / 2 := by
    have : (K + 1) * (16 * |z₁.2 - a.2|) ≤ (K + 1) * (8 * κ) := by linarith
    linarith [le_of_mul_le_mul_left this (by linarith)]
  have e2 : η' * (2 * ρ₀) ≤ κ / 2 := by
    have : 64 * (K + 1) * η' * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right η'1 κ0.le
    rw [← κρ]; nlinarith
  rw [abs_le] at a1 a2
  have K1 : (K + 1) * κ = ρ₀ / 8 := by linarith
  have line : ∀ s t t' x : ℝ, σ₁ (t, s) ≤ 0 → 0 ≤ σ₁ (t', s) → ∃ x ∈ uIcc t t', σ₁ (x, s) = 0 := fun s t t' _ h h' => by
    have c : Continuous fun x : ℝ => σ₁ (x, s) := (H.cont _ h₁).comp (by fun_prop)
    exact intermediate_value_uIcc c.continuousOn ⟨(min_le_left _ _).trans h, h'.trans (le_max_right _ _)⟩
  -- the point to the right
  obtain ⟨q, hq, uq, q1, q2, q3⟩ : ∃ q, σ₁ q = 0 ∧ uu K z₁ ≤ uu K q ∧ q.1 = z₁.1 + ρ₀ ∧ z₁.2 - q.2 ≤ κ ∧ q.2 ≤ z₁.2 := by
    have n := ord _ (ca.2 (2 * ρ₀) (by linarith) r2 (z₁.1 + ρ₀ - a.1) (by rw [abs_le]; constructor <;> linarith)).2
    rw [show a.1 + (z₁.1 + ρ₀ - a.1) = z₁.1 + ρ₀ by ring] at n
    have p : 0 < σ₁ (z₁.1 + ρ₀, z₁.2 + κ) := H.up' h₁ hz.ge (by simpa using κ0) (by simp only [add_sub_cancel_left]; linarith)
    have c : Continuous fun s : ℝ => σ₁ (z₁.1 + ρ₀, s) := (H.cont _ h₁).comp (by fun_prop)
    obtain ⟨s, hs, e⟩ := intermediate_value_uIcc (a := a.2 - η' * (2 * ρ₀)) (b := z₁.2 + κ) c.continuousOn (show (0 : ℝ) ∈ _ from ⟨(min_le_left _ _).trans n.le, p.le.trans (le_max_right _ _)⟩)
    have s1 : z₁.2 - κ ≤ s := (le_min (by linarith) (by linarith)).trans hs.1
    have s2 : s ≤ z₁.2 + κ := hs.2.trans (max_le (by nlinarith) le_rfl)
    have u1 : uu K z₁ ≤ uu K (z₁.1 + ρ₀, s) := by
      have := mul_le_mul_of_nonneg_left (show s - z₁.2 ≤ κ by linarith) (show 0 ≤ K + 1 by linarith)
      simp only [uu]; linarith
    exact ⟨_, e, u1, rfl, by simp only []; linarith, (H.chain h₁ hz e u1).1⟩
  have q4 : z₁.2 - q.2 ≤ 32 * (K + 1) * (η * ρ₀) := not_lt.1 fun k => by
    have := H.steep h₀ h₁ h₂ c₀ c₂ co big η0 η4 ρ0 ρr hz hq uq (by simp [ρ0.le]) (by simp [ρ0.le]) (by rw [q1]; simp [abs_of_pos ρ0]) (by rw [abs_le]; constructor <;> linarith) k
    have := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 * K + 1 by linarith)
    linarith
  -- the point to the left
  obtain ⟨p, hp, up, p1, p2⟩ : ∃ p, σ₁ p = 0 ∧ uu K p ≤ uu K z₁ ∧ p.1 = z₁.1 - ρ₀ ∧ p.2 - z₁.2 ≤ κ := by
    rcases le_or_gt (σ₁ (z₁.1 - ρ₀, z₁.2 + κ)) 0 with j | j
    · exfalso
      have y : 0 < σ₁ (z₁.1 + (K + 1) * κ, z₁.2 + κ) := H.up' h₁ hz.ge (by simpa using κ0) (by simp only [add_sub_cancel_left]; linarith)
      obtain ⟨t, ht, e⟩ := line _ _ _ 0 j y.le
      rw [uIcc_of_le (by linarith)] at ht
      have u1 : uu K (t, z₁.2 + κ) ≤ uu K z₁ := by simp only [uu]; linarith [ht.2]
      have := H.steep h₀ h₁ h₂ c₀ c₂ co big η0 η4 ρ0 ρr e hq (u1.trans uq) (by rw [abs_le]; constructor <;> simp only [] <;> linarith [ht.1, ht.2]) (by simp only [add_sub_cancel_left]; rw [abs_of_pos κ0]; linarith) (by rw [q1]; simp [abs_of_pos ρ0]) (by rw [abs_le]; constructor <;> linarith) (by simp only []; linarith)
      have := mul_le_mul_of_nonneg_left (show z₁.2 + κ - q.2 ≤ 2 * κ by linarith) (show 0 ≤ 2 * K + 1 by linarith)
      simp only [] at *
      linarith [ht.2]
    · have n : σ₁ (z₁.1 - ρ₀, z₁.2 - κ) < 0 := H.dn' h₁ hz.le (by simpa using κ0) (by simp only [sub_sub_cancel]; linarith)
      obtain ⟨s, hs, e⟩ := H.zero_vert h₁ (by linarith) n.le j.le
      refine ⟨_, e, ?_, rfl, by simp only []; linarith [hs.2]⟩
      have := mul_le_mul_of_nonneg_left (show z₁.2 - s ≤ κ by linarith [hs.1]) (show 0 ≤ K + 1 by linarith)
      simp only [uu]; linarith
  have p3 : z₁.2 ≤ p.2 := (H.chain h₁ hp hz up).1
  have p4 : p.2 - z₁.2 ≤ 32 * (K + 1) * (η * ρ₀) := not_lt.1 fun k => by
    have := H.steep h₀ h₁ h₂ c₀ c₂ co big η0 η4 ρ0 ρr hp hz up (by rw [p1]; simp [abs_of_pos ρ0]) (by rw [abs_le]; constructor <;> linarith) (by simp [ρ0.le]) (by simp [ρ0.le]) k
    have := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 2 * K + 1 by linarith)
    linarith
  exact ⟨⟨q, hq, uq, q1, q4⟩, ⟨p, hp, up, p1, p4⟩⟩

lemma cor_big_neg (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|) : r < |(-z₁).2 - (-z₀).2| ∨ r < |(-z₁).2 - (-z₂).2| := by
  rcases big with j | j
  · left; rwa [Prod.snd_neg, Prod.snd_neg, show -z₁.2 - -z₀.2 = -(z₁.2 - z₀.2) by ring, abs_neg]
  · right; rwa [Prod.snd_neg, Prod.snd_neg, show -z₁.2 - -z₂.2 = -(z₁.2 - z₂.2) by ring, abs_neg]

/-- **A corner next to a calm member is calm at all scales**, with a constant that does not depend on the neighbour. -/
theorem _root_.Gap.ParW561.Sys.near (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 512 * (K + 1) ^ 2 * η ≤ 1) {ρ₀ : ℝ} (ρ0 : 0 < ρ₀) (ρr : 8 * (K + 1) * ρ₀ ≤ r) (hz : σ₁ z₁ = 0) (hσ : σ ∈ 𝒮)
    {a : ℝ × ℝ} {η' r' : ℝ} (ca : Calm σ a η' r') (η'0 : 0 < η') (η'1 : 64 * (K + 1) * η' ≤ 1) (r2 : 2 * ρ₀ ≤ r') (a1 : |z₁.1 - a.1| ≤ ρ₀) (a2 : 16 * (K + 1) * |z₁.2 - a.2| ≤ ρ₀) :
    Calm σ₁ z₁ (96 * (K + 1) * η) (ρ₀ / 2) := by
  have η2 : 128 * (K + 1) ^ 2 * η ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (K + 1)) η0.le]
  rcases H.tot σ₁ h₁ σ hσ with k | k
  · -- `σ₁` lies below `σ`
    have := start_above H.rev (σ₀ := rev σ₀) (σ₁ := rev σ₁) (σ₂ := rev σ₂) (σ := rev σ) ⟨_, h₀, rfl⟩ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ c₀.rev c₂.rev co.rev (cor_big_neg big) η0 η1 ρ0 ρr (by simp [rev, hz]) ca.rev η'0 η'1 r2
      (by rwa [Prod.fst_neg, Prod.fst_neg, show -z₁.1 - -a.1 = -(z₁.1 - a.1) by ring, abs_neg]) (by rwa [Prod.snd_neg, Prod.snd_neg, show -z₁.2 - -a.2 = -(z₁.2 - a.2) by ring, abs_neg])
      (fun p hp => by have := (k (-p)).1; simp only [rev] at *; linarith [this (by linarith)])
    have := H.rev.scales (σ₀ := rev σ₀) (σ₁ := rev σ₁) (σ₂ := rev σ₂) ⟨_, h₀, rfl⟩ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ c₀.rev c₂.rev co.rev (cor_big_neg big) η0 η2 ρr (by simp [rev, hz]) this.1 this.2
    have := this.rev
    rwa [rev_rev, neg_neg] at this
  · have := start_above H h₀ h₁ h₂ c₀ c₂ co big η0 η1 ρ0 ρr hz ca η'0 η'1 r2 a1 a2 fun p => (k p).2
    exact H.scales h₀ h₁ h₂ c₀ c₂ co big η0 η2 ρr hz this.1 this.2

#print axioms Gap.ParW561.Sys.scales
#print axioms Gap.ParW561.Sys.near
end Gap.ParW563
