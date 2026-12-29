import Mathlib
import Gap.ParW565
import Gap.ParW568


/-!
# ParW569: from small scales to a fixed scale, and outward

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `parallel` (ParW602).

* `climb`: next to two calm corners, small fall over the length `ρ` gives small fall over the length `2ρ` (mirror lemma `Sys.steep`).
* **`near`**: a corner next to a calm member is `(96 (K + 1) η, ρ₁ / 2)`-calm, where `ρ₁` depends on the two other corners only. In `Sys.near` (ParW563) the scale shrinks with the neighbour's scale, so it cannot be iterated.
* **`outward`**: if all members in the disc of radius `R` are graphs with constant `η`, then in the disc of radius `11 R / 10` they are graphs with constant `192 (K + 1) η`. A point `p` outside is the corner of a square whose opposite corner is the centre; the other two corners lie in the old disc.

**Assumed:** nothing. Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology
open Gap.ParW561 Gap.ParW562 Gap.ParW563 Gap.ParW565 Gap.ParW566 Gap.ParW567 Gap.ParW568
namespace Gap.ParW569

variable {K : ℝ} {𝒮 : Set (ℝ × ℝ → ℝ)} {σ σ₀ σ₁ σ₂ : ℝ × ℝ → ℝ} {c z z₀ z₁ z₂ z₃ : ℝ × ℝ} {η R r w m ω ρ d : ℝ} {f : ℝ → ℝ}

/-- `σ` goes from `z` to the right over the length `ρ` and falls by at most `d`. -/
def RS (K : ℝ) (σ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (ρ d : ℝ) : Prop := ∃ q, σ q = 0 ∧ uu K z ≤ uu K q ∧ q.1 = z.1 + ρ ∧ z.2 - q.2 ≤ d
/-- The same to the left. -/
def LS (K : ℝ) (σ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (ρ d : ℝ) : Prop := ∃ q, σ q = 0 ∧ uu K q ≤ uu K z ∧ q.1 = z.1 - ρ ∧ q.2 - z.2 ≤ d

lemma LS.rev (h : LS K σ z ρ d) : RS K (rev σ) (-z) ρ d := by
  obtain ⟨q, a, b, c, e⟩ := h
  exact ⟨-q, by simp [ParW563.rev, a], by simp only [uu, Prod.fst_neg, Prod.snd_neg] at *; linarith, by simp [c]; ring, by simp only [Prod.snd_neg]; linarith⟩

lemma RS.rev (h : RS K (rev σ) (-z) ρ d) : LS K σ z ρ d := by
  obtain ⟨q, a, b, c, e⟩ := h
  refine ⟨-q, by simpa [ParW563.rev] using a, by simp only [uu, Prod.fst_neg, Prod.snd_neg] at *; linarith, ?_, ?_⟩
  · simp only [Prod.fst_neg] at *; linarith
  · simp only [Prod.snd_neg] at *; linarith

/-- **From one scale to twice the scale.** -/
theorem climb (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 512 * (K + 1) ^ 2 * η ≤ 1) {ρ' : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ ≤ ρ') (ρ2 : ρ' ≤ 2 * ρ) (ρr : 8 * (K + 1) * ρ' ≤ r) (hz : σ₁ z₁ = 0)
    (h : RS K σ₁ z₁ ρ (32 * (K + 1) * (η * ρ))) : RS K σ₁ z₁ ρ' (32 * (K + 1) * (η * ρ')) := by
  have K0 := H.K0
  obtain ⟨q, hq, uq, q1, q2⟩ := h
  have ρ'0 : 0 < ρ' := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F = 32 * (K + 1) * (η * ρ') := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; positivity
  have FF : 32 * (K + 1) * (η * ρ) ≤ F := by rw [hF]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ρ1 η0.le) (by linarith)
  have big1 : 8 * ((K + 1) * (2 * F)) ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right η1 ρ'0.le
    rw [hF]; nlinarith
  have KF : 0 ≤ K * F := by positivity
  have η4 : η ≤ 1 / 4 := by nlinarith [mul_nonneg (mul_nonneg K0 K0) η0.le, mul_nonneg K0 η0.le]
  have st := fun B hB uB x1 x2 k => H.steep h₀ h₁ h₂ c₀ c₂ co big η0 η4 (A := z₁) (B := B) ρ'0 ρr hz hB uB (by simp [ρ'0.le]) (by simp [ρ'0.le]) x1 x2 k
  rcases le_or_gt 0 (σ₁ (z₁.1 + ρ', z₁.2 - 2 * F)) with k | k
  · -- the member leaves through the bottom
    exfalso
    have lo : σ₁ (z₁.1 - (K + 1) * (2 * F), z₁.2 - 2 * F) < 0 := H.dn' h₁ hz.le (by simp only []; linarith) (by simp only []; nlinarith)
    obtain ⟨e, he, hB⟩ := H.zero_seg h₁ lo.le k
    set B := (z₁.1 - (K + 1) * (2 * F), z₁.2 - 2 * F) + e • ((z₁.1 + ρ', z₁.2 - 2 * F) - (z₁.1 - (K + 1) * (2 * F), z₁.2 - 2 * F)) with hBd
    have B2 : B.2 = z₁.2 - 2 * F := by simp [hBd]
    have B1 : B.1 ≤ z₁.1 + ρ' := by
      have : B.1 = z₁.1 + ρ' - (1 - e) * (ρ' + (K + 1) * (2 * F)) := by simp [hBd]; ring
      rw [this]; have : 0 ≤ (1 - e) * (ρ' + (K + 1) * (2 * F)) := mul_nonneg (by linarith [he.2]) (by positivity)
      linarith
    have uB : uu K z₁ ≤ uu K B := not_lt.1 fun j => by have := (H.chain h₁ hB hz j.le).1; linarith
    have uB' : uu K q ≤ uu K B := not_lt.1 fun j => by have := (H.chain h₁ hB hq j.le).1; linarith
    have g := (H.chain h₁ hq hB uB').2
    have q3 := (H.chain h₁ hz hq uq).1
    have : K * q.2 ≤ K * z₁.2 := mul_le_mul_of_nonneg_left q3 K0
    have g' : z₁.1 + ρ - K * (2 * F) ≤ B.1 := by rw [B2] at g; nlinarith
    have := st B hB uB (by rw [abs_le]; constructor <;> nlinarith) (by rw [B2, abs_le]; constructor <;> nlinarith) (by rw [B2]; linarith)
    rw [B2] at this
    nlinarith
  · have hi : 0 ≤ σ₁ (z₁.1 + ρ', z₁.2) := by
      have cc : Continuous fun s : ℝ => σ₁ (z₁.1 + ρ', z₁.2 + s) := (H.cont σ₁ h₁).comp (by fun_prop)
      have lim : Tendsto (fun s : ℝ => σ₁ (z₁.1 + ρ', z₁.2 + s)) (𝓝[>] 0) (𝓝 (σ₁ (z₁.1 + ρ', z₁.2))) := by
        have := (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ' / (K + 1) by positivity)] with s hs
      have h2 := hs.2
      rw [lt_div_iff₀ (by linarith)] at h2
      exact (H.up' h₁ hz.ge (by simp only []; linarith [hs.1]) (by simp only []; nlinarith [hs.1])).le
    obtain ⟨s, hs, e⟩ := H.zero_vert h₁ (by linarith) k.le hi
    have uB : uu K z₁ ≤ uu K (z₁.1 + ρ', s) := by
      have : (K + 1) * s ≤ (K + 1) * z₁.2 := mul_le_mul_of_nonneg_left hs.2 (by linarith)
      simp only [uu]; linarith
    refine ⟨_, e, uB, rfl, not_lt.1 fun j => ?_⟩
    have := st _ e uB (by simp [abs_of_pos ρ'0]) (by rw [abs_le]; simp only []; constructor <;> nlinarith [hs.1, hs.2]) j
    simp only [] at this
    have : (2 * K + 1) * (z₁.2 - s) ≤ (2 * K + 1) * (2 * F) := mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by linarith)
    nlinarith

/-- From any small scale to the scale `ρ₁`. -/
theorem climbs (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 512 * (K + 1) ^ 2 * η ≤ 1) {ρ₁ : ℝ} (ρr : 8 * (K + 1) * ρ₁ ≤ r) (hz : σ₁ z₁ = 0) :
    ∀ n : ℕ, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ρ₁ ≤ 2 ^ n * ρ → RS K σ₁ z₁ ρ (32 * (K + 1) * (η * ρ)) → RS K σ₁ z₁ ρ₁ (32 * (K + 1) * (η * ρ₁)) := fun n => by
  have K0 := H.K0
  induction n with
  | zero => intro ρ a b c h; rw [pow_zero, one_mul] at c; rwa [le_antisymm c b]
  | succ n ih =>
    intro ρ a b c h
    refine ih (min (2 * ρ) ρ₁) (lt_min (by linarith) (a.trans_le b)) (min_le_right _ _) ?_ (climb H h₀ h₁ h₂ c₀ c₂ co big η0 η1 a (le_min (by linarith) b) (min_le_left _ _) ?_ hz h)
    · rw [mul_min_of_nonneg _ _ (by positivity)]; rw [pow_succ] at c
      exact le_min (by linarith) (le_mul_of_one_le_left (a.trans_le b).le (one_le_pow₀ (by norm_num)))
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans ρr

/-- **A corner next to a calm member is calm up to the scale `ρ₁ / 2`**, however small the neighbour's scale is. -/
theorem near (H : Sys K 𝒮) (h₀ : σ₀ ∈ 𝒮) (h₁ : σ₁ ∈ 𝒮) (h₂ : σ₂ ∈ 𝒮) (c₀ : Calm σ₀ z₀ η r) (c₂ : Calm σ₂ z₂ η r) (co : Cor z₀ z₁ z₂) (big : r < |z₁.2 - z₀.2| ∨ r < |z₁.2 - z₂.2|)
    (η0 : 0 < η) (η1 : 512 * (K + 1) ^ 2 * η ≤ 1) {ρ₀ ρ₁ : ℝ} (ρ0 : 0 < ρ₀) (ρ01 : ρ₀ ≤ ρ₁) (ρr : 8 * (K + 1) * ρ₁ ≤ r) (hz : σ₁ z₁ = 0) (hσ : σ ∈ 𝒮)
    {a : ℝ × ℝ} {η' r' : ℝ} (ca : Calm σ a η' r') (η'0 : 0 < η') (η'1 : 64 * (K + 1) * η' ≤ 1) (r2 : 2 * ρ₀ ≤ r') (a1 : |z₁.1 - a.1| ≤ ρ₀) (a2 : 16 * (K + 1) * |z₁.2 - a.2| ≤ ρ₀) :
    Calm σ₁ z₁ (96 * (K + 1) * η) (ρ₁ / 2) := by
  have K0 := H.K0
  have η2 : 128 * (K + 1) ^ 2 * η ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (K + 1)) η0.le]
  have ρr0 : 8 * (K + 1) * ρ₀ ≤ r := (mul_le_mul_of_nonneg_left ρ01 (by linarith)).trans ρr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ₁ / ρ₀) (one_lt_two)
  rw [div_lt_iff₀ ρ0] at hn
  -- both starts at the small scale
  have both : RS K σ₁ z₁ ρ₀ (32 * (K + 1) * (η * ρ₀)) ∧ LS K σ₁ z₁ ρ₀ (32 * (K + 1) * (η * ρ₀)) := by
    rcases H.tot σ₁ h₁ σ hσ with k | k
    · have := start_above H.rev (σ₀ := rev σ₀) (σ₁ := rev σ₁) (σ₂ := rev σ₂) (σ := rev σ) ⟨_, h₀, rfl⟩ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ c₀.rev c₂.rev co.rev (cor_big_neg big) η0 η1 ρ0 ρr0 (by simp [rev, hz]) ca.rev η'0 η'1 r2
        (by rwa [Prod.fst_neg, Prod.fst_neg, show -z₁.1 - -a.1 = -(z₁.1 - a.1) by ring, abs_neg]) (by rwa [Prod.snd_neg, Prod.snd_neg, show -z₁.2 - -a.2 = -(z₁.2 - a.2) by ring, abs_neg])
        (fun p hp => by have := (k (-p)).1; simp only [rev] at *; linarith [this (by linarith)])
      have e : LS K (rev σ₁) (-z₁) ρ₀ (32 * (K + 1) * (η * ρ₀)) := this.2
      have e := e.rev
      rw [rev_rev, neg_neg] at e
      exact ⟨e, RS.rev this.1⟩
    · exact start_above H h₀ h₁ h₂ c₀ c₂ co big η0 η1 ρ0 ρr0 hz ca η'0 η'1 r2 a1 a2 fun p => (k p).2
  have R := climbs H h₀ h₁ h₂ c₀ c₂ co big η0 η1 ρr hz n ρ₀ ρ0 ρ01 hn.le both.1
  have L := climbs H.rev (σ₀ := rev σ₀) (σ₁ := rev σ₁) (σ₂ := rev σ₂) ⟨_, h₀, rfl⟩ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩ c₀.rev c₂.rev co.rev (cor_big_neg big) η0 η1 ρr (by simp [rev, hz]) n ρ₀ ρ0 ρ01 hn.le both.2.rev
  exact H.scales h₀ h₁ h₂ c₀ c₂ co big η0 η2 ρr hz R L.rev

/-- A graph is calm. -/
lemma _root_.Gap.ParW566.Gr.calm (g : Gr σ z f η w) (η0 : 0 < η) (η1 : 2 * η ≤ 1) (w0 : 0 < w) : Calm σ z (2 * η) w := ⟨g.on w0.le, fun ρ ρ0 ρ1 x hx => by
  have l := g.lip (z.1 + x) z.1
  rw [g.val, add_sub_cancel_left] at l
  have l := abs_le.1 (l.trans (mul_le_mul_of_nonneg_left hx η0.le))
  have ηρ : 0 < η * ρ := by positivity
  have ηρ1 : 2 * η * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right η1 ρ0.le
  have a : |z.1 + x - z.1| ≤ w := by rw [add_sub_cancel_left]; exact hx.trans ρ1
  exact ⟨g.pos _ _ a (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith) (by linarith), g.neg _ _ a (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith) (by linarith)⟩⟩

lemma InD.mono {p : ℝ × ℝ} {R' : ℝ} (h : InD c R p) (R0 : 0 ≤ R) (hR : R ≤ R') : InD c R' p := h.near R0 (u := 0) (by simp) (by simp) (by linarith)

/-- **Outward**: graphs in a disc give graphs in a disc that is larger by the factor `11/10`; the constant grows by the factor `192 (K + 1)`. -/
theorem outward (H : Sys K 𝒮) (G : Gra 𝒮 c R η w) (R0 : 0 < R) (w0 : 0 < w) (η0 : 0 < η) (η1 : 12288 * (K + 1) ^ 2 * η ≤ 1) : ∃ w' > 0, Gra 𝒮 c (11 / 10 * R) (192 * (K + 1) * η) w' := by
  have K0 := H.K0
  have k1 : 1 ≤ (K + 1) ^ 2 := one_le_pow₀ (by linarith)
  have η2 : 2 * η ≤ 1 := by nlinarith
  have η3 : 512 * (K + 1) ^ 2 * (2 * η) ≤ 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = min w (R / 4) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min w0 (by linarith)
  have rw' : r ≤ w := by rw [hr]; exact min_le_left _ _
  have rR : r ≤ R / 4 := by rw [hr]; exact min_le_right _ _
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = r / (48 * (K + 1)) := ⟨_, rfl⟩
  have ρ1 : 0 < ρ₁ := by rw [hρ₁]; positivity
  have ρ48 : 48 * (K + 1) * ρ₁ = r := by rw [hρ₁]; field_simp
  have ρr : 8 * (K + 1) * ρ₁ ≤ r := by rw [← ρ48]; nlinarith
  have base : ∀ p, InD c R p → ∀ σ ∈ 𝒮, σ p = 0 → Calm σ p (2 * η) r := fun p hp σ hσ h => by
    obtain ⟨f, g⟩ := G p hp σ hσ h
    exact (g.calm η0 η2 w0).mono rw'
  have base' : ∀ p, InD c R p → ∀ σ ∈ 𝒮, σ p = 0 → Calm σ p (192 * (K + 1) * η) (ρ₁ / 2) := fun p hp σ hσ h => by
    refine (base p hp σ hσ h).wider (by linarith) (by nlinarith) ?_
    rw [show 192 * (K + 1) * η / (2 * η) = 96 * (K + 1) by field_simp; norm_num]; linarith
  have all : ∀ p, InD c (12 / 10 * R) p → ∀ σ ∈ 𝒮, σ p = 0 → Calm σ p (192 * (K + 1) * η) (ρ₁ / 2) := fun p hp => by
    obtain ⟨V, hV⟩ : ∃ V, V = |p.1 - c.1| + |p.2 - c.2| + 1 := ⟨_, rfl⟩
    have a1 := abs_nonneg (p.1 - c.1)
    have a2 := abs_nonneg (p.2 - c.2)
    have V0 : 0 < V := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (V * (64 * (K + 1)) / ρ₁)
    have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    rw [div_lt_iff₀ ρ1] at hN
    have st : V / N * (64 * (K + 1)) ≤ ρ₁ := by rw [div_mul_eq_mul_div, div_le_iff₀ N0]; linarith
    have ind : ∀ k : ℕ, k ≤ N → ∀ σ ∈ 𝒮, σ (c.1 + k / N * (p.1 - c.1), c.2 + k / N * (p.2 - c.2)) = 0 → Calm σ (c.1 + k / N * (p.1 - c.1), c.2 + k / N * (p.2 - c.2)) (192 * (K + 1) * η) (ρ₁ / 2) := fun k => by
      induction k with
      | zero => exact fun _ => base' _ (by simp [InD]; positivity)
      | succ k ih =>
        intro hk σ₁ h₁ hz
        obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((k + 1 : ℕ) : ℝ) / N := ⟨_, rfl⟩
        have s0 : 0 ≤ s := by rw [hs]; positivity
        have s1 : s ≤ 1 := by rw [hs, div_le_one N0]; exact_mod_cast hk
        rw [← hs] at hz ⊢
        obtain ⟨x, hx⟩ : ∃ x, x = s * (p.1 - c.1) := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y, y = s * (p.2 - c.2) := ⟨_, rfl⟩
        rw [← hx, ← hy] at hz ⊢
        have xy : x ^ 2 + y ^ 2 ≤ (12 / 10 * R) ^ 2 := by
          have : x ^ 2 + y ^ 2 = s ^ 2 * ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) := by rw [hx, hy]; ring
          rw [this]
          exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ s0 s1)).trans hp
        by_cases hin : InD c R (c.1 + x, c.2 + y)
        · exact base' _ hin σ₁ h₁ hz
        have out : R ^ 2 < x ^ 2 + y ^ 2 := by simpa [InD] using hin
        obtain ⟨σ₀, h₀, e₀⟩ := H.cov (c.1 + (x + y) / 2, c.2 + (y - x) / 2)
        obtain ⟨σ₂, h₂, e₂⟩ := H.cov (c.1 + (x - y) / 2, c.2 + (x + y) / 2)
        obtain ⟨σ, hσ, e⟩ := H.cov (c.1 + k / N * (p.1 - c.1), c.2 + k / N * (p.2 - c.2))
        have ca := ih (by omega) σ hσ e
        have dif : s - k / N = 1 / N := by rw [hs]; push_cast; ring
        have near : ∀ t : ℝ, |t| ≤ V → |s * t - k / N * t| * (64 * (K + 1)) ≤ ρ₁ := fun t ht => by
          rw [← sub_mul, dif, abs_mul, abs_of_pos (by positivity)]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) st
          rw [div_mul_eq_mul_div, one_mul]
          exact div_le_div_of_nonneg_right ht N0.le
        have n1 := near (p.1 - c.1) (by linarith)
        have n2 := near (p.2 - c.2) (by linarith)
        rw [← hx] at n1
        rw [← hy] at n2
        have big : R / 2 < max |(x + y) / 2| |(x - y) / 2| := by
          by_contra j
          rw [not_lt, max_le_iff, abs_le, abs_le] at j
          have : ((x + y) / 2) ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith [j.1.1]) j.1.2
          have : ((x - y) / 2) ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith [j.2.1]) j.2.2
          nlinarith
        have := ParW569.near H h₀ h₁ h₂ (base _ (by simp only [InD]; nlinarith) σ₀ h₀ e₀) (base _ (by simp only [InD]; nlinarith) σ₂ h₂ e₂) (z₁ := (c.1 + x, c.2 + y)) ⟨by simp only []; ring, by simp only []; ring⟩ (by
          rcases lt_max_iff.1 big with j | j
          · left; rw [show (c.1 + x, c.2 + y).2 - (c.1 + (x + y) / 2, c.2 + (y - x) / 2).2 = (x + y) / 2 by simp only []; ring]; linarith
          · right; rw [show (c.1 + x, c.2 + y).2 - (c.1 + (x - y) / 2, c.2 + (x + y) / 2).2 = -((x - y) / 2) by simp only []; ring, abs_neg]; linarith) (by linarith) η3 (ρ₀ := ρ₁ / 4) (ρ₁ := ρ₁) (by linarith) (by linarith) ρr hz hσ ca (by positivity) (by nlinarith) (by linarith)
          (by rw [show (c.1 + x, c.2 + y).1 - (c.1 + ↑k / ↑N * (p.1 - c.1), c.2 + ↑k / ↑N * (p.2 - c.2)).1 = x - ↑k / ↑N * (p.1 - c.1) by simp only []; ring]; nlinarith [abs_nonneg (x - ↑k / ↑N * (p.1 - c.1)), mul_nonneg K0 (abs_nonneg (x - ↑k / ↑N * (p.1 - c.1)))])
          (by rw [show (c.1 + x, c.2 + y).2 - (c.1 + ↑k / ↑N * (p.1 - c.1), c.2 + ↑k / ↑N * (p.2 - c.2)).2 = y - ↑k / ↑N * (p.2 - c.2) by simp only []; ring]; linarith)
        rwa [show 96 * (K + 1) * (2 * η) = 192 * (K + 1) * η by ring] at this
    have := ind N le_rfl
    rw [div_self N0.ne', one_mul, one_mul, add_sub_cancel, add_sub_cancel, Prod.mk.eta] at this
    exact this
  -- calm near every point of the smaller disc, hence graphs
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = min (ρ₁ / 2) (R / 20) := ⟨_, rfl⟩
  have r10 : 0 < r₁ := by rw [hr₁]; exact lt_min (by linarith) (by linarith)
  refine ⟨r₁ / (4 * (K + 1)), by positivity, fun p hp σ hσ h => ?_⟩
  refine graph H hσ h (by positivity) (by nlinarith) r10 (fun q hq q1 q2 => (all q (hp.near (by linarith) q1 q2 ?_) σ hσ hq).mono (by rw [hr₁]; exact min_le_left _ _)) (by field_simp; rfl) (by positivity)
  have : r₁ ≤ R / 20 := by rw [hr₁]; exact min_le_right _ _
  linarith

#print axioms near
#print axioms outward
end Gap.ParW569
