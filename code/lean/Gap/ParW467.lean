import Mathlib
import Gap.Round42

/-!
# ParW467: two functions without a cell, for every level

Paper: "Foliations of the plane without stable squares", Section 10: a step of the theorem `theorem3` (ParW639).

* `unicoherent`: a compact Hausdorff, locally path connected, simply connected space is unicoherent: if two closed connected sets cover it, their intersection is connected. (Not in Mathlib. Proof: if the intersection splits, glue `h/2` and `-h/2` to a map to the circle and lift it.)
* `Cell R u v b c`: **a cell of `(u, v)` at the values `(b, c)` in `R`**: four points of `R`, joined in this order inside `R` by paths on which `v < c`, `u > b`, `v > c`, `u < b`. So `(u - b, v - c)` has winding number `±1` on a loop.
* `cell_zero`: in a rectangle a cell contains a point with `u = b`, `v = c` (Poincaré-Miranda).
* **`lemma1`**: `v x₁ < β < v x₂`. There is a connected set `S` on which `v = β`, which every connected set through `x₁`, `x₂` meets, and on which EVERY continuous `u` without cell with `v` is constant. `S` depends on `v`, `x₁`, `x₂`, `β` only; no level is excepted.

The loop of a cell may cross itself. The degree on the loop is `±1`, and `cell_zero` finds the common value. With this definition no plane topology (Jordan, Janiszewski) is needed.
**Assumed:** nothing.
Only the axioms `propext`, `Classical.choice`, `Quot.sound` are used.
-/

set_option linter.all false
set_option maxHeartbeats 1000000
open Set Filter Topology

namespace Gap.ParW467

/-! ## PART 1. Unicoherence -/

lemma int_const {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsPreconnected A) {f : X → ℝ} (cf : ContinuousOn f A) (h : ∀ x ∈ A, ∃ n : ℤ, f x = n) {x y : X} (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  have key : ∀ x ∈ A, ∀ y ∈ A, ¬ f x < f y := fun x hx y hy l => by
    obtain ⟨n, hn⟩ := h x hx; obtain ⟨m, hm⟩ := h y hy
    have nm : n + 1 ≤ m := by rw [hn, hm] at l; exact_mod_cast l
    have nm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast nm
    obtain ⟨z, hz, e⟩ := hA.intermediate_value hx hy cf (show (n : ℝ) + 1 / 2 ∈ Icc (f x) (f y) by rw [hn, hm]; constructor <;> linarith)
    obtain ⟨k, hk⟩ := h z hz
    rw [hk] at e
    have a : (n : ℝ) < k := by linarith
    have b : (k : ℝ) < n + 1 := by linarith
    have a : n < k := by exact_mod_cast a
    have b : k < n + 1 := by exact_mod_cast b
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

lemma meets_frontier {Y : Type*} [TopologicalSpace Y] {T H : Set Y} (hT : IsPreconnected T) {x y : Y} (hy : y ∈ T) (yH : y ∈ H) (hx : x ∈ T) (xH : x ∉ H) : (T ∩ frontier H).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have nf : ∀ z ∈ T, z ∉ frontier H := fun z hz h => (hn ▸ (⟨hz, h⟩ : z ∈ T ∩ frontier H) : z ∈ (∅ : Set Y))
  obtain ⟨z, -, hz, hz'⟩ := hT (interior H) (closure H)ᶜ isOpen_interior isClosed_closure.isOpen_compl (fun z hz => by
    by_cases h : z ∈ closure H
    · exact Or.inl (by by_contra h'; exact nf z hz ⟨h, h'⟩)
    · exact Or.inr h) ⟨y, hy, by by_contra h; exact nf y hy ⟨subset_closure yH, h⟩⟩ ⟨x, hx, fun h => nf x hx ⟨h, fun h' => xH (interior_subset h')⟩⟩
  exact hz' (subset_closure (interior_subset hz))

instance : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
instance : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]

/-- **Unicoherence.** -/
theorem unicoherent {A B : Set X} (cA : IsClosed A) (cB : IsClosed B) (hA : IsPreconnected A) (hB : IsPreconnected B) (hAB : A ∪ B = univ) : IsPreconnected (A ∩ B) := by
  classical
  rw [isPreconnected_closed_iff]
  rintro t t' ct ct' cov ⟨x, hx, xt⟩ ⟨y, hy, yt⟩
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  obtain ⟨h, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed ((cA.inter cB).inter ct) ((cA.inter cB).inter ct') (disjoint_left.2 fun z hz hz' => (hn ▸ (⟨hz.1, hz.2, hz'.2⟩ : z ∈ A ∩ B ∩ (t ∩ t')) : z ∈ (∅ : Set X)))
  let φ : X → AddCircle (1 : ℝ) := fun z => if z ∈ A then ((h z / 2 : ℝ) : AddCircle (1 : ℝ)) else ((-(h z / 2) : ℝ) : AddCircle (1 : ℝ))
  have half : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have onB : ∀ z ∈ B, φ z = ((-(h z / 2) : ℝ) : AddCircle (1 : ℝ)) := fun z hz => by
    by_cases za : z ∈ A
    · simp only [φ, if_pos za]
      rcases cov ⟨za, hz⟩ with k | k
      · have : h z = 0 := h0 ⟨⟨za, hz⟩, k⟩
        rw [this]; simp
      · have : h z = 1 := h1 ⟨⟨za, hz⟩, k⟩
        rw [this]; exact half
    · simp only [φ, if_neg za]
  have onA : ∀ z ∈ A, φ z = ((h z / 2 : ℝ) : AddCircle (1 : ℝ)) := fun z hz => by simp only [φ, if_pos hz]
  have cq : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' 1
  have ch := h.continuous
  have cφ : Continuous φ := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ cA cB
    · exact (cq.comp (by fun_prop : Continuous fun z => h z / 2)).continuousOn.congr onA
    · exact (cq.comp (by fun_prop : Continuous fun z => -(h z / 2))).continuousOn.congr onB
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts (⟨φ, cφ⟩ : C(X, AddCircle (1 : ℝ))) x (h x / 2) (onA x hx.1).symm
  have hF : ∀ z, ((F z : ℝ) : AddCircle (1 : ℝ)) = φ z := fun z => congrFun hF z
  have cF := F.continuous
  have iA := int_const hA (f := fun z => F z - h z / 2) (by fun_prop) (fun z hz => by
    have := hF z
    rw [onA z hz, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at this
    obtain ⟨n, hn⟩ := this; exact ⟨n, by rw [← hn]; simp⟩) hx.1 hy.1
  have iB := int_const hB (f := fun z => F z + h z / 2) (by fun_prop) (fun z hz => by
    have := hF z
    rw [onB z hz, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at this
    obtain ⟨n, hn⟩ := this; exact ⟨n, by rw [sub_neg_eq_add] at hn; rw [← hn]; simp⟩) hx.2 hy.2
  have hx0 : h x = 0 := h0 ⟨hx, xt⟩
  have hy1 : h y = 1 := h1 ⟨hy, yt⟩
  simp only [hx0, hy1] at iA iB
  linarith

/-! ## PART 2. Cells -/

/-- **A cell** of `(u, v)` at the values `(b, c)` in the set `R`. -/
def Cell {Y : Type*} [TopologicalSpace Y] (R : Set Y) (u v : Y → ℝ) (b c : ℝ) : Prop :=
  ∃ P₁ P₂ P₃ P₄ : Y, JoinedIn (R ∩ {x | v x < c}) P₁ P₂ ∧ JoinedIn (R ∩ {x | b < u x}) P₂ P₃ ∧ JoinedIn (R ∩ {x | c < v x}) P₃ P₄ ∧ JoinedIn (R ∩ {x | u x < b}) P₄ P₁

lemma Cell.map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {R : Set Y} {R' : Set Z} {u v : Z → ℝ} {b c : ℝ} {ψ : Y → Z} (cψ : Continuous ψ) (hψ : MapsTo ψ R R') (h : Cell R (u ∘ ψ) (v ∘ ψ) b c) : Cell R' u v b c := by
  have key : ∀ {A : Set Y} {B : Set Z} {P Q : Y}, MapsTo ψ A B → JoinedIn A P Q → JoinedIn B (ψ P) (ψ Q) := fun hm ⟨γ, hγ⟩ => ⟨γ.map cψ, fun t => hm (hγ t)⟩
  obtain ⟨P₁, P₂, P₃, P₄, h1, h2, h3, h4⟩ := h
  exact ⟨ψ P₁, ψ P₂, ψ P₃, ψ P₄, key (fun x hx => ⟨hψ hx.1, hx.2⟩) h1, key (fun x hx => ⟨hψ hx.1, hx.2⟩) h2, key (fun x hx => ⟨hψ hx.1, hx.2⟩) h3, key (fun x hx => ⟨hψ hx.1, hx.2⟩) h4⟩

lemma Cell.mono {Y : Type*} [TopologicalSpace Y] {R R' : Set Y} {u v : Y → ℝ} {b c : ℝ} (hR : R ⊆ R') (h : Cell R u v b c) : Cell R' u v b c := Cell.map (ψ := id) continuous_id (fun x hx => hR hx) h

/-- **A cell in a rectangle contains a common value.** -/
theorem cell_zero {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) {u v : ℝ × ℝ → ℝ} (cu : ContinuousOn u (Icc a₁ a₂ ×ˢ Icc b₁ b₂)) (cv : ContinuousOn v (Icc a₁ a₂ ×ˢ Icc b₁ b₂)) {b c : ℝ}
    (h : Cell (Icc a₁ a₂ ×ˢ Icc b₁ b₂) u v b c) : ∃ x ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, u x = b ∧ v x = c := by
  obtain ⟨P₁, P₂, P₃, P₄, ⟨γ₁, h1⟩, ⟨γ₂, h2⟩, ⟨γ₃, h3⟩, ⟨γ₄, h4⟩⟩ := h
  let k : ℝ × ℝ → ℝ × ℝ := fun z => (max a₁ (min a₂ z.1), max b₁ (min b₂ z.2))
  have ck : Continuous k := by unfold k; fun_prop
  have mk : ∀ z, k z ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂ := fun z => ⟨⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩⟩
  have ik : ∀ z ∈ Icc a₁ a₂ ×ˢ Icc b₁ b₂, k z = z := fun z hz => Prod.ext (by show max a₁ (min a₂ z.1) = z.1; rw [min_eq_right hz.1.2, max_eq_right hz.1.1]) (by show max b₁ (min b₂ z.2) = z.2; rw [min_eq_right hz.2.2, max_eq_right hz.2.1])
  -- the map of the square with the four paths on its sides
  let E : (Fin 2 → ℝ) → ℝ × ℝ := fun x => (1 - x 1) • γ₁.extend (x 0) + x 1 • γ₃.extend (1 - x 0) + (1 - x 0) • γ₄.extend (1 - x 1) + x 0 • γ₂.extend (x 1) - ((1 - x 0) * (1 - x 1)) • P₁ - (x 0 * (1 - x 1)) • P₂ - (x 0 * x 1) • P₃ - ((1 - x 0) * x 1) • P₄
  have c1 := γ₁.continuous_extend; have c2 := γ₂.continuous_extend; have c3 := γ₃.continuous_extend; have c4 := γ₄.continuous_extend
  have cE : Continuous E := by unfold E; fun_prop
  have E1 : ∀ x, x 1 = 0 → E x = γ₁.extend (x 0) := fun x h => by
    simp only [E, h, sub_zero, one_smul, zero_smul, mul_one, mul_zero, Path.extend_one, Path.extend_zero]; module
  have E2 : ∀ x, x 0 = 1 → E x = γ₂.extend (x 1) := fun x h => by
    simp only [E, h, sub_self, one_smul, zero_smul, zero_mul, one_mul, Path.extend_one, Path.extend_zero]; module
  have E3 : ∀ x, x 1 = 1 → E x = γ₃.extend (1 - x 0) := fun x h => by
    simp only [E, h, sub_self, one_smul, zero_smul, mul_zero, mul_one, Path.extend_one, Path.extend_zero]; module
  have E4 : ∀ x, x 0 = 0 → E x = γ₄.extend (1 - x 1) := fun x h => by
    simp only [E, h, sub_zero, one_smul, zero_smul, zero_mul, one_mul, Path.extend_one, Path.extend_zero]; module
  have ex : ∀ {P Q : ℝ × ℝ} (γ : Path P Q) {A : Set (ℝ × ℝ)}, (∀ t, γ t ∈ A) → ∀ s, γ.extend s ∈ A := fun γ A h s => h _
  have cK : Continuous fun x => k (E x) := ck.comp cE
  obtain ⟨x, -, hx⟩ := Gap.Round42.poincareMiranda 2 (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one) (fun x => ![u (k (E x)) - b, v (k (E x)) - c]) (by
    refine continuousOn_pi.2 fun i => Continuous.continuousOn ?_
    fin_cases i
    · exact (cu.comp_continuous cK fun x => mk _).sub continuous_const
    · exact (cv.comp_continuous cK fun x => mk _).sub continuous_const) (fun x hx i h => by
    fin_cases i
    · have h : x 0 = 0 := h
      have := ex γ₄ h4 (1 - x 1)
      show u (k (E x)) - b ≤ 0
      rw [E4 x h, ik _ this.1]; exact sub_nonpos.2 (le_of_lt this.2)
    · have h : x 1 = 0 := h
      have := ex γ₁ h1 (x 0)
      show v (k (E x)) - c ≤ 0
      rw [E1 x h, ik _ this.1]; exact sub_nonpos.2 (le_of_lt this.2)) (fun x hx i h => by
    fin_cases i
    · have h : x 0 = 1 := h
      have := ex γ₂ h2 (x 1)
      show 0 ≤ u (k (E x)) - b
      rw [E2 x h, ik _ this.1]; exact sub_nonneg.2 (le_of_lt this.2)
    · have h : x 1 = 1 := h
      have := ex γ₃ h3 (1 - x 0)
      show 0 ≤ v (k (E x)) - c
      rw [E3 x h, ik _ this.1]; exact sub_nonneg.2 (le_of_lt this.2))
  exact ⟨k (E x), mk _, sub_eq_zero.1 (congrFun hx 0), sub_eq_zero.1 (congrFun hx 1)⟩

/-! ## PART 3. The connected set `S` -/

/-- **`lemma1`, full form**: each point of `S` can be joined to `x₁` by a connected set on which `v ≤ β`. -/
theorem lemma1_full {v : X → ℝ} (cv : Continuous v) {x₁ x₂ : X} {β : ℝ} (h1 : v x₁ < β) (h2 : β < v x₂) :
    ∃ S : Set X, IsPreconnected S ∧ (∀ x ∈ S, v x = β) ∧ (∀ T, IsPreconnected T → x₁ ∈ T → x₂ ∈ T → (T ∩ S).Nonempty) ∧ (∀ x ∈ S, ∃ T, IsPreconnected T ∧ x₁ ∈ T ∧ x ∈ T ∧ ∀ y ∈ T, v y ≤ β) ∧
      ∀ u : X → ℝ, Continuous u → (∀ b c, ¬ Cell univ u v b c) → ∀ x ∈ S, ∀ y ∈ S, u x = u y := by
  have oL : IsOpen {x | v x < β} := isOpen_lt cv continuous_const
  set O := connectedComponentIn {x | v x < β} x₁ with hO
  have oO : IsOpen O := oL.connectedComponentIn
  have O1 : x₁ ∈ O := mem_connectedComponentIn h1
  have Ov : O ⊆ {x | v x < β} := connectedComponentIn_subset _ _
  have pO : IsPreconnected O := isPreconnected_connectedComponentIn
  have clO : ∀ x ∈ closure O, v x ≤ β := fun x hx => (closure_minimal (fun y hy => (Ov hy).le) (isClosed_le cv continuous_const)) hx
  have oC : IsOpen (closure O)ᶜ := isClosed_closure.isOpen_compl
  have x2 : x₂ ∈ (closure O)ᶜ := fun h => absurd (clO _ h) (not_le.2 h2)
  -- the boundary of a component of an open set is outside the set
  have bd : ∀ x ∈ (closure O)ᶜ, frontier (connectedComponentIn (closure O)ᶜ x) ⊆ closure O := fun x hx z hz => by
    by_contra hc
    have oz : IsOpen (connectedComponentIn (closure O)ᶜ z) := oC.connectedComponentIn
    have zz : z ∈ connectedComponentIn (closure O)ᶜ z := mem_connectedComponentIn hc
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hz.1 _ oz zz
    have e := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
    have : z ∈ connectedComponentIn (closure O)ᶜ x := by rw [← e]; exact zz
    exact hz.2 (by rw [oC.connectedComponentIn.interior_eq]; exact this)
  set G := connectedComponentIn (closure O)ᶜ x₂ with hG
  have oG : IsOpen G := oC.connectedComponentIn
  have G2 : x₂ ∈ G := mem_connectedComponentIn x2
  have pG : IsPreconnected G := isPreconnected_connectedComponentIn
  have GO : G ⊆ (closure O)ᶜ := connectedComponentIn_subset _ _
  have ne1 : ∀ x ∈ (closure O)ᶜ, x₁ ∉ connectedComponentIn (closure O)ᶜ x := fun x hx h => connectedComponentIn_subset _ _ h (subset_closure O1)
  -- the complement of `G` is connected
  have pC : IsPreconnected Gᶜ := by
    refine isPreconnected_of_forall x₁ fun y hy => ?_
    by_cases hc : y ∈ closure O
    · exact ⟨closure O, fun z hz hz' => GO hz' hz, subset_closure O1, hc, pO.closure⟩
    · set H := connectedComponentIn (closure O)ᶜ y
      have yH : y ∈ H := mem_connectedComponentIn hc
      have dj : Disjoint H G := disjoint_left.2 fun z hz hz' => hy (by
        have e := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
        rw [hG, ← e]; exact yH)
      obtain ⟨z, -, hz⟩ := meets_frontier (T := univ) (H := H) isPreconnected_univ (mem_univ _) yH (mem_univ _) (ne1 y hc)
      refine ⟨closure O ∪ closure H, ?_, Or.inl (subset_closure O1), Or.inr (subset_closure yH), pO.closure.union z (bd y hc hz) hz.1 isPreconnected_connectedComponentIn.closure⟩
      rintro w (hw | hw) hw'
      · exact GO hw' hw
      · exact disjoint_left.1 (dj.closure_left oG) hw hw'
  have S0 : frontier G = closure G ∩ Gᶜ := by rw [frontier, oG.interior_eq]; rfl
  have pS : IsPreconnected (frontier G) := by
    rw [S0]
    exact unicoherent isClosed_closure oG.isClosed_compl pG.closure pC (eq_univ_of_forall fun x => by
      by_cases h : x ∈ G
      · exact Or.inl (subset_closure h)
      · exact Or.inr h)
  have SO : frontier G ⊆ closure O := bd x₂ x2
  have vS : ∀ x ∈ frontier G, v x = β := fun x hx => by
    refine le_antisymm (clO x (SO hx)) (not_lt.1 fun h => ?_)
    have oH : IsOpen (connectedComponentIn {x | v x < β} x) := oL.connectedComponentIn
    have xH : x ∈ connectedComponentIn {x | v x < β} x := mem_connectedComponentIn h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (SO hx) _ oH xH
    have e := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
    have xO : x ∈ O := by rw [hO, ← e]; exact xH
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hx.1 O oO xO
    exact GO hw' (subset_closure hw)
  refine ⟨frontier G, pS, vS, fun T hT t1 t2 => meets_frontier hT t2 G2 t1 (ne1 x₂ x2), fun x hx => ⟨closure O, pO.closure, subset_closure O1, SO hx, clO⟩, fun u cu nc => ?_⟩
  -- a cell from two values on `S`
  have key : ∀ x ∈ frontier G, ∀ y ∈ frontier G, ¬ u x < u y := fun x hx y hy l => by
    obtain ⟨b, b1, b2⟩ := exists_between l
    have o1 : IsOpen {z | u z < b} := isOpen_lt cu continuous_const
    have o2 : IsOpen {z | b < u z} := isOpen_lt continuous_const cu
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (SO hx) _ o1.connectedComponentIn (mem_connectedComponentIn b1)
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (SO hy) _ o2.connectedComponentIn (mem_connectedComponentIn b2)
    have pc : ∀ {U : Set X} {z : X}, IsOpen U → z ∈ U → IsPathConnected (connectedComponentIn U z) := fun oU hz => (oU.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 hz)
    have J4 := ((pc o1 b1).joinedIn x (mem_connectedComponentIn b1) p hp)
    have J2 := ((pc o2 b2).joinedIn q hq y (mem_connectedComponentIn b2))
    obtain ⟨γ, hγ⟩ := (pc oL h1).joinedIn p hp' q hq'
    -- the path in `O` stays below a smaller level
    obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty) (cv.comp γ.continuous).continuousOn
    obtain ⟨c, c1, c2⟩ := exists_between (show v (γ t) < β from Ov (hγ t))
    have o3 : IsOpen {z | c < v z} := isOpen_lt continuous_const cv
    have inn : frontier G ⊆ connectedComponentIn {z | c < v z} y := pS.subset_connectedComponentIn hy fun z hz => by show c < v z; rw [vS z hz]; exact c2
    have J3 := (pc o3 (show c < v y by rw [vS y hy]; exact c2)).joinedIn y (inn hy) x (inn hx)
    refine nc b c ⟨p, q, y, x, ⟨γ, fun s => ⟨mem_univ _, lt_of_le_of_lt (ht (mem_univ s)) c1⟩⟩, J2.mono fun z hz => ⟨mem_univ _, connectedComponentIn_subset _ _ hz⟩, J3.mono fun z hz => ⟨mem_univ _, connectedComponentIn_subset _ _ hz⟩, J4.mono fun z hz => ⟨mem_univ _, connectedComponentIn_subset _ _ hz⟩⟩
  exact fun x hx y hy => le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- **Two functions without a cell, for every level.** -/
theorem lemma1 {v : X → ℝ} (cv : Continuous v) {x₁ x₂ : X} {β : ℝ} (h1 : v x₁ < β) (h2 : β < v x₂) :
    ∃ S : Set X, IsPreconnected S ∧ (∀ x ∈ S, v x = β) ∧ (∀ T, IsPreconnected T → x₁ ∈ T → x₂ ∈ T → (T ∩ S).Nonempty) ∧
      ∀ u : X → ℝ, Continuous u → (∀ b c, ¬ Cell univ u v b c) → ∀ x ∈ S, ∀ y ∈ S, u x = u y := by
  obtain ⟨S, h1, h2, h3, -, h4⟩ := lemma1_full cv h1 h2
  exact ⟨S, h1, h2, h3, h4⟩

/-- `lemma1` applies to the unit square. -/
example {v : unitInterval × unitInterval → ℝ} (cv : Continuous v) {x₁ x₂} {β : ℝ} (h1 : v x₁ < β) (h2 : β < v x₂) := lemma1 cv h1 h2

/-- **A cell exists**: the coordinates on a square at the value zero. -/
example : Cell (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) Prod.fst Prod.snd 0 0 := by
  have key : ∀ {P Q : ℝ × ℝ} {A : Set (ℝ × ℝ)}, segment ℝ P Q ⊆ A → JoinedIn A P Q := fun h => ((convex_segment _ _).isPathConnected ⟨_, left_mem_segment _ _ _⟩).joinedIn _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _) |>.mono h
  refine ⟨(-1, -1), (1, -1), (1, 1), (-1, 1), key ?_, key ?_, key ?_, key ?_⟩ <;>
  · rintro _ ⟨a, b, a0, b0, ab, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> simp <;> linarith

#print axioms unicoherent
#print axioms cell_zero
#print axioms lemma1
end Gap.ParW467
