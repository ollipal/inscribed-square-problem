import Mathlib

/-!
# The grid curve with 214 cells

Proposition 25 of the paper "Inscribed squares can be small". The curve is given by its 100 boundary lattice points in
order (file `code/results/tvcells/records/n214_i8.txt`); the figure of the paper shows it translated by `(2, 4)`. Everything
is decided by the kernel (`decide +kernel`; no `native_decide`, no extra axiom).

Definitions, in lattice form:
* a grid curve is a cyclic list of distinct lattice points, consecutive ones at distance 1;
  its edges are the segments between consecutive points;
* a cell `[x, x+1] × [y, y+1]` is inside if an odd number of vertical edges cross the
  horizontal ray from its centre to the right (parity count; that this is the inner domain is the
  Jordan curve theorem, not used);
* `i(J)`: the largest `k` such that a `k × k` block of cells is inside;
* `S(J)`: the largest side of a square whose four corners are lattice points of `J`.
-/

namespace Gap.Grid

abbrev Pt := ℤ × ℤ

def J214 : List Pt := [(2, 21), (3, 21), (3, 20), (3, 19), (4, 19), (5, 19), (6, 19), (7, 19), (8, 19), (9, 19), (9, 18), (9, 17), (8, 17), (7, 17), (6, 17), (5, 17), (4, 17), (4, 16), (3, 16), (3, 15), (3, 14), (3, 13), (3, 12), (4, 12), (4, 11), (5, 11), (6, 11), (7, 11), (7, 10), (8, 10), (9, 10), (10, 10), (11, 10), (11, 11), (11, 12), (11, 13), (12, 13), (13, 13), (13, 12), (13, 11), (13, 10), (13, 9), (12, 9), (12, 8), (12, 7), (13, 7), (13, 6), (12, 6), (12, 5), (12, 4), (13, 4), (14, 4), (14, 5), (15, 5), (16, 5), (17, 5), (17, 6), (18, 6), (19, 6), (20, 6), (21, 6), (21, 7), (21, 8), (21, 9), (21, 10), (21, 11), (21, 12), (21, 13), (21, 14), (20, 14), (20, 15), (19, 15), (19, 16), (18, 16), (17, 16), (16, 16), (16, 17), (16, 18), (15, 18), (15, 19), (14, 19), (14, 20), (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (12, 24), (11, 24), (10, 24), (9, 24), (8, 24), (7, 24), (6, 24), (5, 24), (4, 24), (3, 24), (2, 24), (2, 23), (2, 22)]

/-- Consecutive points (cyclically) as edges. -/
def edges (L : List Pt) : List (Pt × Pt) := L.zip (L.rotate 1)

def unitStep (e : Pt × Pt) : Bool :=
  (e.1.1 - e.2.1).natAbs + (e.1.2 - e.2.2).natAbs == 1

/-- A grid curve: distinct points, consecutive ones (cyclically) at distance 1, at least 4. -/
def IsGridCurve (L : List Pt) : Prop := L.Nodup ∧ 4 ≤ L.length ∧ ∀ e ∈ edges L, unitStep e = true

/-- Vertical edges at abscissa `> x` spanning `[y, y+1]`. -/
def crossings (L : List Pt) (x y : ℤ) : ℕ :=
  ((edges L).filter fun e => e.1.1 == e.2.1 && decide (x < e.1.1) && min e.1.2 e.2.2 == y &&
    max e.1.2 e.2.2 == y + 1).length

/-- The cell with lower-left corner `(x, y)` is inside (parity count). -/
def inside (L : List Pt) (x y : ℤ) : Bool := crossings L x y % 2 == 1

def minX (L : List Pt) : ℤ := (L.map Prod.fst).foldl min (L.headD (0, 0)).1
def maxX (L : List Pt) : ℤ := (L.map Prod.fst).foldl max (L.headD (0, 0)).1
def minY (L : List Pt) : ℤ := (L.map Prod.snd).foldl min (L.headD (0, 0)).2
def maxY (L : List Pt) : ℤ := (L.map Prod.snd).foldl max (L.headD (0, 0)).2

def rangeZ (a b : ℤ) : List ℤ := (List.range (b - a).toNat).map fun i : ℕ => a + (i : ℤ)

/-- Number of inside cells (all inside cells lie in the bounding box, `inside_mem_box`). -/
def cellCount (L : List Pt) : ℕ :=
  ((rangeZ (minX L) (maxX L)).flatMap fun x =>
    (rangeZ (minY L) (maxY L)).filter fun y => inside L x y).length

/-- A `k × k` block of inside cells with lower-left cell `(x, y)`. -/
def blockB (L : List Pt) (k : ℕ) (x y : ℤ) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j => inside L (x + i) (y + j)

/-- Lattice square on `L` with consecutive corners `p, q` turning left: the other corners are
`q + R(q - p)`, `p + R(q - p)`, `R` the rotation by 90°. (`square_turn_right`: a square turning
right is this with `p, q` exchanged, so these are all squares with four lattice corners on `L`.) -/
def rot (v : Pt) : Pt := (-v.2, v.1)

def IsLatticeSquareOn (L : List Pt) (p q : Pt) : Prop :=
  p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ q + rot (q - p) ∈ L ∧ p + rot (q - p) ∈ L

def side2 (p q : Pt) : ℤ := (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

theorem square_turn_right (L : List Pt) (p q : Pt) (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q)
    (hr : q - rot (q - p) ∈ L) (hs : p - rot (q - p) ∈ L) :
    IsLatticeSquareOn L q p ∧ side2 q p = side2 p q := by
  refine ⟨⟨hq, hp, hne.symm, ?_, ?_⟩, ?_⟩
  · convert hs using 1; ext <;> simp [rot] <;> ring
  · convert hr using 1; ext <;> simp [rot] <;> ring
  · simp [side2]; ring

theorem J214_gridCurve : IsGridCurve J214 := by
  refine ⟨?_, by decide, ?_⟩
  · decide +kernel
  · decide +kernel

theorem J214_edges : (edges J214).length = 100 := by decide +kernel

theorem J214_box : maxX J214 - minX J214 = 19 ∧ maxY J214 - minY J214 = 20 := by decide +kernel

theorem J214_cells : cellCount J214 = 214 := by decide +kernel

/-! ## `S(J_214)² = 29` -/

theorem J214_square_29 : IsLatticeSquareOn J214 (7, 24) (2, 22) ∧ side2 (7, 24) (2, 22) = 29 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

private lemma J214_squares_bool : ∀ p ∈ J214, ∀ q ∈ J214,
    (decide (p ≠ q) && decide (q + rot (q - p) ∈ J214) && decide (p + rot (q - p) ∈ J214)) = true →
      side2 p q ≤ 29 := by
  decide +kernel

theorem J214_squares_le : ∀ p q, IsLatticeSquareOn J214 p q → side2 p q ≤ 29 := by
  rintro p q ⟨hp, hq, hne, hr, hs⟩
  exact J214_squares_bool p hp q hq (by simp [hne, hr, hs])

/-! ## Inside cells lie in the bounding box -/

private lemma J214_edges_in_box : ∀ e ∈ edges J214,
    minX J214 ≤ e.1.1 ∧ e.1.1 ≤ maxX J214 ∧ minY J214 ≤ e.1.2 ∧ e.1.2 ≤ maxY J214 ∧
    minY J214 ≤ e.2.2 ∧ e.2.2 ≤ maxY J214 := by
  decide +kernel

private lemma J214_left_even : ∀ y ∈ rangeZ (minY J214) (maxY J214),
    crossings J214 (minX J214 - 1) y % 2 = 0 := by
  decide +kernel

lemma mem_rangeZ {a b y : ℤ} (h1 : a ≤ y) (h2 : y < b) : y ∈ rangeZ a b := by
  unfold rangeZ
  rw [List.mem_map]
  exact ⟨(y - a).toNat, List.mem_range.2 (show (y - a).toNat < (b - a).toNat by omega), by omega⟩

lemma crossings_congr {L : List Pt} {x x' y : ℤ}
    (h : ∀ e ∈ edges L, (x < e.1.1 ↔ x' < e.1.1)) : crossings L x y = crossings L x' y := by
  unfold crossings
  congr 1
  apply List.filter_congr
  intro e he
  have := h e he
  by_cases hx : x < e.1.1
  · simp [hx, this.1 hx]
  · simp [hx, mt this.2 hx]

theorem J214_inside_box {x y : ℤ} (h : inside J214 x y = true) :
    minX J214 ≤ x ∧ x < maxX J214 ∧ minY J214 ≤ y ∧ y < maxY J214 := by
  have hpos : crossings J214 x y ≠ 0 := by
    intro h0; simp [inside, h0] at h
  obtain ⟨e, he, hp⟩ : ∃ e ∈ edges J214, (e.1.1 == e.2.1 && decide (x < e.1.1) &&
      min e.1.2 e.2.2 == y && max e.1.2 e.2.2 == y + 1) = true := by
    have := List.length_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hpos)
    obtain ⟨e, he⟩ := this
    exact ⟨e, (List.mem_filter.1 he).1, (List.mem_filter.1 he).2⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := J214_edges_in_box e he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨-, hx⟩, hmin⟩, hmax⟩ := hp
  have hy1 : minY J214 ≤ y := by rw [← hmin]; exact le_min b3 b5
  have hy2 : y < maxY J214 := by
    have : max e.1.2 e.2.2 ≤ maxY J214 := max_le b4 b6
    omega
  refine ⟨?_, by omega, hy1, hy2⟩
  by_contra hlt
  push Not at hlt
  have heq : crossings J214 x y = crossings J214 (minX J214 - 1) y :=
    crossings_congr fun e' he' => by
      obtain ⟨c1, -⟩ := J214_edges_in_box e' he'
      constructor <;> intro <;> omega
  have := J214_left_even y (mem_rangeZ hy1 hy2)
  have hf : inside J214 x y = false := by
    unfold inside; rw [heq, this]; rfl
  rw [hf] at h; exact Bool.false_ne_true h

/-! ## `i(J_214) = 8` -/

theorem J214_block_8 : blockB J214 8 13 6 = true := by decide +kernel

private lemma J214_no9_box : ∀ x ∈ rangeZ (minX J214) (maxX J214),
    ∀ y ∈ rangeZ (minY J214) (maxY J214), blockB J214 9 x y = false := by
  decide +kernel

lemma blockB_mono {L : List Pt} {k l : ℕ} (hkl : k ≤ l) {x y : ℤ} (h : blockB L l x y = true) :
    blockB L k x y = true := by
  simp only [blockB, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi j hj => h i (by omega) j (by omega)

theorem J214_no_block {k : ℕ} (hk : 9 ≤ k) (x y : ℤ) : blockB J214 k x y = false := by
  by_contra hb
  have h9 := blockB_mono hk (Bool.not_eq_false _ ▸ hb)
  have hin : inside J214 x y = true := by
    simp only [blockB, List.all_eq_true, List.mem_range] at h9
    simpa using h9 0 (by norm_num) 0 (by norm_num)
  obtain ⟨a1, a2, a3, a4⟩ := J214_inside_box hin
  rw [J214_no9_box x (mem_rangeZ a1 a2) y (mem_rangeZ a3 a4)] at h9
  exact absurd h9 (by decide)

end Gap.Grid
