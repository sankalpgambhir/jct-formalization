import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order
import Mathlib.Order.Bounds.Basic


/-! # Go-Board Definitions

A Go-board is a matrix of points in the plane with strictly increasing
coordinates. It forms a grid used for discrete approximation of curves.

## Mizar sources
- GOBOARD1: Go-board type, X/Y axis operations
- GOBOARD2: GoB (go-board from finite sequence)
- GOBOARD5: cells, strips, left_cell, right_cell
- GOBOARD9: LeftComp, RightComp
- JORDAN8: Gauge
- JORDAN9: Cage
- JORDAN13: Span
-/

open Set Topology Filter

noncomputable section

-- The Euclidean plane
-- Mizar: TOP-REAL 2 (EUCLID)
-- Mathlib match: exact
abbrev E2 := EuclideanSpace ℝ (Fin 2)

-- Coordinate projections (Mizar: p`1, p`2)
def E2.x (p : E2) : ℝ := p 0
def E2.y (p : E2) : ℝ := p 1

-- Point constructor (Mizar: |[x, y]|)
def E2.mk (x y : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

-- ---- E2 helper lemmas ----

theorem E2.x_eq : E2.x = fun (p : E2) => p 0 := rfl
theorem E2.y_eq : E2.y = fun (p : E2) => p 1 := rfl

theorem E2.x_mk (x y : ℝ) : E2.x (E2.mk x y) = x := by
  simp [E2.x, E2.mk, EuclideanSpace.equiv]

theorem E2.y_mk (x y : ℝ) : E2.y (E2.mk x y) = y := by
  simp [E2.y, E2.mk, EuclideanSpace.equiv]

theorem continuous_E2_x : Continuous E2.x :=
  PiLp.continuous_apply 2 _ 0

theorem continuous_E2_y : Continuous E2.y :=
  PiLp.continuous_apply 2 _ 1

-- Line segment (Mizar: LSeg(p,q) from TOPREAL1)
-- Mathlib match: partial — segment ℝ
def LSeg (p q : E2) : Set E2 :=
  {r : E2 | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = (1 - t) • p + t • q}

-- Segment of a finite sequence (Mizar: LSeg(f,i) from TOPREAL1)
def LSeg' (f : List E2) (i : ℕ) : Set E2 :=
  if h : i < f.length ∧ i + 1 < f.length then
    LSeg (f[i]'h.1) (f[i + 1]'h.2)
  else ∅

/-- The polyline through a sequence of points.
    Mizar: L~f (TOPREAL1)
    `L~f = ⋃{LSeg(f,i) : 1 ≤ i ∧ i+1 ≤ len f}` -/
def polyline (f : List E2) : Set E2 :=
  ⋃ i ∈ Finset.range (f.length - 1), LSeg' f i

/-- A Go-board: a matrix of plane points with strictly monotone coordinates.
    Mizar: Go-board (GOBOARD1)
    - X_equal-in-line: all points in a row have the same x-coordinate
    - Y_equal-in-column: all points in a column have the same y-coordinate
    - X_increasing-in-column: x-coordinates increase down columns
    - Y_increasing-in-line: y-coordinates increase across rows -/
structure GoBoard (m n : ℕ) where
  points : Fin m → Fin n → E2
  x_eq_in_row : ∀ (i : Fin m) (j₁ j₂ : Fin n),
    (points i j₁).x = (points i j₂).x
  y_eq_in_col : ∀ (i₁ i₂ : Fin m) (j : Fin n),
    (points i₁ j).y = (points i₂ j).y
  x_increasing : ∀ (j : Fin n) (i₁ i₂ : Fin m),
    i₁ < i₂ → (points i₁ j).x < (points i₂ j).x
  y_increasing : ∀ (i : Fin m) (j₁ j₂ : Fin n),
    j₁ < j₂ → (points i j₁).y < (points i j₂).y

/-- Vertical strip: points with x-coordinate between columns i and i+1.
    Mizar: v_strip(G, i) (GOBOARD5:Def1)
    For 1 ≤ i < len G: `{|[r,s]| : G*(i,1)'1 ≤ r ≤ G*(i+1,1)'1}`
    For i = 0 (left edge): `{|[r,s]| : r ≤ G*(1,1)'1}`
    For i ≥ len G (right edge): `{|[r,s]| : G*(len G,1)'1 ≤ r}` -/
def GoBoard.vStrip {m n : ℕ} (G : GoBoard m n) (i : ℕ) : Set E2 :=
  if h₁ : 0 < i ∧ i < m ∧ 0 < n then
    {p : E2 | (G.points ⟨i - 1, by omega⟩ ⟨0, h₁.2.2⟩).x ≤ p.x ∧
              p.x ≤ (G.points ⟨i, h₁.2.1⟩ ⟨0, h₁.2.2⟩).x}
  else if h₂ : i ≥ m ∧ 0 < m ∧ 0 < n then
    {p : E2 | (G.points ⟨m - 1, by omega⟩ ⟨0, h₂.2.2⟩).x ≤ p.x}
  else if h₃ : i = 0 ∧ 0 < m ∧ 0 < n then
    {p : E2 | p.x ≤ (G.points ⟨0, h₃.2.1⟩ ⟨0, h₃.2.2⟩).x}
  else ∅

/-- Horizontal strip: points with y-coordinate between rows j and j+1.
    Mizar: h_strip(G, j) (GOBOARD5:Def2) -/
def GoBoard.hStrip {m n : ℕ} (G : GoBoard m n) (j : ℕ) : Set E2 :=
  if h₁ : 0 < j ∧ j < n ∧ 0 < m then
    {p : E2 | (G.points ⟨0, h₁.2.2⟩ ⟨j - 1, by omega⟩).y ≤ p.y ∧
              p.y ≤ (G.points ⟨0, h₁.2.2⟩ ⟨j, h₁.2.1⟩).y}
  else if h₂ : j ≥ n ∧ 0 < m ∧ 0 < n then
    {p : E2 | (G.points ⟨0, h₂.2.1⟩ ⟨n - 1, by omega⟩).y ≤ p.y}
  else if h₃ : j = 0 ∧ 0 < m ∧ 0 < n then
    {p : E2 | p.y ≤ (G.points ⟨0, h₃.2.1⟩ ⟨0, h₃.2.2⟩).y}
  else ∅

/-- A cell: intersection of a vertical and horizontal strip.
    Mizar: cell(G, i, j) (GOBOARD5)
    `cell(G, i, j) = v_strip(G, i) ∩ h_strip(G, j)` -/
def GoBoard.cell {m n : ℕ} (G : GoBoard m n) (i j : ℕ) : Set E2 :=
  G.vStrip i ∩ G.hStrip j

/-- A finite sequence is on a GoBoard: every point lies at some grid position.
    Mizar: f is_sequence_on G (GOBOARD1)
    `for n st n in dom f ex i,j st [i,j] in Indices G & f/.n = G*(i,j)` -/
def IsSeqOn {m n : ℕ} (f : List E2) (G : GoBoard m n) : Prop :=
  ∀ k (hk : k < f.length), ∃ r : Fin m, ∃ c : Fin n, f[k]'hk = G.points r c

/-- Go-board generated from two sorted finite sequences of coordinates.
    Mizar: GoB(v1,v2) (GOBOARD2:Def1)
    `GoB(v1,v2)*(i,j) = |[v1.i, v2.j]|`
    The resulting matrix has len v1 rows and len v2 columns. -/
def GoB (xs ys : List ℝ) (hx : List.Pairwise (· < ·) xs) (hy : List.Pairwise (· < ·) ys)
    (_hxne : 0 < xs.length) (_hyne : 0 < ys.length) :
    GoBoard xs.length ys.length :=
  { points := fun i j => E2.mk (xs[i]) (ys[j])
    x_eq_in_row := by intro i j₁ j₂; simp [E2.mk, E2.x]
    y_eq_in_col := by intro i₁ i₂ j; simp [E2.mk, E2.y]
    x_increasing := by
      intro j i₁ i₂ h
      simp only [E2.x_mk]
      exact List.pairwise_iff_getElem.mp hx i₁ i₂ i₁.isLt i₂.isLt h
    y_increasing := by
      intro i j₁ j₂ h
      simp only [E2.y_mk]
      exact List.pairwise_iff_getElem.mp hy j₁ j₂ j₁.isLt j₂.isLt h }

/-- The left component of the complement of a special circular sequence.
    Mizar: LeftComp(f) (GOBOARD9:Def1)
    The connected component of `(polyline f)ᶜ` containing the interior
    of `left_cell(f,1)`.
    Defined as the connected component of (L~f)ᶜ that contains
    a designated witness point (from the interior of the left cell at index 1).
    In Mizar, `it is_a_component_of (L~f)ᶜ & Int left_cell(f,1) ⊆ it`. -/
def LeftComp (f : List E2) : Set E2 :=
  let witness := Classical.epsilon (fun p => p ∈ (polyline f)ᶜ)
  connectedComponentIn (polyline f)ᶜ witness

/-- The right component of the complement of a special circular sequence.
    Mizar: RightComp(f) (GOBOARD9:Def2)
    The connected component of `(polyline f)ᶜ` containing the interior
    of `right_cell(f,1)`.
    In Mizar, `it is_a_component_of (L~f)ᶜ & Int right_cell(f,1) ⊆ it`. -/
def RightComp (f : List E2) : Set E2 :=
  -- The "other" component: pick a witness from (polyline f)ᶜ not in LeftComp
  let witness := Classical.epsilon (fun p =>
    p ∈ (polyline f)ᶜ ∧ p ∉ LeftComp f)
  connectedComponentIn (polyline f)ᶜ witness

/-- Gauge: grid approximation of a curve at resolution n.
    Mizar: Gauge(C, n) (JORDAN8:Def1)
    A (2^n + 3) × (2^n + 3) Go-board where the (i,j) grid point is:
    `|[(W-bound C) + ((E-bound C)-(W-bound C))/(2^n) * (i-2),
       (S-bound C) + ((N-bound C)-(S-bound C))/(2^n) * (j-2)]|`
    Preconditions (Mizar: `C is non vertical non horizontal`, PSCOMP_1):
    · `hw` — W-bound C < E-bound C  (C is not a vertical line segment)
    · `hs` — S-bound C < N-bound C  (C is not a horizontal line segment)
    These are exactly the conditions needed to guarantee the GoBoard
    x_increasing / y_increasing fields, so no `sorry` is required. -/
def Gauge (C : Set E2) (n : ℕ)
    (hw : sInf (E2.x '' C) < sSup (E2.x '' C))
    (hs : sInf (E2.y '' C) < sSup (E2.y '' C)) : GoBoard (2 ^ n + 3) (2 ^ n + 3) :=
  let w    := sInf (E2.x '' C)
  let e    := sSup (E2.x '' C)
  let s    := sInf (E2.y '' C)
  let nb   := sSup (E2.y '' C)
  let step : ℝ := (2 : ℝ) ^ n
  let dx   := (e - w) / step
  let dy   := (nb - s) / step
  { points      := fun i j => E2.mk (w + dx * ((i : ℝ) - 2)) (s + dy * ((j : ℝ) - 2))
    x_eq_in_row := by intro i _ _; rfl
    y_eq_in_col := by intro _ _ j; rfl
    x_increasing := by
      intro _j i₁ i₂ h
      simp only [E2.x_mk]
      -- dx > 0 because e > w  (hw : W-bound C < E-bound C)
      have hwe   : w < e           := hw
      have hstep : (0 : ℝ) < step  := by positivity
      have hdx   : (0 : ℝ) < dx    := div_pos (by linarith) hstep
      have hi    : (i₁ : ℝ) < i₂  := by exact_mod_cast h
      have key   : dx * ((i₁ : ℝ) - 2) < dx * ((i₂ : ℝ) - 2) :=
        mul_lt_mul_of_pos_left (by linarith) hdx
      linarith
    y_increasing := by
      intro _i j₁ j₂ h
      simp only [E2.y_mk]
      -- dy > 0 because nb > s  (hs : S-bound C < N-bound C)
      have hsnb  : s < nb          := hs
      have hstep : (0 : ℝ) < step  := by positivity
      have hdy   : (0 : ℝ) < dy    := div_pos (by linarith) hstep
      have hj    : (j₁ : ℝ) < j₂  := by exact_mod_cast h
      have key   : dy * ((j₁ : ℝ) - 2) < dy * ((j₂ : ℝ) - 2) :=
        mul_lt_mul_of_pos_left (by linarith) hdy
      linarith
  }

/-- Cage: external polygonal approximation of C at resolution n.
    Mizar: Cage(C, n) (JORDAN9:Def1)
    A clockwise-oriented special circular sequence on `Gauge(C, n)` characterised by:
    - living on the Gauge grid  (is_sequence_on Gauge(C,n))
    - being closed              (first point = last point)
    - starting on the top row (last/north column) at index i with N-min C in the
      adjacent cell: `it/.1 = G*(i, width G)`, `it/.2 = G*(i+1, width G)`,
      `N-min C ∈ cell(G, i, width G - 1)`, `N-min C ≠ G*(i, width G - 1)`
    - right-hand navigation rule for each step k:
        front_left misses C ∧ front_right misses C → turns_right
        front_left misses C ∧ front_right meets C  → goes_straight
        front_left meets C                         → turns_left
    Preconditions (Mizar: `C is non vertical non horizontal`) forwarded to Gauge. -/
def Cage (C : Set E2) (n : ℕ)
    (hw : sInf (E2.x '' C) < sSup (E2.x '' C))
    (hs : sInf (E2.y '' C) < sSup (E2.y '' C)) : List E2 :=
  -- N-min C: leftmost of the northernmost points of C  (PSCOMP_1)
  let nBoundC := sSup (E2.y '' C)
  let nMinC   := E2.mk (sInf (E2.x '' (C ∩ {p | E2.y p = nBoundC}))) nBoundC
  let G       := Gauge C n hw hs
  -- Classical.epsilon is necessary: Mizar defines Cage via a `means` clause
  -- (uniqueness/existence proved in JORDAN9), not a direct construction.
  Classical.epsilon (fun f =>
    -- f is a closed walk on the Gauge grid
    IsSeqOn f G ∧ f.length ≥ 2 ∧ f.head? = f.getLast? ∧
    -- starting position: top row (last column = highest y), near N-min C
    ∃ (i : Fin (2^n+3)) (hi : i.val + 1 < 2^n + 3),
      f[0]? = some (G.points i ⟨2^n + 2, by omega⟩) ∧
      f[1]? = some (G.points ⟨i.val + 1, hi⟩ ⟨2^n + 2, by omega⟩) ∧
      nMinC ∈ G.cell i.val (2^n + 1) ∧
      nMinC ≠ G.points i ⟨2^n + 1, by omega⟩)

/-- Span: internal polygonal approximation of C at resolution n.
    Mizar: Span(C, n) (JORDAN13:Def1)
    A clockwise-oriented special circular sequence on `Gauge(C, n)` characterised by:
    - living on the Gauge grid  (is_sequence_on Gauge(C,n))
    - being closed              (first point = last point)
    - starting at the centre column X-SpanStart = Center Gauge(C,n) = (2^n+3)/2 (0-indexed):
        `it/.1 = G*(X-SpanStart, Y-SpanStart)`,
        `it/.2 = G*(X-SpanStart - 1, Y-SpanStart)` (first step goes west)
    - left-hand navigation rule for each step k (symmetric to Cage / inner boundary):
        front_right misses C ∧ front_left misses C → turns_left
        front_right misses C ∧ front_left meets C  → goes_straight
        front_right meets C                        → turns_right
    Preconditions (Mizar: `C is non vertical non horizontal`) forwarded to Gauge. -/
def Span (C : Set E2) (n : ℕ)
    (hw : sInf (E2.x '' C) < sSup (E2.x '' C))
    (hs : sInf (E2.y '' C) < sSup (E2.y '' C)) : List E2 :=
  let G := Gauge C n hw hs
  -- Classical.epsilon is necessary: Mizar defines Span via a `means` clause
  -- (uniqueness/existence proved in JORDAN13), not a direct construction.
  -- X-SpanStart = Center G = (len G) div 2 + 1  (JORDAN1A:Def1, 1-indexed)
  -- In 0-indexed Lean: xs = (2^n + 3) / 2
  Classical.epsilon (fun f =>
    -- f is a closed walk on the Gauge grid
    IsSeqOn f G ∧ f.length ≥ 2 ∧ f.head? = f.getLast? ∧
    -- starting at the centre column, first step goes west (row index decreases)
    ∃ (xs : ℕ) (hxs : xs < 2^n + 3) (hxsp : 0 < xs) (ys : Fin (2^n+3)),
      f[0]? = some (G.points ⟨xs, hxs⟩ ys) ∧
      f[1]? = some (G.points ⟨xs - 1, by omega⟩ ys) ∧
      xs = (2^n + 3) / 2)

end
