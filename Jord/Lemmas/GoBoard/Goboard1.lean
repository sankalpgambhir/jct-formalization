import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon


/-! # Introduction to Go-Board - Part I. Basic Notations

Mizar article: GOBOARD1 (Kotowicz, Nakamura 1992)
Source: 30 theorems, 4 definitions.

## Definitions
- `X_axis(f)`, `Y_axis(f)` — x/y coordinate projections of point sequences
- `Go-board` mode (non-empty matrix of points)

## Key results
- Points of a finite sequence lie on L~f (Th1)
- Row/column uniqueness in monotone Go-boards (Th2–Th3)
-/
open Set Topology Filter

noncomputable section

/-- X-axis projection: extract x-coordinates from a list of E2 points. -/
def xAxis (f : List E2) : List ℝ := f.map E2.x

/-- Y-axis projection: extract y-coordinates from a list of E2 points. -/
def yAxis (f : List E2) : List ℝ := f.map E2.y

/-- Mizar Th1: Points of f lie on L~f for sequences of length ≥ 2. -/
theorem goboard1_1 (f : List E2) (hf : f.length ≥ 2) (i : ℕ) (hi : i < f.length) :
    f[i] ∈ polyline f := sorry

/-- Mizar Th2: In an X-increasing-in-column Go-board, the column index
    of a point is uniquely determined by its x-coordinate. -/
theorem goboard1_2 {m n : ℕ} (G : GoBoard m n) (p : E2)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n)
    (hp₁ : p = G.points i₁ j₁) (hp₂ : p = G.points i₂ j₂) :
    i₁ = i₂ := sorry

/-- Mizar Th3: In a Y-increasing-in-line Go-board, the row index is unique. -/
theorem goboard1_3 {m n : ℕ} (G : GoBoard m n) (p : E2)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n)
    (hp₁ : p = G.points i₁ j₁) (hp₂ : p = G.points i₂ j₂) :
    j₁ = j₂ := sorry

end
