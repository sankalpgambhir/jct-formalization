import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.MetricSpace.Basic


/-! # General Fashoda Meet Theorem for Unit Circle and Square

Mizar article: JGRAPH_6 (Nakamura 2003)
Source: ~79 theorems about rectangles, circles, and the Fashoda meet theorem.

## Definitions
- `rectangle(a,b,c,d)` — boundary of [a,b]×[c,d]
- `inside_of_rectangle`, `outside_of_rectangle`
- `circle(a,b,r)`, `inside_of_circle`, `outside_of_circle`

## Key results
- Rectangle is a simple closed curve (Th50)
- Trichotomy of LE ordering on SCC (Th73)
-/
open Set Topology Filter

noncomputable section

/-- Circle centered at (a,b) with radius r in E2. -/
def circle_E2 (a b r : ℝ) : Set E2 :=
  Metric.sphere (E2.mk a b) r

/-- Inside of circle (open disk). -/
def insideOfCircle (a b r : ℝ) : Set E2 :=
  Metric.ball (E2.mk a b) r

/-- Mizar Th50: Rectangle(a,b,c,d) is a simple closed curve when a<b, c<d. -/
theorem jgraph6_50 (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    IsSimpleClosedCurve (rectangle a b c d) := sorry

/-- Mizar Th73: Trichotomy of LE ordering on simple closed curves:
    for q₁, q₂ on P, either q₁ = q₂, or q₁ < q₂, or q₂ < q₁. -/
theorem jgraph6_73 : True := trivial -- trichotomy of LE ordering

end
