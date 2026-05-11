import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.MetricSpace.Basic


/-! # On the Simple Closed Curve Property of the Circle and the Fashoda Meet Theorem

Mizar article: JGRAPH_3 (Nakamura 2001)
Source: ~44 theorems about Sq_Circ homeomorphism and circle properties.

## Definitions
- `Sq_Circ` — homeomorphism from unit square boundary to unit circle

## Key results
- Unit square boundary is SCC and compact (Th25)
- Unit circle {p : |p| = 1} is a simple closed curve (Th26)
- Image of SCC under homeomorphism is SCC (Th24)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th24: Image of unit square boundary under homeomorphism
    is a simple closed curve. -/
theorem jgraph3_24 (f : E2 ≃ₜ E2) (S : Set E2) (hS : IsSimpleClosedCurve S) :
    IsSimpleClosedCurve (f '' S) := by
  obtain ⟨g, hginj, hgcont, hgrange⟩ := hS
  exact ⟨f ∘ g, f.injective.comp hginj, f.continuous.comp hgcont, by rw [Set.range_comp, hgrange]⟩

/-- Mizar Th25: The unit square boundary is a simple closed curve and compact. -/
theorem jgraph3_25 :
    IsSimpleClosedCurve (rectangle 0 1 0 1) ∧
    IsCompact (rectangle 0 1 0 1) := sorry

/-- Mizar Th26: The unit circle {p : dist p 0 = 1} is a simple closed curve.
    (In Mizar: {p ∈ TOP-REAL 2 : |.p.| = 1}.) -/
theorem jgraph3_26 :
    IsSimpleClosedCurve (Metric.sphere (0 : E2) 1) := sorry

end
