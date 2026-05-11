import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.TopologicalPlane


/-! # Special Polygons

Mizar article: SPPOL_2 (Byliński, Nakamura 1995)
Source: 59 theorems, 16 lemmas, 5 definitions.

## Definitions
- `S-Sequence_in_R2` mode
- `is_S-P_arc_joining` — S-P arc joining two points
- `Special_polygon_in_R2` mode
- `[.r₁,r₂,s₁,s₂.]` — rectangle as special polygon

## Key results
- Reverse of special sequence is special (Th40)
- Rectangle as special polygon (Th55–56)
- S-P arcs are compact (Th57)
- SCC splits into two S-P arcs (Th59)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th40: Reverse of a special sequence is special. -/
theorem sppol2_40 (f : List E2) (hf : IsSpecialSeq f) :
    IsSpecialSeq f.reverse := sorry

/-- Mizar Th55: Rectangle [r₁,r₂,s₁,s₂] is a special polygon
    when r₁ ≠ r₂ and s₁ ≠ s₂. -/
theorem sppol2_55 (r₁ r₂ s₁ s₂ : ℝ) (hr : r₁ ≠ r₂) (hs : s₁ ≠ s₂) :
    IsSpecialPolygon [E2.mk r₁ s₁, E2.mk r₂ s₁, E2.mk r₂ s₂,
                      E2.mk r₁ s₂, E2.mk r₁ s₁] := sorry

/-- Mizar Th57: S-P arcs are compact. -/
theorem sppol2_57 (f : List E2) (hf : IsSSeq f) :
    IsCompact (polyline f) := sorry

/-- Mizar Th59: A special polygonal set splits into two S-P arcs:
    P = P₁ ∪ P₂, P₁ ∩ P₂ = {p₁, p₂}. -/
theorem sppol2_59 (f : List E2) (hf : IsSpecialCircularSeq f)
    (p₁ p₂ : E2) (hp₁ : p₁ ∈ polyline f) (hp₂ : p₂ ∈ polyline f)
    (hne : p₁ ≠ p₂) :
    ∃ A₁ A₂ : Set E2, polyline f = A₁ ∪ A₂ ∧ A₁ ∩ A₂ = {p₁, p₂} := sorry

end
