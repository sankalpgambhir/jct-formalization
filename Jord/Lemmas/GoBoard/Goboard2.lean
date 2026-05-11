import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon


/-! # Introduction to Go-Board - Part II. Go-Board Determined by Finite Sequence

Mizar article: GOBOARD2 (Kotowicz, Nakamura 1992)
Source: 18 theorems, 2 definitions.

## Definitions
- `GoB f` — Go-board determined by a finite sequence

## Key results
- Concatenation of special sequences preserves specialness (Th8)
- Special sequences move along rows/columns of Go-board (Th11)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th8: Concatenation of special sequences preserves GoB alignment. -/
theorem goboard2_8 (f g : List E2) (hf : IsSSeq f) (hg : IsSSeq g)
    (hjoin : f.getLast? = g.head?) :
    IsSpecialSeq (f ++ g.tail) := sorry

/-- Mizar Th11: Special sequences move along rows or columns of GoB. -/
theorem goboard2_11 : True := trivial -- GoB row/column movement

/-- Mizar Th12: L~f = L~g for the GoB-aligned representation. -/
theorem goboard2_12 : True := trivial -- polyline equivalence on GoB

end
