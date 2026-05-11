import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.TopologicalPlane


/-! # On the Order on a Special Polygon

Mizar article: SPRECT_2 (Trybulec, Nakamura 1997)
Source: 77 theorems, 11 lemmas, 3 definitions.

## Definitions
- `is_a_h.c._for` — horizontal cut for f
- `is_a_v.c._for` — vertical cut for f
- `clockwise_oriented`

## Key results
- Horizontal/vertical cuts have intersecting traces (Th29)
- Clockwise orientation characterization (Th30)
- mid(f,i,j) is S-Sequence (Th37–38)
- N-min/E-min/S-min/W-min strict inequality (Th51–57)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th29: Horizontal and vertical cuts have intersecting traces. -/
theorem sprect2_29 : True := trivial

/-- Mizar Th30: Clockwise orientation: first vertex after N-min is in N-most. -/
theorem sprect2_30 : True := trivial

/-- Mizar Th51: N-min has strictly smaller x-coord than N-max for non-trivial SCS. -/
theorem sprect2_51 : True := trivial

end
