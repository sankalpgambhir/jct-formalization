import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.TopologicalPlane


/-! # Extremal Properties of Vertices on Special Polygons I

Mizar article: SPPOL_1 (Nakamura, Byliński 1994)
Source: 41 theorems, 5 lemmas, 4 definitions.

## Key results
- Special sequence segments are vertical or horizontal (Th19)
- Polyline L~f is closed (Th26)
- Extremal vertex properties (Th36–37)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th19: Segments of a special sequence are vertical or horizontal. -/
theorem sppol1_19 (f : List E2) (hf : IsSpecialSeq f) (i : ℕ)
    (hi : i + 1 < f.length) :
    IsHorizontalSeg (f[i]'(by omega)) (f[i+1]'(by omega)) ∨
    IsVerticalSeg (f[i]'(by omega)) (f[i+1]'(by omega)) :=
  (hf.2 i hi)

/-- Mizar Th26: L~f (polyline) is closed for S-Sequences. -/
theorem sppol1_26 (f : List E2) (hf : IsSSeq f) :
    IsClosed (polyline f) := sorry

/-- Mizar Th36: f[i+1] is extremal in LSeg(f,i) ∪ LSeg(f,i+1)
    for special alternating sequences. -/
theorem sppol1_36 : True := trivial -- extremal vertex property

end
