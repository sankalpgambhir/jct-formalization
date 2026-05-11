import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane


/-! # Reconstructions of Special Sequences

Mizar article: JORDAN3 (Nakamura, Matuszewski 1996)
Source: ~48 theorems about S-Sequence operations.

## Definitions
- `Index(p,f)` — minimal segment index containing p
- `L_Cut(f,p)` / `R_Cut(f,p)` — left/right subsequences
- `B_Cut(f,p,q)` — sub-path from p to q
- `LE`, `LT` — ordering on line segments

## Key results
- Index function theory (Th7–14)
- L_Cut/R_Cut preserve S-Seq (Th33–35)
- B_Cut extracts S-Seq joining (Th36)
- Concatenation preserves S-Seq (Th38–39)
-/
open Set Topology Filter

noncomputable section

/-- Index of a point on a polyline: the minimal segment index i such
    that p ∈ LSeg(f, i). -/
def PolylineIndex (f : List E2) (p : E2) : ℕ := sorry

/-- Left cut: sub-sequence from p to end. -/
def LCut (f : List E2) (p : E2) : List E2 := sorry

/-- Right cut: sub-sequence from start to p. -/
def RCut (f : List E2) (p : E2) : List E2 := sorry

/-- B_Cut: sub-path from p to q = R_Cut(L_Cut(f,p),q). -/
def BCut (f : List E2) (p q : E2) : List E2 := sorry

/-- Mizar Th7: Index(p,f) ≥ 0 and Index(p,f) < len f - 1. -/
theorem jordan3_7 (f : List E2) (p : E2) (hf : IsSSeq f)
    (hp : p ∈ polyline f) :
    PolylineIndex f p + 1 < f.length := sorry

/-- Mizar Th15: Reverse of S-Seq is S-Seq. -/
theorem jordan3_15 (f : List E2) (hf : IsSSeq f) :
    IsSSeq f.reverse := sorry

/-- Mizar Th33: L_Cut produces an S-Seq. -/
theorem jordan3_33 (f : List E2) (p : E2) (hf : IsSSeq f)
    (hp : p ∈ polyline f) :
    IsSSeq (LCut f p) := sorry

/-- Mizar Th34: R_Cut produces an S-Seq. -/
theorem jordan3_34 (f : List E2) (p : E2) (hf : IsSSeq f)
    (hp : p ∈ polyline f) :
    IsSSeq (RCut f p) := sorry

/-- Mizar Th36: B_Cut(f,p,q) is_S-Seq_joining p, q. -/
theorem jordan3_36 (f : List E2) (p q : E2) (hf : IsSSeq f)
    (hp : p ∈ polyline f) (hq : q ∈ polyline f) :
    IsSSeqJoining (BCut f p q) p q := sorry

/-- Mizar Th38: Concatenation theorem — f ^ mid(g,2,len g) is S-Seq
    when L~f ∩ L~g = {junction point}. -/
theorem jordan3_38 (f g : List E2) (hf : IsSSeq f) (hg : IsSSeq g)
    (hfg : polyline f ∩ polyline g = {f.getLast!}) :
    IsSSeq (f ++ g.tail) := sorry

/-- Mizar Th41: L~R_Cut(f,p) ⊆ L~f. -/
theorem jordan3_41 (f : List E2) (p : E2) :
    polyline (RCut f p) ⊆ polyline f := sorry

/-- Mizar Th42: L~L_Cut(f,p) ⊆ L~f. -/
theorem jordan3_42 (f : List E2) (p : E2) :
    polyline (LCut f p) ⊆ polyline f := sorry

end
