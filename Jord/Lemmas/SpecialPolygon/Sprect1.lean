import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.TopologicalPlane
import Jord.Defs.JordanProperty


/-! # On Rectangular Finite Sequences of the Points of the Plane

Mizar article: SPRECT_1 (Trybulec, Nakamura 1997)
Source: 89 theorems, 3 definitions.

## Definitions
- `rectangular` attribute for FinSequence of E2
- `Jordan` attribute for subsets

## Key results
- W-bound, S-bound, N-bound, E-bound via proj1/proj2 (Th43–46)
- Bounds of union = min/max of individual bounds (Th47–50)
- Rectangle is Jordan (Th87)
- LeftComp ∩ RightComp = ∅ for rectangular sequences (Th88–89)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th43: wBound of union equals min of wBounds. -/
theorem sprect1_43 (A B : Set E2) (hA : A.Nonempty) (hB : B.Nonempty) :
    wBound (A ∪ B) = min (wBound A) (wBound B) := sorry

/-- Mizar Th44: sBound of union equals min of sBounds. -/
theorem sprect1_44 (A B : Set E2) (hA : A.Nonempty) (hB : B.Nonempty) :
    sBound (A ∪ B) = min (sBound A) (sBound B) := sorry

/-- Mizar Th45: nBound of union equals max of nBounds. -/
theorem sprect1_45 (A B : Set E2) (hA : A.Nonempty) (hB : B.Nonempty) :
    nBound (A ∪ B) = max (nBound A) (nBound B) := sorry

/-- Mizar Th46: eBound of union equals max of eBounds. -/
theorem sprect1_46 (A B : Set E2) (hA : A.Nonempty) (hB : B.Nonempty) :
    eBound (A ∪ B) = max (eBound A) (eBound B) := sorry

/-- Mizar Th87: Rectangle [r₁,r₂,s₁,s₂] is Jordan when r₁ < r₂ and s₁ < s₂. -/
theorem sprect1_87 (r₁ r₂ s₁ s₂ : ℝ) (hr : r₁ < r₂) (hs : s₁ < s₂) :
    IsJordan (rectangle r₁ r₂ s₁ s₂) := sorry

/-- Mizar Th88: LeftComp f ∩ RightComp f = ∅ for rectangular special sequences. -/
theorem sprect1_88 (f : List E2) (hf : IsSpecialCircularSeq f) :
    Disjoint (LeftComp f) (RightComp f) := sorry

end
