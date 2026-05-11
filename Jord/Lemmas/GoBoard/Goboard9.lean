import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty


/-! # Left and Right Component of the Complement of a Special Closed Curve

Mizar article: GOBOARD9 (Trybulec 1995)
Source: 23 theorems, 1 lemma, 2 definitions.

## Definitions
- `LeftComp f` — connected component of (L~f)ᶜ containing Int(left_cell(f,1))
- `RightComp f` — similarly for right_cell

## Key results
- Connected subsets meeting a component lie in that component (Th4)
- Int left_cell(f,k) ⊆ LeftComp f for all k (Th19)
- RightComp f = LeftComp(Rev f) (Th21)
- Int right_cell(f,k) ⊆ RightComp f for all k (Th23)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th4: A connected subset of Complement that meets a component
    lies entirely in that component. -/
theorem goboard9_4 (f : List E2) (S U : Set E2)
    (hS : IsPreconnected S) (hSc : S ⊆ (polyline f)ᶜ)
    (hU : IsPreconnected U) (hUc : U ⊆ (polyline f)ᶜ)
    (hmeet : (S ∩ U).Nonempty) :
    S ⊆ U ∨ U ⊆ S := sorry

/-- Mizar Th19: Interior of left_cell(f,k) ⊆ LeftComp f for all k. -/
theorem goboard9_19 (f : List E2) (hf : IsSpecialCircularSeq f) (k : ℕ)
    (hk : k + 1 < f.length) :
    interior (leftCell f k) ⊆ LeftComp f := sorry

/-- Mizar Th21: RightComp f = LeftComp(f.reverse). -/
theorem goboard9_21 (f : List E2) (hf : IsSpecialCircularSeq f) :
    RightComp f = LeftComp f.reverse := sorry

/-- Mizar Th23: Interior of right_cell(f,k) ⊆ RightComp f for all k. -/
theorem goboard9_23 (f : List E2) (hf : IsSpecialCircularSeq f) (k : ℕ)
    (hk : k + 1 < f.length) :
    interior (rightCell f k) ⊆ RightComp f := sorry

end
