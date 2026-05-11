import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane


/-! # On Outside Fashoda Meet Theorem

Mizar article: JGRAPH_2 (Nakamura 2001)
Source: ~48 theorems about pasting lemma, Out_In_Sq map, half-plane closedness.

## Definitions
- `Out_In_Sq` — continuous map from NonZero E2 to unit square boundary

## Key results
- Pasting lemma (Th1): gluing continuous functions on closed sets
- Half-plane sets are closed (Th46–48)
- Out_In_Sq restricted to quadrants is continuous (Th38–39)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th1: Pasting lemma — continuous functions on closed sets with
    agreeing overlap yield a continuous function on the union.
    Mathlib match: exact — `ContinuousOn.if'` or `IsClosed.union_continuousOn` -/
theorem jgraph2_1 (A B : Set E2) (f g : E2 → E2)
    (hA : IsClosed A) (hB : IsClosed B)
    (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (hfg : ∀ x ∈ A ∩ B, f x = g x)
    [DecidablePred (fun x => x ∈ A)] :
        ContinuousOn (fun x => if x ∈ A then f x else g x) (A ∪ B) := by
    have hOnA : ContinuousOn (fun x => if x ∈ A then f x else g x) A := by
        refine hf.congr ?_
        intro x hx
        simp [hx]
    have hOnB : ContinuousOn (fun x => if x ∈ A then f x else g x) B := by
        refine hg.congr ?_
        intro x hxB
        by_cases hxA : x ∈ A
        · simpa [hxA] using (hfg x ⟨hxA, hxB⟩)
        · simp [hxA]
    exact hOnA.union_of_isClosed hOnB hA hB

/-- Mizar Th46: {p : p.x ≥ 0} is closed in E2. -/
theorem jgraph2_46 : IsClosed {p : E2 | p.x ≥ 0} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)

/-- Mizar Th47: {p : p.x ≤ 0} is closed in E2. -/
theorem jgraph2_47 : IsClosed {p : E2 | p.x ≤ 0} :=
    isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const

/-- Mizar Th48: {p : p.y ≥ 0} is closed in E2. -/
theorem jgraph2_48 : IsClosed {p : E2 | p.y ≥ 0} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)

end
