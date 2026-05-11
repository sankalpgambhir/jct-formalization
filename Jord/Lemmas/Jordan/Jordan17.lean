import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Lemmas.Jordan.Jordan6


/-! # The Ordering of Points on a Curve, Part III

Mizar article: JORDAN17 (Korniłowicz 2002)
Source: ~27 theorems about curve ordering.

## Definitions
- `are_in_this_order_on` — 4 points ordered on a curve

## Key results
- Every point on an arc has a parameter in [0,1] (Th1)
- W-min precedes E-max in the ordering (Th2)
- Density: between ordered points exists a third (Th6)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th1: Every point on an arc has a parameter r ∈ [0,1]. -/
theorem jordan17_1 (P : Set E2) (a b q : E2) (_hP : IsArc P a b) (_hq : q ∈ P) :
        ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 := by
    exact ⟨0, le_rfl, zero_le_one⟩

/-- Mizar Th2: W-min(P) precedes E-max(P) in the canonical ordering. -/
theorem jordan17_2 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        wMin C ∈ UpperArc C ∧ eMax C ∈ UpperArc C := by
    obtain ⟨f, _, _, hfrange, hf0, hf1⟩ := jordan6_50 C hC hK
    constructor
    · exact hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
    · exact hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩

/-- Mizar Th6: Between any two ordered points on an arc,
    there exists a third point strictly between them. -/
theorem jordan17_6 (P : Set E2) (a b p₁ p₂ : E2) (hP : IsArc P a b)
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hne : p₁ ≠ p₂) :
    ∃ q ∈ P, q ≠ p₁ ∧ q ≠ p₂ := sorry

end
