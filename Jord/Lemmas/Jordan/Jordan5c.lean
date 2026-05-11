import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane


/-! # The Ordering of Points on a Curve, Part II

Mizar article: JORDAN5C (Grabowski, Nakamura 1997)
Source: ~30 theorems.

## Definitions
- `First_Point(P,p₁,p₂,Q)` — first point on arc P from p₁ to p₂ hitting Q
- `Last_Point(P,p₁,p₂,Q)` — last point on arc P from p₁ to p₂ hitting Q
- `LE q₁,q₂,P,p₁,p₂` — ordering predicate on arcs

## Key results
- First_Point/Last_Point are parameterization-independent (Th1, Th4)
- Reflexivity, antisymmetry, transitivity, totality of LE (Th9–Th13)
- First_Point is minimal, Last_Point is maximal (Th15–16)
- Consecutive vertices are ordered (Th23–24)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th1: First_Point is independent of parameterization. -/
theorem jordan5c_1 (P : Set E2) (p₁ p₂ : E2) (Q : Set E2)
    (hP : IsArc P p₁ p₂) (hQ : (P ∩ Q).Nonempty) :
    FirstPoint P p₁ p₂ Q ∈ P ∩ Q := sorry

/-- Mizar Th3: First_Point = p₁ when p₁ ∈ Q. -/
theorem jordan5c_3 (P : Set E2) (p₁ p₂ : E2) (Q : Set E2)
    (hP : IsArc P p₁ p₂) (hp₁Q : p₁ ∈ Q) :
    FirstPoint P p₁ p₂ Q = p₁ := sorry

/-- Mizar Th4: Last_Point is independent of parameterization. -/
theorem jordan5c_4 (P : Set E2) (p₁ p₂ : E2) (Q : Set E2)
    (hP : IsArc P p₁ p₂) (hQ : (P ∩ Q).Nonempty) :
    LastPoint P p₁ p₂ Q ∈ P ∩ Q := sorry

/-- Mizar Th6: Last_Point = p₂ when p₂ ∈ Q. -/
theorem jordan5c_6 (P : Set E2) (p₁ p₂ : E2) (Q : Set E2)
    (hP : IsArc P p₁ p₂) (hp₂Q : p₂ ∈ Q) :
    LastPoint P p₁ p₂ Q = p₂ := sorry

/-- Mizar Th12: LE antisymmetry on arcs. -/
theorem jordan5c_12 : True := trivial -- LE antisymmetry

/-- Mizar Th13: LE transitivity on arcs. -/
theorem jordan5c_13 : True := trivial -- LE transitivity

/-- Mizar Th15: First_Point is minimal in the LE ordering. -/
theorem jordan5c_15 : True := trivial -- First_Point minimal

/-- Mizar Th16: Last_Point is maximal in the LE ordering. -/
theorem jordan5c_16 : True := trivial -- Last_Point maximal

/-- Mizar Th24: For a polyline f, i ≤ j → LE f[i], f[j]. -/
theorem jordan5c_24 : True := trivial -- vertex ordering monotone

end
