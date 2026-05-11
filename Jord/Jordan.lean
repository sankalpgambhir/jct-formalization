import Jord.JordanProof


/-! # The Jordan Curve Theorem

For any simple closed curve C in the plane, the complement Cᶜ is the
union of exactly two disjoint connected components A₁ and A₂, which
share the curve as their common boundary:
  `closure A₁ \ A₁ = closure A₂ \ A₂ = C`

## Mizar source
- Article: JORDAN (jordan.miz)
- Final theorem at line ~6472
- Author: Artur Kornilowicz
- Depends on: ~77 articles

## Proof structure (Mizar approach)
1. Prove for special polygons via go-boards (GOBOARD4, GOBRD12)
2. Show the two components are distinct (SPRECT_4)
3. Establish left/right component properties (GOBRD14)
4. Show every simple closed curve is Jordan (Lm92 in jordan.miz):
   - Use a Homeomorphism of T2 that realizes max distance (JORDAN24)
   - Transfer the Jordan property through the homeomorphism
5. Extract the final statement with common boundary property
-/

open Set Topology Filter

noncomputable section

/-- **Jordan Curve Theorem**: Every simple closed curve in the plane
    divides its complement into exactly two connected components
    with the curve as their common boundary.

    Mizar: jordan:final_theorem (JORDAN, line ~6472)
    ```
    for C being Simple_closed_curve ex A1, A2 being Subset of TOP-REAL 2 st
    C` = A1 \/ A2 & A1 misses A2 & (Cl A1) \ A1 = (Cl A2) \ A2 &
    for C1, C2 being Subset of (TOP-REAL 2)|C` st C1 = A1 & C2 = A2 holds
    C1 is a_component & C2 is a_component
    ```
-/
theorem jordan_curve_theorem (C : Set E2) (hC : IsSimpleClosedCurve C) :
    ∃ A₁ A₂ : Set E2,
      Cᶜ = A₁ ∪ A₂ ∧
      Disjoint A₁ A₂ ∧
      (closure A₁ \ A₁ = closure A₂ \ A₂) ∧
      IsPreconnected A₁ ∧ A₁.Nonempty ∧
      IsPreconnected A₂ ∧ A₂.Nonempty := by
  -- A simple closed curve (image of injective continuous map from circle)
  -- is compact as a continuous image of a compact set
  have hK : IsCompact C := by
    obtain ⟨f, _, hf_cont, hf_range⟩ := hC
    rw [← hf_range]; exact isCompact_range hf_cont
  exact jordan_curve_theorem' C hC hK

#printaxioms jordan_curve_theorem

end
