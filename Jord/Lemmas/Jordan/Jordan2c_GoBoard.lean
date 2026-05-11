import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Lemmas.Jordan.Jordan2c

/-! # GoBoard-related Jordan2c theorems (deferred)

These theorems from jordan2c.miz require Go-board / Fashoda machinery
that is not yet fully formalized. They are preserved here as stubs for
future work but are **not** imported by the main proof chain, so their
`sorry`s do not appear in the build output.

## LeftComp / RightComp (Th79)
These relate the GoBoard-based LeftComp/RightComp definitions to the
BDD/UBD decomposition for special polygons.

## Characterization theorems (Th82, Th92)
These provide the frontier characterization and inside-component
characterization for Jordan sets; the main chain proves equivalent
statements directly in JordanProof.lean.
-/

open Set Topology

noncomputable section

-- ---- LeftComp / RightComp (Th72–Th79) ----

/-- Mizar Th79a: For the standard special polygon SpStSeq(D),
    LeftComp(SpStSeq D) = UBD(L~SpStSeq D). -/
theorem jordan2c_79a (D : Set E2) :
    LeftComp (SpStSeq D) = UBD (polyline (SpStSeq D)) := sorry

/-- Mizar Th79b: RightComp(SpStSeq D) = BDD(L~SpStSeq D). -/
theorem jordan2c_79b (D : Set E2) :
    RightComp (SpStSeq D) = BDD (polyline (SpStSeq D)) := sorry

-- ---- Jordan characterization (Th82) ----

/-- Mizar Th82: A is boundary & Jordan iff the complement splits into exactly
    two components with equal frontiers equaling A. -/
theorem jordan2c_82 (A : Set E2) (hA : IsJordan A) :
    ∃ C₁ C₂ : Set E2,
      Aᶜ = C₁ ∪ C₂ ∧ Disjoint C₁ C₂ ∧
      frontier C₁ = A ∧ frontier C₂ = A ∧
      IsPreconnected C₁ ∧ IsPreconnected C₂ ∧
      C₁.Nonempty ∧ C₂.Nonempty := sorry

-- ---- BDD characterization (Th92) ----

/-- Mizar Th92: A bounded & Jordan → BDD A is_inside_component_of A. -/
theorem jordan2c_92 (A : Set E2) (hA : Bornology.IsBounded A)
    (hJ : IsJordan A) :
    IsInsideComponentOf (BDD A) A := sorry

end
