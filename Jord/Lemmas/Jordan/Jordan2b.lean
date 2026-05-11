import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane


/-! # Projections in n-Dimensional Euclidean Space to Each Coordinates

Mizar article: JORDAN2B (Matuszewski, Nakamura 1997)
Source: ~30 theorems about coordinate projections.

## Key result
- Coordinate projection from TOP-REAL n to ℝ is continuous (Th1)
- Coordinate access on zero vector and scalar multiplication (Th2–3)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th1: Coordinate projection E2 → ℝ is continuous.
    Mathlib match: exact — `continuous_apply` -/
theorem jordan2b_1_x : Continuous E2.x := continuous_E2_x

theorem jordan2b_1_y : Continuous E2.y := continuous_E2_y

/-- Mizar Th2: Zero vector coordinate access. -/
theorem jordan2b_2_x : E2.x 0 = 0 := by
  simp [E2.x]

theorem jordan2b_2_y : E2.y 0 = 0 := by
  simp [E2.y]

/-- Mizar Th3: Scalar multiplication coordinate. -/
theorem jordan2b_3 (r : ℝ) (p : E2) : E2.x (r • p) = r * E2.x p := by
  simp [E2.x, PiLp.smul_apply, smul_eq_mul]

/-- Continuous projection from E2 × E2 to first E2. -/
theorem jordan2b_prod_fst : Continuous (Prod.fst : E2 × E2 → E2) :=
  continuous_fst

/-- Continuous projection from E2 × E2 to second E2. -/
theorem jordan2b_prod_snd : Continuous (Prod.snd : E2 × E2 → E2) :=
  continuous_snd

end
