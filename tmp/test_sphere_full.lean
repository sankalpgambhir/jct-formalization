import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic

open Set Metric

noncomputable section

namespace SphereArc

-- Definitions
def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

-- Continuity
theorem continuous_sqParamX : Continuous sqParamX := by
  unfold sqParamX
  refine continuous_const.max (continuous_const.min (Continuous.min ?_ ?_))
  · exact continuous_const.add (continuous_const.mul continuous_id)
  · exact (continuous_const.mul continuous_id).sub continuous_const

theorem continuous_sqParamY : Continuous sqParamY := by
  unfold sqParamY
  refine continuous_const.max (continuous_const.min (Continuous.min ?_ ?_))
  · exact continuous_const.add (continuous_const.mul continuous_id)
  · exact (continuous_const.mul continuous_id).sub continuous_const

theorem continuous_sqParam : Continuous sqParam :=
  Continuous.prod_mk continuous_sqParamX continuous_sqParamY

-- Boundary values
@[simp] theorem sqParam_zero : sqParam 0 = (-1, -1) := by
  simp only [sqParam, sqParamX, sqParamY]
  norm_num

@[simp] theorem sqParam_one : sqParam 1 = (-1, -1) := by
  simp only [sqParam, sqParamX, sqParamY]
  norm_num

-- Bounds
theorem sqParamX_le_one (t : ℝ) : sqParamX t ≤ 1 :=
  le_trans (le_max_right _ _) (min_le_left _ _)

theorem sqParamX_ge_neg_one (t : ℝ) : -1 ≤ sqParamX t :=
  le_max_left _ _

theorem sqParamY_le_one (t : ℝ) : sqParamY t ≤ 1 :=
  le_trans (le_max_right _ _) (min_le_left _ _)

theorem sqParamY_ge_neg_one (t : ℝ) : -1 ≤ sqParamY t :=
  le_max_left _ _

end SphereArc
