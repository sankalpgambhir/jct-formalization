import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

-- Test: for t ∈ [0, 1/4], sqParamY t = -1
example (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1/4)) : sqParamY t = -1 := by
  simp only [sqParamY]
  have h1 : 8 * t - 3 ≤ -1 := by linarith [ht.2]
  have h2 : -8 * t + 7 ≥ 5 := by linarith [ht.1]
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7)]
  rw [min_eq_left (by linarith)]
  rw [max_eq_left (by linarith)]
