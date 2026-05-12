import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

-- For t ∈ [0, 1/4]: y = -1 (bottom edge)
lemma sqParamY_eq_neg_one_of_le_quarter (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) :
    sqParamY t = -1 := by
  simp only [sqParamY]
  have : 8 * t - 3 ≤ -1 := by linarith
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7)]
  rw [min_eq_left (by linarith)]
  rw [max_eq_left (by linarith)]

-- For t ∈ [1/4, 1/2]: x = 1 (right edge)
lemma sqParamX_eq_one_of_quarter_to_half (t : ℝ) (h0 : 1/4 ≤ t) (h1 : t ≤ 1/2) :
    sqParamX t = 1 := by
  simp only [sqParamX]
  have h_inner : min (-8 * t + 5) (8 * t - 1) ≥ 1 := by
    constructor <;> linarith
  rw [min_eq_left (by linarith : -8 * t + 5 ≤ 8 * t - 1).symm.le]
  sorry

-- For t ∈ [1/2, 3/4]: y = 1 (top edge)
-- For t ∈ [3/4, 1]: x = -1 (left edge)

-- Full sphere membership
theorem sqParam_mem_sphere (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sqParam t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  sorry
