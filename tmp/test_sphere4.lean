import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

-- For t ∈ [1/4, 1/2]: x = 1 (right edge)
lemma sqParamX_eq_one_of_quarter_to_half (t : ℝ) (h0 : 1/4 ≤ t) (h1 : t ≤ 1/2) :
    sqParamX t = 1 := by
  simp only [sqParamX]
  -- inner min is ≥ 1, so min 1 that = 1, then max(-1, 1) = 1
  have hlo : 8 * t - 1 ≥ 1 := by linarith
  have hhi : -8 * t + 5 ≥ 1 := by linarith
  have hmin_ge : min (-8 * t + 5) (8 * t - 1) ≥ 1 := le_min hhi.le hlo.le
  rw [min_eq_left hmin_ge]
  exact max_eq_right (by linarith)

-- For t ∈ [1/2, 3/4]: y = 1 (top edge)
lemma sqParamY_eq_one_of_half_to_three_quarter (t : ℝ) (h0 : 1/2 ≤ t) (h1 : t ≤ 3/4) :
    sqParamY t = 1 := by
  simp only [sqParamY]
  have hlo : 8 * t - 3 ≥ 1 := by linarith
  have hhi : -8 * t + 7 ≥ 1 := by linarith
  have hmin_ge : min (-8 * t + 7) (8 * t - 3) ≥ 1 := le_min hhi.le hlo.le
  rw [min_eq_left hmin_ge]
  exact max_eq_right (by linarith)

-- For t ∈ [3/4, 1]: x = -1 (left edge)
lemma sqParamX_eq_neg_one_of_three_quarter_to_one (t : ℝ) (h0 : 3/4 ≤ t) (h1 : t ≤ 1) :
    sqParamX t = -1 := by
  simp only [sqParamX]
  have : -8 * t + 5 ≤ -1 := by linarith
  have : 8 * t - 1 ≥ 5 := by linarith
  rw [min_eq_left (by linarith : -8 * t + 5 ≤ 8 * t - 1)]
  rw [min_eq_left (by linarith)]
  exact max_eq_left (by linarith)

-- For t ∈ [0, 1/4]: y = -1  (bottom edge)
lemma sqParamY_eq_neg_one_of_le_quarter (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) :
    sqParamY t = -1 := by
  simp only [sqParamY]
  have : 8 * t - 3 ≤ -1 := by linarith
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7)]
  rw [min_eq_left (by linarith)]
  rw [max_eq_left (by linarith)]
