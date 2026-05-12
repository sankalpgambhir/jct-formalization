import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

theorem sqParamX_le_one (t : ℝ) : sqParamX t ≤ 1 := by
  simp only [sqParamX]; exact max_le (by linarith) (min_le_left _ _)
theorem sqParamX_ge_neg_one (t : ℝ) : -1 ≤ sqParamX t := le_max_left _ _
theorem sqParamY_le_one (t : ℝ) : sqParamY t ≤ 1 := by
  simp only [sqParamY]; exact max_le (by linarith) (min_le_left _ _)
theorem sqParamY_ge_neg_one (t : ℝ) : -1 ≤ sqParamY t := le_max_left _ _

lemma sqParamY_bottom (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : sqParamY t = -1 := by
  simp only [sqParamY]
  have : 8 * t - 3 ≤ -1 := by linarith
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7), min_eq_left (by linarith),
      max_eq_left (by linarith)]

lemma sqParamX_right (t : ℝ) (h0 : 1/4 ≤ t) (h1 : t ≤ 1/2) : sqParamX t = 1 := by
  simp only [sqParamX]
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]

lemma sqParamY_top (t : ℝ) (h0 : 1/2 ≤ t) (h1 : t ≤ 3/4) : sqParamY t = 1 := by
  simp only [sqParamY]
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]

lemma sqParamX_left (t : ℝ) (h0 : 3/4 ≤ t) (h1 : t ≤ 1) : sqParamX t = -1 := by
  simp only [sqParamX]
  rw [min_eq_left (by linarith : -8 * t + 5 ≤ 8 * t - 1),
      min_eq_left (by linarith : -8 * t + 5 ≤ 1), max_eq_left (by linarith)]

theorem sqParam_mem_sphere (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sqParam t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, sqParam]
  simp only [sub_zero]
  -- Need: max |sqParamX t| |sqParamY t| = 1
  -- Case split on which quarter t is in
  rcases le_or_lt t (1/4) with h14 | h14
  · -- t ∈ [0, 1/4]: y = -1, so |y| = 1
    rw [sqParamY_bottom t ht.1 h14, abs_neg, abs_one]
    exact max_eq_right (abs_le.mpr ⟨by linarith [sqParamX_ge_neg_one t],
      sqParamX_le_one t⟩)
  · rcases le_or_lt t (1/2) with h12 | h12
    · -- t ∈ [1/4, 1/2]: x = 1, so |x| = 1
      rw [sqParamX_right t h14.le h12, abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith [sqParamY_ge_neg_one t],
        sqParamY_le_one t⟩)
    · rcases le_or_lt t (3/4) with h34 | h34
      · -- t ∈ [1/2, 3/4]: y = 1, so |y| = 1
        rw [sqParamY_top t h12.le h34, abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith [sqParamX_ge_neg_one t],
          sqParamX_le_one t⟩)
      · -- t ∈ [3/4, 1]: x = -1, so |x| = 1
        rw [sqParamX_left t h34.le ht.2, abs_neg, abs_one]
        exact max_eq_left (abs_le.mpr ⟨by linarith [sqParamY_ge_neg_one t],
          sqParamY_le_one t⟩)
