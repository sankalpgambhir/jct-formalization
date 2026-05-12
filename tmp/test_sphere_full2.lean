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

def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

theorem sqParamX_le_one (t : ℝ) : sqParamX t ≤ 1 :=
  le_trans (le_max_right _ _) (min_le_left _ _)

theorem sqParamX_ge_neg_one (t : ℝ) : -1 ≤ sqParamX t :=
  le_max_left _ _

theorem sqParamY_le_one (t : ℝ) : sqParamY t ≤ 1 :=
  le_trans (le_max_right _ _) (min_le_left _ _)

theorem sqParamY_ge_neg_one (t : ℝ) : -1 ≤ sqParamY t :=
  le_max_left _ _

-- Edge value lemmas
lemma sqParamY_bottom (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : sqParamY t = -1 := by
  unfold sqParamY
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7)]
  rw [min_eq_left (by linarith : 8 * t - 3 ≤ 1)]
  rw [max_eq_left (by linarith)]

lemma sqParamX_right (t : ℝ) (h0 : 1/4 ≤ t) (h1 : t ≤ 1/2) : sqParamX t = 1 := by
  unfold sqParamX
  rw [min_eq_left (le_min (by linarith) (by linarith))]
  rw [max_eq_right (by linarith)]

lemma sqParamY_top (t : ℝ) (h0 : 1/2 ≤ t) (h1 : t ≤ 3/4) : sqParamY t = 1 := by
  unfold sqParamY
  rw [min_eq_left (le_min (by linarith) (by linarith))]
  rw [max_eq_right (by linarith)]

lemma sqParamX_left (t : ℝ) (h0 : 3/4 ≤ t) (h1 : t ≤ 1) : sqParamX t = -1 := by
  unfold sqParamX
  have : -8 * t + 5 ≤ 8 * t - 1 := by linarith
  rw [min_eq_left this]
  have : -8 * t + 5 ≤ 1 := by linarith
  rw [min_eq_right this]
  exact max_eq_left (by linarith)

-- Linear value lemmas
lemma sqParamX_bottom (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : sqParamX t = 8 * t - 1 := by
  unfold sqParamX
  rw [min_eq_right (by linarith : 8 * t - 1 ≤ -8 * t + 5)]
  rw [min_eq_right (by linarith : 8 * t - 1 ≤ 1)]
  exact max_eq_right (by linarith)

lemma sqParamY_right (t : ℝ) (h0 : 1/4 ≤ t) (h1 : t ≤ 1/2) : sqParamY t = 8 * t - 3 := by
  unfold sqParamY
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7)]
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ 1)]
  exact max_eq_right (by linarith)

lemma sqParamX_top (t : ℝ) (h0 : 1/2 ≤ t) (h1 : t ≤ 3/4) : sqParamX t = -8 * t + 5 := by
  unfold sqParamX
  rw [min_eq_left (by linarith : -8 * t + 5 ≤ 8 * t - 1)]
  rw [min_eq_right (by linarith : -8 * t + 5 ≤ 1)]
  exact max_eq_right (by linarith)

lemma sqParamY_left (t : ℝ) (h0 : 3/4 ≤ t) (h1 : t ≤ 1) : sqParamY t = -8 * t + 7 := by
  unfold sqParamY
  rw [min_eq_left (by linarith : -8 * t + 7 ≤ 8 * t - 3)]
  rw [min_eq_right (by linarith : -8 * t + 7 ≤ 1)]
  exact max_eq_right (by linarith)

-- Sphere membership
-- The key: Metric.sphere (0 : ℝ × ℝ) 1 = {p | dist p 0 = 1}
-- And dist (a,b) (0,0) = max |a| |b| in the product metric (L∞)
-- Note: simp unfolds 0 : ℝ × ℝ to (0, 0), and sub_zero simplifies |a - 0| to |a|.

-- Let's see what the goal looks like:
-- example (p : ℝ × ℝ) : p ∈ Metric.sphere (0 : ℝ × ℝ) 1 ↔ max |p.1| |p.2| = 1 := by
--   simp [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq]

theorem sqParam_mem_sphere (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    sqParam t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, sqParam]
  -- Goal should be max |sqParamX t - 0| |sqParamY t - 0| = 1
  -- which after sub_zero becomes max |sqParamX t| |sqParamY t| = 1
  simp only [sub_zero]
  by_cases h14 : t ≤ 1/4
  · rw [sqParamY_bottom t ht.1 h14, abs_neg, abs_one]
    exact max_eq_right (abs_le.mpr ⟨by linarith [sqParamX_ge_neg_one t],
      sqParamX_le_one t⟩)
  · push_neg at h14
    by_cases h12 : t ≤ 1/2
    · rw [sqParamX_right t h14.le h12, abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith [sqParamY_ge_neg_one t],
        sqParamY_le_one t⟩)
    · push_neg at h12
      by_cases h34 : t ≤ 3/4
      · rw [sqParamY_top t h12.le h34, abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith [sqParamX_ge_neg_one t],
          sqParamX_le_one t⟩)
      · push_neg at h34
        rw [sqParamX_left t h34.le ht.2, abs_neg, abs_one]
        exact max_eq_left (abs_le.mpr ⟨by linarith [sqParamY_ge_neg_one t],
          sqParamY_le_one t⟩)

end SphereArc
