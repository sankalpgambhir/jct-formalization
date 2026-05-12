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

-- Edge lemmas (copies)
lemma sqParamY_bottom (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : sqParamY t = -1 := by
  unfold sqParamY
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7)]
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ 1)]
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
  rw [min_eq_left (by linarith : -8 * t + 5 ≤ 8 * t - 1)]
  rw [min_eq_right (by linarith : -8 * t + 5 ≤ 1)]
  exact max_eq_left (by linarith)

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

-- Surjectivity: every point on the L∞ unit sphere is hit by sqParam on [0,1]
theorem sqParam_surj_Icc (x y : ℝ) (hp : max (|x|) (|y|) = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, sqParam t = (x, y) := by
  have hx_le : |x| ≤ 1 := le_of_le_of_eq (le_max_left _ _) hp
  have hy_le : |y| ≤ 1 := le_of_le_of_eq (le_max_right _ _) hp
  have hx_bnd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx_le
  have hy_bnd : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy_le
  by_cases hy_neg : y = -1
  · -- Bottom edge: y = -1, -1 ≤ x ≤ 1
    refine ⟨(x + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    unfold sqParam; congr 1
    · rw [sqParamX_bottom _ (by linarith) (by linarith)]; ring
    · rw [sqParamY_bottom _ (by linarith) (by linarith)]; linarith
  · by_cases hx_pos : x = 1
    · -- Right edge: x = 1, -1 < y ≤ 1
      refine ⟨(y + 3) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      unfold sqParam; congr 1
      · rw [sqParamX_right _ (by linarith) (by linarith)]; linarith
      · rw [sqParamY_right _ (by linarith) (by linarith)]; ring
    · by_cases hy_pos : y = 1
      · -- Top edge: y = 1, -1 ≤ x < 1
        refine ⟨(5 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqParam; congr 1
        · rw [sqParamX_top _ (by linarith) (by linarith)]; ring
        · rw [sqParamY_top _ (by linarith) (by linarith)]; linarith
      · -- Left edge: x = -1 (derived), -1 < y < 1
        have hy_lt : |y| < 1 := by
          rcases lt_or_eq_of_le hy_le with h | h
          · exact h
          · exfalso
            by_cases hpos : 0 ≤ y
            · exact hy_pos (by rwa [abs_of_nonneg hpos] at h)
            · push_neg at hpos
              exact hy_neg (by rwa [abs_of_neg hpos, neg_eq_iff_eq_neg] at h)
        have hx_abs : |x| = 1 := le_antisymm hx_le (by
          by_contra hlt
          push_neg at hlt
          linarith [max_lt hlt hy_lt])
        have hx_eq : x = -1 := by
          by_cases hpos : 0 ≤ x
          · exact absurd (by rwa [abs_of_nonneg hpos] at hx_abs) hx_pos
          · push_neg at hpos
            rwa [abs_of_neg hpos, neg_eq_iff_eq_neg] at hx_abs
        refine ⟨(7 - y) / 8, ⟨by linarith [hy_bnd.1], by linarith [hy_bnd.2]⟩, ?_⟩
        unfold sqParam; congr 1
        · rw [sqParamX_left _ (by linarith [hy_bnd.2]) (by linarith [hy_bnd.1])]; linarith
        · rw [sqParamY_left _ (by linarith [hy_bnd.2]) (by linarith [hy_bnd.1])]; ring

end SphereArc
