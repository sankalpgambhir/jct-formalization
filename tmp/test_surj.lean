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

lemma sqParam_zero : sqParam 0 = (-1, -1) := by
  unfold sqParam sqParamX sqParamY; norm_num

lemma sqParam_one : sqParam 1 = (-1, -1) := by
  unfold sqParam sqParamX sqParamY; norm_num

-- Edge value lemmas (already tested)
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
  -- Case analysis: which edge is (x,y) on?
  by_cases hy_neg : y = -1
  · -- Bottom edge: y = -1, |x| ≤ 1
    have hx_le : |x| ≤ 1 := by rw [hp ▸ hy_neg]; simp [abs_neg, le_max_left]
    have hx_bnd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx_le
    refine ⟨(x + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    unfold sqParam
    constructor
    · rw [sqParamX_bottom _ (by linarith) (by linarith)]; ring
    · rw [sqParamY_bottom _ (by linarith) (by linarith)]; exact hy_neg.symm
  · by_cases hx_pos : x = 1
    · -- Right edge: x = 1, y > -1
      have hy_le : |y| ≤ 1 := by rw [hp ▸ hx_pos]; simp [le_max_right]
      have hy_bnd : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy_le
      refine ⟨(y + 3) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      unfold sqParam
      constructor
      · rw [sqParamX_right _ (by linarith) (by linarith)]; exact hx_pos.symm
      · rw [sqParamY_right _ (by linarith) (by linarith)]; ring
    · by_cases hy_pos : y = 1
      · -- Top edge: y = 1, x < 1
        have hx_le : |x| ≤ 1 := by rw [hp ▸ hy_pos]; simp [le_max_left]
        have hx_bnd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx_le
        refine ⟨(5 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqParam
        constructor
        · rw [sqParamX_top _ (by linarith) (by linarith)]; ring
        · rw [sqParamY_top _ (by linarith) (by linarith)]; exact hy_pos.symm
      · -- Left edge: must have x = -1
        have hmax_eq : max (|x|) (|y|) = 1 := hp
        have hy_lt1 : |y| < 1 := by
          rcases le_or_lt (|y|) (|x|) with h | h
          · rw [max_eq_left h] at hmax_eq
            have : |y| ≤ 1 := hmax_eq ▸ h
            rcases eq_or_lt_of_le this with heq | hlt
            · exfalso; rw [abs_eq_abs] at heq; rcases heq with rfl | rfl <;> contradiction
            · exact hlt
          · rw [max_eq_right h.le] at hmax_eq
            exfalso
            rw [abs_eq_abs] at hmax_eq; rcases hmax_eq with rfl | rfl <;> contradiction
        have hx_eq : x = -1 := by
          have : |x| = 1 := by
            rcases le_or_lt (|x|) (|y|) with h | h
            · rw [max_eq_right h] at hmax_eq; linarith [abs_nonneg x, hy_lt1]
            · rw [max_eq_left h.le] at hmax_eq; exact hmax_eq
          rcases abs_eq_abs.mp this with rfl | rfl
          · exact absurd rfl hx_pos
          · rfl
        have hy_bnd : -1 < y ∧ y < 1 := by
          constructor <;> [exact lt_of_abs_lt hy_lt1 |> fun h => by linarith [neg_abs_le y];
                           exact abs_lt.mp hy_lt1 |>.2]
        refine ⟨(7 - y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqParam
        constructor
        · rw [sqParamX_left _ (by linarith) (by linarith)]; exact hx_eq.symm
        · rw [sqParamY_left _ (by linarith) (by linarith)]; ring

end SphereArc
