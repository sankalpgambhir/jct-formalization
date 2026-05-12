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

-- Injectivity on [0, 1)
theorem sqParam_injOn : InjOn sqParam (Ico (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hX : sqParamX t₁ = sqParamX t₂ := congrArg Prod.fst heq
  have hY : sqParamY t₁ = sqParamY t₂ := congrArg Prod.snd heq
  by_cases h1a : t₁ ≤ 1/4
  · -- t₁ on bottom
    rw [sqParamY_bottom t₁ ht₁.1 h1a] at hY
    by_cases h2a : t₂ ≤ 1/4
    · rw [sqParamX_bottom t₁ ht₁.1 h1a, sqParamX_bottom t₂ ht₂.1 h2a] at hX; linarith
    · push_neg at h2a
      by_cases h2b : t₂ ≤ 1/2
      · rw [sqParamY_right t₂ h2a.le h2b] at hY; linarith
      · push_neg at h2b
        by_cases h2c : t₂ ≤ 3/4
        · rw [sqParamY_top t₂ h2b.le h2c] at hY; linarith
        · push_neg at h2c
          rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY; linarith [ht₂.2]
  · push_neg at h1a
    by_cases h1b : t₁ ≤ 1/2
    · -- t₁ on right: X = 1, Y = 8t₁-3
      rw [sqParamX_right t₁ h1a.le h1b] at hX
      rw [sqParamY_right t₁ h1a.le h1b] at hY
      by_cases h2a : t₂ ≤ 1/4
      · -- Adjacent segments: both coords needed
        rw [sqParamX_bottom t₂ ht₂.1 h2a] at hX
        rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY; linarith
      · push_neg at h2a
        by_cases h2b : t₂ ≤ 1/2
        · rw [sqParamY_right t₂ h2a.le h2b] at hY; linarith
        · push_neg at h2b
          by_cases h2c : t₂ ≤ 3/4
          · rw [sqParamX_top t₂ h2b.le h2c] at hX; linarith
          · push_neg at h2c
            rw [sqParamX_left t₂ h2c.le ht₂.2.le] at hX; linarith
    · push_neg at h1b
      by_cases h1c : t₁ ≤ 3/4
      · -- t₁ on top: Y = 1, X = -8t₁+5
        rw [sqParamY_top t₁ h1b.le h1c] at hY
        rw [sqParamX_top t₁ h1b.le h1c] at hX
        by_cases h2a : t₂ ≤ 1/4
        · rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY; linarith
        · push_neg at h2a
          by_cases h2b : t₂ ≤ 1/2
          · -- Adjacent segments: both coords needed
            rw [sqParamX_right t₂ h2a.le h2b] at hX
            rw [sqParamY_right t₂ h2a.le h2b] at hY; linarith
          · push_neg at h2b
            by_cases h2c : t₂ ≤ 3/4
            · rw [sqParamX_top t₂ h2b.le h2c] at hX; linarith
            · push_neg at h2c
              rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY; linarith
      · push_neg at h1c
        -- t₁ on left: X = -1, Y = -8t₁+7
        rw [sqParamX_left t₁ h1c.le ht₁.2.le] at hX
        rw [sqParamY_left t₁ h1c.le ht₁.2.le] at hY
        by_cases h2a : t₂ ≤ 1/4
        · -- Adjacent segments: both coords needed
          rw [sqParamX_bottom t₂ ht₂.1 h2a] at hX
          rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY; linarith [ht₁.2]
        · push_neg at h2a
          by_cases h2b : t₂ ≤ 1/2
          · rw [sqParamX_right t₂ h2a.le h2b] at hX; linarith
          · push_neg at h2b
            by_cases h2c : t₂ ≤ 3/4
            · -- Adjacent segments: both coords needed
              rw [sqParamX_top t₂ h2b.le h2c] at hX
              rw [sqParamY_top t₂ h2b.le h2c] at hY; linarith
            · push_neg at h2c
              rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY; linarith

end SphereArc
