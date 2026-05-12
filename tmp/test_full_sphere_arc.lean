import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Parametrization of the L∞ unit sphere in ℝ × ℝ

The L∞ unit sphere `Metric.sphere (0 : ℝ × ℝ) 1` is the boundary of the unit
square `[-1, 1]²`.

We define `sqParam : ℝ → ℝ × ℝ` tracing the boundary counterclockwise from `(-1, -1)`,
and prove injectivity on `[0,1)` and surjectivity onto the sphere from `[0,1]`.
-/

open Set Metric

noncomputable section

namespace SphereArc

-- ============================================================================
-- Section 1: Definitions
-- ============================================================================

def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

-- ============================================================================
-- Section 2: Continuity
-- ============================================================================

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

-- ============================================================================
-- Section 3: Boundary values and bounds
-- ============================================================================

@[simp] theorem sqParam_zero : sqParam 0 = (-1, -1) := by
  unfold sqParam sqParamX sqParamY; norm_num

@[simp] theorem sqParam_one : sqParam 1 = (-1, -1) := by
  unfold sqParam sqParamX sqParamY; norm_num

theorem sqParamX_le_one (t : ℝ) : sqParamX t ≤ 1 :=
  le_trans (le_max_right _ _) (min_le_left _ _)

theorem sqParamX_ge_neg_one (t : ℝ) : -1 ≤ sqParamX t :=
  le_max_left _ _

theorem sqParamY_le_one (t : ℝ) : sqParamY t ≤ 1 :=
  le_trans (le_max_right _ _) (min_le_left _ _)

theorem sqParamY_ge_neg_one (t : ℝ) : -1 ≤ sqParamY t :=
  le_max_left _ _

-- ============================================================================
-- Section 4: Edge lemmas
-- ============================================================================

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

-- ============================================================================
-- Section 5: Sphere membership
-- ============================================================================

theorem sqParam_mem_sphere (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    sqParam t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, sqParam]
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

-- ============================================================================
-- Section 6: Injectivity on [0, 1)
-- ============================================================================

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
    · -- t₁ on right
      rw [sqParamX_right t₁ h1a.le h1b] at hX
      rw [sqParamY_right t₁ h1a.le h1b] at hY
      by_cases h2a : t₂ ≤ 1/4
      · rw [sqParamX_bottom t₂ ht₂.1 h2a] at hX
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
      · -- t₁ on top
        rw [sqParamY_top t₁ h1b.le h1c] at hY
        rw [sqParamX_top t₁ h1b.le h1c] at hX
        by_cases h2a : t₂ ≤ 1/4
        · rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY; linarith
        · push_neg at h2a
          by_cases h2b : t₂ ≤ 1/2
          · rw [sqParamX_right t₂ h2a.le h2b] at hX
            rw [sqParamY_right t₂ h2a.le h2b] at hY; linarith
          · push_neg at h2b
            by_cases h2c : t₂ ≤ 3/4
            · rw [sqParamX_top t₂ h2b.le h2c] at hX; linarith
            · push_neg at h2c
              rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY; linarith
      · push_neg at h1c
        -- t₁ on left
        rw [sqParamX_left t₁ h1c.le ht₁.2.le] at hX
        rw [sqParamY_left t₁ h1c.le ht₁.2.le] at hY
        by_cases h2a : t₂ ≤ 1/4
        · rw [sqParamX_bottom t₂ ht₂.1 h2a] at hX
          rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY; linarith [ht₁.2]
        · push_neg at h2a
          by_cases h2b : t₂ ≤ 1/2
          · rw [sqParamX_right t₂ h2a.le h2b] at hX; linarith
          · push_neg at h2b
            by_cases h2c : t₂ ≤ 3/4
            · rw [sqParamX_top t₂ h2b.le h2c] at hX
              rw [sqParamY_top t₂ h2b.le h2c] at hY; linarith
            · push_neg at h2c
              rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY; linarith

-- ============================================================================
-- Section 7: Surjectivity onto the sphere from [0,1]
-- ============================================================================

theorem sqParam_surj_Icc (x y : ℝ) (hp : max (|x|) (|y|) = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, sqParam t = (x, y) := by
  have hx_le : |x| ≤ 1 := le_of_le_of_eq (le_max_left _ _) hp
  have hy_le : |y| ≤ 1 := le_of_le_of_eq (le_max_right _ _) hp
  have hx_bnd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx_le
  have hy_bnd : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy_le
  by_cases hy_neg : y = -1
  · refine ⟨(x + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    unfold sqParam; congr 1
    · rw [sqParamX_bottom _ (by linarith) (by linarith)]; ring
    · rw [sqParamY_bottom _ (by linarith) (by linarith)]; linarith
  · by_cases hx_pos : x = 1
    · refine ⟨(y + 3) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      unfold sqParam; congr 1
      · rw [sqParamX_right _ (by linarith) (by linarith)]; linarith
      · rw [sqParamY_right _ (by linarith) (by linarith)]; ring
    · by_cases hy_pos : y = 1
      · refine ⟨(5 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqParam; congr 1
        · rw [sqParamX_top _ (by linarith) (by linarith)]; ring
        · rw [sqParamY_top _ (by linarith) (by linarith)]; linarith
      · -- Left edge: derive x = -1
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
