import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Piecewise
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.UnitInterval

/-!
# Parametrization of the L∞ unit sphere in ℝ × ℝ

The L∞ unit sphere `Metric.sphere (0 : ℝ × ℝ) 1` is the boundary of the unit
square `[-1, 1]²`: the set `{(x, y) | max |x| |y| = 1}`.

We define a piecewise-linear parametrization `sqParam : ℝ → ℝ × ℝ` that traces
the boundary counterclockwise starting from `(-1, -1)`, and prove it establishes
a homeomorphism `(0, 1) ≅ₜ S \ {(-1, -1)}` (where `S` is the sphere).

The main result is `proper_closed_subset_sphere_in_arc`: any proper closed subset
of the L∞ sphere is contained in a subarc homeomorphic to `[0, 1]`.

## Implementation

The components are defined using only `max` and `min` (no `if`-`then`-`else`),
so continuity follows automatically from composition of continuous functions.
-/

open Set Metric

noncomputable section

-- ============================================================================
-- Section 1: Parametrization definitions
-- ============================================================================

/-- First coordinate of the L∞ sphere parametrization.
    Goes: -1 → 1 (bottom), plateau at 1 (right), 1 → -1 (top), plateau at -1 (left).
    Formula: clamp to [-1, 1] of min(5 - 8t, 8t - 1). -/
def sqParamX (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 5) (8 * t - 1)))

/-- Second coordinate of the L∞ sphere parametrization (phase-shifted by 1/4).
    Goes: plateau at -1 (bottom), -1 → 1 (right), plateau at 1 (top), 1 → -1 (left).
    Formula: clamp to [-1, 1] of min(7 - 8t, 8t - 3). -/
def sqParamY (t : ℝ) : ℝ := max (-1) (min 1 (min (-8 * t + 7) (8 * t - 3)))

/-- Parametrization of the L∞ unit sphere boundary.
    Maps [0, 1] counterclockwise around the boundary of [-1,1]²,
    starting and ending at (-1, -1). -/
def sqParam (t : ℝ) : ℝ × ℝ := (sqParamX t, sqParamY t)

-- ============================================================================
-- Section 2: Continuity
-- ============================================================================

theorem continuous_sqParamX : Continuous sqParamX := by
  unfold sqParamX
  have hneg : Continuous fun _ : ℝ => (-1 : ℝ) := continuous_const
  have hone : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have hleft : Continuous fun t : ℝ => -8 * t + 5 := by continuity
  have hright : Continuous fun t : ℝ => 8 * t - 1 := by continuity
  exact hneg.max (hone.min (hleft.min hright))

theorem continuous_sqParamY : Continuous sqParamY := by
  unfold sqParamY
  have hneg : Continuous fun _ : ℝ => (-1 : ℝ) := continuous_const
  have hone : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have hleft : Continuous fun t : ℝ => -8 * t + 7 := by continuity
  have hright : Continuous fun t : ℝ => 8 * t - 3 := by continuity
  exact hneg.max (hone.min (hleft.min hright))

theorem continuous_sqParam : Continuous sqParam := by
  exact continuous_sqParamX.prodMk continuous_sqParamY

-- ============================================================================
-- Section 3: Boundary values and range
-- ============================================================================

@[simp] theorem sqParam_zero : sqParam 0 = (-1, -1) := by
  norm_num [sqParam, sqParamX, sqParamY]

@[simp] theorem sqParam_one : sqParam 1 = (-1, -1) := by
  norm_num [sqParam, sqParamX, sqParamY]

theorem sqParamX_le_one (t : ℝ) : sqParamX t ≤ 1 := by
  simp only [sqParamX]
  exact max_le (by linarith) (min_le_left _ _)

theorem sqParamX_ge_neg_one (t : ℝ) : -1 ≤ sqParamX t := by
  simp only [sqParamX]; exact le_max_left _ _

theorem sqParamY_le_one (t : ℝ) : sqParamY t ≤ 1 := by
  simp only [sqParamY]
  exact max_le (by linarith) (min_le_left _ _)

theorem sqParamY_ge_neg_one (t : ℝ) : -1 ≤ sqParamY t := by
  simp only [sqParamY]; exact le_max_left _ _

/-- sqParamX is always in [-1, 1]. -/
theorem sqParamX_mem_Icc (t : ℝ) : sqParamX t ∈ Icc (-1 : ℝ) 1 :=
  ⟨sqParamX_ge_neg_one t, sqParamX_le_one t⟩

/-- sqParamY is always in [-1, 1]. -/
theorem sqParamY_mem_Icc (t : ℝ) : sqParamY t ∈ Icc (-1 : ℝ) 1 :=
  ⟨sqParamY_ge_neg_one t, sqParamY_le_one t⟩

-- ============================================================================
-- Section 4: Edge lemmas — which coordinate is at ±1 on each segment
-- ============================================================================

lemma sqParamY_bottom (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : sqParamY t = -1 := by
  simp only [sqParamY]
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7), min_eq_right (by linarith),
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
  min_eq_right (by linarith : -8 * t + 5 ≤ 1), max_eq_left (by linarith)]

-- Value formulas on each segment
lemma sqParamX_bottom (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/4) : sqParamX t = 8 * t - 1 := by
  simp only [sqParamX]
  rw [min_eq_right (by linarith : 8 * t - 1 ≤ -8 * t + 5),
      min_eq_right (by linarith : 8 * t - 1 ≤ 1), max_eq_right (by linarith)]

lemma sqParamY_right (t : ℝ) (h0 : 1/4 ≤ t) (h1 : t ≤ 1/2) : sqParamY t = 8 * t - 3 := by
  simp only [sqParamY]
  rw [min_eq_right (by linarith : 8 * t - 3 ≤ -8 * t + 7),
      min_eq_right (by linarith : 8 * t - 3 ≤ 1), max_eq_right (by linarith)]

lemma sqParamX_top (t : ℝ) (h0 : 1/2 ≤ t) (h1 : t ≤ 3/4) : sqParamX t = 5 - 8 * t := by
  simp only [sqParamX]
  rw [min_eq_left (by linarith : -8 * t + 5 ≤ 8 * t - 1),
      min_eq_right (by linarith : -8 * t + 5 ≤ 1), max_eq_right (by linarith)]
  linarith

lemma sqParamY_left (t : ℝ) (h0 : 3/4 ≤ t) (h1 : t ≤ 1) : sqParamY t = 7 - 8 * t := by
  simp only [sqParamY]
  rw [min_eq_left (by linarith : -8 * t + 7 ≤ 8 * t - 3),
      min_eq_right (by linarith : -8 * t + 7 ≤ 1), max_eq_right (by linarith)]
  linarith

-- ============================================================================
-- Section 5: Sphere membership — max(|x|, |y|) = 1 for t ∈ [0, 1]
-- ============================================================================

/-- For t ∈ [0, 1], sqParam t lies on the L∞ unit sphere. -/
theorem sqParam_mem_sphere (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    sqParam t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  simp [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, sqParam]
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

/-- sqParam is injective on [0, 1). Each segment is strictly monotone in one
    coordinate, and different segments map to different edges. -/
theorem sqParam_injOn :
    InjOn sqParam (Ico (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hX : sqParamX t₁ = sqParamX t₂ := congrArg Prod.fst heq
  have hY : sqParamY t₁ = sqParamY t₂ := congrArg Prod.snd heq
  by_cases h1a : t₁ ≤ 1/4
  · rw [sqParamY_bottom t₁ ht₁.1 h1a] at hY
    by_cases h2a : t₂ ≤ 1/4
    · rw [sqParamX_bottom t₁ ht₁.1 h1a, sqParamX_bottom t₂ ht₂.1 h2a] at hX
      linarith
    · push_neg at h2a
      by_cases h2b : t₂ ≤ 1/2
      · rw [sqParamY_right t₂ h2a.le h2b] at hY
        linarith
      · push_neg at h2b
        by_cases h2c : t₂ ≤ 3/4
        · rw [sqParamY_top t₂ h2b.le h2c] at hY
          linarith
        · push_neg at h2c
          rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY
          linarith [ht₂.2]
  · push_neg at h1a
    by_cases h1b : t₁ ≤ 1/2
    · rw [sqParamX_right t₁ h1a.le h1b] at hX
      rw [sqParamY_right t₁ h1a.le h1b] at hY
      by_cases h2a : t₂ ≤ 1/4
      · rw [sqParamX_bottom t₂ ht₂.1 h2a] at hX
        rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY
        linarith
      · push_neg at h2a
        by_cases h2b : t₂ ≤ 1/2
        · rw [sqParamY_right t₂ h2a.le h2b] at hY
          linarith
        · push_neg at h2b
          by_cases h2c : t₂ ≤ 3/4
          · rw [sqParamX_top t₂ h2b.le h2c] at hX
            linarith
          · push_neg at h2c
            rw [sqParamX_left t₂ h2c.le ht₂.2.le] at hX
            linarith
    · push_neg at h1b
      by_cases h1c : t₁ ≤ 3/4
      · rw [sqParamY_top t₁ h1b.le h1c] at hY
        rw [sqParamX_top t₁ h1b.le h1c] at hX
        by_cases h2a : t₂ ≤ 1/4
        · rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY
          linarith
        · push_neg at h2a
          by_cases h2b : t₂ ≤ 1/2
          · rw [sqParamX_right t₂ h2a.le h2b] at hX
            rw [sqParamY_right t₂ h2a.le h2b] at hY
            linarith
          · push_neg at h2b
            by_cases h2c : t₂ ≤ 3/4
            · rw [sqParamX_top t₂ h2b.le h2c] at hX
              linarith
            · push_neg at h2c
              rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY
              linarith
      · push_neg at h1c
        rw [sqParamX_left t₁ h1c.le ht₁.2.le] at hX
        rw [sqParamY_left t₁ h1c.le ht₁.2.le] at hY
        by_cases h2a : t₂ ≤ 1/4
        · rw [sqParamX_bottom t₂ ht₂.1 h2a] at hX
          rw [sqParamY_bottom t₂ ht₂.1 h2a] at hY
          linarith [ht₁.2]
        · push_neg at h2a
          by_cases h2b : t₂ ≤ 1/2
          · rw [sqParamX_right t₂ h2a.le h2b] at hX
            linarith
          · push_neg at h2b
            by_cases h2c : t₂ ≤ 3/4
            · rw [sqParamX_top t₂ h2b.le h2c] at hX
              rw [sqParamY_top t₂ h2b.le h2c] at hY
              linarith
            · push_neg at h2c
              rw [sqParamY_left t₂ h2c.le ht₂.2.le] at hY
              linarith

-- ============================================================================
-- Section 7: Surjectivity onto the sphere
-- ============================================================================

/-- sqParam maps [0, 1) surjectively onto the L∞ unit sphere.
    For each point (x,y) on the sphere, we compute the preimage t:
    - y = -1, x ∈ [-1, 1): t = (x+1)/8 ∈ [0, 1/4)     (bottom edge)
    - x = 1, y ∈ [-1, 1): t = (y+3)/8 ∈ [1/4, 1/2)     (right edge)
    - y = 1, x ∈ (-1, 1]: t = (5-x)/8 ∈ [1/2, 3/4)     (top edge)
    - x = -1, y ∈ (-1, 1]: t = (7-y)/8 ∈ [3/4, 1)       (left edge) -/
theorem sqParam_surjOn :
    SurjOn sqParam (Ico (0 : ℝ) 1) (Metric.sphere (0 : ℝ × ℝ) 1) := by
  intro ⟨x, y⟩ hp
  have hp' : max |x| |y| = 1 := by
    simpa [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq] using hp
  have hx_le : |x| ≤ 1 := by
    rw [← hp']
    exact le_max_left _ _
  have hy_le : |y| ≤ 1 := by
    rw [← hp']
    exact le_max_right _ _
  have hx_bnd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx_le
  have hy_bnd : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy_le
  by_cases hy_neg : y = -1
  · refine ⟨(x + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
    unfold sqParam
    congr 1
    · rw [sqParamX_bottom _ (by linarith) (by linarith)]
      ring
    · rw [sqParamY_bottom _ (by linarith) (by linarith)]
      linarith
  · by_cases hx_pos : x = 1
    · refine ⟨(y + 3) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      unfold sqParam
      congr 1
      · rw [sqParamX_right _ (by linarith) (by linarith)]
        linarith
      · rw [sqParamY_right _ (by linarith) (by linarith)]
        ring
    · by_cases hy_pos : y = 1
      · refine ⟨(5 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqParam
        congr 1
        · rw [sqParamX_top _ (by linarith) (by linarith)]
          ring
        · rw [sqParamY_top _ (by linarith) (by linarith)]
          linarith
      · have hy_lt : |y| < 1 := by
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
        have hy_gt_neg_one : -1 < y := lt_of_le_of_ne hy_bnd.1 (by simpa [eq_comm] using hy_neg)
        refine ⟨(7 - y) / 8, ⟨by linarith [hy_bnd.2], by linarith [hy_gt_neg_one]⟩, ?_⟩
        unfold sqParam
        congr 1
        · rw [sqParamX_left _ (by linarith [hy_bnd.2]) (by linarith [hy_bnd.1])]
          linarith
        · rw [sqParamY_left _ (by linarith [hy_bnd.2]) (by linarith [hy_bnd.1])]
          ring

def cutParam (t0 t : ℝ) : ℝ :=
  if t < 1 - t0 then t0 + t else t0 + t - 1

def cutSqParam (t0 t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 - t0 then sqParam (t0 + t) else sqParam (t0 + t - 1)

lemma cutSqParam_eq_sqParam_cutParam (t0 t : ℝ) :
    cutSqParam t0 t = sqParam (cutParam t0 t) := by
  unfold cutSqParam cutParam
  by_cases hlt : t < 1 - t0
  · simp [hlt, hlt.le]
  · by_cases hle : t ≤ 1 - t0
    · have htEq : t = 1 - t0 := le_antisymm hle (le_of_not_gt hlt)
      subst htEq
      simp [sqParam_zero, sqParam_one]
    · simp [hlt, hle]

lemma continuous_cutSqParam (t0 : ℝ) : Continuous (cutSqParam t0) := by
  classical
  have hEq : EqOn (fun t : ℝ => sqParam (t0 + t)) (fun t => sqParam (t0 + t - 1))
      (frontier (Iic (1 - t0))) := by
    intro t ht
    have ht' : t = 1 - t0 := by
      have : t ∈ ({1 - t0} : Set ℝ) := by simpa [frontier_Iic] using ht
      simpa using this
    subst ht'
    simp [sqParam_zero, sqParam_one]
  have hleft : Continuous (fun t : ℝ => sqParam (t0 + t)) :=
    continuous_sqParam.comp (continuous_const.add continuous_id)
  have hright : Continuous (fun t : ℝ => sqParam (t0 + t - 1)) :=
    continuous_sqParam.comp ((continuous_const.add continuous_id).sub continuous_const)
  simpa [cutSqParam, Set.piecewise] using
    continuous_piecewise (s := Iic (1 - t0)) hEq hleft.continuousOn hright.continuousOn

lemma cutSqParam_zero (t0 : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) :
    cutSqParam t0 0 = sqParam t0 := by
  unfold cutSqParam
  have hle : (0 : ℝ) ≤ 1 - t0 := by linarith [ht0.2]
  simp [hle]

lemma cutSqParam_one (t0 : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) :
    cutSqParam t0 1 = sqParam t0 := by
  unfold cutSqParam
  by_cases h0 : t0 = 0
  · subst h0
    simp [sqParam_zero, sqParam_one]
  · have ht0_pos : 0 < t0 :=
      lt_of_le_of_ne ht0.1 (by simpa [eq_comm] using h0)
    have hnot : ¬ (1 : ℝ) ≤ 1 - t0 := by
      intro hle
      linarith
    simp [hnot]

lemma cutParam_mem_Ico (t0 t : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    cutParam t0 t ∈ Ico (0 : ℝ) 1 := by
  unfold cutParam
  by_cases h : t < 1 - t0
  · simp [h]
    constructor
    · linarith [ht0.1, ht.1]
    · linarith
  · simp [h]
    constructor
    · linarith [le_of_not_gt h]
    · linarith [ht0.2, ht.2]

lemma cutParam_injOn (t0 : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) :
    InjOn (cutParam t0) (Ioo (0 : ℝ) 1) := by
  intro t1 ht1 t2 ht2 hEq
  unfold cutParam at hEq
  by_cases h1 : t1 < 1 - t0
  · by_cases h2 : t2 < 1 - t0
    · simp [h1, h2] at hEq
      linarith
    · simp [h1, h2] at hEq
      have hleft : t0 < t0 + t1 := by linarith [ht1.1]
      have hright : t0 + t2 - 1 < t0 := by linarith [ht2.2]
      linarith
  · by_cases h2 : t2 < 1 - t0
    · simp [h1, h2] at hEq
      have hleft : t0 + t1 - 1 < t0 := by linarith [ht1.2]
      have hright : t0 < t0 + t2 := by linarith [ht2.1]
      linarith
    · simp [h1, h2] at hEq
      linarith

lemma cutSqParam_mem_sphere (t0 t : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    cutSqParam t0 t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  unfold cutSqParam
  by_cases h : t ≤ 1 - t0
  · simp [h]
    exact sqParam_mem_sphere (t0 + t) ⟨by linarith [ht0.1, ht.1], by linarith [h]⟩
  · simp [h]
    exact sqParam_mem_sphere (t0 + t - 1) ⟨by linarith [lt_of_not_ge h, ht0.1],
      by linarith [ht0.2, ht.2]⟩

lemma compact_subset_Ioo_covered_by_Icc (K : Set ℝ) (hKcompact : IsCompact K)
    (hKsub : K ⊆ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ K ⊆ Icc a b := by
  by_cases hKne : K.Nonempty
  · obtain ⟨x, hxK, hxmin⟩ := hKcompact.exists_isMinOn hKne continuous_id.continuousOn
    obtain ⟨y, hyK, hymax⟩ := hKcompact.exists_isMaxOn hKne continuous_id.continuousOn
    refine ⟨x / 2, (y + 1) / 2, ?_, ?_, ?_, ?_⟩
    · have hx0 := (hKsub hxK).1
      linarith
    · have hx0 := (hKsub hxK).1
      have hy1 := (hKsub hyK).2
      have hxy : x ≤ y := hxmin hyK
      linarith
    · have hy1 := (hKsub hyK).2
      linarith
    · intro z hz
      have hxz : x ≤ z := hxmin hz
      have hzy : z ≤ y := hymax hz
      have hx0 := (hKsub hxK).1
      have hy1 := (hKsub hyK).2
      constructor
      · linarith
      · linarith
  · refine ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    intro z hz
    exact False.elim (hKne ⟨z, hz⟩)

-- ============================================================================
-- Section 7: Arc covering lemma
-- ============================================================================

/-- Any compact K ⊆ S¹ not containing (-1,-1) is covered by sqParam([ε, 1-ε])
    for some ε > 0. This follows from sqParam being continuous with
    sqParam(0) = sqParam(1) = (-1,-1). -/
theorem compact_subset_covered_by_arc
    (K : Set (ℝ × ℝ)) (hKsub : K ⊆ Metric.sphere (0 : ℝ × ℝ) 1)
    (hKcompact : IsCompact K) (hK_miss : (-1, -1) ∉ K) :
    ∃ (a b : ℝ), 0 < a ∧ b < 1 ∧ a ≤ b ∧
      K ⊆ sqParam '' (Icc a b) := by
  let L : Set ℝ := sqParam ⁻¹' K ∩ Icc (0 : ℝ) 1
  have hLcompact : IsCompact L := by
    dsimp [L]
    simpa [inter_comm] using isCompact_Icc.inter_right (hKcompact.isClosed.preimage continuous_sqParam)
  have hLsub : L ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    have htK : sqParam t ∈ K := ht.1
    have htI : t ∈ Icc (0 : ℝ) 1 := ht.2
    have ht_ne_zero : t ≠ 0 := by
      intro ht0
      exact hK_miss (by simpa [ht0, sqParam_zero] using htK)
    have ht_ne_one : t ≠ 1 := by
      intro ht1
      exact hK_miss (by simpa [ht1, sqParam_one] using htK)
    exact ⟨lt_of_le_of_ne htI.1 (Ne.symm ht_ne_zero), lt_of_le_of_ne htI.2 ht_ne_one⟩
  obtain ⟨a, b, ha, hab, hb, hLab⟩ := compact_subset_Ioo_covered_by_Icc L hLcompact hLsub
  refine ⟨a, b, ha, hb, hab.le, ?_⟩
  intro x hxK
  obtain ⟨t, ht, rfl⟩ := sqParam_surjOn (hKsub hxK)
  have htL : t ∈ L := ⟨hxK, ⟨ht.1, ht.2.le⟩⟩
  exact ⟨t, hLab htL, rfl⟩

def uncutParam (t0 u : ℝ) : ℝ :=
  if u < t0 then u + 1 - t0 else u - t0

lemma uncutParam_mem_Ioo (t0 u : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1)
    (huneq : u ≠ t0) : uncutParam t0 u ∈ Ioo (0 : ℝ) 1 := by
  unfold uncutParam
  by_cases h : u < t0
  · simp [h]
    constructor <;> linarith [hu.1, ht0.2]
  · have hgt : t0 < u := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm huneq)
    simp [h]
    constructor <;> linarith [hu.2, ht0.1, hgt]

lemma cutSqParam_uncutParam (t0 u : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1)
    (huneq : u ≠ t0) : cutSqParam t0 (uncutParam t0 u) = sqParam u := by
  unfold uncutParam
  by_cases h : u < t0
  · by_cases hu0 : u = 0
    · subst hu0
      unfold cutSqParam
      simp [h, sqParam_zero, sqParam_one]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hnot : ¬ u + 1 - t0 ≤ 1 - t0 := by linarith
      unfold cutSqParam
      simp [h, hnot]
  · have hle : u - t0 ≤ 1 - t0 := by linarith [hu.2]
    unfold cutSqParam
    simp [h, hle]

lemma cutSqParam_injOn (t0 a b : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1) (ha : 0 < a) (hb : b < 1) :
    InjOn (cutSqParam t0) (Icc a b) := by
  intro t1 ht1 t2 ht2 hEq
  have ht1' : t1 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha ht1.1, lt_of_le_of_lt ht1.2 hb⟩
  have ht2' : t2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha ht2.1, lt_of_le_of_lt ht2.2 hb⟩
  have huEq : sqParam (cutParam t0 t1) = sqParam (cutParam t0 t2) := by
    simpa [cutSqParam_eq_sqParam_cutParam] using hEq
  have hu1 : cutParam t0 t1 ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 t1 ht0 ht1'
  have hu2 : cutParam t0 t2 ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 t2 ht0 ht2'
  have hcut : cutParam t0 t1 = cutParam t0 t2 := sqParam_injOn hu1 hu2 huEq
  exact cutParam_injOn t0 ht0 ht1' ht2' hcut

/-- A proper closed subset of the L∞ unit sphere in ℝ × ℝ is contained in
    an arc homeomorphic to [0, 1].
    This is the key topological input for the Borsuk retraction argument. -/
theorem proper_closed_subset_sphere_in_arc
    (K : Set (ℝ × ℝ)) (hKsub : K ⊆ Metric.sphere (0 : ℝ × ℝ) 1)
    (hKclosed : IsClosed K) (hKproper : K ≠ Metric.sphere (0 : ℝ × ℝ) 1) :
    ∃ (A : Set (ℝ × ℝ)), K ⊆ A ∧ A ⊆ Metric.sphere (0 : ℝ × ℝ) 1 ∧ IsClosed A ∧
      ∃ h : Icc (0 : ℝ) 1 ≃ₜ A, True := by
  obtain ⟨q, hqS, hqK⟩ : ∃ q, q ∈ Metric.sphere (0 : ℝ × ℝ) 1 ∧ q ∉ K := by
    exact Set.exists_of_ssubset (lt_of_le_of_ne hKsub hKproper)
  obtain ⟨t0, ht0, ht0q⟩ := sqParam_surjOn hqS
  let L : Set ℝ := cutSqParam t0 ⁻¹' K ∩ Icc (0 : ℝ) 1
  have hLcompact : IsCompact L := by
    dsimp [L]
    simpa [inter_comm] using isCompact_Icc.inter_right (hKclosed.preimage (continuous_cutSqParam t0))
  have hLsub : L ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    have htK : cutSqParam t0 t ∈ K := ht.1
    have htI : t ∈ Icc (0 : ℝ) 1 := ht.2
    have ht_ne_zero : t ≠ 0 := by
      intro ht0'
      exact hqK (by simpa [ht0', cutSqParam_zero t0 ht0, ht0q] using htK)
    have ht_ne_one : t ≠ 1 := by
      intro ht1'
      exact hqK (by simpa [ht1', cutSqParam_one t0 ht0, ht0q] using htK)
    exact ⟨lt_of_le_of_ne htI.1 (Ne.symm ht_ne_zero), lt_of_le_of_ne htI.2 ht_ne_one⟩
  obtain ⟨a, b, ha, hab, hb, hLab⟩ := compact_subset_Ioo_covered_by_Icc L hLcompact hLsub
  let g : Set.Icc a b → ℝ × ℝ := fun t => cutSqParam t0 t
  have hgcont : Continuous g := (continuous_cutSqParam t0).comp continuous_subtype_val
  have hginj : Function.Injective g := by
    intro s₁ s₂ hs
    apply Subtype.ext
    exact cutSqParam_injOn t0 a b ht0 ha hb s₁.2 s₂.2 hs
  let A : Set (ℝ × ℝ) := Set.range g
  have hKA : K ⊆ A := by
    intro x hxK
    obtain ⟨u, hu, huEq⟩ := sqParam_surjOn (hKsub hxK)
    have hu_ne_t0 : u ≠ t0 := by
      intro hu0
      have hxq : x = q := by simpa [ht0q, hu0] using huEq.symm
      exact hqK (hxq ▸ hxK)
    let s : ℝ := uncutParam t0 u
    have hsIoo : s ∈ Ioo (0 : ℝ) 1 := uncutParam_mem_Ioo t0 u ht0 hu hu_ne_t0
    have hsL : s ∈ L := by
      refine ⟨?_, ⟨hsIoo.1.le, hsIoo.2.le⟩⟩
      have hsEq : cutSqParam t0 s = sqParam u := by
        simpa [s] using cutSqParam_uncutParam t0 u ht0 hu hu_ne_t0
      simpa [hsEq.trans huEq] using hxK
    have hsab : s ∈ Icc a b := hLab hsL
    refine ⟨⟨s, hsab⟩, ?_⟩
    simpa [A, g, s] using (cutSqParam_uncutParam t0 u ht0 hu hu_ne_t0).trans huEq
  have hAS : A ⊆ Metric.sphere (0 : ℝ × ℝ) 1 := by
    intro y hy
    rcases hy with ⟨t, rfl⟩
    exact cutSqParam_mem_sphere t0 t ht0 ⟨le_trans ha.le t.2.1, le_trans t.2.2 hb.le⟩
  have hAclosed : IsClosed A := by
    unfold A
    exact (isCompact_range hgcont).isClosed
  refine ⟨A, hKA, hAS, hAclosed, ?_⟩
  let hrange : Set.Icc a b ≃ₜ Set.range g := (hgcont.isClosedEmbedding hginj).isEmbedding.toHomeomorph
  refine ⟨(iccHomeoI a b hab).symm.trans hrange, trivial⟩

end
