import Jord.Lemmas.Jordan.SphereArc

open Set Metric SphereArc

-- Prove injectivity of sqParam on [0, 1)
-- Strategy: on each segment, sqParam is determined by the varying coordinate.
-- Different segments map to different edges (one coordinate is ±1 and the other isn't).

-- Helper: on [0, 1/4], sqParam t = (8t-1, -1), so t₁ = t₂ ↔ sqParamX t₁ = sqParamX t₂
-- On [1/4, 1/2], sqParam t = (1, 8t-3), so t₁ = t₂ ↔ sqParamY t₁ = sqParamY t₂
-- etc.

-- Key observation: if sqParam t₁ = sqParam t₂ and they're on different segments,
-- then one coord of t₁ side is ±1 and that same coord on t₂ side is strictly between -1 and 1,
-- contradiction.

-- Actually let me think about this more carefully. The edges overlap at corners:
-- sqParam(0) = (-1,-1), sqParam(1/4) = (1,-1), sqParam(1/2) = (1,1),
-- sqParam(3/4) = (-1,1), sqParam(1) = (-1,-1)
-- So corners ARE shared between adjacent segments. But on [0,1) we exclude t=1.

-- The strict injectivity within each segment:
-- [0, 1/4]: (8t-1, -1) → injective since 8t-1 is strictly monotone
-- (1/4, 1/2]: (1, 8t-3) → injective since 8t-3 is strictly monotone
-- (1/2, 3/4]: (-8t+5, 1) → injective since -8t+5 is strictly monotone
-- (3/4, 1): (-1, -8t+7) → injective since -8t+7 is strictly monotone

-- Cross-segment: different segments have at most corner overlaps, and
-- the only common values at segment boundaries are the 4 corners,
-- which have unique preimages in [0, 1).

-- Let me try to write a proof by contradiction / case analysis

-- First, let me prove strict monotonicity helpers

-- Within [0, 1/4], sqParamX is strictly monotone
lemma sqParamX_strictMono_bottom : StrictMonoOn (fun t => sqParamX t) (Icc 0 (1/4)) := by
  intro t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ hlt
  rw [sqParamX_bottom t₁ h1a h1b, sqParamX_bottom t₂ h2a h2b]
  linarith

-- Within [1/4, 1/2], sqParamY is strictly monotone
lemma sqParamY_strictMono_right : StrictMonoOn (fun t => sqParamY t) (Icc (1/4) (1/2)) := by
  intro t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ hlt
  rw [sqParamY_right t₁ h1a h1b, sqParamY_right t₂ h2a h2b]
  linarith

-- Within [1/2, 3/4], sqParamX is strictly anti-monotone
lemma sqParamX_strictAntiOn_top : StrictAntiOn (fun t => sqParamX t) (Icc (1/2) (3/4)) := by
  intro t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ hlt
  rw [sqParamX_top t₁ h1a h1b, sqParamX_top t₂ h2a h2b]
  linarith

-- Within [3/4, 1], sqParamY is strictly anti-monotone
lemma sqParamY_strictAntiOn_left : StrictAntiOn (fun t => sqParamY t) (Icc (3/4) 1) := by
  intro t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ hlt
  rw [sqParamY_left t₁ h1a h1b, sqParamY_left t₂ h2a h2b]
  linarith

-- Now the full injectivity proof
-- Actually, let me think about cross-segment. If t₁ is on bottom (y=-1) and
-- t₂ is on top (y=1), then sqParamY t₁ = -1 ≠ 1 = sqParamY t₂.
-- If t₁ is on bottom (y=-1) and t₂ is on right (x=1),
-- then sqParam t₁ = (8t₁-1, -1), sqParam t₂ = (1, 8t₂-3).
-- Equal means 8t₁-1 = 1 and -1 = 8t₂-3.
-- So t₁ = 1/4, t₂ = 1/4. Same point!
-- Similarly for other adjacent segments.

-- So the proof is actually: same segment → use strict mono;
-- adjacent segments → can only agree at the shared endpoint;
-- non-adjacent segments → different coordinate values.

-- Actually, the simplest approach: classify by which coordinate is at its extreme.
-- If sqParamY = -1 (bottom or extreme left endpoint), then sqParamX determines t
-- If sqParamX = 1, then sqParamY determines t
-- If sqParamY = 1, then sqParamX determines t
-- If sqParamX = -1, then sqParamY determines t
-- But there might be overlap at corners.

-- Even simpler: use the Prod.ext approach.
-- sqParam t₁ = sqParam t₂ means sqParamX t₁ = sqParamX t₂ AND sqParamY t₁ = sqParamY t₂.

-- Let me try:
-- Case 1: Both in [0, 1/4]. sqParamY = -1 for both. sqParamX = 8t-1 for both.
--   So 8t₁-1 = 8t₂-1, hence t₁ = t₂. ✓
-- Case 2: t₁ in [0, 1/4], t₂ in (1/4, 1/2].
--   sqParamY t₁ = -1, sqParamY t₂ = 8t₂-3. So -1 = 8t₂-3, t₂ = 1/4. Contradiction with t₂ > 1/4.
-- Case 3: t₁ in [0, 1/4], t₂ in (1/2, 3/4].
--   sqParamY t₁ = -1, sqParamY t₂ = 1. Contradiction.
-- Case 4: t₁ in [0, 1/4], t₂ in (3/4, 1).
--   sqParamX t₁ = 8t₁-1 ∈ [-1, 1], sqParamX t₂ = -1.
--   So 8t₁-1 = -1, t₁ = 0.
--   sqParamY t₂ = 7-8t₂ ∈ (-1, 1), sqParamY t₁ = -1.
--   So 7-8t₂ = -1, t₂ = 1. Contradiction with t₂ < 1.
-- And so on for all 10 pairs (with symmetry, 6 unordered pairs).

-- This is tedious but mechanical. Let me write it.

-- Actually, let me use a different approach. Let me define a "segment index"
-- function seg : [0,1) → Fin 4, and prove that:
-- (1) Same segment → injective (strict mono in one coord)
-- (2) Adjacent segments → only agree at boundary (but boundary point is in exactly one segment due to half-open intervals)
-- (3) Non-adjacent segments → different coordinate values

-- Wait, actually with half-open intervals [0,1/4], (1/4,1/2], (1/2,3/4], (3/4,1),
-- the segments partition [0,1) and each pair of adjacent segments has the boundary
-- point in the LEFT segment. So t=1/4 is in segment 0, t=1/2 in segment 1, t=3/4 in segment 2.

-- Let me just write a direct proof with all 10 cases.

theorem sqParam_injOn_test :
    InjOn sqParam (Ico (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  -- We work by splitting into which segment each t is in
  -- and use the edge lemmas + strict monotonicity
  have hX : sqParamX t₁ = sqParamX t₂ := congrArg Prod.fst heq
  have hY : sqParamY t₁ = sqParamY t₂ := congrArg Prod.snd heq
  -- 4 cases for t₁, 4 cases for t₂ → 16 cases (many symmetric)
  by_cases h1_0 : t₁ ≤ 1/4
  · -- t₁ on bottom edge: sqParam t₁ = (8t₁-1, -1)
    rw [sqParamY_bottom t₁ ht₁.1 h1_0] at hY
    -- Need sqParamY t₂ = -1
    by_cases h2_0 : t₂ ≤ 1/4
    · -- Both on bottom
      rw [sqParamX_bottom t₁ ht₁.1 h1_0, sqParamX_bottom t₂ ht₂.1 h2_0] at hX
      linarith
    · push_neg at h2_0
      by_cases h2_1 : t₂ ≤ 1/2
      · -- t₂ on right edge: sqParamY t₂ = 8t₂-3
        rw [sqParamY_right t₂ h2_0.le h2_1] at hY; linarith
      · push_neg at h2_1
        by_cases h2_2 : t₂ ≤ 3/4
        · -- t₂ on top edge: sqParamY t₂ = 1
          rw [sqParamY_top t₂ h2_1.le h2_2] at hY; linarith
        · -- t₂ on left edge: sqParamY t₂ = 7-8t₂
          push_neg at h2_2
          rw [sqParamY_left t₂ h2_2.le ht₂.2.le] at hY
          -- -1 = 7-8t₂ → t₂ = 1, contradicts t₂ < 1
          linarith
  · push_neg at h1_0
    by_cases h1_1 : t₁ ≤ 1/2
    · -- t₁ on right edge: sqParam t₁ = (1, 8t₁-3)
      rw [sqParamX_right t₁ h1_0.le h1_1] at hX
      by_cases h2_0 : t₂ ≤ 1/4
      · -- t₂ on bottom: sqParamX t₂ = 8t₂-1
        rw [sqParamX_bottom t₂ ht₂.1 h2_0] at hX; linarith
      · push_neg at h2_0
        by_cases h2_1 : t₂ ≤ 1/2
        · -- Both on right
          rw [sqParamY_right t₁ h1_0.le h1_1, sqParamY_right t₂ h2_0.le h2_1] at hY
          linarith
        · push_neg at h2_1
          by_cases h2_2 : t₂ ≤ 3/4
          · -- t₂ on top: sqParamX t₂ = 5-8t₂
            rw [sqParamX_top t₂ h2_1.le h2_2] at hX; linarith
          · push_neg at h2_2
            -- t₂ on left: sqParamX t₂ = -1
            rw [sqParamX_left t₂ h2_2.le ht₂.2.le] at hX; linarith
    · push_neg at h1_1
      by_cases h1_2 : t₁ ≤ 3/4
      · -- t₁ on top edge: sqParam t₁ = (5-8t₁, 1)
        rw [sqParamY_top t₁ h1_1.le h1_2] at hY
        by_cases h2_0 : t₂ ≤ 1/4
        · rw [sqParamY_bottom t₂ ht₂.1 h2_0] at hY; linarith
        · push_neg at h2_0
          by_cases h2_1 : t₂ ≤ 1/2
          · rw [sqParamX_right t₂ h2_0.le h2_1] at hX
            rw [sqParamX_top t₁ h1_1.le h1_2] at hX; linarith
          · push_neg at h2_1
            by_cases h2_2 : t₂ ≤ 3/4
            · -- Both on top
              rw [sqParamX_top t₁ h1_1.le h1_2, sqParamX_top t₂ h2_1.le h2_2] at hX
              linarith
            · push_neg at h2_2
              -- t₂ on left: sqParamY t₂ = 7-8t₂
              rw [sqParamY_left t₂ h2_2.le ht₂.2.le] at hY; linarith
      · push_neg at h1_2
        -- t₁ on left edge: sqParam t₁ = (-1, 7-8t₁)
        rw [sqParamX_left t₁ h1_2.le ht₁.2.le] at hX
        by_cases h2_0 : t₂ ≤ 1/4
        · -- t₂ on bottom: sqParamX t₂ = 8t₂-1
          rw [sqParamX_bottom t₂ ht₂.1 h2_0] at hX
          -- -1 = 8t₂-1 → t₂ = 0
          have ht2_0 : t₂ = 0 := by linarith
          -- sqParamY t₁ = 7-8t₁, sqParamY t₂ = sqParamY 0 = -1
          rw [sqParamY_left t₁ h1_2.le ht₁.2.le, ht2_0, sqParamY_bottom 0 le_rfl (by linarith)] at hY
          -- 7-8t₁ = -1 → t₁ = 1, contradicts t₁ < 1
          linarith [ht₁.2]
        · push_neg at h2_0
          by_cases h2_1 : t₂ ≤ 1/2
          · -- t₂ on right: sqParamX t₂ = 1
            rw [sqParamX_right t₂ h2_0.le h2_1] at hX; linarith
          · push_neg at h2_1
            by_cases h2_2 : t₂ ≤ 3/4
            · -- t₂ on top: sqParamX t₂ = 5-8t₂
              rw [sqParamX_top t₂ h2_1.le h2_2] at hX; linarith
            · push_neg at h2_2
              -- Both on left
              rw [sqParamY_left t₁ h1_2.le ht₁.2.le, sqParamY_left t₂ h2_2.le ht₂.2.le] at hY
              linarith

