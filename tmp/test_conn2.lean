import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2

#check @isPathConnected_compl_of_one_lt_rank
-- Check: does it give path-connected compl of singleton in E2?

-- Check what we have for disconnecting intervals
#check isPreconnected_Ioo
-- We know (a,b) is preconnected. We need (a,b) \ {c} is NOT preconnected.

-- Try to find it
#check Set.Ioo
-- Let's just look for the disconnect result

-- Actually, simpler: we can prove the interval minus a point is disconnected
-- using IVT or just sets
-- (0,2) \ {1} = (0,1) ∪ (1,2), and these are disjoint nonempty open sets.

example : ¬IsPreconnected (Set.Ioo (0 : ℝ) 2 \ {(1 : ℝ)}) := by
  intro h
  have h1 : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 \ {(1 : ℝ)} := by
    simp [Set.mem_diff, Set.mem_Ioo, Set.mem_singleton_iff]; norm_num
  have h2 : (3/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 \ {(1 : ℝ)} := by
    simp [Set.mem_diff, Set.mem_Ioo, Set.mem_singleton_iff]; norm_num
  -- Use IVT: preconnected → intermediate value
  have := h.intermediate_value h1 h2 continuous_id.continuousOn
  -- 1 should be in the image
  have h1mem : (1 : ℝ) ∈ Set.Icc (1/2 : ℝ) (3/2) := by constructor <;> norm_num
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := this h1mem
  -- z ∈ Ioo 0 2 \ {1} but id z = 1, so z = 1, contradiction
  simp at hz3
  exact hz2 hz3
