import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.NormedSpace.Connected

-- Check: ℝ² \ {pt} is connected
-- We need: rank > 1 → compl of singleton is path-connected

#check isPathConnected_compl_of_one_lt_rank
#check isConnected_compl_singleton_of_one_lt_rank
#check IsPreconnected.open_subset_isPreconnected_of_forall

-- Check: open interval minus point is disconnected
#check not_isPreconnected_Ioo_of_mem

-- Check: open subset of ℝ minus point connected?
-- No, the KEY point is: (a,b) \ {c} for a < c < b is NOT connected
-- This uses isPreconnected_iff_forall_pair or just Ioo

example : ¬IsPreconnected (Set.Ioo (0:ℝ) 2 \ {(1:ℝ)}) := by
  sorry -- need to show this

-- This is what we need: an injective continuous image of S¹ has empty interior
-- Approach: if ball(x,ε) ⊆ C ≅ S¹, stereographic project to get open U ⊆ ℝ ≅ ball ⊆ ℝ²
-- Remove a point: ℝ line disconnects but ℝ² plane doesn't

-- What about IsPreconnected.diff_singleton or not?
-- In ℝ²: open connected minus point is still path-connected (for dim > 1)
-- In ℝ: open interval minus interior point is disconnected
