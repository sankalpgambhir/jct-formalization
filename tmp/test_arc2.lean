import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Basic

open Set

-- Check what's available for Icc homeomorphisms
#check Set.IccHomeoI
#check unitInterval
#check Set.Icc
-- Check: embedding from compact to T2 gives closed embedding
#check Continuous.isClosedEmbedding
#check IsEmbedding.toHomeomorph
-- Check: continuous injective from compact to T2
#check IsCompact.isClosedEmbedding_of_injective
