import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Basic

open Set

-- Try outputting with set_option
set_option pp.all false in
#check @Set.IccHomeoI
set_option pp.all false in
#check @IsEmbedding.toHomeomorph
set_option pp.all false in
#check @Continuous.isClosedEmbedding
