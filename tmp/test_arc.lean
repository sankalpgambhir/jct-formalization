import Jord.Defs.TopologicalPlane
import Jord.Lemmas.Jordan.SphereArc
import Mathlib.Topology.Separation.Hausdorff

open Set Metric

noncomputable section

-- Test: Can we build a homeomorphism from the sphere parametrization?
-- sqParam restricted to [a, b] ⊆ (0, 1) is injective continuous from compact to T2.
-- So it's a closed embedding, hence a homeomorphism onto its range.

-- Key: sqParam restricted to Icc a b with 0 < a, b < 1 gives
-- a homeomorphism Icc a b ≃ₜ sqParam '' (Icc a b)

-- And Icc a b ≃ₜ Icc 0 1 via affine rescaling (when a < b)
-- Mathlib: Set.IccHomeoI or similar?
#check Set.IccHomeoI
-- Hmm, that lives in proper Mathlib
-- Alternative: use iccHomeoI or Homeomorph.Set.Icc_Icc
-- Or just construct it directly
