import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDimension

-- Goal: show continuous image of S¹ in ℝ² has empty interior
-- Strategy: show it has Hausdorff dimension ≤ 1 or measure zero

-- Check what's available for Hausdorff dimension
#check dimH_image_le -- dimH of image under Holder/Lipschitz map
#check dimH_range_le -- dimH of range
#check dimH_le_of_hausdorffMeasure_ne_top
#check MeasureTheory.Measure.addHaar_ball_pos

-- Key question: does Mathlib have dimH S¹ ≤ 1?
-- Or can we show μ(range f) = 0 for f : ℝ → ℝ²?

-- Check for measure of range of lower-dimensional continuous map
example : True := by
  -- Check what isOpen_pos_measure gives us
  trivial
