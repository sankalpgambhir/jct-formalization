import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

open Set Bornology

abbrev E2 := EuclideanSpace ℝ (Fin 2)

example : ¬ IsBounded (Set.univ : Set E2) := by
  rw [Metric.isBounded_iff]
  push Not
  intro C
  refine ⟨0, mem_univ _, (|C| + 2) • EuclideanSpace.single 0 (1 : ℝ), mem_univ _, ?_⟩
  simp only [dist_zero_left, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one]
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith [abs_nonneg C])]
  linarith [le_abs_self C]
