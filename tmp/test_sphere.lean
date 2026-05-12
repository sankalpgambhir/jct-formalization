import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

example (p : ℝ × ℝ) : p ∈ Metric.sphere (0 : ℝ × ℝ) 1 ↔ max |p.1| |p.2| = 1 := by
  simp only [Metric.mem_sphere, Prod.dist_eq]
  simp [Real.dist_eq]
