import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Topology Filter Metric

abbrev E2 := EuclideanSpace ℝ (Fin 2)

example (p x₀ : E2) (hval : (2 : ℕ) • p - x₀ = x₀) : p = x₀ := by
  have h1 : (2 : ℕ) • p = (2 : ℕ) • x₀ := by
    rw [sub_eq_iff_eq_add] at hval; rw [two_nsmul x₀]; exact hval
  have h2 : (2 : ℕ) • (p - x₀) = 0 := by rw [nsmul_sub, h1, sub_self]
  have h3 : (2 : ℝ) • (p - x₀) = 0 := by rw [two_smul, ← two_nsmul]; exact h2
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num))
