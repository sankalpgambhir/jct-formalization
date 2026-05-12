import Jord.Lemmas.Jordan.BorsukRetraction
import Mathlib.Analysis.Normed.Module.Connected

open Metric Set

noncomputable section
abbrev E2' := EuclideanSpace ℝ (Fin 2)

example (q : E2') (r : ℝ) : IsPreconnected (sphere q r) := by
  apply isPreconnected_sphere _ q r
  change 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2))
  simp only [EuclideanSpace, rank_pi, Module.rank_self]
  simp [Cardinal.sum_const, Cardinal.mk_fin]
