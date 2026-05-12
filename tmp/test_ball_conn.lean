import Jord.Jordan

open Set Metric Filter Topology

section BallDiffSingleton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a normed space of dimension ≥ 2, a metric ball minus one interior point
    is preconnected. -/
lemma isPreconnected_ball_diff_singleton (h_rank : 1 < Module.rank ℝ E)
    {x : E} {ε : ℝ} (hε : 0 < ε) {c : E} (hc : c ∈ ball x ε) :
    IsPreconnected (ball x ε \ {c}) := by
  -- Strategy: for any p, q in ball(x,ε) \ {c}, connect them by
  -- at most two line segments staying in ball \ {c}.
  -- If c ∉ segment p q, the segment [p,q] works (ball is convex).
  -- If c ∈ segment p q, perturb via a perpendicular direction.
  rw [isPreconnected_iff_subset_of_isClopen]
  intro U hU hUne hUsub
  intro p hp
  -- The key idea: ball(x,ε)\{c} is path-connected because for any two points,
  -- we can find a broken line (at most 2 segments) avoiding c using dim ≥ 2.
  -- Instead of formalizing this directly, use that every point connects
  -- to a sphere centered at c inside the ball, and that sphere is connected.

  -- Actually, let's use a clean approach: every point of ball(x,ε)\{c}
  -- can be connected to sphere(c, r) for small r, and sphere is connected.
  -- sphere(c, r) ⊆ ball(x,ε) \ {c} for r < dist(c, sphere(x,ε)) = ε - dist x c.
  sorry

end BallDiffSingleton

-- The E2-specific version
abbrev E2' := EuclideanSpace ℝ (Fin 2)

lemma one_lt_rank_E2 : 1 < Module.rank ℝ E2' := by
  have : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.rank ℝ (Fin 2 → ℝ) :=
    LinearEquiv.rank_eq (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  rw [this, rank_pi]
  simp [Module.rank_self, Cardinal.sum_const]

end
