import Jord.Defs.GoBoard
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Ball minus one point is path-connected in dimension ≥ 2

We prove that `ball x ε \ {c}` is path-connected (hence preconnected)
whenever `c ∈ ball x ε` and the ambient space has rank > 1.

Strategy: every point connects to a small sphere around c via a radial
segment, and the sphere is path-connected.
-/

open Set Metric Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a normed space of dimension ≥ 2, `ball x ε \ {c}` is path-connected
for any `c ∈ ball x ε`. -/
theorem isPathConnected_ball_diff_singleton
    (h_rank : 1 < Module.rank ℝ E)
    {x : E} {ε : ℝ} (hε : 0 < ε) {c : E} (hc : c ∈ ball x ε) :
    IsPathConnected (ball x ε \ {c}) := by
  -- Choose r for the connecting sphere: sphere(c, r) ⊆ ball(x, ε) \ {c}
  set r := (ε - dist x c) / 3 with hr_def
  have hcε : dist x c < ε := mem_ball.mp hc
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ ε - dist x c := by linarith
  -- sphere(c, r) ⊆ ball(x, ε) \ {c}
  have hsph_sub : sphere c r ⊆ ball x ε \ {c} := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      calc dist x q ≤ dist x c + dist c q := dist_triangle _ _ _
        _ = dist x c + r := by rw [mem_sphere.mp hq]
        _ < ε := by linarith
    · intro hqc
      rw [mem_singleton_iff] at hqc
      simp [hqc, mem_sphere, dist_self] at hq
      linarith
  -- sphere(c, r) is path-connected
  have hsph_pc : IsPathConnected (sphere c r) :=
    isPathConnected_sphere h_rank c (le_of_lt hr_pos)
  -- Get a base point on the sphere
  have hsph_ne : (sphere c r).Nonempty := hsph_pc.nonempty
  obtain ⟨q₀, hq₀⟩ := hsph_ne
  -- It suffices to show every point of ball\{c} is joined to q₀ in ball\{c}
  -- via a path in ball\{c}, and q₀ ∈ ball\{c}.
  have hq₀_mem : q₀ ∈ ball x ε \ {c} := hsph_sub hq₀
  -- For any p ∈ ball(x,ε)\{c}, the radial projection
  --   proj(p) = c + r • (p - c) / ‖p - c‖
  -- lies on sphere(c, r), and the segment [p, proj(p)] lies in ball(x,ε)\{c}.
  -- So p is path-connected to proj(p) (via affine path), and proj(p) is
  -- path-connected to q₀ (via sphere connectivity).
  sorry

end
