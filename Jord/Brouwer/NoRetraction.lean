import Jord.Brouwer.brouwer

/-!
# No-Retraction Theorem

There is no continuous retraction from a closed ball onto its boundary sphere.
This is a corollary of the Brouwer Fixed Point Theorem.

## Main results

* `no_retraction_closedBall_sphere` : There is no continuous map from the closed
  unit ball to the unit sphere that fixes every point of the sphere.
-/

open Set

/-- **No-Retraction Theorem**: There is no continuous retraction from the closed
    unit ball `Metric.closedBall 0 1` in a finite-dimensional normed space onto
    the unit sphere `Metric.sphere 0 1`.

    Proof: Suppose `r` is such a retraction. Define `g(x) = -r(x)`.
    Then `g` maps the closed ball into the sphere (⊆ closed ball), is continuous,
    so has a fixed point `p` by Brouwer. Then `p = g(p) = -r(p)`.
    Since `r(p)` is on the sphere, `‖r(p)‖ = 1`, so `‖p‖ = ‖-r(p)‖ = 1`,
    meaning `p` is also on the sphere. The retraction property gives `r(p) = p`,
    so `p = -p`, hence `p = 0`. But `‖p‖ = 1 ≠ 0`, contradiction. -/
theorem no_retraction_closedBall_sphere {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    -- r maps closedBall to sphere (not just closedBall)
    (r : Metric.closedBall (0 : V) 1 → V)
    (hr_cont : Continuous r)
    (hr_range : ∀ x, r x ∈ Metric.sphere (0 : V) 1)
    (hr_retract : ∀ x : Metric.closedBall (0 : V) 1,
      (x : V) ∈ Metric.sphere (0 : V) 1 → r x = x) :
    False := by
  -- Inclusion: sphere ⊆ closedBall
  have sphere_sub : Metric.sphere (0 : V) 1 ⊆ Metric.closedBall (0 : V) 1 :=
    Metric.sphere_subset_closedBall
  -- Define g : closedBall → closedBall by g(x) = -r(x)
  have neg_mem : ∀ x : Metric.closedBall (0 : V) 1,
      -r x ∈ Metric.closedBall (0 : V) 1 := by
    intro x
    have := hr_range x
    rw [Metric.mem_sphere, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, this]
  let g : C(Metric.closedBall (0 : V) 1, Metric.closedBall (0 : V) 1) :=
    ⟨fun x => ⟨-r x, neg_mem x⟩,
     Continuous.subtype_mk (continuous_neg.comp hr_cont) _⟩
  -- Brouwer FPT gives a fixed point
  obtain ⟨p, hp⟩ := brouwer_fixed_point
    (Metric.closedBall (0 : V) 1)
    (convex_closedBall 0 1)
    (isCompact_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    g
  -- At the fixed point: -r(p) = (p : V)
  have hp_eq : -r p = (p : V) := congr_arg Subtype.val hp
  -- r(p) is on the sphere by assumption
  have hrp_on : r p ∈ Metric.sphere (0 : V) 1 := hr_range p
  -- So ‖r p‖ = 1, hence ‖p‖ = ‖-r p‖ = ‖r p‖ = 1
  have hp_norm : ‖(p : V)‖ = 1 := by
    rw [← hp_eq, norm_neg]
    rwa [Metric.mem_sphere, dist_zero_right] at hrp_on
  -- p is on the sphere
  have hp_sphere : (p : V) ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hp_norm
  -- Retraction: r(p) = p
  have hrp_eq : r p = (p : V) := hr_retract p hp_sphere
  -- From -r(p) = p and r(p) = p: p = -p
  have hp_neg : (p : V) = -(p : V) := by
    have h1 : r p = -(p : V) := neg_eq_iff_eq_neg.mp hp_eq
    exact hrp_eq.symm.trans h1
  -- So p = 0
  have hp_zero : (p : V) = 0 := by
    -- From p = -p: 2p = 0
    have : (p : V) + (p : V) = 0 := by
      calc (p : V) + (p : V) = -(p : V) + (p : V) := by rw [← hp_neg]
        _ = 0 := neg_add_cancel _
    have h2 : (2 : ℝ) • (p : V) = 0 := by rw [two_smul]; exact this
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- But ‖p‖ = 1 ≠ 0
  simp [hp_zero] at hp_norm
