import Jord.Defs.GoBoard
import Jord.Brouwer.brouwer

open Set Metric

-- Test: no retraction from closedBall to sphere for a general ball
theorem no_retraction_closedBall_sphere_general
    (p : E2) (r : ℝ) (hr : 0 < r)
    (g : closedBall p r → E2) (hg_cont : Continuous g)
    (hg_sphere : ∀ x, g x ∈ sphere p r)
    (hg_fix : ∀ x : closedBall p r, (x : E2) ∈ sphere p r → g x = x) :
    False := by
  -- g(x) ∈ sphere means ‖g(x) - p‖ = r for all x
  have hg_norm : ∀ x : closedBall p r, ‖g x - p‖ = r := by
    intro x; rw [← dist_eq_norm]; exact mem_sphere.mp (hg_sphere x)
  -- Define h : closedBall → closedBall by h(x) = 2p - g(x)
  let h : closedBall p r → closedBall p r := fun x =>
    ⟨2 • p - g x, by
      rw [mem_closedBall, dist_eq_norm]
      have : ‖2 • p - g x - p‖ = ‖p - g x‖ := by congr 1; module
      rw [this, norm_sub_rev]
      exact le_of_eq (hg_norm x)⟩
  have hh_cont : Continuous h := by
    apply Continuous.subtype_mk
    exact continuous_const.sub hg_cont
  -- Brouwer FPT gives a fixed point x₀
  obtain ⟨⟨x₀, hx₀mem⟩, hfp⟩ := brouwer_fixed_point (closedBall p r)
    (convex_closedBall p r) (isCompact_closedBall p r)
    ⟨p, mem_closedBall_self hr.le⟩ ⟨h, hh_cont⟩
  -- Extract: 2p - g(x₀) = x₀
  have hval : 2 • p - g ⟨x₀, hx₀mem⟩ = x₀ := congr_arg Subtype.val hfp
  -- g(x₀) = 2p - x₀
  have hg_eq : g ⟨x₀, hx₀mem⟩ = 2 • p - x₀ := by linear_combination -hval
  -- x₀ ∈ sphere: ‖x₀ - p‖ = r
  have hx₀_sphere : x₀ ∈ sphere p r := by
    rw [mem_sphere, dist_eq_norm]
    have h1 := hg_norm ⟨x₀, hx₀mem⟩
    rw [hg_eq] at h1
    have : ‖2 • p - x₀ - p‖ = ‖p - x₀‖ := by congr 1; module
    rw [this, norm_sub_rev] at h1
    exact h1
  -- g fixes sphere: g(x₀) = x₀
  have hg_id := hg_fix ⟨x₀, hx₀mem⟩ hx₀_sphere
  -- 2p - x₀ = x₀ → p = x₀
  have hp_eq : p = x₀ := by linear_combination (1/2 : ℝ) • (hval.symm.trans (by rw [hg_id]))
  -- ‖x₀ - p‖ = r but x₀ = p gives 0 = r
  have : ‖x₀ - p‖ = r := by rwa [mem_sphere, dist_eq_norm] at hx₀_sphere
  rw [← hp_eq, sub_self, norm_zero] at this
  linarith
