import Jord.Jordan

open Set Metric Filter Topology Function

/-!
# Ball minus point is preconnected in E2

In a normed space of dimension ≥ 2, `ball x ε \ {c}` is preconnected
whenever `c ∈ ball x ε`. The proof uses that each point of the punctured
ball can be connected to a small sphere around `c` by a radial segment,
and the sphere is preconnected (via `isPreconnected_sphere`).
-/

section BallDiffSingleton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma radial_proj_mem_sphere {c : E} {r : ℝ} (hr : 0 < r)
    {p : E} (hp : p ≠ c) :
    c + (r / ‖p - c‖) • (p - c) ∈ sphere c r := by
  rw [mem_sphere, dist_eq_norm]
  have hne : ‖p - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  simp only [add_sub_cancel_left]
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _))]
  exact div_mul_cancel₀ _ hne

private lemma radial_proj_mem_ball {x : E} {ε : ℝ} {c : E} (hc : c ∈ ball x ε)
    {r : ℝ} (hr : 0 < r) (hr' : r < ε - dist x c)
    {p : E} (hp : p ≠ c) :
    c + (r / ‖p - c‖) • (p - c) ∈ ball x ε := by
  rw [mem_ball]
  calc dist x (c + (r / ‖p - c‖) • (p - c))
      ≤ dist x c + dist c (c + (r / ‖p - c‖) • (p - c)) := dist_triangle _ _ _
    _ = dist x c + r := by
        congr 1
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))]
    _ < dist x c + (ε - dist x c) := add_lt_add_left hr' _
    _ = ε := by ring

private lemma segment_avoids_center {c : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {u : E} (hu : ‖u‖ = 1) :
    ∀ (s : ℝ), s ∈ Icc 0 1 → c + ((1 - s) * r₁ + s * r₂) • u ≠ c := by
  intro s hs
  intro h
  have : ((1 - s) * r₁ + s * r₂) • u = 0 := by
    have := congr_arg (· - c) h; simp at this; exact this
  rw [smul_eq_zero] at this
  rcases this with h | h
  · linarith [hs.1, hs.2, mul_nonneg (sub_nonneg.mpr hs.2) hr₁.le,
              mul_nonneg hs.1 hr₂.le]
  · simp [hu] at h

lemma isPreconnected_ball_diff_singleton_of_one_lt_rank
    (h_rank : 1 < Module.rank ℝ E)
    {x : E} {ε : ℝ} (hε : 0 < ε) {c : E} (hc : c ∈ ball x ε) :
    IsPreconnected (ball x ε \ {c}) := by
  -- Choose r for the connecting sphere
  set r := (ε - dist x c) / 2 with hr_def
  have hcε : dist x c < ε := mem_ball.mp hc
  have hr : 0 < r := by positivity
  have hr' : r < ε - dist x c := by linarith
  -- sphere(c, r) ⊆ ball(x, ε) \ {c}
  have hsph_sub : sphere c r ⊆ ball x ε \ {c} := by
    intro q hq
    constructor
    · rw [mem_ball]
      calc dist x q ≤ dist x c + dist c q := dist_triangle _ _ _
        _ = dist x c + r := by rw [(mem_sphere.mp hq)]
        _ < ε := by linarith
    · exact fun hqc => by simp [mem_sphere, hqc] at hq; linarith
  -- sphere(c, r) is preconnected
  have hsph_pre : IsPreconnected (sphere c r) := isPreconnected_sphere h_rank c r
  -- sphere(c, r) is preconnected as subset of ball \ {c}
  have hsph_pre' : IsPreconnected (sphere c r) :=  hsph_pre
  -- Now show: for every p ∈ ball(x,ε) \ {c}, p connects to sphere(c,r) in ball(x,ε)\{c}
  -- via the radial segment from p to its projection on sphere(c,r).
  -- We use isPreconnected_biUnion_of.
  -- For each p ∈ ball(x,ε) \ {c}, let S_p = segment ℝ p (proj_p) where
  -- proj_p = c + r * (p-c)/‖p-c‖.
  -- S_p ⊆ ball(x,ε) \ {c}, S_p is preconnected, S_p ∩ sphere(c,r) ∋ proj_p.
  -- ball(x,ε) \ {c} = ⋃ (p), S_p (since p ∈ S_p).

  -- Instead of biUnion, let's show directly using forall_pair definition.
  rw [isPreconnected_iff_subset_of_isClopen]
  intro U hU ⟨p, hp, hpU⟩ hUsub
  -- Every point in ball(x,ε) \ {c} is in U.
  intro q hq
  -- Connect p and q through sphere(c,r).
  -- Project p to sphere
  have hpne : p ≠ c := fun h => hp.2 (mem_singleton_iff.mpr h)
  have hqne : q ≠ c := fun h => hq.2 (mem_singleton_iff.mpr h)
  let proj_p := c + (r / ‖p - c‖) • (p - c)
  let proj_q := c + (r / ‖q - c‖) • (q - c)
  have hproj_p_sph : proj_p ∈ sphere c r := radial_proj_mem_sphere hr hpne
  have hproj_q_sph : proj_q ∈ sphere c r := radial_proj_mem_sphere hr hqne
  have hproj_p_ball : proj_p ∈ ball x ε := (hsph_sub hproj_p_sph).1
  have hproj_q_ball : proj_q ∈ ball x ε := (hsph_sub hproj_q_sph).1
  -- Show proj_p ∈ U (by connecting p to proj_p via segment in ball\{c})
  -- The segment from p to proj_p stays in ball (convex) and avoids c.
  -- Segment [p, proj_p]: parameterize as c + ((1-t)*‖p-c‖ + t*r) • u where u = (p-c)/‖p-c‖
  -- All coefficients are > 0, so ≠ c. And in ball by convexity.
  -- Therefore segment is connected subset of ball\{c} containing both p (in U) and proj_p.
  -- Since U is clopen in ball\{c}, proj_p ∈ U.

  -- Similarly proj_q ∈ U (by connecting through sphere from proj_p to proj_q).
  -- sphere is connected, proj_p ∈ U, sphere ⊆ ball\{c}, U clopen → sphere ⊆ U → proj_q ∈ U.
  -- Then q ∈ U (by segment from proj_q to q).

  -- Let's show segment [p, proj_p] ⊆ ball(x,ε) \ {c}
  have hseg_p : segment ℝ p proj_p ⊆ ball x ε \ {c} := by
    intro m hm
    obtain ⟨a, b, ha, hb, hab, hm_eq⟩ := hm
    constructor
    · -- m ∈ ball by convexity
      rw [mem_ball]
      calc dist x m = ‖m - x‖ := dist_eq_norm _ _
        _ = ‖a • (p - x) + b • (proj_p - x)‖ := by
            rw [hm_eq]; simp [smul_sub, hab]; ring_nf
        _ ≤ ‖a • (p - x)‖ + ‖b • (proj_p - x)‖ := norm_add_le _ _
        _ = a * ‖p - x‖ + b * ‖proj_p - x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * ε + b * ε := by
            apply add_lt_add
            · exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) (by
                by_contra h; push_neg at h
                have : a = 0 := le_antisymm (not_lt.mp h) ha
                have : b = 1 := by linarith [hab]
                simp_all [this]
                sorry) -- need a > 0 or handle a = 0 case
            · sorry  -- similar
        _ = ε := by rw [← add_mul, hab, one_mul]
    · -- m ≠ c
      sorry
  sorry

end BallDiffSingleton
