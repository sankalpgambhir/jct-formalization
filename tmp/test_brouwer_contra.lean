import Jord.Defs.GoBoard
import Jord.Brouwer.brouwer

open Set Metric

noncomputable section

def DiskProj (p : E2) (r : ℝ) (x : E2) (_ : x ≠ p) : E2 :=
  p + (r / ‖x - p‖) • (x - p)

lemma DiskProj_mem_sphere (p : E2) (r : ℝ) (hr : 0 < r)
    (x : E2) (hx : x ≠ p) : DiskProj p r x hx ∈ sphere p r := by
  simp only [DiskProj, mem_sphere, dist_eq_norm]
  have hne : ‖x - p‖ ≠ 0 := by positivity
  have hnn : (0 : ℝ) ≤ r / ‖x - p‖ := div_nonneg hr.le (norm_nonneg _)
  calc ‖p + (r / ‖x - p‖) • (x - p) - p‖
      = ‖(r / ‖x - p‖) • (x - p)‖ := by congr 1; abel
    _ = r / ‖x - p‖ * ‖x - p‖ := by rw [norm_smul, Real.norm_of_nonneg hnn]
    _ = r := div_mul_cancel₀ r hne

lemma DiskProj_fix_sphere (p : E2) (r : ℝ) (hr : 0 < r)
    (x : E2) (hx : x ≠ p) (hxs : x ∈ sphere p r) :
    DiskProj p r x hx = x := by
  simp only [DiskProj]
  have hxnorm : ‖x - p‖ = r := by rwa [mem_sphere, dist_eq_norm] at hxs
  rw [hxnorm, div_self (ne_of_gt hr), one_smul]
  abel

-- Continuity of DiskProj on closedBall \ {p}
-- For this we need DiskProj as a function on subtypes, but for now test the contradiction

-- Test: brouwer_contradiction_from_avoiding_map
-- g : closedBall → closedBall avoids q ∈ ball, fixes sphere
-- DiskProj_q ∘ g : closedBall → sphere is a retraction → contradiction
-- Wait, DiskProj projects from q, not from p!
-- We need to project from q: DiskProj(q, ...) but that sends to sphere(q, ...)
-- Actually, in the Mizar proof, DiskProj is from p (center of ball) but maps
-- closedBall \ {q} → sphere when q ≠ p... No.

-- Let me re-read the Mizar proof structure.
-- DiskProj(p, r) maps E2 \ {p} → sphere(p, r)
-- g : closedBall(p, r) → closedBall(p, r) avoids q, fixes sphere(p, r)
-- q ≠ p (since q ∈ ball and p center... well q could be p!)
-- Actually q ∈ A ⊆ C and p ∈ P ⊆ Cᶜ so q ≠ p. Good.
-- But DiskProj from p won't help directly because g avoids q, not p.

-- Actually, we need to project from q, not p!
-- Define DiskProjQ(x) = center + r/‖x - center‖ • (x - center) no that's from center.
-- Hmm. The Mizar DiskProj projects from a point q ∈ ball to the sphere.
-- DiskProj(q, center, r): takes x ≠ q, sends to sphere(center, r).
-- That's a radial projection from q.

-- Actually in Mizar jordan.miz, DiskProj sends closedBall \ {interior point}
-- to sphere by projecting from that interior point.
-- Let me re-read the definition.

end
