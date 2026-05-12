import Jord.Defs.GoBoard

open Set Metric

example (p x : E2) : p + (x - p) = x := by
  abel

example (p x : E2) (r : ℝ) (h : ‖x - p‖ = r) (hr : r > 0) :
    ‖(r / ‖x - p‖) • (x - p)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _))]
  rw [h]
  exact div_mul_cancel₀ r (ne_of_gt hr)

example (p x : E2) (r : ℝ) :
    ‖p + (r / ‖x - p‖) • (x - p) - p‖ = ‖(r / ‖x - p‖) • (x - p)‖ := by
  congr 1
  abel

-- DiskProj_mem_sphere
noncomputable def DiskProj (p : E2) (r : ℝ) (x : E2) (_ : x ≠ p) : E2 :=
  p + (r / ‖x - p‖) • (x - p)

example (p : E2) (r : ℝ) (hr : 0 < r) (x : E2) (hx : x ≠ p) :
    DiskProj p r x hx ∈ sphere p r := by
  simp only [DiskProj, mem_sphere, dist_eq_norm]
  have hne : ‖x - p‖ ≠ 0 := by positivity
  have hnn : (0 : ℝ) ≤ r / ‖x - p‖ := div_nonneg hr.le (norm_nonneg _)
  calc ‖p + (r / ‖x - p‖) • (x - p) - p‖
      = ‖(r / ‖x - p‖) • (x - p)‖ := by congr 1; abel
    _ = r / ‖x - p‖ * ‖x - p‖ := by rw [norm_smul, Real.norm_of_nonneg hnn]
    _ = r := div_mul_cancel₀ r hne

-- DiskProj_fix_sphere
example (p : E2) (r : ℝ) (hr : 0 < r) (x : E2) (hx : x ≠ p) (hxs : x ∈ sphere p r) :
    DiskProj p r x hx = x := by
  simp only [DiskProj]
  have hxnorm : ‖x - p‖ = r := by rwa [mem_sphere, dist_eq_norm] at hxs
  have hne : ‖x - p‖ ≠ 0 := by positivity
  rw [hxnorm, div_self (ne_of_gt hr), one_smul]
  abel

-- no_retraction via Brouwer directly
-- If g : closedBall → sphere fixing sphere, define h(x) = 2p - g(x).
-- h maps closedBall to closedBall (since g(x) ∈ sphere ⊆ closedBall, and 2p - g(x) =
-- p + (p - g(x)) reflection, ‖h(x) - p‖ = ‖p - g(x)‖ = r)
-- Actually h maps to sphere, so h maps closedBall → sphere ⊆ closedBall.
-- Brouwer gives h(x₀) = x₀, i.e. 2p - g(x₀) = x₀ ⟹ g(x₀) = 2p - x₀.
-- g(x₀) ∈ sphere: ‖g(x₀) - p‖ = r, so ‖p - x₀‖ = r, so x₀ ∈ sphere.
-- g fixes sphere: g(x₀) = x₀, so 2p - x₀ = x₀, so p = x₀.
-- But ‖x₀ - p‖ = r > 0 and x₀ = p gives 0 = r, contradiction.

-- Or simply: compose DiskProj with 2p - g(x) — no wait, that's more complicated.
-- Actually the simplest: g maps closedBall to sphere, fixing sphere.
-- This IS a retraction. Brouwer says any continuous self-map of a convex compact set
-- has a fixed point. So apply Brouwer to g' : closedBall → closedBall → closedBall
-- where g' includes g followed by rotation. But we need fixed-point-free.
-- Actually we need to USE Brouwer to DERIVE a contradiction.
-- If g : closedBall → sphere is a retraction, then there exists a fixed-point-free
-- map. Define φ : sphere → sphere with no fixed points (e.g., antipodal: x ↦ 2p - x).
-- Then φ ∘ g : closedBall → closedBall has no fixed point.
-- If φ(g(x)) = x, then x ∈ range(φ ∘ g) ⊆ sphere, so g(x) = x (retraction),
-- hence φ(x) = x, contradicting φ having no fixed points.
-- So Brouwer gives a contradiction.

-- Let me test this approach:
example : True := trivial
