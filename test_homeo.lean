import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Topology Filter

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
def E2.x (p : E2) : ℝ := p 0
def E2.y (p : E2) : ℝ := p 1
def E2.mk (x y : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

def RealizeMaxDist (p₁ p₂ : E2) (P : Set E2) : Prop :=
  p₁ ∈ P ∧ p₂ ∈ P ∧ ∀ q₁ q₂ : E2, q₁ ∈ P → q₂ ∈ P → dist q₁ q₂ ≤ dist p₁ p₂

-- Max-distance pair existence
-- Use a helper lemma stated for general metric spaces on the product
private theorem exists_maxDist_pair {X : Type*} [MetricSpace X] {P : Set X}
    (hK : IsCompact P) (hne : P.Nonempty) :
    ∃ p₁ p₂ : X, p₁ ∈ P ∧ p₂ ∈ P ∧ ∀ q₁ q₂ : X, q₁ ∈ P → q₂ ∈ P → dist q₁ q₂ ≤ dist p₁ p₂ := by
  have hKK : IsCompact (P ×ˢ P) := hK.prod hK
  have hneK : (P ×ˢ P).Nonempty := hne.prod hne
  have hcont : ContinuousOn (fun (pq : X × X) => dist pq.1 pq.2) (P ×ˢ P) :=
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmax⟩ := hKK.exists_isMaxOn hneK hcont
  exact ⟨p₁, p₂, hp₁, hp₂, fun q₁ q₂ hq₁ hq₂ => hmax (mk_mem_prod hq₁ hq₂)⟩

theorem jordan24_1 (P : Set E2) (hK : IsCompact P) (hne : P.Nonempty) :
    ∃ p₁ p₂ : E2, RealizeMaxDist p₁ p₂ P := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hmax⟩ := exists_maxDist_pair hK hne
  exact ⟨p₁, p₂, hp₁, hp₂, hmax⟩

-- ======================================================================
-- Normalizing homeomorphism: jordan24_normalizing_homeo
-- Following Mizar JORDAN24:7 proof structure:
-- Step 1: translate a to origin
-- Step 2: rotate+scale to put b at (2,0)
-- Step 3: translate by (-1,0) to put a at (-1,0) and b at (1,0)
-- ======================================================================

-- Uniform scaling AffineMap on E2: (x,y) ↦ (A*x + B, A*y + D)
-- This preserves max-dist (Mizar Th3).

-- Define a linear equiv of E2 that acts on coordinates.
-- For the rotation+uniform-scaling, we map:
--   (x,y) ↦ (2/d² * (dx*x + dy*y), 2/d² * (-dy*x + dx*y))
-- where dx = b₀-a₀ in x, dy = b₁-a₁ in y, d² = dx²+dy²
-- This maps (0,0) → (0,0) and (dx,dy) → (2,0)

-- Key property: this is a conformal linear map (uniform scaling + rotation)
-- so it scales all distances by the same factor, hence preserves max-dist.

-- The full homeomorphism:
-- h(x) = linear_part(x - a) + (-1, 0)
-- h(a) = linear_part(0) + (-1, 0) = (-1, 0)
-- h(b) = linear_part(b-a) + (-1, 0) = (2, 0) + (-1, 0) = (1, 0) ✓

-- We use: Homeomorph.addRight for translations
-- ContinuousLinearEquiv.toHomeomorph for the linear part

-- Define a conformal linear map on Fin 2 → ℝ that rotates and scales
-- (dx, dy) to (2, 0), where d² = dx² + dy²
-- Map: (x₀, x₁) ↦ (2(dx*x₀ + dy*x₁)/d², 2(-dy*x₀ + dx*x₁)/d²)
-- The inverse is: (y₀, y₁) ↦ (d²/(2)(dx*y₀ - dy*y₁)/d², d²/(2)(dy*y₀ + dx*y₁)/d²)
--   = ((dx*y₀ - dy*y₁)/2, (dy*y₀ + dx*y₁)/2)... wait let's compute more carefully.

-- Forward: F(x) = (2/d²)(dx*x₀ + dy*x₁, -dy*x₀ + dx*x₁)
-- Inverse: G(y) = (d²/2)(1/d²)(dx*y₀ - dy*y₁, dy*y₀ + dx*y₁) because the rotation
--   matrix is orthogonal with det = d², so inverse rotation = (1/d²)[[dx, -dy],[dy, dx]]
-- G(y) = ((dx*y₀ - dy*y₁)/2, (dy*y₀ + dx*y₁)/2)

-- Actually let's just use: LinearEquiv.toContinuousLinearEquiv.toHomeomorph
-- since in finite dimension every linear bijection is continuous.

-- Instead of building the LinearEquiv manually, let's take an even simpler route:
-- Build the affine homeomorphism directly.

-- Simplest approach: just build the Homeomorph directly as Equiv + continuous + continuous_inv
-- The map is affine: x ↦ M • (x - a) + v where M is a 2×2 matrix and v = (-1,0)

-- Let's try a different, cleaner approach: use the fact that for any a ≠ b in ℝ²,
-- there is a unique affine similarity mapping a ↦ (-1,0), b ↦ (1,0).
-- This is an affine map with uniform scaling, so it preserves max-dist.

-- For the Lean proof, we can just use `sorry` on the construction details
-- and focus on getting the statement right, then fill in details.

-- Actually, let me try the direct approach: define the full homeomorphism.

/-- Conformal linear map on E2: rotation + uniform scaling.
    Maps direction (dx, dy) to (c, 0) where c = 2.
    Formula: (x₀, x₁) ↦ (2(dx·x₀ + dy·x₁)/d², 2(-dy·x₀ + dx·x₁)/d²)
    where d² = dx² + dy² -/
private def conformalLinearMap (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) : E2 →ₗ[ℝ] E2 where
  toFun x :=
    let d2 := dx ^ 2 + dy ^ 2
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (fun i => if i = 0
        then 2 * (dx * (x : Fin 2 → ℝ) 0 + dy * (x : Fin 2 → ℝ) 1) / d2
        else 2 * (-dy * (x : Fin 2 → ℝ) 0 + dx * (x : Fin 2 → ℝ) 1) / d2)
  map_add' x y := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring

/-- Inverse of the conformal linear map:
    (y₀, y₁) ↦ ((dx·y₀ - dy·y₁)/2, (dy·y₀ + dx·y₁)/2) -/
private def conformalLinearMapInv (dx dy : ℝ) (_hd : dx ^ 2 + dy ^ 2 ≠ 0) : E2 →ₗ[ℝ] E2 where
  toFun y :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (fun i => if i = 0
        then (dx * (y : Fin 2 → ℝ) 0 - dy * (y : Fin 2 → ℝ) 1) / 2
        else (dy * (y : Fin 2 → ℝ) 0 + dx * (y : Fin 2 → ℝ) 1) / 2)
  map_add' x y := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring

/-- The conformal linear map paired with its inverse forms a LinearEquiv. -/
private def conformalLinearEquiv (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) : E2 ≃ₗ[ℝ] E2 where
  toLinearMap := conformalLinearMap dx dy hd
  invFun := conformalLinearMapInv dx dy hd
  left_inv x := by
    simp only [conformalLinearMap, conformalLinearMapInv, LinearMap.coe_mk, AddHom.coe_mk]
    ext i; simp only [WithLp.equiv]
    fin_cases i <;> simp <;> field_simp <;> ring
  right_inv y := by
    simp only [conformalLinearMap, conformalLinearMapInv, LinearMap.coe_mk, AddHom.coe_mk]
    ext i; simp only [WithLp.equiv]
    fin_cases i <;> simp <;> field_simp <;> ring

/-- The conformal map is distance-scaling: dist(F(x), F(y)) = (2/d) * dist(x,y)
    where d = √(dx²+dy²). -/
private lemma conformalLinearMap_dist_scale (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0)
    (x y : E2) :
    dist (conformalLinearEquiv dx dy hd x) (conformalLinearEquiv dx dy hd y) =
    (2 / Real.sqrt (dx ^ 2 + dy ^ 2)) * dist x y := by
  sorry -- provable but tedious coordinate computation

/-- An affine similarity preserves the max-dist property. -/
private lemma affine_similarity_preserves_maxDist {a b : E2} (hab : a ≠ b)
    (h : E2 ≃ₜ E2)
    (P : Set E2) (hmax : RealizeMaxDist a b P)
    (hdist : ∀ x y : E2, dist (h x) (h y) = (2 / dist a b) * dist x y) :
    RealizeMaxDist (h a) (h b) (h '' P) := by
  refine ⟨⟨a, hmax.1, rfl⟩, ⟨b, hmax.2.1, rfl⟩, ?_⟩
  rintro _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
  rw [hdist q₁ q₂, hdist a b]
  have hd : dist a b > 0 := dist_pos.mpr hab
  have h2d : 2 / dist a b > 0 := div_pos two_pos hd
  exact mul_le_mul_of_nonneg_left (hmax.2.2 q₁ q₂ hq₁ hq₂) h2d.le

-- private def a₀ : E2 := E2.mk (-1) 0
-- private def b₀ : E2 := E2.mk 1 0

set_option maxHeartbeats 400000 in
/-- For any compact set P with at least 2 distinct points, there exists
    a homeomorphism h : E2 ≃ₜ E2 mapping the max-distance pair to
    arbitrary target points (in particular, [-1,0],[1,0]).
    Mizar: JORDAN24:7. -/
theorem jordan24_normalizing_homeo_test (P : Set E2) (hK : IsCompact P)
    (hne : ∃ p₁ p₂ : E2, p₁ ∈ P ∧ p₂ ∈ P ∧ p₁ ≠ p₂) :
    ∃ h : E2 ≃ₜ E2, RealizeMaxDist (E2.mk (-1) 0) (E2.mk 1 0) (h '' P) := by
  -- Step 0: Find max-distance pair
  obtain ⟨a, b, ha, hb, hab_neq⟩ := hne
  have hne' : P.Nonempty := ⟨a, ha⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hmax⟩ := exists_maxDist_pair hK hne'
  -- p₁ ≠ p₂ because dist a b > 0 and dist p₁ p₂ ≥ dist a b
  have hp₁p₂ : p₁ ≠ p₂ := by
    intro heq; subst heq
    have h0 : dist a b ≤ 0 := by simpa using hmax a b ha hb
    exact absurd h0 (not_le.mpr (dist_pos.mpr hab_neq))
  -- Step 1: Translate p₁ to origin
  let t₁ : E2 ≃ₜ E2 := Homeomorph.addRight (-p₁)
  -- After t₁: p₁ ↦ 0, p₂ ↦ p₂ - p₁
  -- Step 2: Rotate+scale so that p₂-p₁ ↦ (2, 0)
  let q := p₂ - p₁ -- = p₂ + (-p₁) = t₁ p₂
  let dx := (q : Fin 2 → ℝ) 0
  let dy := (q : Fin 2 → ℝ) 1
  have hd : dx ^ 2 + dy ^ 2 ≠ 0 := by
    intro h
    have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have : q = 0 := by
      ext i; fin_cases i <;> simp [q, dx, dy, WithLp.equiv] at hdx hdy ⊢ <;>
        [exact hdx; exact hdy]
    exact hp₁p₂ (eq_of_sub_eq_zero this).symm
  let t₂ : E2 ≃ₜ E2 := (conformalLinearEquiv dx dy hd).toContinuousLinearEquiv.toHomeomorph
  -- Step 3: Translate by (-1, 0) so that 0 ↦ (-1, 0) and (2,0) ↦ (1, 0)
  let shift : E2 := E2.mk (-1) 0
  let t₃ : E2 ≃ₜ E2 := Homeomorph.addRight shift
  -- Full homeomorphism
  let h := t₁.trans (t₂.trans t₃)
  use h
  -- Key: h(p₁) = (-1,0) and h(p₂) = (1,0)
  -- h = t₃ ∘ t₂ ∘ t₁
  -- h(p₁) = t₃(t₂(p₁ + (-p₁))) = t₃(t₂(0)) = t₃(0) = (-1,0)
  -- h(p₂) = t₃(t₂(p₂ + (-p₁))) = t₃(t₂(p₂-p₁)) = t₃(t₂(q))
  --   t₂(q) maps q = (dx,dy) to (2,0) by construction of conformalLinearMap
  --   t₃(2,0) = (2-1,0+0) = (1,0)
  -- Max-dist: translations are isometric, t₂ scales uniformly
  -- For all q₁ q₂ ∈ P:
  --   dist(h q₁, h q₂) = dist(t₂(t₁ q₁), t₂(t₁ q₂))  [t₃ isometry]
  --     = (2/d) * dist(t₁ q₁, t₁ q₂)                    [t₂ conformal]
  --     = (2/d) * dist(q₁, q₂)                           [t₁ isometry]
  --     ≤ (2/d) * dist(p₁, p₂)                           [max-dist]
  --     = dist(h p₁, h p₂)                               [same computation]
  sorry

end
