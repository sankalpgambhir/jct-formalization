import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Topology Filter

noncomputable section

private def conformalLinearMap (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) :
    E2 →ₗ[ℝ] E2 where
  toFun x :=
    let d2 := dx ^ 2 + dy ^ 2
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (fun i => if i = 0
        then 2 * (dx * (x : Fin 2 → ℝ) 0 + dy * (x : Fin 2 → ℝ) 1) / d2
        else 2 * (-dy * (x : Fin 2 → ℝ) 0 + dx * (x : Fin 2 → ℝ) 1) / d2)
  map_add' x y := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring

private def conformalLinearMapInv (dx dy : ℝ) (_hd : dx ^ 2 + dy ^ 2 ≠ 0) :
    E2 →ₗ[ℝ] E2 where
  toFun y :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (fun i => if i = 0
        then (dx * (y : Fin 2 → ℝ) 0 - dy * (y : Fin 2 → ℝ) 1) / 2
        else (dy * (y : Fin 2 → ℝ) 0 + dx * (y : Fin 2 → ℝ) 1) / 2)
  map_add' x y := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring

private def conformalLinearEquiv (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) :
    E2 ≃ₗ[ℝ] E2 where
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

-- Key helper: norm² scaling property
private lemma conformal_norm_sq_scale (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) (v : E2) :
    ‖(conformalLinearEquiv dx dy hd) v‖ ^ 2 = (4 / (dx ^ 2 + dy ^ 2)) * ‖v‖ ^ 2 := by
  -- Use EuclideanSpace.real_norm_sq_eq: ‖x‖² = ∑ i, (x i)²
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  -- Unfold conformalLinearEquiv to coordinates
  simp only [conformalLinearEquiv, conformalLinearMap, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv, Equiv.refl_apply]
  simp only [Function.comp, ite_true, ite_false]
  -- Now should be a pure algebraic identity
  field_simp
  ring

-- The distance inequality
set_option maxHeartbeats 400000 in
private lemma conformalLinearEquiv_dist_le (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) (x y z w : E2)
    (hle : dist x y ≤ dist z w) :
    dist (conformalLinearEquiv dx dy hd x) (conformalLinearEquiv dx dy hd y) ≤
    dist (conformalLinearEquiv dx dy hd z) (conformalLinearEquiv dx dy hd w) := by
  simp only [dist_eq_norm, ← map_sub (conformalLinearEquiv dx dy hd).toLinearEquiv]
  rw [dist_eq_norm] at hle
  have hc : (0 : ℝ) < 4 / (dx ^ 2 + dy ^ 2) := by positivity
  have h1 := conformal_norm_sq_scale dx dy hd (x - y)
  have h2 := conformal_norm_sq_scale dx dy hd (z - w)
  -- ‖x-y‖² ≤ ‖z-w‖²
  have hle_sq : ‖x - y‖ ^ 2 ≤ ‖z - w‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - y)]) hle
  -- ‖F(x-y)‖² ≤ ‖F(z-w)‖²
  have hFle_sq : ‖(conformalLinearEquiv dx dy hd).toLinearEquiv (x - y)‖ ^ 2 ≤
                 ‖(conformalLinearEquiv dx dy hd).toLinearEquiv (z - w)‖ ^ 2 := by
    show ‖(conformalLinearEquiv dx dy hd) (x - y)‖ ^ 2 ≤
         ‖(conformalLinearEquiv dx dy hd) (z - w)‖ ^ 2
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hle_sq hc.le
  -- ‖F(x-y)‖ ≤ ‖F(z-w)‖
  calc ‖(conformalLinearEquiv dx dy hd).toLinearEquiv (x - y)‖
      = Real.sqrt (‖(conformalLinearEquiv dx dy hd).toLinearEquiv (x - y)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖(conformalLinearEquiv dx dy hd).toLinearEquiv (z - w)‖ ^ 2) :=
        Real.sqrt_le_sqrt hFle_sq
    _ = ‖(conformalLinearEquiv dx dy hd).toLinearEquiv (z - w)‖ :=
        Real.sqrt_sq (norm_nonneg _)
