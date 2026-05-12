import Jord.Defs.GoBoard
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Brouwer.brouwer
import Jord.Brouwer.NoRetraction
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Piecewise
import Mathlib.Topology.TietzeExtension

open Set Topology Filter Metric

noncomputable section

-- ============================================================================
-- Test: arc_retraction_in_disk
-- ============================================================================

-- Approach: Extend val ∘ h.symm : A → ℝ via Tietze on E2,
-- clamp to [0,1], compose with h to get R : closedBall → A.

lemma arc_retraction_in_disk (p : E2) (r : ℝ) (hr : 0 < r)
    (A : Set E2) (hAclosed : IsClosed A) (hAsub : A ⊆ closedBall p r)
    (hAne : A.Nonempty)
    (hAarc : ∃ h : Set.Icc (0 : ℝ) 1 ≃ₜ A, True) :
    ∃ R : closedBall p r → A, Continuous R ∧
      ∀ x : closedBall p r, (x : E2) ∈ A → (R x : E2) = x := by
  obtain ⟨h, _⟩ := hAarc
  -- Build ContinuousMap f : A → ℝ via val ∘ h.symm
  let f : C(↥A, ℝ) := ⟨fun a => ((h.symm a : Icc (0 : ℝ) 1) : ℝ),
    continuous_subtype_val.comp h.symm.continuous⟩
  -- Tietze: extend f to g : C(E2, ℝ) with g|_A = f
  obtain ⟨g, hg_ext⟩ := ContinuousMap.exists_restrict_eq hAclosed f
  -- R : closedBall → A via clamp ∘ g ∘ inclusion, then h
  let R : closedBall p r → ↥A := fun x =>
    h (Set.projIcc (0 : ℝ) 1 zero_le_one (g (x : E2)))
  refine ⟨R, ?_, ?_⟩
  · -- Continuity
    exact h.continuous.comp (continuous_projIcc.comp (g.continuous.comp continuous_subtype_val))
  · -- Retraction: R(x) = x when x ∈ A
    intro x hxA
    simp only [R]
    -- Extract: g at x equals f at ⟨x, hxA⟩
    have hg_eq : g (x : E2) = ((h.symm ⟨(x : E2), hxA⟩ : Icc (0 : ℝ) 1) : ℝ) := by
      have := DFunLike.ext_iff.mp hg_ext ⟨(x : E2), hxA⟩
      simp [ContinuousMap.restrict, f] at this
      exact this
    rw [hg_eq, Set.projIcc_of_mem zero_le_one (h.symm ⟨(x : E2), hxA⟩).prop]
    exact congr_arg Subtype.val (h.apply_symm_apply ⟨(x : E2), hxA⟩)

end
