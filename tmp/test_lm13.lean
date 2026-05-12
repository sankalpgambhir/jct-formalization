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

open Set Topology Filter Metric Classical

noncomputable section

-- ============================================================================
-- Test: pasting_to_punctured_disk (Lm13, bounded case)
-- ============================================================================

-- Helper: frontier(closure P) ⊆ frontier P when P is open
lemma frontier_closure_subset_frontier_of_isOpen {X : Type*} [TopologicalSpace X]
    {P : Set X} (hP : IsOpen P) : frontier (closure P) ⊆ frontier P := by
  intro x ⟨hxcl, hxni⟩
  rw [closure_closure] at hxcl
  refine ⟨hxcl, ?_⟩
  rw [hP.interior_eq]
  exact fun hxP => hxni (interior_maximal subset_closure hP hxP)

-- Sphere is disjoint from closure P when P ⊆ ball and frontier P ⊆ A ⊆ C ⊆ ball
lemma sphere_disjoint_closure {p : E2} {r : ℝ}
    {P : Set E2} {A C : Set E2}
    (hPopen : IsOpen P) (hPball : P ⊆ ball p r)
    (hfront : frontier P ⊆ A) (hAsub : A ⊆ C) (hCsub : C ⊆ ball p r) :
    Disjoint (closure P) (sphere p r) := by
  rw [Set.disjoint_left]
  intro x hxcl hxs
  have hxnP : x ∉ P := by
    intro h
    have h1 := mem_ball.mp (hPball h)
    have h2 := mem_sphere.mp hxs
    linarith
  have hxfP : x ∈ frontier P :=
    ⟨hxcl, by rw [hPopen.interior_eq]; exact hxnP⟩
  have h1 := mem_ball.mp (hCsub (hAsub (hfront hxfP)))
  have h2 := mem_sphere.mp hxs
  linarith

-- Full pasting lemma
lemma pasting_to_punctured_disk
    (p : E2) (r : ℝ) (hr : 0 < r)
    (C : Set E2) (hCclosed : IsClosed C) (hCsub : C ⊆ ball p r)
    (P : Set E2) (hPopen : IsOpen P) (hPpre : IsPreconnected P)
    (hPne : P.Nonempty) (hPsub : P ⊆ Cᶜ) (hp : p ∈ P)
    (hPmax : ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPball : P ⊆ ball p r)
    (A : Set E2) (hAsub : A ⊆ C) (hAclosed : IsClosed A)
    (hfront : frontier P ⊆ A)
    (R : closedBall p r → A) (hRcont : Continuous R)
    (hRretract : ∀ x : closedBall p r, (x : E2) ∈ A → (R x : E2) = x) :
    ∃ g : closedBall p r → closedBall p r,
      Continuous g ∧ (∀ x, (g x : E2) ≠ p) ∧
      (∀ x : closedBall p r, (x : E2) ∈ sphere p r → (g x : E2) = x) := by
  have hAcball : A ⊆ closedBall p r := (hAsub.trans hCsub).trans ball_subset_closedBall
  -- Sphere disjoint from closure P
  have h_disj := sphere_disjoint_closure hPopen hPball hfront hAsub hCsub
  -- The splitting set
  let S : Set (closedBall p r) := Subtype.val ⁻¹' closure P
  have hS_closed : IsClosed S := isClosed_closure.preimage continuous_subtype_val
  -- Decidability for piecewise
  haveI : ∀ a, Decidable (a ∈ S) := fun a => Classical.dec _
  -- Define the two branches
  let f₁ : closedBall p r → closedBall p r := fun x =>
    ⟨(R x : E2), hAcball (R x).prop⟩
  let f₂ : closedBall p r → closedBall p r := id
  -- Define g via piecewise
  let g : closedBall p r → closedBall p r := S.piecewise f₁ f₂
  refine ⟨g, ?_, ?_, ?_⟩
  · -- Continuity via continuous_piecewise
    apply continuous_piecewise
    · -- Agreement on frontier of S
      intro a ha
      -- a ∈ frontier S: a ∈ closure S and a ∉ interior S
      -- Since S is closed, a ∈ S, so (a : E2) ∈ closure P
      have haclP : (a : E2) ∈ closure P := by
        have h := frontier_subset_closure ha
        rwa [hS_closed.closure_eq] at h
      -- a ∉ interior S, and val⁻¹(P) ⊆ interior S (since open), so (a : E2) ∉ P
      have hanP : (a : E2) ∉ P := by
        intro haP
        exact ha.2 (interior_maximal (preimage_mono (subset_closure (s := P)))
          (hPopen.preimage continuous_subtype_val) haP)
      have haA : (a : E2) ∈ A :=
        hfront ⟨haclP, by rw [hPopen.interior_eq]; exact hanP⟩
      exact Subtype.ext (hRretract a haA)
    · -- ContinuousOn f₁ on closure S = S
      rw [hS_closed.closure_eq]
      exact ((continuous_subtype_val.comp hRcont).subtype_mk _).continuousOn
    · -- ContinuousOn f₂ on closure Sᶜ
      exact continuousOn_id
  · -- g avoids p
    intro x
    show (g x : E2) ≠ p
    by_cases hx : x ∈ S
    · -- x ∈ S (closure P): g(x) = f₁(x) = (R x).val ∈ A ⊆ C, but p ∈ P ⊆ Cᶜ
      simp only [g, Set.piecewise, hx, if_pos]
      intro heq
      exact hPsub hp (hAsub (show p ∈ A from heq ▸ (R x).prop))
    · -- x ∉ S: g(x) = f₂(x) = x, but p ∈ closure P so p ∈ S
      simp only [g, Set.piecewise, hx, if_neg, not_false_eq_true, f₂, id]
      intro heq
      have : p ∈ closure P := subset_closure hp
      rw [← heq] at this
      exact hx this
  · -- g fixes sphere
    intro x hxs
    show (g x : E2) = (x : E2)
    have hxnS : x ∉ S := fun hxcl =>
      Set.disjoint_left.mp h_disj hxcl hxs
    simp [g, Set.piecewise, hxnS, f₂]

end
