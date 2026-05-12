import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane

open Set

/-- A continuous injective function [0,1] → [0,1] with f(0)=0 and f(1)=1 is surjective. -/
lemma surjective_of_inj_cont_unit_interval
    (f : Icc (0:ℝ) 1 → Icc (0:ℝ) 1)
    (hf_inj : Function.Injective f)
    (hf_cont : Continuous f)
    (hf0 : f ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩)
    (hf1 : f ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩) :
    Function.Surjective f := by
  -- f is strictly monotone (continuous injective on connected ordered set)
  -- For any y ∈ [0,1], f(0) = 0 ≤ y ≤ 1 = f(1), so by IVT ∃ t with f(t) = y
  intro ⟨y, hy0, hy1⟩
  have hconn : IsPreconnected (Set.univ : Set (Icc (0:ℝ) 1)) :=
    isPreconnected_univ
  -- Use IVT: f is continuous on a connected set, f(0)=0, f(1)=1
  -- The projection Subtype.val ∘ f is continuous with values in [0,1]
  set g := Subtype.val ∘ f with hg_def
  have hg_cont : Continuous g := continuous_subtype_val.comp hf_cont
  have hg0 : g ⟨0, le_refl 0, zero_le_one⟩ = 0 := by
    simp only [hg_def, Function.comp_apply]
    exact congrArg Subtype.val hf0
  have hg1 : g ⟨1, zero_le_one, le_refl 1⟩ = 1 := by
    simp only [hg_def, Function.comp_apply]
    exact congrArg Subtype.val hf1
  -- y ∈ [0, 1] = [g(0), g(1)]
  have hy_mem : y ∈ Icc (g ⟨0, le_refl 0, zero_le_one⟩) (g ⟨1, zero_le_one, le_refl 1⟩) := by
    rw [hg0, hg1]; exact ⟨hy0, hy1⟩
  -- IVT on connected set
  have h0_mem : (⟨0, le_refl 0, zero_le_one⟩ : Icc (0:ℝ) 1) ∈ (Set.univ : Set (Icc (0:ℝ) 1)) :=
    Set.mem_univ _
  have h1_mem : (⟨1, zero_le_one, le_refl 1⟩ : Icc (0:ℝ) 1) ∈ (Set.univ : Set (Icc (0:ℝ) 1)) :=
    Set.mem_univ _
  obtain ⟨t, _, ht_val⟩ := hconn.intermediate_value h0_mem h1_mem hg_cont.continuousOn hy_mem
  exact ⟨t, Subtype.ext ht_val⟩

/-- jordan6_46: If P₁ ⊆ P₂ and both are arcs from p₁ to p₂, then P₁ = P₂. -/
theorem jordan6_46_test (P₁ P₂ : Set E2) (p₁ p₂ : E2)
    (h₁ : IsArc P₁ p₁ p₂) (h₂ : IsArc P₂ p₁ p₂) (hsub : P₁ ⊆ P₂) :
    P₁ = P₂ := by
  obtain ⟨f, hfinj, hfcont, hfrange, hf0, hf1⟩ := h₁
  obtain ⟨g, hginj, hgcont, hgrange, hg0, hg1⟩ := h₂
  -- g is a homeomorphism onto P₂ (injective continuous from compact to Hausdorff)
  -- g⁻¹ is continuous on P₂
  -- g⁻¹ ∘ f : [0,1] → [0,1] is continuous injective, fixes 0 and 1
  -- By surjectivity, range f = range g, so P₁ = P₂
  sorry
