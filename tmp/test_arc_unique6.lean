import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane

open Set Function Topology

/-- A continuous injective function [0,1] → [0,1] with f(0)=0 and f(1)=1 is surjective. -/
lemma surjective_of_inj_cont_unit_interval
    (f : Icc (0:ℝ) 1 → Icc (0:ℝ) 1)
    (hf_inj : Injective f)
    (hf_cont : Continuous f)
    (hf0 : f ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩)
    (hf1 : f ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩) :
    Surjective f := by
  intro ⟨y, hy0, hy1⟩
  set v := Subtype.val ∘ f
  have hv_cont : Continuous v := continuous_subtype_val.comp hf_cont
  have hv0 : v ⟨0, le_refl 0, zero_le_one⟩ = 0 := congrArg Subtype.val hf0
  have hv1 : v ⟨1, zero_le_one, le_refl 1⟩ = 1 := congrArg Subtype.val hf1
  have hy_mem : y ∈ Icc (v ⟨0, le_refl 0, zero_le_one⟩) (v ⟨1, zero_le_one, le_refl 1⟩) := by
    rw [hv0, hv1]; exact ⟨hy0, hy1⟩
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ _) (mem_univ _)
    hv_cont.continuousOn hy_mem
  exact ⟨t, Subtype.ext ht⟩

/-- jordan6_46: If P₁ ⊆ P₂ and both are arcs from p₁ to p₂, then P₁ = P₂. -/
theorem jordan6_46_proof (P₁ P₂ : Set E2) (p₁ p₂ : E2)
    (h₁ : IsArc P₁ p₁ p₂) (h₂ : IsArc P₂ p₁ p₂) (hsub : P₁ ⊆ P₂) :
    P₁ = P₂ := by
  obtain ⟨f, hfinj, hfcont, hfrange, hf0, hf1⟩ := h₁
  obtain ⟨g, hginj, hgcont, hgrange, hg0, hg1⟩ := h₂
  rw [← hfrange, ← hgrange]
  apply Subset.antisymm
  · -- range f ⊆ range g (easy: from hsub)
    intro y hy
    have : y ∈ P₁ := hfrange ▸ hy
    have : y ∈ P₂ := hsub this
    exact hgrange ▸ this
  · -- range g ⊆ range f (hard: IVT argument)
    have hg_emb : IsEmbedding g := (hgcont.isClosedEmbedding hginj).isEmbedding
    let ge := hg_emb.toHomeomorph  -- ge : Icc 0 1 ≃ₜ range g
    have hf_into : ∀ x, f x ∈ range g := by
      intro x; rw [hgrange]; exact hsub (hfrange ▸ mem_range_self x)
    -- h = ge⁻¹ ∘ f : [0,1] → [0,1]
    let h : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 :=
      fun x => ge.symm ⟨f x, hf_into x⟩
    have hh_cont : Continuous h :=
      ge.symm.continuous.comp (hfcont.subtype_mk _)
    have hh_inj : Injective h := by
      intro a b hab
      exact hfinj (congrArg Subtype.val (ge.symm.injective hab))
    -- h(0) = ge⁻¹(f(0)) = ge⁻¹(p₁) = ge⁻¹(g(0)) = 0
    have hh0 : h ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩ := by
      -- ge.symm ⟨f 0, _⟩ = 0
      -- f 0 = p₁ = g 0, so ⟨f 0, _⟩ = ⟨g 0, _⟩ = ge 0, so ge.symm (ge 0) = 0
      have key : (⟨f ⟨0, le_refl 0, zero_le_one⟩, hf_into _⟩ : range g) =
          ge ⟨0, le_refl 0, zero_le_one⟩ := by
        apply Subtype.ext
        simp [ge, IsEmbedding.toHomeomorph, Equiv.ofInjective]
        exact (hf0.trans hg0.symm)
      simp only [h, key, ge.symm_apply_apply]
    have hh1 : h ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩ := by
      have key : (⟨f ⟨1, zero_le_one, le_refl 1⟩, hf_into _⟩ : range g) =
          ge ⟨1, zero_le_one, le_refl 1⟩ := by
        apply Subtype.ext
        simp [ge, IsEmbedding.toHomeomorph, Equiv.ofInjective]
        exact (hf1.trans hg1.symm)
      simp only [h, key, ge.symm_apply_apply]
    -- h is surjective
    have hsurj := surjective_of_inj_cont_unit_interval h hh_inj hh_cont hh0 hh1
    -- For any y ∈ range g, find preimage under f
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨s, hs⟩ := hsurj (ge.symm ⟨g t, mem_range_self t⟩)
    -- hs : ge.symm ⟨f s, _⟩ = ge.symm ⟨g t, _⟩
    -- Apply ge.symm.injective to get ⟨f s, _⟩ = ⟨g t, _⟩, i.e. f s = g t
    exact ⟨s, congrArg Subtype.val (ge.symm.injective hs)⟩
