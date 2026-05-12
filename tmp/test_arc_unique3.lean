import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane

open Set Function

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
  -- It suffices to show range g ⊆ range f (other direction from hsub + ranges)
  rw [← hfrange, ← hgrange]
  apply Subset.antisymm
  · intro y hy; rw [hfrange]; exact hsub (hfrange ▸ hy)
  · -- Show range g ⊆ range f using IVT-based surjectivity
    -- g : [0,1] → E2 is a closed embedding (compact → Hausdorff)
    -- g induces a homeomorphism [0,1] ≃ₜ (range g) (with subspace topology)
    -- Restrict f to map into range g, then compose with g⁻¹
    -- f maps into P₁ ⊆ P₂ = range g
    intro y hy
    rw [hgrange] at hy
    -- Need to show y ∈ range f, i.e., y ∈ P₁
    -- We know y ∈ P₂ = range g
    -- Strategy: define h = g⁻¹ ∘ f : [0,1] → [0,1], show it's surjective
    -- Then every element of [0,1] is hit by h, so every element of range g is hit by f

    -- g as a function to its range is a homeomorphism
    have hg_emb : Topology.IsClosedEmbedding (rangeFactorization g) :=
      Continuous.isClosedEmbedding (continuous_rangeFactorization g hgcont)
        (Injective.rangeFactorization hginj)
    -- The inverse of g (as a map to range g)
    set ginv := hg_emb.isEmbedding.toHomeomorph.symm with hginv_def
    -- ginv : range g ≃ₜ Icc 0 1
    -- f maps into range g
    have hf_into_range : ∀ x, f x ∈ range g := by
      intro x; rw [hgrange]; exact hsub (hfrange ▸ mem_range_self x)
    -- h : [0,1] → [0,1]
    set h : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 :=
      fun x => ginv ⟨f x, hf_into_range x⟩ with hh_def
    -- h is continuous
    have hh_cont : Continuous h :=
      ginv.continuous.comp (Continuous.subtype_mk (hfcont.codRestrict _) _)
    -- h is injective
    have hh_inj : Injective h := by
      intro a b hab
      simp only [hh_def] at hab
      have h1 := ginv.injective hab
      have h2 : f a = f b := by exact congrArg Subtype.val h1
      exact hfinj h2
    -- h(0) = ginv(f(0)) = ginv(p₁) = ginv(g(0)) = 0
    have hh0 : h ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩ := by
      simp only [hh_def, hf0, hg0]
      -- Need: ginv ⟨g 0, _⟩ = 0
      -- ginv = homeomorph.symm, where homeomorph maps x ↦ ⟨g x, mem_range_self x⟩
      -- So ginv ⟨g x, _⟩ = x
      change ginv ⟨p₁, _⟩ = _
      conv_lhs => rw [show (⟨p₁, _⟩ : range g) = ⟨g ⟨0, le_refl 0, zero_le_one⟩,
        mem_range_self _⟩ from Subtype.ext hg0.symm]
      exact hg_emb.isEmbedding.toHomeomorph.symm_apply_apply ⟨0, le_refl 0, zero_le_one⟩
    have hh1 : h ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩ := by
      simp only [hh_def, hf1, hg1]
      change ginv ⟨p₂, _⟩ = _
      conv_lhs => rw [show (⟨p₂, _⟩ : range g) = ⟨g ⟨1, zero_le_one, le_refl 1⟩,
        mem_range_self _⟩ from Subtype.ext hg1.symm]
      exact hg_emb.isEmbedding.toHomeomorph.symm_apply_apply ⟨1, zero_le_one, le_refl 1⟩
    -- h is surjective
    have hsurj := surjective_of_inj_cont_unit_interval h hh_inj hh_cont hh0 hh1
    -- Get preimage of y
    obtain ⟨t, rfl⟩ := hy
    -- t ∈ range g, find h-preimage of ginv(t)
    obtain ⟨s, hs⟩ := hsurj (ginv ⟨g t, mem_range_self t⟩)
    simp only [hh_def] at hs
    -- ginv ⟨f s, _⟩ = ginv ⟨g t, _⟩
    have h1 := ginv.injective hs
    have h2 : f s = g t := congrArg Subtype.val h1
    exact ⟨s, h2⟩
