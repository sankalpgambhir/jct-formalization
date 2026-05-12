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
  · -- range f ⊆ range g: f maps into P₁ ⊆ P₂ = range g
    intro y hy; rw [← hgrange]; exact hsub (hfrange ▸ hy)
  · -- range g ⊆ range f: use surjectivity of g⁻¹ ∘ f
    -- g is an embedding (injective continuous, compact domain, T2 codomain)
    have hg_emb : IsEmbedding g :=
      (hgcont.isClosedEmbedding hginj).isEmbedding
    -- Homeomorphism g̃ : [0,1] ≃ₜ range g
    set g̃ := hg_emb.toHomeomorph  -- g̃ : Icc 0 1 ≃ₜ range g
    -- f maps into range g (since range f = P₁ ⊆ P₂ = range g)
    have hf_into : ∀ x, f x ∈ range g := by
      intro x; rw [hgrange]; exact hsub (hfrange ▸ mem_range_self x)
    -- Define h = g̃⁻¹ ∘ f : [0,1] → [0,1]
    set h : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 :=
      fun x => g̃.symm ⟨f x, hf_into x⟩
    -- h is continuous
    have hh_cont : Continuous h :=
      g̃.symm.continuous.comp (hfcont.subtype_mk _)
    -- h is injective
    have hh_inj : Injective h := by
      intro a b hab
      have h1 := g̃.symm.injective hab
      exact hfinj (congrArg Subtype.val h1)
    -- h(0) = 0: g̃⁻¹(f(0)) = g̃⁻¹(p₁) = g̃⁻¹(g(0)) = 0
    have hh0 : h ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩ := by
      show g̃.symm ⟨f ⟨0, le_refl 0, zero_le_one⟩, _⟩ = _
      rw [hf0, show (⟨p₁, _⟩ : range g) = ⟨g ⟨0, le_refl 0, zero_le_one⟩, mem_range_self _⟩
        from Subtype.ext hg0.symm]
      exact hg_emb.toHomeomorph_symm_apply _
    -- h(1) = 1
    have hh1 : h ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩ := by
      show g̃.symm ⟨f ⟨1, zero_le_one, le_refl 1⟩, _⟩ = _
      rw [hf1, show (⟨p₂, _⟩ : range g) = ⟨g ⟨1, zero_le_one, le_refl 1⟩, mem_range_self _⟩
        from Subtype.ext hg1.symm]
      exact hg_emb.toHomeomorph_symm_apply _
    -- h is surjective
    have hsurj := surjective_of_inj_cont_unit_interval h hh_inj hh_cont hh0 hh1
    -- For any y ∈ range g, find preimage under f
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨s, hs⟩ := hsurj (g̃.symm ⟨g t, mem_range_self t⟩)
    -- h(s) = g̃⁻¹(g(t)), so g̃(h(s)) = g(t), so f(s) = g(t)
    have : g̃.symm ⟨f s, hf_into s⟩ = g̃.symm ⟨g t, mem_range_self t⟩ := hs
    have h1 := g̃.symm.injective this
    exact ⟨s, congrArg Subtype.val h1⟩
