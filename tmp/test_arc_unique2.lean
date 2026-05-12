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
  intro ⟨y, hy0, hy1⟩
  have hconn : IsPreconnected (Set.univ : Set (Icc (0:ℝ) 1)) := isPreconnected_univ
  set g := Subtype.val ∘ f with hg_def
  have hg_cont : Continuous g := continuous_subtype_val.comp hf_cont
  have hg0 : g ⟨0, le_refl 0, zero_le_one⟩ = 0 := by
    simp only [hg_def, Function.comp_apply]; exact congrArg Subtype.val hf0
  have hg1 : g ⟨1, zero_le_one, le_refl 1⟩ = 1 := by
    simp only [hg_def, Function.comp_apply]; exact congrArg Subtype.val hf1
  have hy_mem : y ∈ Icc (g ⟨0, le_refl 0, zero_le_one⟩) (g ⟨1, zero_le_one, le_refl 1⟩) := by
    rw [hg0, hg1]; exact ⟨hy0, hy1⟩
  obtain ⟨t, _, ht_val⟩ := hconn.intermediate_value (mem_univ _) (mem_univ _)
    hg_cont.continuousOn hy_mem
  exact ⟨t, Subtype.ext ht_val⟩

/-- jordan6_46: If P₁ ⊆ P₂ and both are arcs from p₁ to p₂, then P₁ = P₂. -/
theorem jordan6_46_test (P₁ P₂ : Set E2) (p₁ p₂ : E2)
    (h₁ : IsArc P₁ p₁ p₂) (h₂ : IsArc P₂ p₁ p₂) (hsub : P₁ ⊆ P₂) :
    P₁ = P₂ := by
  obtain ⟨f, hfinj, hfcont, hfrange, hf0, hf1⟩ := h₁
  obtain ⟨g, hginj, hgcont, hgrange, hg0, hg1⟩ := h₂
  -- g is a closed embedding (compact → T2)
  have hge : Topology.IsClosedEmbedding (Set.rangeFactorization g) := by
    apply Continuous.isClosedEmbedding
    · exact continuous_rangeFactorization g hgcont
    · exact Function.Injective.rangeFactorization hginj
  -- Actually, let's use the Homeomorph directly
  -- g : Icc 0 1 → E2 injective continuous from compact Hausdorff
  -- Get homeomorphism onto range
  have hgemb : Topology.IsEmbedding (Set.rangeFactorization g) := by
    exact (Continuous.isClosedEmbedding (continuous_rangeFactorization g hgcont)
      (Function.Injective.rangeFactorization hginj)).isEmbedding
  set ge := hgemb.toHomeomorph with hge_def
  -- ge : Icc 0 1 ≃ₜ range g
  -- For each x ∈ Icc 0 1, f(x) ∈ P₁ ⊆ P₂ = range g
  have hf_mem : ∀ x, f x ∈ range g := by
    intro x; rw [hgrange]; exact hsub (hfrange ▸ mem_range_self x)
  -- Define h : Icc 0 1 → Icc 0 1 by h(x) = ge.symm ⟨f(x), hf_mem x⟩
  set h : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun x => ge.symm ⟨f x, hf_mem x⟩ with hh_def
  -- h is continuous
  have hh_cont : Continuous h := by
    apply ge.symm.continuous.comp
    exact continuous_subtype_mk _ (hfcont.codRestrict _)
  -- h is injective
  have hh_inj : Function.Injective h := by
    intro a b hab
    have : ge.symm ⟨f a, hf_mem a⟩ = ge.symm ⟨f b, hf_mem b⟩ := hab
    have := ge.symm.injective this
    have := congrArg Subtype.val this
    exact hfinj (by exact this)
  -- h(0) = 0
  have hh0 : h ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩ := by
    simp only [hh_def]
    have : f ⟨0, le_refl 0, zero_le_one⟩ = g ⟨0, le_refl 0, zero_le_one⟩ := by
      rw [hf0, hg0]
    sorry
  -- h(1) = 1
  have hh1 : h ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩ := by
    sorry
  -- By surjectivity, range f = range g
  have hsurj := surjective_of_inj_cont_unit_interval h hh_inj hh_cont hh0 hh1
  rw [← hfrange, ← hgrange]
  ext y; constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h x, by
      simp only [hh_def]
      have := (ge.symm ⟨f x, hf_mem x⟩)
      sorry⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := hsurj x
    exact ⟨t, by
      simp only [hh_def] at ht
      sorry⟩
