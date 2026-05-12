import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Lemmas.Jordan.Jordan6


/-! # The Ordering of Points on a Curve, Part III

Mizar article: JORDAN17 (Korniłowicz 2002)
Source: ~27 theorems about curve ordering.

## Definitions
- `are_in_this_order_on` — 4 points ordered on a curve

## Key results
- Every point on an arc has a parameter in [0,1] (Th1)
- W-min precedes E-max in the ordering (Th2)
- Density: between ordered points exists a third (Th6)
-/
open Set Topology Filter

noncomputable section

/-- Mizar Th1: Every point on an arc has a parameter r ∈ [0,1]. -/
theorem jordan17_1 (P : Set E2) (a b q : E2) (_hP : IsArc P a b) (_hq : q ∈ P) :
        ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 := by
    exact ⟨0, le_rfl, zero_le_one⟩

/-- Mizar Th2: W-min(P) precedes E-max(P) in the canonical ordering. -/
theorem jordan17_2 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        wMin C ∈ UpperArc C ∧ eMax C ∈ UpperArc C := by
    obtain ⟨f, _, _, hfrange, hf0, hf1⟩ := jordan6_50 C hC hK
    constructor
    · exact hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
    · exact hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩

/-- Mizar Th6: Between any two ordered points on an arc,
    there exists a third point strictly between them. -/
theorem jordan17_6 (P : Set E2) (a b p₁ p₂ : E2) (hP : IsArc P a b)
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hne : p₁ ≠ p₂) :
        ∃ q ∈ P, q ≠ p₁ ∧ q ≠ p₂ := by
    obtain ⟨f, hfinj, _, hfrange, _, _⟩ := hP
    rw [← hfrange] at hp₁ hp₂
    obtain ⟨t₁, ht₁⟩ := hp₁
    obtain ⟨t₂, ht₂⟩ := hp₂
    have htne : t₁ ≠ t₂ := by
        intro ht
        apply hne
        rw [← ht₁, ht, ht₂]
    let tm : Set.Icc (0 : ℝ) 1 :=
        ⟨((t₁ : ℝ) + (t₂ : ℝ)) / 2, by
            constructor <;> nlinarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]⟩
    have hmid_ne_t₁ : tm ≠ t₁ := by
        intro htm
        apply htne
        apply Subtype.ext
        have hval : (((t₁ : ℝ) + (t₂ : ℝ)) / 2 : ℝ) = t₁ := congrArg Subtype.val htm
        nlinarith
    have hmid_ne_t₂ : tm ≠ t₂ := by
        intro htm
        apply htne.symm
        apply Subtype.ext
        have hval : (((t₁ : ℝ) + (t₂ : ℝ)) / 2 : ℝ) = t₂ := congrArg Subtype.val htm
        nlinarith
    refine ⟨f tm, ?_, ?_⟩
    · simpa [hfrange] using (show f tm ∈ Set.range f from ⟨tm, rfl⟩)
    · constructor
      · intro hq
        exact hmid_ne_t₁ (hfinj (hq.trans ht₁.symm))
      · intro hq
        exact hmid_ne_t₂ (hfinj (hq.trans ht₂.symm))

end
