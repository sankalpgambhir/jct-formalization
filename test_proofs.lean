import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Connected.PathConnected

open Set Topology Filter

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

-- ---- jordan2c_65 ----

theorem jordan2c_65 (U : Set E2) (hU : IsOpen U) :
    ∀ x ∈ U, ∀ V ∈ nhdsWithin x U, ∃ W ∈ nhdsWithin x U,
      W ⊆ V ∧ IsPathConnected W := by
  intro x hx V hV
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hV ⊢
  obtain ⟨W, ⟨hWnhds, hWpc, _⟩, hWV⟩ := (pathConnected_subset_basis hU hx).mem_iff.mp hV
  exact ⟨W, hWnhds, hWV, hWpc⟩

-- ---- jordan2c_86 ----

def E2.x (p : E2) : ℝ := p 0
def E2.y (p : E2) : ℝ := p 1
def E2.mk (x y : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

def LSeg (p q : E2) : Set E2 :=
  {r : E2 | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = (1 - t) • p + t • q}

def LSeg' (f : List E2) (i : ℕ) : Set E2 :=
  if h : i < f.length ∧ i + 1 < f.length then
    LSeg (f[i]'h.1) (f[i + 1]'h.2)
  else ∅

def polyline (f : List E2) : Set E2 :=
  ⋃ i ∈ Finset.range (f.length - 1), LSeg' f i

-- Each LSeg is the image of a continuous map on [0,1] → E2
-- hence compact, hence closed
theorem lseg_isClosed (p q : E2) : IsClosed (LSeg p q) := by
  -- LSeg is the image of t ↦ (1-t)•p + t•q on Set.Icc 0 1
  have : LSeg p q = (fun t : ℝ => (1 - t) • p + t • q) '' Set.Icc 0 1 := by
    ext r; simp only [LSeg, Set.mem_setOf, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨t, ht0, ht1, rfl⟩
  rw [this]
  apply IsCompact.isClosed
  apply IsCompact.image isCompact_Icc
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem jordan2c_86 (f : List E2) (hf : f.length ≥ 2) :
    IsClosed (polyline f) := by
  unfold polyline
  apply isClosed_biUnion_finset
  intro i hi
  simp only [LSeg']
  split
  · exact lseg_isClosed _ _
  · exact isClosed_empty

end
