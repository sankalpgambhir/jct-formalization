import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.Basic

/-!
# SCC empty interior proof

Strategy: If ball(x,ε) ⊆ C and C ≅ S¹, then f⁻¹ maps closedBall(x,ε/2) homeomorphically
to a compact connected subset of S¹. This is either all of S¹ or a proper closed arc ≅ [0,1].

In Case 2 (closed arc): closedBall(x,ε/2) ≅ [0,1]. Remove an interior point t of [0,1]:
[0,1]\{t} is disconnected, but closedBall\{one point} is connected in dim ≥ 2. Contradiction.

In Case 1 (S¹): closedBall ≅ S¹. Remove 2 points from S¹: disconnected.
Remove 2 points from closedBall in dim ≥ 2: connected. Contradiction.

Key lemmas needed:
- closedBall \ {p} is connected (dim ≥ 2)
- Icc a b \ {t} is not preconnected for t ∈ Ioo a b
- S¹ \ {p, q} is not preconnected for p ≠ q
-/

open Set Metric

-- Fact 1: Ioo minus an interior point is disconnected
-- More precisely: Icc 0 1 \ {t} is not preconnected for t ∈ Ioo 0 1
-- Proof: Icc 0 1 \ {t} = Ico 0 t ∪ Ioc t 1, and these are separated.

-- Actually, let's show Ioo a b \ {t} is not preconnected for t ∈ Ioo a b.
-- Equivalently, it has at least 2 connected components.

-- Simpler: (Iio t) and (Ioi t) partition ℝ \ {t} into two clopen sets.
-- The restriction to Ioo a b \ {t} gives two nonempty open sets.

example (a b t : ℝ) (hab : a < b) (hat : a < t) (htb : t < b) :
    ¬IsPreconnected (Ioo a b \ {t}) := by
  intro hpc
  -- Ioo a b \ {t} = (Ioo a t) ∪ (Ioo t b)
  have hU : Ioo a b \ {t} = Ioo a t ∪ Ioo t b := by
    ext x
    simp only [mem_diff, mem_Ioo, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨hax, hxb⟩, hxt⟩
      rcases lt_or_gt_of_ne hxt with h | h
      · left; exact ⟨hax, h⟩
      · right; exact ⟨h, hxb⟩
    · rintro (⟨hax, hxt⟩ | ⟨htx, hxb⟩)
      · exact ⟨⟨hax, lt_trans hxt htb⟩, ne_of_lt hxt⟩
      · exact ⟨⟨lt_trans hat htx, hxb⟩, ne_of_gt htx⟩
  rw [hU] at hpc
  -- Both Ioo a t and Ioo t b are nonempty
  have hne1 : (Ioo a t).Nonempty := nonempty_Ioo.mpr hat
  have hne2 : (Ioo t b).Nonempty := nonempty_Ioo.mpr htb
  -- They're disjoint
  have hdisj : Disjoint (Ioo a t) (Ioo t b) := by
    rw [Set.disjoint_left]
    intro x ⟨_, hxt⟩ ⟨htx, _⟩
    exact lt_irrefl x (lt_trans hxt htx)
  -- Both are open
  have ho1 : IsOpen (Ioo a t) := isOpen_Ioo
  have ho2 : IsOpen (Ioo t b) := isOpen_Ioo
  -- A preconnected set that's a union of two disjoint open nonempty sets: contradiction
  have := hpc (Ioo a t) (Ioo t b) ho1 ho2 (Subset.refl _)
    hne1.choose_spec.1 hne2.choose_spec.1
  sorry

end
