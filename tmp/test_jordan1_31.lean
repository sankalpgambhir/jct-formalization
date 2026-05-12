import Jord.Lemmas.Jordan.Jordan1

open Jord TopologicalPlane Set

/-- frontier (interior (Trectangle a b c d)) = rectangle a b c d -/
theorem jordan1_31_proof (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    frontier (interior (Trectangle a b c d)) = rectangle a b c d := by
  unfold rectangle
  -- T is closed
  have hclosed : IsClosed (Trectangle a b c d) := by
    have h1 : IsClosed {p : E2 | a ≤ E2.x p} :=
      isClosed_le continuous_const continuous_E2_x
    have h2 : IsClosed {p : E2 | E2.x p ≤ b} :=
      isClosed_le continuous_E2_x continuous_const
    have h3 : IsClosed {p : E2 | c ≤ E2.y p} :=
      isClosed_le continuous_const continuous_E2_y
    have h4 : IsClosed {p : E2 | E2.y p ≤ d} :=
      isClosed_le continuous_E2_y continuous_const
    have htri : Trectangle a b c d =
        {p : E2 | a ≤ E2.x p} ∩ {p | E2.x p ≤ b} ∩ {p | c ≤ E2.y p} ∩ {p | E2.y p ≤ d} := by
      ext p; simp only [Trectangle, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
    rw [htri]; exact ((h1.inter h2).inter h3).inter h4
  -- T is convex
  have hconv := Trectangle_convex a b c d
  -- interior T is nonempty: the midpoint is in the open rectangle ⊆ interior
  have hint_ne : (interior (Trectangle a b c d)).Nonempty := by
    refine ⟨E2.mk ((a + b) / 2) ((c + d) / 2), ?_⟩
    rw [mem_interior]
    refine ⟨{p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d}, ?_, ?_, ?_⟩
    · intro p ⟨h1, h2, h3, h4⟩; exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩
    · have h1 : IsOpen {p : E2 | a < E2.x p} := isOpen_lt continuous_const continuous_E2_x
      have h2 : IsOpen {p : E2 | E2.x p < b} := isOpen_lt continuous_E2_x continuous_const
      have h3 : IsOpen {p : E2 | c < E2.y p} := isOpen_lt continuous_const continuous_E2_y
      have h4 : IsOpen {p : E2 | E2.y p < d} := isOpen_lt continuous_E2_y continuous_const
      have hset : {p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d} =
          {p : E2 | a < E2.x p} ∩ {p | E2.x p < b} ∩ {p | c < E2.y p} ∩ {p | E2.y p < d} := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
      rw [hset]; exact ((h1.inter h2).inter h3).inter h4
    · simp only [Set.mem_setOf_eq, E2.x_mk, E2.y_mk]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- closure(interior T) = closure T (convex + nonempty interior)
  have key : closure (interior (Trectangle a b c d)) = closure (Trectangle a b c d) :=
    hconv.closure_interior_eq_closure_of_nonempty_interior hint_ne
  rw [frontier, frontier, key, interior_interior]
