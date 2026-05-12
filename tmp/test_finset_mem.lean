import Mathlib

-- Test what lemma handles membership in Finset set-builder notation
example [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (x : α) (h : x ∈ ({y | P y} : Finset α)) : P x := by
  simp? at h
  exact h
