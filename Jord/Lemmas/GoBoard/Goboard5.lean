import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon


/-! # Decomposing a Go Board into Cells

Mizar article: GOBOARD5 (Nakamura, Trybulec 1995)
Source: 31 theorems, 2 lemmas, 6 definitions.

## Definitions
- `v_strip(G,i)`, `h_strip(G,j)` — vertical/horizontal strips
- `cell(G,i,j)` = v_strip ∩ h_strip
- `special_circular_sequence` mode
- `left_cell(f,k)`, `right_cell(f,k)`

## Key results
- Cell adjacency: cell(G,i,j) ∩ cell(G,i+1,j) = LSeg(G*(i+1,j), G*(i+1,j+1)) (Th25)
- left_cell/right_cell for each traversal direction (Th27–30)
- left_cell(f,k) ∩ right_cell(f,k) = LSeg(f,k) (Th31)
-/
open Set Topology Filter

noncomputable section

/-- Left cell of a polyline at segment k: the cell to the left of LSeg(f,k). -/
def leftCell (f : List E2) (k : ℕ) : Set E2 := sorry

/-- Right cell of a polyline at segment k: the cell to the right of LSeg(f,k). -/
def rightCell (f : List E2) (k : ℕ) : Set E2 := sorry

/-- Mizar Th25: Adjacent cells share a common edge (line segment). -/
theorem goboard5_25 {m n : ℕ} (G : GoBoard m n) (i : ℕ) (j : ℕ)
    (hi : i + 1 < m) (hj : j + 1 < n) :
    G.cell i j ∩ G.cell (i + 1) j =
      LSeg (G.points ⟨i + 1, by omega⟩ ⟨j, by omega⟩)
           (G.points ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩) := sorry

/-- Mizar Th31: left_cell(f,k) ∩ right_cell(f,k) = LSeg(f,k). -/
theorem goboard5_31 (f : List E2) (k : ℕ) (hf : IsSpecialCircularSeq f)
    (hk : k + 1 < f.length) :
    leftCell f k ∩ rightCell f k = LSeg' f k := sorry

end
