import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.Connected.Basic


/-! # Special Polygon Definitions

Polygonal curves whose segments are parallel to the coordinate axes.

## Mizar sources
- SPPOL_1: horizontal, vertical attributes for segments
- SPPOL_2: Special_polygon_in_R2
- TOPREAL1: being_S-Seq (one-to-one, unfolded, s.n.c., special, len ≥ 2)
- SPRECT_1: SpStSeq, rectangular
- SPRECT_2: clockwise_oriented
-/

open Set Topology Filter

noncomputable section

/-- A segment from p to q is horizontal: same y-coordinate.
    Mizar: horizontal (SPPOL_1)
    `for p,q st p in P & q in P holds p'2 = q'2` -/
def IsHorizontalSeg (p q : E2) : Prop := p.y = q.y

/-- A segment from p to q is vertical: same x-coordinate.
    Mizar: vertical (SPPOL_1)
    `for p,q st p in P & q in P holds p'1 = q'1` -/
def IsVerticalSeg (p q : E2) : Prop := p.x = q.x

/-- A sequence is alternating: consecutive segments alternate between
    horizontal and vertical.
    Mizar: alternating (SPPOL_1) -/
def IsAlternating (f : List E2) : Prop :=
  ∀ i (hi : i + 2 < f.length),
    (IsHorizontalSeg (f[i]'(by omega)) (f[i+1]'(by omega)) →
     IsVerticalSeg (f[i+1]'(by omega)) (f[i+2]'(by omega))) ∧
    (IsVerticalSeg (f[i]'(by omega)) (f[i+1]'(by omega)) →
     IsHorizontalSeg (f[i+1]'(by omega)) (f[i+2]'(by omega)))

/-- A finite sequence is unfolded: consecutive segments share no interior points.
    Mizar: unfolded (TOPREAL1)
    `for i st 1 ≤ i & i+1 ≤ len f holds LSeg(f,i) ∩ LSeg(f,i+1) = {f/.(i+1)}` -/
def IsUnfolded (f : List E2) : Prop :=
  ∀ i (hi : i + 2 < f.length),
    LSeg' f i ∩ LSeg' f (i + 1) = {f[i + 1]'(by omega)}

/-- A finite sequence is s.n.c. (semi-normal curve): non-consecutive segments
    don't intersect.
    Mizar: s.n.c. (TOPREAL1)
    `for i,j st i+1 < j & j+1 ≤ len f holds LSeg(f,i) misses LSeg(f,j)` -/
def IsSnc (f : List E2) : Prop :=
  ∀ i j, i + 1 < j → j + 1 < f.length →
    Disjoint (LSeg' f i) (LSeg' f j)

/-- A finite sequence follows a go-board ("is_sequence_on GoB f").
    Mizar: special (TOPREAL1) -/
def IsSpecialSeq (f : List E2) : Prop :=
  f.length ≥ 2 ∧
  ∀ i (hi : i + 1 < f.length),
    IsHorizontalSeg (f[i]'(by omega)) (f[i+1]'(by omega)) ∨
    IsVerticalSeg (f[i]'(by omega)) (f[i+1]'(by omega))

/-- An S-Sequence in R2: one-to-one, len ≥ 2, unfolded, s.n.c., and special.
    Mizar: being_S-Seq (TOPREAL1)
    `f is one-to-one & len f >= 2 & f is unfolded s.n.c. special` -/
def IsSSeq (f : List E2) : Prop :=
  f.Nodup ∧ f.length ≥ 2 ∧ IsUnfolded f ∧ IsSnc f ∧ IsSpecialSeq f

/-- An S-Seq joining two points.
    Mizar: g is_S-Seq_joining p1,p2 (JORDAN3)
    `g is being_S-Seq & g.1 = p1 & g.(len g) = p2` -/
def IsSSeqJoining (f : List E2) (p₁ p₂ : E2) : Prop :=
  IsSSeq f ∧ f.head? = some p₁ ∧ f.getLast? = some p₂

/-- A special circular sequence: non-constant, s.n.c., first = last.
    Mizar: special_circular_sequence (GOBOARD5)
    Closed polygonal curve on go-board -/
def IsSpecialCircularSeq (f : List E2) : Prop :=
  f.length ≥ 2 ∧ f.head? = f.getLast? ∧
  IsUnfolded f ∧ IsSnc f ∧ IsSpecialSeq f

/-- A special polygon in R2.
    Mizar: Special_polygon_in_R2 (SPPOL_2) -/
def IsSpecialPolygon (f : List E2) : Prop :=
  IsSpecialCircularSeq f ∧ IsAlternating f

/-- Standard special sequence representation of a curve's bounding rectangle.
    Mizar: SpStSeq(C) (SPRECT_1)
    `SpStSeq C = ⟨NW-corner C, NE-corner C, SE-corner C⟩ ^ ⟨SW-corner C, NW-corner C⟩` -/
def SpStSeq (C : Set E2) : List E2 :=
  [nwCorner C, neCorner C, seCorner C, swCorner C, nwCorner C]

/-- N-min of a set: the leftmost among the northernmost points.
    Mizar: N-min(P) (PSCOMP_1)
    `|[lower_bound(proj1.:(P ∩ Horizontal_Line(N-bound P))), N-bound P]|` -/
def nMin (P : Set E2) : E2 :=
  E2.mk (sInf (E2.x '' (P ∩ horizontalLine (nBound P)))) (nBound P)

/-- N-most: the set of points at the north bound.
    Mizar: N-most(P) = P ∩ Horizontal_Line(N-bound P) -/
def nMost (P : Set E2) : Set E2 := P ∩ horizontalLine (nBound P)

/-- Rotate a circular sequence so that a given point becomes the first element.
    Mizar: Rotate(f, p) (FINSEQ_6) -/
def rotateSeq (f : List E2) (p : E2) : List E2 :=
  let n := f.findIdx (· == p)
  if n = 0 then f
  else (f.drop n) ++ (f.take n)

/-- A special circular sequence is clockwise oriented.
    Mizar: clockwise_oriented (SPRECT_2)
    `(Rotate(f, N-min L~f))/.2 ∈ N-most L~f`
    The second element of the rotated sequence (starting at N-min) lies
    in the northernmost horizontal strip of L~f. -/
def IsClockwiseOriented (f : List E2) : Prop :=
  let curve := polyline f
  let rotated := rotateSeq f (nMin curve)
  match rotated[1]? with
  | some p => p ∈ nMost curve
  | none => False

/-- A special circular sequence is rectangular.
    Mizar: rectangular (SPRECT_1)
    `ex D being non empty compact Subset of TOP-REAL 2 st f = SpStSeq D` -/
def IsRectangular (f : List E2) : Prop :=
  ∃ D : Set E2, f = SpStSeq D

end
