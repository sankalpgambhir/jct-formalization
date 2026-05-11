import Jord.Defs.GoBoard
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homeomorph.Defs


/-! # Topological Plane Definitions

Rectangles, circles, halflines, bounding boxes, and simple closed curves.

## Mizar sources
- TOPREAL1: halflines, L~ (polyline)
- TOPREAL2: Simple_closed_curve, R^2-unit_square
- TOPREALA: Trectangle, R2Homeomorphism
- PSCOMP_1: bounding box (W-bound, N-bound, etc.)
-/

open Set Topology Filter

noncomputable section

/-- A simple closed curve: a subset of the plane homeomorphic to the unit square
    boundary (equivalently, the circle S¹).
    Mizar: Simple_closed_curve (TOPREAL2)
    `P is being_simple_closed_curve` iff there exists a homeomorphism from
    R²|R²-unit_square to R²|P.
    Mathlib match: approximate — define via embedding of circle -/
def IsSimpleClosedCurve (C : Set E2) : Prop :=
  ∃ f : Metric.sphere (0 : ℝ × ℝ) 1 → E2,
    Function.Injective f ∧ Continuous f ∧ Set.range f = C

/-- North halfline from a point.
    Mizar: north_halfline(p) (TOPREAL1)
    `{q : q'1 = p'1 ∧ q'2 > p'2}` -/
def northHalfline (p : E2) : Set E2 :=
  {q : E2 | q.x = p.x ∧ q.y > p.y}

/-- South halfline from a point.
    Mizar: south_halfline(p) (TOPREAL1) -/
def southHalfline (p : E2) : Set E2 :=
  {q : E2 | q.x = p.x ∧ q.y < p.y}

/-- East halfline from a point.
    Mizar: east_halfline(p) (TOPREAL1) -/
def eastHalfline (p : E2) : Set E2 :=
  {q : E2 | q.y = p.y ∧ q.x > p.x}

/-- West halfline from a point.
    Mizar: west_halfline(p) (TOPREAL1) -/
def westHalfline (p : E2) : Set E2 :=
  {q : E2 | q.y = p.y ∧ q.x < p.x}

/-- Vertical line through x-coordinate a.
    Mizar: Vertical_Line(a) (used in JORDAN6, JORDAN21) -/
def verticalLine (a : ℝ) : Set E2 :=
  {p : E2 | p.x = a}

/-- Horizontal line through y-coordinate b.
    Mizar: Horizontal_Line(b) -/
def horizontalLine (b : ℝ) : Set E2 :=
  {p : E2 | p.y = b}

/-- The closed rectangle [a,b] × [c,d].
    Mizar: Trectangle(a,b,c,d) (TOPREALA)
    Mathlib match: partial — Set.Icc in product -/
def Trectangle (a b c d : ℝ) : Set E2 :=
  {p : E2 | a ≤ p.x ∧ p.x ≤ b ∧ c ≤ p.y ∧ p.y ≤ d}

/-- West bound of a set: infimum of x-coordinates.
    Mizar: W-bound(A) = lower_bound(proj1|A) (PSCOMP_1) -/
def wBound (A : Set E2) : ℝ := sInf (E2.x '' A)

/-- East bound of a set: supremum of x-coordinates.
    Mizar: E-bound(A) = upper_bound(proj1|A) (PSCOMP_1) -/
def eBound (A : Set E2) : ℝ := sSup (E2.x '' A)

/-- South bound of a set: infimum of y-coordinates.
    Mizar: S-bound(A) = lower_bound(proj2|A) (PSCOMP_1) -/
def sBound (A : Set E2) : ℝ := sInf (E2.y '' A)

/-- North bound of a set: supremum of y-coordinates.
    Mizar: N-bound(A) = upper_bound(proj2|A) (PSCOMP_1) -/
def nBound (A : Set E2) : ℝ := sSup (E2.y '' A)

/-- West-most point on a compact set at W-bound.
    Mizar: W-min(P) (PSCOMP_1)
    `W-min(P) = |[W-bound P, lower_bound(proj2.:(P /\ Vertical_Line(W-bound P)))]|` -/
def wMin (P : Set E2) : E2 :=
  E2.mk (wBound P) (sInf (E2.y '' (P ∩ verticalLine (wBound P))))

/-- East-most point on a compact set at E-bound.
    Mizar: E-max(P) (PSCOMP_1)
    `E-max(P) = |[E-bound P, upper_bound(proj2.:(P /\ Vertical_Line(E-bound P)))]|` -/
def eMax (P : Set E2) : E2 :=
  E2.mk (eBound P) (sSup (E2.y '' (P ∩ verticalLine (eBound P))))

/-- North-west corner of the bounding box.
    Mizar: NW-corner(C) (SPRECT_1) -/
def nwCorner (C : Set E2) : E2 := E2.mk (wBound C) (nBound C)

/-- North-east corner of the bounding box.
    Mizar: NE-corner(C) (SPRECT_1) -/
def neCorner (C : Set E2) : E2 := E2.mk (eBound C) (nBound C)

/-- South-east corner of the bounding box.
    Mizar: SE-corner(C) (SPRECT_1) -/
def seCorner (C : Set E2) : E2 := E2.mk (eBound C) (sBound C)

/-- South-west corner of the bounding box.
    Mizar: SW-corner(C) (SPRECT_1) -/
def swCorner (C : Set E2) : E2 := E2.mk (wBound C) (sBound C)

/-- Two points realize the maximum distance in a compact set.
    Mizar: p1,p2 realize-max-dist-in P (JORDAN21)
    `p1, p2 ∈ P ∧ dist(p1,p2) = max{dist(x,y) : x,y ∈ P}` -/
def RealizeMaxDist (p₁ p₂ : E2) (P : Set E2) : Prop :=
  p₁ ∈ P ∧ p₂ ∈ P ∧ ∀ q₁ q₂ : E2, q₁ ∈ P → q₂ ∈ P → dist q₁ q₂ ≤ dist p₁ p₂

/-- The boundary of a closed rectangle (the four edges).
    Mizar: rectangle(a,b,c,d) (TOPREALA)
    This is the topological frontier of the closed rectangle. -/
def rectangle (a b c d : ℝ) : Set E2 :=
  frontier (Trectangle a b c d)

/-- The closed inside of a rectangle: [a,b] × [c,d].
    Mizar: ClosedInsideOfRectangle(a,b,c,d) (TOPREALA)
    Same as Trectangle — the closed rectangular region. -/
def ClosedInsideOfRectangle (a b c d : ℝ) : Set E2 :=
  Trectangle a b c d

/-- An arc between two points: injective continuous image of [0,1].
    Mizar: A is_an_arc_of p1,p2 (TOPREAL1)
    There exists a homeomorphism f : [0,1] → E2|A such that f(0)=p1, f(1)=p2. -/
def IsArc (A : Set E2) (p₁ p₂ : E2) : Prop :=
  ∃ f : Set.Icc (0 : ℝ) 1 → E2,
    Function.Injective f ∧ Continuous f ∧ Set.range f = A ∧
    f ⟨0, le_refl 0, zero_le_one⟩ = p₁ ∧
    f ⟨1, zero_le_one, le_refl 1⟩ = p₂

/-- A homeomorphism of E2 (self-homeomorphism).
    Mizar: Homeomorphism of TOP-REAL 2 (TOPGRP_1) -/
abbrev E2Homeo := E2 ≃ₜ E2

/-- The connected component containing a point in a subspace.
    Mizar: Component_of Down(x, S) where S is a subset.
    `connectedComponentIn S x` from Mathlib. -/
def componentOf (S : Set E2) (x : E2) : Set E2 :=
  connectedComponentIn S x

end
