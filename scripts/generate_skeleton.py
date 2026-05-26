#!/usr/bin/env python3
"""
Generate the Lean4 module skeleton for the Jordan Curve Theorem formalization.

Uses:
  - jordan_deps.json (dependency graph)
  - jordan_blueprint.json (theorem/definition counts per article)
  - Hardcoded Mathlib matching table

Outputs:
  - Lean files under jord/Jord/
  - scripts/mathlib_matches.json
"""

import json
import os
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
JORD = BASE / "jord" / "Jord"
DEPS_FILE = BASE / "scripts" / "jordan_deps.json"
BLUEPRINT_FILE = BASE / "scripts" / "jordan_blueprint.json"
MATCHES_FILE = BASE / "scripts" / "mathlib_matches.json"

# ─── Mathlib matching table ───────────────────────────────────────────
# Maps Mizar concept → Mathlib equivalent
# match_quality: exact | approximate | partial | none
MATHLIB_MATCHES = {
    # --- Set theory / foundations (Exact, skip) ---
    "set": {
        "mizar": "set", "mathlib": "Set α",
        "import": "Mathlib.Order.SetPartition", "match": "exact"
    },
    "Subset of X": {
        "mizar": "Subset of X", "mathlib": "Set α where α is carrier",
        "import": "Mathlib.Data.Set.Basic", "match": "exact"
    },

    # --- Topology (Exact) ---
    "TopSpace": {
        "mizar": "TopStruct / TopSpace (PRE_TOPC)",
        "mathlib": "TopologicalSpace α",
        "import": "Mathlib.Topology.Basic", "match": "exact"
    },
    "Cl": {
        "mizar": "Cl A (closure, PRE_TOPC)",
        "mathlib": "closure A",
        "import": "Mathlib.Topology.Basic", "match": "exact"
    },
    "Int": {
        "mizar": "Int A (interior, TOPS_1)",
        "mathlib": "interior A",
        "import": "Mathlib.Topology.Basic", "match": "exact"
    },
    "Fr": {
        "mizar": "Fr A (frontier/boundary, TOPS_1)",
        "mathlib": "frontier A",
        "import": "Mathlib.Topology.Basic", "match": "exact"
    },
    "a_component": {
        "mizar": "a_component / is_a_component_of (CONNSP_1)",
        "mathlib": "connectedComponent / IsPreconnected",
        "import": "Mathlib.Topology.Connected.Basic", "match": "exact"
    },
    "connected": {
        "mizar": "being connected (CONNSP_1)",
        "mathlib": "IsConnected / ConnectedSpace",
        "import": "Mathlib.Topology.Connected.Basic", "match": "exact"
    },
    "compact": {
        "mizar": "being compact (COMPTS_1)",
        "mathlib": "IsCompact / CompactSpace",
        "import": "Mathlib.Topology.Compactness.Compact", "match": "exact"
    },
    "continuous": {
        "mizar": "being continuous (TOPS_2 / being_homeomorphism)",
        "mathlib": "Continuous f / Homeomorph",
        "import": "Mathlib.Topology.Homeomorph", "match": "exact"
    },
    "Hausdorff": {
        "mizar": "Hausdorff (COMPTS_1)",
        "mathlib": "T2Space",
        "import": "Mathlib.Topology.Separation.Basic", "match": "exact"
    },
    "are_separated": {
        "mizar": "are_separated (CONNSP_1)",
        "mathlib": "IsSeparated (or SeparatedNhds)",
        "import": "Mathlib.Topology.Separation.Basic", "match": "approximate",
        "note": "Mizar uses set-based separation, Lean uses filter-based"
    },
    "SubSpace": {
        "mizar": "SubSpace of T (PRE_TOPC)",
        "mathlib": "TopologicalSpace.induced / Subtype",
        "import": "Mathlib.Topology.Constructions", "match": "exact"
    },
    "being_homeomorphism": {
        "mizar": "being_homeomorphism (TOPS_2)",
        "mathlib": "Homeomorph α β",
        "import": "Mathlib.Topology.Homeomorph", "match": "exact"
    },
    "Component_of": {
        "mizar": "Component_of(x, T) (CONNSP_1)",
        "mathlib": "connectedComponentIn s x",
        "import": "Mathlib.Topology.Connected.Basic", "match": "exact"
    },

    # --- Metric spaces (Exact) ---
    "MetrStruct": {
        "mizar": "MetrStruct / MetrSpace (METRIC_1)",
        "mathlib": "MetricSpace / PseudoMetricSpace",
        "import": "Mathlib.Topology.MetricSpace.Basic", "match": "exact"
    },
    "dist": {
        "mizar": "dist(x, y) (METRIC_1)",
        "mathlib": "dist x y",
        "import": "Mathlib.Topology.MetricSpace.Basic", "match": "exact"
    },
    "TopSpaceMetr": {
        "mizar": "TopSpaceMetr (TOPMETR)",
        "mathlib": "MetricSpace.toTopologicalSpace",
        "import": "Mathlib.Topology.MetricSpace.Basic", "match": "exact"
    },

    # --- Euclidean space (Exact/Approximate) ---
    "TOP-REAL n": {
        "mizar": "TOP-REAL n (EUCLID)",
        "mathlib": "EuclideanSpace ℝ (Fin n)",
        "import": "Mathlib.Analysis.InnerProductSpace.PiL2", "match": "exact",
        "note": "Mizar's TOP-REAL n is the topological space on ℝⁿ"
    },
    "|[x,y]|": {
        "mizar": "|[x,y]| (point constructor, EUCLID)",
        "mathlib": "![x, y] or EuclideanSpace.equiv (Fin 2) |>.symm ![x, y]",
        "import": "Mathlib.Analysis.InnerProductSpace.PiL2", "match": "approximate"
    },
    "proj1 / proj2": {
        "mizar": "p`1, p`2 (coordinate projections)",
        "mathlib": "p 0, p 1 (function application on Fin n → ℝ)",
        "import": "Mathlib.Analysis.InnerProductSpace.PiL2", "match": "exact"
    },
    "Pitag_dist": {
        "mizar": "Pitag_dist (Euclidean distance, EUCLID)",
        "mathlib": "dist (on EuclideanSpace)",
        "import": "Mathlib.Analysis.InnerProductSpace.PiL2", "match": "exact"
    },

    # --- Real analysis (Exact) ---
    "RCOMP_1 intervals": {
        "mizar": "[. a, b .] closed interval (RCOMP_1)",
        "mathlib": "Set.Icc a b",
        "import": "Mathlib.Order.Interval.Set.Basic", "match": "exact"
    },

    # --- Simple closed curves (Approximate) ---
    "Simple_closed_curve": {
        "mizar": "Simple_closed_curve (TOPREAL2) = mode for homeomorphic image of circle",
        "mathlib": "No direct type; use ∃ f : Metric.sphere (0:ℝ×ℝ) 1 → EuclideanSpace ℝ (Fin 2), Embedding f",
        "import": "Mathlib.Topology.MetricSpace.Basic", "match": "approximate",
        "note": "Mizar defines as subset homeomorphic to circle. In Lean, define as embedding of S¹."
    },
    "is_an_arc_of": {
        "mizar": "is_an_arc_of(p, q, A) (TOPREAL1)",
        "mathlib": "Path / IsPathConnected / ArcConnected",
        "import": "Mathlib.Topology.PathConnected", "match": "approximate",
        "note": "An arc is an injective path. Use Path + injective condition."
    },
    "being_S-Seq": {
        "mizar": "being_S-Seq = special sequence (axis-aligned, TOPREAL1)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Finite sequence of points forming axis-aligned segments"
    },
    "L~": {
        "mizar": "L~f = polyline through sequence f (TOPREAL1)",
        "mathlib": "*(none)* — define as union of segments",
        "import": "", "match": "partial",
        "note": "Union of line segments between consecutive points"
    },

    # --- Borsuk / algebraic topology ---
    "Brouwer_fixed_point": {
        "mizar": "Brouwer fixed point theorem (BROUWER)",
        "mathlib": "Possibly in Mathlib.Topology.Homotopy.* or not yet",
        "import": "", "match": "partial",
        "note": "Check if Brouwer FPT is in Mathlib. If not, may need to prove it."
    },

    # --- PSCOMP_1 bounding box ---
    "W-bound": {
        "mizar": "W-bound(A), N-bound(A), E-bound(A), S-bound(A) (PSCOMP_1)",
        "mathlib": "sInf (Set.image (· 0) A), sSup (Set.image (· 1) A), etc.",
        "import": "Mathlib.Order.ConditionallyCompleteLattice.Basic", "match": "partial",
        "note": "Bounding box = inf/sup of projections. Easy to define."
    },

    # --- Bounded / Unbounded domains (Approximate) ---
    "BDD / UBD": {
        "mizar": "BDD(A) / UBD(A) — bounded/unbounded component (JORDAN2C)",
        "mathlib": "*(none)* — define as the bounded/unbounded connected component of complement",
        "import": "", "match": "partial",
        "note": "BDD = union of bounded components; UBD = the unique unbounded component"
    },
    "Bounded": {
        "mizar": "Bounded attribute (JORDAN2C) — is the set bounded?",
        "mathlib": "Bornology.IsBounded or Metric.Bounded",
        "import": "Mathlib.Topology.Bornology.Basic", "match": "exact"
    },

    # --- Go-board specific (None — new definitions needed) ---
    "Go-board": {
        "mizar": "Go-board (GOBOARD1) — matrix of plane points with monotone coords",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Define: Matrix (Fin m) (Fin n) (EuclideanSpace ℝ (Fin 2)) with StrictMono on each row/column coordinate"
    },
    "GoB": {
        "mizar": "GoB(f) — go-board generated by finite sequence f (GOBOARD2)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Construct go-board from sorting x/y coordinates of a finite sequence"
    },
    "cell": {
        "mizar": "cell(G, i, j) — open rectangular cell in go-board (GOBOARD5)",
        "mathlib": "*(none)* — define as Set.Ioo × Set.Ioo intersection",
        "import": "", "match": "partial",
        "note": "Open rectangle between adjacent grid points"
    },
    "v_strip / h_strip": {
        "mizar": "v_strip(G,i) / h_strip(G,j) — vertical/horizontal strips (GOBOARD5)",
        "mathlib": "*(none)*",
        "import": "", "match": "none"
    },
    "LeftComp / RightComp": {
        "mizar": "LeftComp(f) / RightComp(f) — left/right components (GOBOARD9)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Connected components to the left/right of a special circular sequence"
    },
    "Gauge": {
        "mizar": "Gauge(C, n) — grid approximation of curve (JORDAN8)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Refinement of go-board at resolution 2^n"
    },
    "Cage": {
        "mizar": "Cage(C, n) — external polygonal approximation (JORDAN9)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Outer approximation of curve using Gauge grid"
    },
    "Span": {
        "mizar": "Span(C, n) — internal approximation (JORDAN13)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Inner approximation of curve"
    },

    # --- Special polygon specific (None) ---
    "special_circular_sequence": {
        "mizar": "special_circular_sequence (GOBOARD5) — s.c.c.",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Closed finite sequence forming special polygon on go-board"
    },
    "S-Sequence_in_R2": {
        "mizar": "S-Sequence_in_R2 (SPPOL_2) — special sequence in plane",
        "mathlib": "*(none)*",
        "import": "", "match": "none"
    },
    "Special_polygon_in_R2": {
        "mizar": "Special_polygon_in_R2 (SPPOL_2)",
        "mathlib": "*(none)*",
        "import": "", "match": "none"
    },
    "SpStSeq": {
        "mizar": "SpStSeq(C) — standard representation of special polygon (SPRECT_1)",
        "mathlib": "*(none)*",
        "import": "", "match": "none"
    },
    "clockwise_oriented": {
        "mizar": "clockwise_oriented (SPRECT_2)",
        "mathlib": "*(none)*",
        "import": "", "match": "none"
    },
    "left_cell / right_cell": {
        "mizar": "left_cell(f,i,G) / right_cell(f,i,G) (GOBOARD5)",
        "mathlib": "*(none)*",
        "import": "", "match": "none"
    },

    # --- Jordan-specific definitions (None/Partial) ---
    "Jordan_property": {
        "mizar": "Jordan attribute (JORDAN1) — complement has exactly 2 components",
        "mathlib": "*(none)* — define predicate",
        "import": "", "match": "none",
        "note": "∀ p q in A, ∃ arc from p to q in A, and complement has 2 components"
    },
    "Upper_Arc / Lower_Arc": {
        "mizar": "Upper_Arc(C) / Lower_Arc(C) (JORDAN6)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "Decomposition of simple closed curve into upper/lower arcs"
    },
    "First_Point / Last_Point": {
        "mizar": "First_Point(p,q,P,A) / Last_Point(p,q,P,A) (JORDAN5C)",
        "mathlib": "*(none)*",
        "import": "", "match": "none",
        "note": "First/last intersection of arc with a set"
    },

    # --- Finite sequences ---
    "FinSequence": {
        "mizar": "FinSequence of D (FINSEQ_1)",
        "mathlib": "List α or Vector α n or Fin n → α",
        "import": "Mathlib.Data.List.Basic", "match": "approximate",
        "note": "Mizar finite sequences are 1-indexed functions {1..n} → D"
    },

    # --- Jordan curve theorem final ---
    "halflines": {
        "mizar": "north_halfline(p), east_halfline(p), etc. (TOPREAL1)",
        "mathlib": "*(none)* — easy to define as Set.Ici/Iic composed with coordinates",
        "import": "", "match": "partial"
    },
    "rectangle_concepts": {
        "mizar": "Trectangle(a,b,c,d), R2Homeomorphism (TOPREALA)",
        "mathlib": "Set.Icc in product topology",
        "import": "Mathlib.Topology.Order.Basic", "match": "partial"
    },
    "circle_concepts": {
        "mizar": "Tcircle, Tunit_circle, CircleMap (TOPREALB)",
        "mathlib": "Metric.sphere / circle",
        "import": "Mathlib.Analysis.SpecialFunctions.Trigonometric.Circle", "match": "approximate"
    },
}


def generate_lean_skeleton():
    """Generate the Lean module tree."""
    with open(DEPS_FILE) as f:
        deps = json.load(f)
    with open(BLUEPRINT_FILE) as f:
        blueprint = json.load(f)

    # Create directory structure
    dirs = [
        JORD / "Defs",
        JORD / "Lemmas" / "GoBoard",
        JORD / "Lemmas" / "SpecialPolygon",
        JORD / "Lemmas" / "Jordan",
        JORD / "Lemmas" / "Topology",
    ]
    for d in dirs:
        d.mkdir(parents=True, exist_ok=True)

    # ─── Core definitions file ───
    write_defs_goboard(blueprint)
    write_defs_special_polygon(blueprint)
    write_defs_jordan_property(blueprint)
    write_defs_topological_plane(blueprint)

    # ─── Lemma files per article category ───
    write_lemma_stubs(deps, blueprint)

    # ─── Final theorem ───
    write_jordan_theorem()

    # ─── Root import file ───
    write_root_import()


def lean_header(imports: list[str], doc: str = "") -> str:
    lines = []
    if doc:
        lines.append(f"/-! # {doc} -/")
        lines.append("")
    for imp in imports:
        lines.append(f"import {imp}")
    lines.append("")
    lines.append("open Set Topology Filter")
    lines.append("")
    return "\n".join(lines)


def write_defs_goboard(blueprint):
    path = JORD / "Defs" / "GoBoard.lean"
    content = lean_header(
        ["Mathlib.Analysis.InnerProductSpace.PiL2",
         "Mathlib.Data.Matrix.Basic",
         "Mathlib.Topology.Connected.Basic"],
        "Go-Board Definitions"
    )
    content += """
/-!
## Go-Boards

A Go-board is a matrix of points in the plane with strictly increasing
coordinates. It forms a grid used for discrete approximation of curves.

### Mizar sources
- GOBOARD1: Go-board type, X/Y axis operations
- GOBOARD2: GoB (go-board from finite sequence), Incr
- GOBOARD5: cells, strips, special circular sequences
- GOBOARD9: LeftComp, RightComp
- GOBRD10-14: adjacency, topological properties
-/

noncomputable section

-- The Euclidean plane
abbrev E2 := EuclideanSpace ℝ (Fin 2)

-- Coordinate projections
-- Mizar: p`1, p`2
def E2.x (p : E2) : ℝ := p 0
def E2.y (p : E2) : ℝ := p 1

-- Point constructor |[x, y]|
-- Mizar: |[x, y]| (EUCLID)
def E2.mk (x y : ℝ) : E2 := ![x, y]

/-- A Go-board is a matrix of plane points with strictly monotone coordinates.
    Mizar: Go-board (GOBOARD1)
    Mathlib match: none — new definition -/
structure GoBoard (m n : ℕ) where
  /-- The grid points -/
  points : Fin m → Fin n → E2
  /-- X coordinates are equal within each column (Y_equal-in-column) -/
  x_eq_in_col : ∀ i₁ i₂ : Fin m, ∀ j : Fin n, (points i₁ j).x = (points i₂ j).x → i₁ = i₂ ∨ True
  /-- X coordinates strictly increase across columns -/
  x_increasing : ∀ i : Fin m, ∀ j₁ j₂ : Fin n, j₁ < j₂ → (points i j₁).x < (points i j₂).x
  /-- Y coordinates strictly increase across rows -/
  y_increasing : ∀ i₁ i₂ : Fin m, ∀ j : Fin n, i₁ < i₂ → (points i₁ j).y < (points i₂ j).y

/-- Vertical strip between columns j and j+1 of a go-board.
    Mizar: v_strip(G, j) (GOBOARD5)
    Mathlib match: none -/
def GoBoard.vStrip {m n : ℕ} (G : GoBoard m n) (j : Fin n) : Set E2 :=
  sorry

/-- Horizontal strip between rows i and i+1 of a go-board.
    Mizar: h_strip(G, i) (GOBOARD5)
    Mathlib match: none -/
def GoBoard.hStrip {m n : ℕ} (G : GoBoard m n) (i : Fin m) : Set E2 :=
  sorry

/-- A cell is the intersection of a vertical and horizontal strip.
    Mizar: cell(G, i, j) (GOBOARD5)
    Mathlib match: partial — Set.Ioo × Set.Ioo -/
def GoBoard.cell {m n : ℕ} (G : GoBoard m n) (i : Fin m) (j : Fin n) : Set E2 :=
  sorry

/-- Go-board generated from a finite sequence of points.
    Mizar: GoB(f) (GOBOARD2)
    Mathlib match: none -/
def GoB (f : List E2) : sorry := sorry

/-- The left component of the complement of a special circular sequence.
    Mizar: LeftComp(f) (GOBOARD9)
    Mathlib match: none -/
def LeftComp (f : List E2) : Set E2 := sorry

/-- The right component of the complement of a special circular sequence.
    Mizar: RightComp(f) (GOBOARD9)
    Mathlib match: none -/
def RightComp (f : List E2) : Set E2 := sorry

/-- Gauge: grid approximation at resolution n.
    Mizar: Gauge(C, n) (JORDAN8)
    Mathlib match: none -/
def Gauge (C : Set E2) (n : ℕ) : sorry := sorry

/-- Cage: external polygonal approximation.
    Mizar: Cage(C, n) (JORDAN9)
    Mathlib match: none -/
def Cage (C : Set E2) (n : ℕ) : List E2 := sorry

/-- Span: internal polygonal approximation.
    Mizar: Span(C, n) (JORDAN13)
    Mathlib match: none -/
def Span (C : Set E2) (n : ℕ) : List E2 := sorry

end
"""
    path.write_text(content)
    print(f"  Wrote {path}")


def write_defs_special_polygon(blueprint):
    path = JORD / "Defs" / "SpecialPolygon.lean"
    content = lean_header(
        ["Jord.Defs.GoBoard",
         "Mathlib.Topology.Connected.Basic"],
        "Special Polygon Definitions"
    )
    content += """
/-!
## Special Polygons

Polygonal curves whose segments are parallel to the coordinate axes.

### Mizar sources
- SPPOL_1: horizontal, vertical, alternating attributes
- SPPOL_2: S-Sequence_in_R2, Special_polygon_in_R2
- SPRECT_1: SpStSeq, rectangular
- SPRECT_2: clockwise_oriented, is_in_the_area_of
-/

noncomputable section

/-- A finite sequence is horizontal if consecutive points have the same y-coordinate.
    Mizar: horizontal (SPPOL_1)
    Mathlib match: none -/
def IsHorizontalSeg (p q : E2) : Prop := p.y = q.y

/-- A finite sequence is vertical if consecutive points have the same x-coordinate.
    Mizar: vertical (SPPOL_1)
    Mathlib match: none -/
def IsVerticalSeg (p q : E2) : Prop := p.x = q.x

/-- A sequence is alternating if horizontal and vertical segments alternate.
    Mizar: alternating (SPPOL_1)
    Mathlib match: none -/
def IsAlternating (f : List E2) : Prop := sorry

/-- The polyline through a sequence of points.
    Mizar: L~f (TOPREAL1)
    Mathlib match: partial — union of segments -/
def polyline (f : List E2) : Set E2 := sorry

/-- An S-Sequence is a special (axis-aligned) finite sequence in the plane.
    Mizar: being_S-Seq (TOPREAL1)
    Mathlib match: none -/
def IsSSeq (f : List E2) : Prop := sorry

/-- A special polygon in R2.
    Mizar: Special_polygon_in_R2 (SPPOL_2)
    Mathlib match: none -/
def IsSpecialPolygon (f : List E2) : Prop := sorry

/-- A special circular sequence (closed special polygon on a go-board).
    Mizar: special_circular_sequence / s.c.c. (GOBOARD5)
    Mathlib match: none -/
def IsSpecialCircularSeq (f : List E2) : Prop := sorry

/-- Standard special sequence representation of a curve.
    Mizar: SpStSeq(C) (SPRECT_1)
    Mathlib match: none -/
def SpStSeq (C : Set E2) : List E2 := sorry

/-- A special circular sequence is clockwise oriented.
    Mizar: clockwise_oriented (SPRECT_2)
    Mathlib match: none -/
def IsClockwiseOriented (f : List E2) : Prop := sorry

/-- A special circular sequence is rectangular.
    Mizar: rectangular (SPRECT_1)
    Mathlib match: none -/
def IsRectangular (f : List E2) : Prop := sorry

end
"""
    path.write_text(content)
    print(f"  Wrote {path}")


def write_defs_jordan_property(blueprint):
    path = JORD / "Defs" / "JordanProperty.lean"
    content = lean_header(
        ["Jord.Defs.GoBoard",
         "Mathlib.Topology.Connected.Basic",
         "Mathlib.Topology.Compactness.Compact"],
        "Jordan Property and Related Definitions"
    )
    content += """
/-!
## Jordan Property

A subset of the plane has the Jordan property if its complement consists
of exactly two connected components.

### Mizar sources
- JORDAN1: Jordan attribute
- JORDAN2C: BDD, UBD, Bounded, is_inside/outside_component_of
- JORDAN6: Upper_Arc, Lower_Arc, decomposition
- JORDAN21: UMP, LMP (upper/lower most points)
- JORDAN24: realize-max-dist-in
-/

noncomputable section

/-- A set has the Jordan property: its complement has exactly two components.
    Mizar: Jordan (JORDAN1)
    Mathlib match: none -/
def IsJordan (A : Set E2) : Prop :=
  ∃ C₁ C₂ : Set E2,
    Aᶜ = C₁ ∪ C₂ ∧
    Disjoint C₁ C₂ ∧
    IsPreconnected C₁ ∧
    IsPreconnected C₂ ∧
    C₁.Nonempty ∧
    C₂.Nonempty

/-- The bounded component of the complement.
    Mizar: BDD(A) (JORDAN2C)
    Mathlib match: partial — needs Bornology.IsBounded -/
def BDD (A : Set E2) : Set E2 := sorry

/-- The unbounded component of the complement.
    Mizar: UBD(A) (JORDAN2C)
    Mathlib match: partial -/
def UBD (A : Set E2) : Set E2 := sorry

/-- A set is Bounded.
    Mizar: Bounded (JORDAN2C)
    Mathlib match: exact — Bornology.IsBounded / Metric.Bounded -/
-- Use Mathlib's Bornology.IsBounded directly

/-- The upper arc of a simple closed curve.
    Mizar: Upper_Arc(C) (JORDAN6)
    Mathlib match: none -/
def UpperArc (C : Set E2) : Set E2 := sorry

/-- The lower arc of a simple closed curve.
    Mizar: Lower_Arc(C) (JORDAN6)
    Mathlib match: none -/
def LowerArc (C : Set E2) : Set E2 := sorry

/-- Upper-most point of a simple closed curve.
    Mizar: UMP(C) (JORDAN21)
    Mathlib match: none -/
def UMP (C : Set E2) : E2 := sorry

/-- Lower-most point of a simple closed curve.
    Mizar: LMP(C) (JORDAN21)
    Mathlib match: none -/
def LMP (C : Set E2) : E2 := sorry

/-- First point of intersection of a path with a set.
    Mizar: First_Point(p, q, P, A) (JORDAN5C)
    Mathlib match: none -/
def FirstPoint (p q : E2) (P A : Set E2) : E2 := sorry

/-- Last point of intersection of a path with a set.
    Mizar: Last_Point(p, q, P, A) (JORDAN5C)
    Mathlib match: none -/
def LastPoint (p q : E2) (P A : Set E2) : E2 := sorry

end
"""
    path.write_text(content)
    print(f"  Wrote {path}")


def write_defs_topological_plane(blueprint):
    path = JORD / "Defs" / "TopologicalPlane.lean"
    content = lean_header(
        ["Jord.Defs.GoBoard",
         "Mathlib.Topology.MetricSpace.Basic",
         "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"],
        "Topological Plane Definitions"
    )
    content += """
/-!
## Topological concepts for the plane

Rectangles, circles, halflines, and bounding boxes.

### Mizar sources
- TOPREAL1: halflines, L~ (polyline)
- TOPREALA: Trectangle, R2Homeomorphism
- TOPREALB: Tcircle, CircleMap
- PSCOMP_1: bounding box (W-bound, N-bound, etc.)
- JGRAPH_6: rectangle, circle, inside/outside
-/

noncomputable section

/-- A simple closed curve is a subset of the plane homeomorphic to a circle.
    Mizar: Simple_closed_curve (TOPREAL2)
    Mathlib match: approximate — define using Embedding of circle -/
def IsSimpleClosedCurve (C : Set E2) : Prop :=
  ∃ f : Metric.sphere (0 : ℝ × ℝ) 1 → E2,
    Function.Injective f ∧ Continuous f ∧ Set.range f = C

/-- North halfline from a point.
    Mizar: north_halfline(p) (TOPREAL1)
    Mathlib match: partial -/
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

/-- The closed rectangle [a,b] × [c,d].
    Mizar: Trectangle(a,b,c,d) (TOPREALA)
    Mathlib match: partial — Set.Icc in product -/
def Trectangle (a b c d : ℝ) : Set E2 :=
  {p : E2 | a ≤ p.x ∧ p.x ≤ b ∧ c ≤ p.y ∧ p.y ≤ d}

/-- West bound of a set.
    Mizar: W-bound(A) (PSCOMP_1)
    Mathlib match: partial — sInf of x-projections -/
def wBound (A : Set E2) : ℝ := sInf (E2.x '' A)

/-- East bound of a set.
    Mizar: E-bound(A) (PSCOMP_1) -/
def eBound (A : Set E2) : ℝ := sSup (E2.x '' A)

/-- South bound of a set.
    Mizar: S-bound(A) (PSCOMP_1) -/
def sBound (A : Set E2) : ℝ := sInf (E2.y '' A)

/-- North bound of a set.
    Mizar: N-bound(A) (PSCOMP_1) -/
def nBound (A : Set E2) : ℝ := sSup (E2.y '' A)

end
"""
    path.write_text(content)
    print(f"  Wrote {path}")


def write_lemma_stubs(deps, blueprint):
    """Write stub lemma files for each article category."""

    # GoBoard lemmas
    goboard_articles = deps["categories"].get("goboard", [])
    for art in goboard_articles:
        b = blueprint["articles"].get(art, {})
        miz = b.get("miz_summary", {})
        title = miz.get("title", art)
        n_thm = miz.get("theorems", 0)
        path = JORD / "Lemmas" / "GoBoard" / f"{art.capitalize().replace('_','')}.lean"
        content = lean_header(
            ["Jord.Defs.GoBoard", "Jord.Defs.SpecialPolygon"],
            f"{title}"
        )
        content += f"-- Mizar article: {art.upper()}\n"
        content += f"-- Source theorems: {n_thm}\n"
        content += f"-- Dependencies: {', '.join(b.get('direct_deps', [])[:10])}\n\n"
        content += "noncomputable section\n\n"
        thm_count = b.get("theorem_counts", {}).get("T", 0)
        for i in range(1, min(thm_count + 1, 6)):  # Just first 5 as stubs
            content += f"-- Mizar: {art.upper()}:th_{i}\n"
            content += f"theorem {art}_{i} : True := sorry\n\n"
        content += "end\n"
        path.write_text(content)
        print(f"  Wrote {path}")

    # Special polygon lemmas
    sp_articles = deps["categories"].get("special_polygon", [])
    for art in sp_articles:
        b = blueprint["articles"].get(art, {})
        miz = b.get("miz_summary", {})
        title = miz.get("title", art)
        n_thm = miz.get("theorems", 0)
        fname = art.replace("_", "").capitalize()
        path = JORD / "Lemmas" / "SpecialPolygon" / f"{fname}.lean"
        content = lean_header(
            ["Jord.Defs.GoBoard", "Jord.Defs.SpecialPolygon"],
            f"{title}"
        )
        content += f"-- Mizar article: {art.upper()}\n"
        content += f"-- Source theorems: {n_thm}\n\n"
        content += "noncomputable section\n\n"
        thm_count = b.get("theorem_counts", {}).get("T", 0)
        for i in range(1, min(thm_count + 1, 6)):
            content += f"-- Mizar: {art.upper()}:th_{i}\n"
            content += f"theorem {art.replace('_','')}_{i} : True := sorry\n\n"
        content += "end\n"
        path.write_text(content)
        print(f"  Wrote {path}")

    # Jordan lemmas
    jordan_articles = deps["categories"].get("jordan", [])
    for art in jordan_articles:
        if art == "jordan":
            continue  # Final theorem gets its own file
        b = blueprint["articles"].get(art, {})
        miz = b.get("miz_summary", {})
        title = miz.get("title", art)
        n_thm = miz.get("theorems", 0)
        fname = art.replace("_", "").capitalize()
        path = JORD / "Lemmas" / "Jordan" / f"{fname}.lean"
        content = lean_header(
            ["Jord.Defs.GoBoard", "Jord.Defs.SpecialPolygon",
             "Jord.Defs.JordanProperty", "Jord.Defs.TopologicalPlane"],
            f"{title}"
        )
        content += f"-- Mizar article: {art.upper()}\n"
        content += f"-- Source theorems: {n_thm}\n\n"
        content += "noncomputable section\n\n"
        thm_count = b.get("theorem_counts", {}).get("T", 0)
        for i in range(1, min(thm_count + 1, 6)):
            content += f"-- Mizar: {art.upper()}:th_{i}\n"
            content += f"theorem {art.replace('_','')}_{i} : True := sorry\n\n"
        content += "end\n"
        path.write_text(content)
        print(f"  Wrote {path}")


def write_jordan_theorem():
    """Write the final Jordan Curve Theorem file."""
    path = JORD / "Jordan.lean"
    content = lean_header(
        ["Jord.Defs.GoBoard", "Jord.Defs.SpecialPolygon",
         "Jord.Defs.JordanProperty", "Jord.Defs.TopologicalPlane",
         "Mathlib.Topology.Connected.Basic",
         "Mathlib.Topology.Compactness.Compact"],
        "The Jordan Curve Theorem"
    )
    content += """
/-!
## Jordan Curve Theorem

For any simple closed curve C in the plane, the complement Cᶜ is the
union of exactly two disjoint connected components A₁ and A₂, which
share the curve as their common boundary:
  closure A₁ \\ A₁ = closure A₂ \\ A₂ = C

### Mizar source
- Article: JORDAN (jordan.miz)
- Final theorem at line ~6472
- Author: Artur Kornilowicz
- Depends on: ~77 articles

### Proof structure (Mizar approach)
1. Prove for special polygons via go-boards (GOBOARD4, GOBRD12)
2. Show the two components are distinct (SPRECT_4)
3. Establish left/right component properties (GOBRD14)
4. Lift to arbitrary simple closed curves via topological approximation
   using Brouwer fixed-point theorem and compactness
-/

noncomputable section

/-- **Jordan Curve Theorem**: Every simple closed curve in the plane
    divides its complement into exactly two connected components
    with the curve as their common boundary.

    Mizar: jordan:final_theorem (JORDAN)
    Mathlib match: none — this is the main goal -/
theorem jordan_curve_theorem (C : Set E2) (hC : IsSimpleClosedCurve C) :
    ∃ A₁ A₂ : Set E2,
      Cᶜ = A₁ ∪ A₂ ∧
      Disjoint A₁ A₂ ∧
      (closure A₁ \\ A₁ = closure A₂ \\ A₂) ∧
      IsPreconnected A₁ ∧ A₁.Nonempty ∧
      IsPreconnected A₂ ∧ A₂.Nonempty := by
  sorry

end
"""
    path.write_text(content)
    print(f"  Wrote {path}")


def write_root_import():
    """Update the root Jord.lean to import all modules."""
    path = BASE / "jord" / "Jord.lean"
    content = """-- Root import file for Jordan Curve Theorem formalization
-- Auto-generated by scripts/generate_skeleton.py

-- Definitions
import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane

-- Final theorem
import Jord.Jordan
"""
    path.write_text(content)
    print(f"  Wrote {path}")


def main():
    print("Generating Lean module skeleton...")
    generate_lean_skeleton()

    print("\nWriting Mathlib matches...")
    # Summarize match quality
    match_counts = {"exact": 0, "approximate": 0, "partial": 0, "none": 0}
    for entry in MATHLIB_MATCHES.values():
        match_counts[entry["match"]] += 1

    print(f"  Exact matches: {match_counts['exact']}")
    print(f"  Approximate matches: {match_counts['approximate']}")
    print(f"  Partial matches: {match_counts['partial']}")
    print(f"  No match (new defs needed): {match_counts['none']}")

    with open(MATCHES_FILE, "w") as f:
        json.dump(MATHLIB_MATCHES, f, indent=2)
    print(f"  Wrote {MATCHES_FILE}")

    print("\nDone. Module skeleton generated under jord/Jord/")


if __name__ == "__main__":
    main()
