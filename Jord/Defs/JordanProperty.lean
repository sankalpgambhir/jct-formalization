import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Order.Basic


/-! # Jordan Property and Related Definitions

## Mizar sources
- JORDAN1: Jordan attribute
- JORDAN2C: BDD, UBD, is_inside_component_of, is_outside_component_of
- JORDAN5C: First_Point, Last_Point
- JORDAN6: Upper_Arc, Lower_Arc
- JORDAN21: UMP, LMP (upper/lower most points)
-/

open Set Topology Filter

noncomputable section

/-- A connected component of the complement that is bounded.
    Mizar: B is_inside_component_of A (JORDAN2C) -/
def IsInsideComponentOf (B A : Set E2) : Prop :=
  IsPreconnected B ∧ B.Nonempty ∧ B ⊆ Aᶜ ∧
  Bornology.IsBounded B ∧
  ∀ C : Set E2, IsPreconnected C → B ⊆ C → C ⊆ Aᶜ → C = B

/-- A connected component of the complement that is unbounded.
    Mizar: B is_outside_component_of A (JORDAN2C) -/
def IsOutsideComponentOf (B A : Set E2) : Prop :=
  IsPreconnected B ∧ B.Nonempty ∧ B ⊆ Aᶜ ∧
  ¬Bornology.IsBounded B ∧
  ∀ C : Set E2, IsPreconnected C → B ⊆ C → C ⊆ Aᶜ → C = B

/-- A set has the Jordan property: its complement has exactly two components.
    Mizar: Jordan (JORDAN1) -/
def IsJordan (A : Set E2) : Prop :=
  ∃ C₁ C₂ : Set E2,
    Aᶜ = C₁ ∪ C₂ ∧
    Disjoint C₁ C₂ ∧
    IsPreconnected C₁ ∧ IsPreconnected C₂ ∧
    C₁.Nonempty ∧ C₂.Nonempty

/-- The bounded domain: union of all bounded components of the complement.
    Mizar: BDD(A) = ⋃{B : B is_inside_component_of A} (JORDAN2C) -/
def BDD (A : Set E2) : Set E2 :=
  ⋃₀ {B : Set E2 | IsInsideComponentOf B A}

/-- The unbounded domain: union of all unbounded components of the complement.
    Mizar: UBD(A) = ⋃{B : B is_outside_component_of A} (JORDAN2C) -/
def UBD (A : Set E2) : Set E2 :=
  ⋃₀ {B : Set E2 | IsOutsideComponentOf B A}

-- Bounded (JORDAN2C): use Mathlib's Bornology.IsBounded directly

/-- Upper-most point of a simple closed curve.
    Mizar: UMP(P) (JORDAN21)
    `UMP(P) = |[(E-bound P + W-bound P)/2,
              upper_bound(proj2.:(P ∩ Vertical_Line((E-bound P + W-bound P)/2)))]|` -/
def UMP (C : Set E2) : E2 :=
  let mid_x := (eBound C + wBound C) / 2
  let slice := C ∩ verticalLine mid_x
  E2.mk mid_x (sSup (E2.y '' slice))

/-- Lower-most point of a simple closed curve.
    Mizar: LMP(P) (JORDAN21) -/
def LMP (C : Set E2) : E2 :=
  let mid_x := (eBound C + wBound C) / 2
  let slice := C ∩ verticalLine mid_x
  E2.mk mid_x (sInf (E2.y '' slice))

/-- The upper arc of a simple closed curve: arc from W-min to E-max
    passing through the "upper" part (higher y-coordinates at the midpoint).
    Mizar: Upper_Arc(P) (JORDAN6:Def8)
    It is the arc from W-min(P) to E-max(P) such that:
    - `it is_an_arc_of W-min(P), E-max(P)`
    - `it ∪ Lower_Arc(P) = P`
    - `it ∩ Lower_Arc(P) = {W-min(P), E-max(P)}`
    - The first intersection with the midpoint vertical line is higher
      on the upper arc than on the lower arc -/
def UpperArc (C : Set E2) : Set E2 :=
  Classical.epsilon (fun A =>
    IsArc A (wMin C) (eMax C) ∧
    (∃ A₂, IsArc A₂ (eMax C) (wMin C) ∧
      A ∪ A₂ = C ∧
      A ∩ A₂ = {wMin C, eMax C} ∧
      UMP C ∈ A))

/-- The lower arc of a simple closed curve: arc from E-max to W-min.
    Mizar: Lower_Arc(P) (JORDAN6:Def9)
    The complementary arc: C \ (UpperArc C \ {wMin C, eMax C}) -/
def LowerArc (C : Set E2) : Set E2 :=
  C \ (UpperArc C \ {wMin C, eMax C})

/-- First point of intersection of an arc from p₁ to p₂ (within P) with set Q.
    Mizar: First_Point(P, p1, p2, Q) (JORDAN5C:Def1)
    The unique point `it ∈ P ∩ Q` such that for any homeomorphism
    `g : I[0,1] → (TOP-REAL 2)|P` with `g(0)=p₁, g(1)=p₂, g(s₂)=it`,
    no `g(t)` with `0 ≤ t < s₂` lies in Q. -/
def FirstPoint (P : Set E2) (p₁ p₂ : E2) (Q : Set E2) : E2 :=
  Classical.epsilon (fun z =>
    z ∈ P ∩ Q ∧
    ∀ (g : ↑(Set.Icc (0 : ℝ) 1) → E2),
      Continuous g → Function.Injective g →
      Set.range g = P →
      g ⟨0, by norm_num⟩ = p₁ →
      g ⟨1, by norm_num⟩ = p₂ →
      ∃ s : ↑(Set.Icc (0 : ℝ) 1), g s = z ∧
        ∀ t : ↑(Set.Icc (0 : ℝ) 1), (t : ℝ) < (s : ℝ) → g t ∉ Q)

/-- Last point of intersection of an arc from p₁ to p₂ (within P) with set Q.
    Mizar: Last_Point(P, p1, p2, Q) (JORDAN5C:Def2) -/
def LastPoint (P : Set E2) (p₁ p₂ : E2) (Q : Set E2) : E2 :=
  Classical.epsilon (fun z =>
    z ∈ P ∩ Q ∧
    ∀ (g : ↑(Set.Icc (0 : ℝ) 1) → E2),
      Continuous g → Function.Injective g →
      Set.range g = P →
      g ⟨0, by norm_num⟩ = p₁ →
      g ⟨1, by norm_num⟩ = p₂ →
      ∃ s : ↑(Set.Icc (0 : ℝ) 1), g s = z ∧
        ∀ t : ↑(Set.Icc (0 : ℝ) 1), (t : ℝ) > (s : ℝ) → g t ∉ Q)

/-- A compact set with max-arc property: a compact subset of the plane
    where the two points realizing maximal distance can be connected
    by arcs that decompose the curve.
    Mizar: `compact with_the_max_arc Subset of TOP-REAL 2` -/
def WithMaxArc (P : Set E2) : Prop :=
  IsCompact P ∧ ∃ p₁ p₂ : E2, RealizeMaxDist p₁ p₂ P

/-- Decomposition of a simple closed curve into two arcs.
    Mizar: JORDAN6 structure — for C = J1 ∪ J2, J1 ∩ J2 = {a,b}.
    Given a simple closed curve C and points a, b ∈ C realizing max distance,
    there exist arcs J₁, J₂ from a to b with C = J₁ ∪ J₂ and J₁ ∩ J₂ = {a,b}. -/
structure CurveDecomp (C : Set E2) (a b : E2) where
  J₁ : Set E2
  J₂ : Set E2
  arc₁ : IsArc J₁ a b
  arc₂ : IsArc J₂ a b
  union : C = J₁ ∪ J₂
  inter : J₁ ∩ J₂ = {a, b}
  ump_in_J₁ : UMP C ∈ J₁
  lmp_in_J₂ : LMP C ∈ J₂
  wbound_eq : wBound C = wBound J₁
  ebound_eq : eBound C = eBound J₁

/-- The complement of a simple closed curve is nonempty.
    Follows from C being compact in ℝ², hence not the whole space. -/
theorem compl_scc_nonempty (C : Set E2) (hC : IsSimpleClosedCurve C) :
    (Cᶜ : Set E2).Nonempty := by
  obtain ⟨f, _, hfcont, hfrange⟩ := hC
  have hK : IsCompact C := hfrange ▸ isCompact_range hfcont
  rw [Set.nonempty_compl]
  intro heq
  rw [heq] at hK
  exact NoncompactSpace.noncompact_univ hK

/-- BDD and UBD partition the complement.
    Mizar: JORDAN2C:27 — C` = BDD C ∪ UBD C -/
theorem bdd_ubd_partition (C : Set E2) (_hC : IsSimpleClosedCurve C) :
    Cᶜ = BDD C ∪ UBD C := by
  ext x
  constructor
  · intro hx
    -- x ∈ Cᶜ: use connectedComponentIn Cᶜ x as witness
    set B := connectedComponentIn Cᶜ x with hBdef
    have hpc : IsPreconnected B := isPreconnected_connectedComponentIn
    have hne : B.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hsub : B ⊆ Cᶜ := connectedComponentIn_subset _ _
    have hmax : ∀ D : Set E2, IsPreconnected D → B ⊆ D → D ⊆ Cᶜ → D = B := by
      intro D hD hBD hDC
      exact (hD.subset_connectedComponentIn (hBD (mem_connectedComponentIn hx)) hDC).antisymm hBD
    by_cases hbdd : Bornology.IsBounded B
    · left; exact ⟨B, ⟨hpc, hne, hsub, hbdd, hmax⟩, mem_connectedComponentIn hx⟩
    · right; exact ⟨B, ⟨hpc, hne, hsub, hbdd, hmax⟩, mem_connectedComponentIn hx⟩
  · rintro (⟨B, hB, hxB⟩ | ⟨B, hB, hxB⟩)
    · exact hB.2.2.1 hxB
    · exact hB.2.2.1 hxB

/-- BDD and UBD are disjoint.
    Mizar: JORDAN2C:24 -/
theorem bdd_ubd_disjoint (C : Set E2) (_hC : IsSimpleClosedCurve C) :
    Disjoint (BDD C) (UBD C) := by
  rw [Set.disjoint_left]
  intro x hxB hxU
  obtain ⟨B₁, hB₁, hxB₁⟩ := hxB
  obtain ⟨B₂, hB₂, hxB₂⟩ := hxU
  -- B₁ ∪ B₂ is preconnected (B₁ ∩ B₂ ∋ x)
  have hinter : (B₁ ∩ B₂).Nonempty := ⟨x, hxB₁, hxB₂⟩
  have hunion : IsPreconnected (B₁ ∪ B₂) := hB₁.1.union' hinter hB₂.1
  -- By maximality of B₁: B₁ ∪ B₂ = B₁, so B₂ ⊆ B₁
  have h₁ := hB₁.2.2.2.2 (B₁ ∪ B₂) hunion Set.subset_union_left
    (Set.union_subset hB₁.2.2.1 hB₂.2.2.1)
  have hB₂sub : B₂ ⊆ B₁ := h₁ ▸ Set.subset_union_right
  -- B₂ ⊆ B₁ and B₁ is bounded → B₂ is bounded
  -- But B₂ is an outside component → unbounded → contradiction
  exact hB₂.2.2.2.1 (hB₁.2.2.2.1.subset hB₂sub)

end
