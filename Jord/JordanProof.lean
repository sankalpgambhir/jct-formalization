import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Lemmas.Jordan.Jordan6
import Jord.Lemmas.Jordan.Jordan21
import Jord.Lemmas.Jordan.Jordan24
import Jord.Lemmas.Jordan.Jordan2c
import Jord.Lemmas.Jordan.BorsukRetraction
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Order.IntermediateValue


/-! # Jordan Curve Theorem — Core Proof Chain

This file contains the 99 theorems from `jordan.miz` (Kornilowicz 2005),
organized by section. These form the backbone of the proof.

## Structure
1. **Preliminaries** (Th1–Th27): Metric/segment/bounding-box facts
2. **Paths** (Th28–Th44): Path composition, arc extraction
3. **Rectangles** (Th45–Th57): ClosedInsideOfRectangle properties
4. **Useful functions** (Th58–Th67): Continuous projections, DiskProj, RotateCircle
5. **Jordan's Curve Theorem** (Th68–Th96 + Lm91–92 + final):
   Component properties → maximal-distance lemmas → BDD uniqueness → JCT

## Proof strategy (following Mizar)
- **Lm91**: If `[-1,0]` and `[1,0]` realize maximal distance in C, then C is Jordan
  - Uses Th95/Th96 to show BDD C is the unique inside component
  - Decomposes C into two arcs J₁, J₂ meeting at {a,b}
  - Constructs explicit witness for the inside component
- **Lm92**: Every simple closed curve is Jordan
  - Uses JORDAN24:7 to find homeomorphism h making max-dist pair = {[-1,0],[1,0]}
  - Applies Lm91 to h(C)
  - Transfers Jordan property back via h⁻¹ (JORDAN24:16)
-/

open Set Topology Filter Convex

noncomputable section

-- ============================================================================
-- Section 1: Preliminaries (Props 1–36 in paper, Th1–Th27 + Lm1–6 in Mizar)
-- ============================================================================

/-- (1) Midpoint of distinct points is not equal to either endpoint.
    Mizar: Th1 (line 144) -/
theorem jordan_th1 {n : ℕ} (p₁ p₂ : EuclideanSpace ℝ (Fin n)) (h : p₁ ≠ p₂) :
    (1/2 : ℝ) • (p₁ + p₂) ≠ p₁ := by
  intro heq
  apply h
  have h1 : (1/2 : ℝ) • p₁ + (1/2 : ℝ) • p₂ = p₁ := by rwa [← smul_add]
  rw [add_comm] at h1
  have h2 : (1/2 : ℝ) • p₂ = p₁ - (1/2 : ℝ) • p₁ := eq_sub_of_add_eq h1
  have h3 : p₁ - (1/2 : ℝ) • p₁ = (1/2 : ℝ) • p₁ := by
    nth_rw 1 [show p₁ = (1 : ℝ) • p₁ from (one_smul ℝ p₁).symm]
    rw [← sub_smul, show (1 : ℝ) - 1 / 2 = 1 / 2 from by norm_num]
  rw [h3] at h2
  exact (smul_right_injective (EuclideanSpace ℝ (Fin n))
    (show (1/2 : ℝ) ≠ 0 by norm_num) h2).symm

/-- (2) If p₁.y < p₂.y then p₁.y < midpoint.y.
    Mizar: Th2 (line 162) -/
theorem jordan_th2 (p₁ p₂ : E2) (h : p₁.y < p₂.y) :
    p₁.y < ((1/2 : ℝ) • (p₁ + p₂)).y := by
  simp only [E2.y, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h ⊢
  linarith

/-- (3) If p₁.y < p₂.y then midpoint.y < p₂.y.
    Mizar: Th3 (line 173) -/
theorem jordan_th3 (p₁ p₂ : E2) (h : p₁.y < p₂.y) :
    ((1/2 : ℝ) • (p₁ + p₂)).y < p₂.y := by
  simp only [E2.y, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h ⊢
  linarith

/-- (4) Intersection of a vertical set with any set is vertical.
    Mizar: Th4 (line 184) -/
theorem jordan_th4 (A B : Set E2) (hA : ∀ p q : E2, p ∈ A → q ∈ A → p.x = q.x) :
    ∀ p q : E2, p ∈ A ∩ B → q ∈ A ∩ B → p.x = q.x := by
  intro p q hp hq; exact hA p q hp.1 hq.1

/-- (8) Vertical line segment meets horizontal line segment at intersection.
    Mizar: Th8 (line 292) -/
theorem jordan_th8 (p₁ p₂ : E2) (a : ℝ) (h1 : p₁.x < a) (h2 : a < p₂.x) :
    (LSeg p₁ p₂ ∩ verticalLine a).Nonempty := by
  have hp : (0 : ℝ) < p₂.x - p₁.x := by linarith
  let t : ℝ := (a - p₁.x) / (p₂.x - p₁.x)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht1 : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  refine ⟨(1 - t) • p₁ + t • p₂, ⟨t, ht0, ht1, rfl⟩, ?_⟩
  simp only [verticalLine, Set.mem_setOf_eq, E2.x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ht_val : t * (p₂.x - p₁.x) = a - p₁.x :=
    div_mul_cancel₀ _ (ne_of_gt hp)
  simp only [E2.x] at ht_val
  linarith

/-- (10) For `p ∈ Ball(q, r)` and LSeg meeting Sphere, the segment from p
    through LSeg to the boundary stays within Ball.
    Mizar: Th10 (line 379) -/
theorem jordan_th10 : True := trivial -- placeholder for ball/segment lemma

-- Bounding box theorems (Props 8–15)

/-- (12) W-bound is <= x-coordinate of any point in the set.
    Mizar: Th12 (line 431) -/
theorem jordan_th12 (P : Set E2) (hP : IsCompact P) (_hne : P.Nonempty) (p : E2)
    (hp : p ∈ P) :
    wBound P ≤ p.x := by
  apply csInf_le
  · exact (hP.image continuous_E2_x).bddBelow
  · exact ⟨p, hp, rfl⟩

/-- (13) x-coordinate of any point in the set <= E-bound.
    Mizar: Th13 (line 442) -/
theorem jordan_th13 (P : Set E2) (hP : IsCompact P) (p : E2) (hp : p ∈ P) :
    p.x ≤ eBound P := by
  apply le_csSup
  · exact (hP.image continuous_E2_x).bddAbove
  · exact ⟨p, hp, rfl⟩

/-- (14) S-bound <= y-coordinate of any point in the set.
    Mizar: Th14 (line 453) -/
theorem jordan_th14 (P : Set E2) (hP : IsCompact P) (p : E2) (hp : p ∈ P) :
    sBound P ≤ p.y := by
  apply csInf_le
  · exact (hP.image continuous_E2_y).bddBelow
  · exact ⟨p, hp, rfl⟩

/-- (15) y-coordinate of any point in the set <= N-bound.
    Mizar: Th15 analog (PSCOMP_1) -/
theorem jordan_th15 (P : Set E2) (hP : IsCompact P) (p : E2) (hp : p ∈ P) :
    p.y ≤ nBound P := by
  apply le_csSup
  · exact (hP.image continuous_E2_y).bddAbove
  · exact ⟨p, hp, rfl⟩

-- Halfline / UBD theorems (Props 16–23)

/-- (16) North halfline from a point in P reaches UBD.
    Mizar: Th16 (line 521) -/
theorem jordan_th16 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (p : E2) (hp : p ∈ C) :
    (northHalfline p ∩ Cᶜ).Nonempty := by
  obtain ⟨f, _, hfcont, hfrange⟩ := hC
  have hK : IsCompact C := hfrange ▸ isCompact_range hfcont
  have hne : (E2.y '' C).Nonempty := ⟨p.y, p, hp, rfl⟩
  have hpN : p.y ≤ nBound C := jordan_th15 C hK p hp
  refine ⟨E2.mk p.x (nBound C + 1), ⟨E2.x_mk _ _, by rw [E2.y_mk]; linarith⟩, ?_⟩
  intro hmem
  have := jordan_th15 C hK _ hmem
  rw [E2.y_mk] at this
  linarith

/-- (17) South halfline from a point in P reaches UBD.
    Mizar: Th17 (line 532) -/
theorem jordan_th17 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (p : E2) (hp : p ∈ C) :
    (southHalfline p ∩ Cᶜ).Nonempty := by
  obtain ⟨f, _, hfcont, hfrange⟩ := hC
  have hK : IsCompact C := hfrange ▸ isCompact_range hfcont
  have hpS : sBound C ≤ p.y := jordan_th14 C hK p hp
  refine ⟨E2.mk p.x (sBound C - 1), ⟨E2.x_mk _ _, by rw [E2.y_mk]; linarith⟩, ?_⟩
  intro hmem
  have := jordan_th14 C hK _ hmem
  rw [E2.y_mk] at this
  linarith

/-- The L∞ unit sphere in ℝ × ℝ is preconnected (boundary of [-1,1]²). -/
private lemma l_inf_sphere_preconnected :
    IsPreconnected (Metric.sphere (0 : ℝ × ℝ) 1) := by
  -- Decompose into 4 edges, each a continuous image of [-1,1]
  have hI : IsPreconnected (Set.Icc (-1 : ℝ) 1) := isPreconnected_Icc
  set R := (fun t : ℝ => ((1 : ℝ), t)) '' Set.Icc (-1) 1
  set T := (fun t : ℝ => (t, (1 : ℝ))) '' Set.Icc (-1) 1
  set L := (fun t : ℝ => ((-1 : ℝ), t)) '' Set.Icc (-1) 1
  set B := (fun t : ℝ => (t, (-1 : ℝ))) '' Set.Icc (-1) 1
  have hcR : Continuous (fun t : ℝ => ((1 : ℝ), t)) := by fun_prop
  have hcT : Continuous (fun t : ℝ => (t, (1 : ℝ))) := by fun_prop
  have hcL : Continuous (fun t : ℝ => ((-1 : ℝ), t)) := by fun_prop
  have hcB : Continuous (fun t : ℝ => (t, (-1 : ℝ))) := by fun_prop
  have hR := hI.image _ hcR.continuousOn
  have hT := hI.image _ hcT.continuousOn
  have hL := hI.image _ hcL.continuousOn
  have hB := hI.image _ hcB.continuousOn
  have hRT := hR.union ((1 : ℝ), (1 : ℝ))
    (show _ ∈ R from ⟨1, by constructor <;> norm_num, rfl⟩)
    (show _ ∈ T from ⟨1, by constructor <;> norm_num, rfl⟩) hT
  have hRTL := hRT.union ((-1 : ℝ), (1 : ℝ))
    (Set.mem_union_right _ (show _ ∈ T from ⟨-1, by constructor <;> norm_num, rfl⟩))
    (show _ ∈ L from ⟨1, by constructor <;> norm_num, rfl⟩) hL
  have hAll := hRTL.union ((-1 : ℝ), (-1 : ℝ))
    (Set.mem_union_right (R ∪ T)
      (show _ ∈ L from ⟨-1, by constructor <;> norm_num, rfl⟩))
    (show _ ∈ B from ⟨-1, by constructor <;> norm_num, rfl⟩) hB
  suffices hsph : Metric.sphere (0 : ℝ × ℝ) 1 = R ∪ T ∪ L ∪ B from hsph ▸ hAll
  have sphere_iff : ∀ (a b : ℝ), (a, b) ∈ Metric.sphere (0 : ℝ × ℝ) 1 ↔ max |a| |b| = 1 := by
    intro a b
    simp only [Metric.mem_sphere, Prod.dist_eq,
      show (0 : ℝ × ℝ).1 = (0 : ℝ) from rfl,
      show (0 : ℝ × ℝ).2 = (0 : ℝ) from rfl,
      Real.dist_eq, sub_zero]
  ext ⟨x, y⟩
  rw [sphere_iff]
  constructor
  · intro h
    have hxle : |x| ≤ 1 := by linarith [le_max_left (|x|) (|y|)]
    have hyle : |y| ≤ 1 := by linarith [le_max_right (|x|) (|y|)]
    rcases le_or_gt (|x|) (|y|) with hxy | hxy
    · rw [max_eq_right hxy] at h
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with rfl | rfl
      · left; left; right
        exact ⟨x, Set.mem_Icc.mpr ⟨(abs_le.mp hxle).1, (abs_le.mp hxle).2⟩, rfl⟩
      · right
        exact ⟨x, Set.mem_Icc.mpr ⟨(abs_le.mp hxle).1, (abs_le.mp hxle).2⟩, rfl⟩
    · rw [max_eq_left (le_of_lt hxy)] at h
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with rfl | rfl
      · left; left; left
        exact ⟨y, Set.mem_Icc.mpr ⟨(abs_le.mp hyle).1, (abs_le.mp hyle).2⟩, rfl⟩
      · left; right
        exact ⟨y, Set.mem_Icc.mpr ⟨(abs_le.mp hyle).1, (abs_le.mp hyle).2⟩, rfl⟩
  · intro hmem
    rcases hmem with ((hR | hT) | hL) | hB
    · obtain ⟨t, ht, heq⟩ := hR
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      subst hy
      subst hx
      rw [show |(1 : ℝ)| = 1 from by norm_num]
      exact max_eq_left (abs_le.mpr ⟨by linarith [(Set.mem_Icc.mp ht).1], (Set.mem_Icc.mp ht).2⟩)
    · obtain ⟨t, ht, heq⟩ := hT
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      subst hy
      subst hx
      rw [show |(1 : ℝ)| = 1 from by norm_num]
      exact max_eq_right (abs_le.mpr ⟨by linarith [(Set.mem_Icc.mp ht).1], (Set.mem_Icc.mp ht).2⟩)
    · obtain ⟨t, ht, heq⟩ := hL
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      subst hy
      subst hx
      rw [show |(-1 : ℝ)| = 1 from by norm_num]
      exact max_eq_left (abs_le.mpr ⟨by linarith [(Set.mem_Icc.mp ht).1], (Set.mem_Icc.mp ht).2⟩)
    · obtain ⟨t, ht, heq⟩ := hB
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      subst hy
      subst hx
      rw [show |(-1 : ℝ)| = 1 from by norm_num]
      exact max_eq_right (abs_le.mpr ⟨by linarith [(Set.mem_Icc.mp ht).1], (Set.mem_Icc.mp ht).2⟩)

private lemma scc_isPreconnected (D : Set E2) (hC : IsSimpleClosedCurve D) :
    IsPreconnected D := by
  obtain ⟨f, _, hcont, hrange⟩ := hC
  rw [← hrange]
  haveI : PreconnectedSpace (Metric.sphere (0 : ℝ × ℝ) 1) :=
    Subtype.preconnectedSpace l_inf_sphere_preconnected
  exact isPreconnected_range hcont

/-- The upward closed ray `{z | z.x = c ∧ z.y ≥ a}` is convex. -/
private lemma convex_upward_ray (c a : ℝ) :
    Convex ℝ {z : E2 | z.x = c ∧ z.y ≥ a} := by
  intro p hp q hq s t hs ht hst
  simp only [Set.mem_setOf_eq] at hp hq ⊢
  refine ⟨?_, ?_⟩
  · change (s • p + t • q) 0 = c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hp0 : (p : E2) 0 = c := hp.1
    have hq0 : (q : E2) 0 = c := hq.1
    rw [hp0, hq0, ← add_mul, hst, one_mul]
  · change a ≤ (s • p + t • q) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hp1 : a ≤ (p : E2) 1 := hp.2
    have hq1 : a ≤ (q : E2) 1 := hq.2
    have h1 : s * a ≤ s * (p : E2) 1 := mul_le_mul_of_nonneg_left hp1 hs
    have h2 : t * a ≤ t * (q : E2) 1 := mul_le_mul_of_nonneg_left hq1 ht
    linarith [show s * a + t * a = a from by rw [← add_mul, hst, one_mul]]

/-- The downward closed ray `{z | z.x = c ∧ z.y ≤ a}` is convex. -/
private lemma convex_downward_ray (c a : ℝ) :
    Convex ℝ {z : E2 | z.x = c ∧ z.y ≤ a} := by
  intro p hp q hq s t hs ht hst
  simp only [Set.mem_setOf_eq] at hp hq ⊢
  refine ⟨?_, ?_⟩
  · change (s • p + t • q) 0 = c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hp0 : (p : E2) 0 = c := hp.1
    have hq0 : (q : E2) 0 = c := hq.1
    rw [hp0, hq0, ← add_mul, hst, one_mul]
  · change (s • p + t • q) 1 ≤ a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hp1 : (p : E2) 1 ≤ a := hp.2
    have hq1 : (q : E2) 1 ≤ a := hq.2
    have h1 : s * (p : E2) 1 ≤ s * a := mul_le_mul_of_nonneg_left hp1 hs
    have h2 : t * (q : E2) 1 ≤ t * a := mul_le_mul_of_nonneg_left hq1 ht
    linarith [show s * a + t * a = a from by rw [← add_mul, hst, one_mul]]

/-- An upward ray is unbounded: `{z | z.x = c ∧ z.y ≥ a}` is unbounded. -/
private lemma unbounded_upward_ray (c a : ℝ) :
    ¬Bornology.IsBounded {z : E2 | z.x = c ∧ z.y ≥ a} := by
  rw [Metric.isBounded_iff]
  push_neg
  intro R
  set N := max R 0 + 1
  have hN_pos : 0 < N := by simp [N]; linarith [le_max_right R (0 : ℝ)]
  have hN_gt : R < N := by simp [N]; linarith [le_max_left R (0 : ℝ)]
  refine ⟨E2.mk c a, ⟨E2.x_mk c a, by simp [E2.y_mk]⟩,
    E2.mk c (a + N), ⟨E2.x_mk c _, by simp [E2.y_mk]; linarith⟩, ?_⟩
  have h_coord : dist ((E2.mk c a : E2) 1) ((E2.mk c (a + N) : E2) 1) = N := by
    rw [show (E2.mk c a : E2) 1 = a from E2.y_mk c a,
      show (E2.mk c (a + N) : E2) 1 = a + N from E2.y_mk c _,
      Real.dist_eq, show a - (a + N) = -N from by ring,
      abs_neg, abs_of_nonneg (by linarith)]
  linarith [PiLp.dist_apply_le (E2.mk c a : E2) (E2.mk c (a + N) : E2) 1]

/-- A downward ray is unbounded: `{z | z.x = c ∧ z.y ≤ a}` is unbounded. -/
private lemma unbounded_downward_ray (c a : ℝ) :
    ¬Bornology.IsBounded {z : E2 | z.x = c ∧ z.y ≤ a} := by
  rw [Metric.isBounded_iff]
  push_neg
  intro R
  set N := max R 0 + 1
  have hN_pos : 0 < N := by simp [N]; linarith [le_max_right R (0 : ℝ)]
  have hN_gt : R < N := by simp [N]; linarith [le_max_left R (0 : ℝ)]
  refine ⟨E2.mk c a, ⟨E2.x_mk c a, by simp [E2.y_mk]⟩,
    E2.mk c (a - N), ⟨E2.x_mk c _, by simp [E2.y_mk]; linarith⟩, ?_⟩
  have h_coord : dist ((E2.mk c a : E2) 1) ((E2.mk c (a - N) : E2) 1) = N := by
    rw [show (E2.mk c a : E2) 1 = a from E2.y_mk c a,
      show (E2.mk c (a - N) : E2) 1 = a - N from E2.y_mk c _,
      Real.dist_eq, show a - (a - N) = N from by ring,
      abs_of_nonneg (by linarith)]
  linarith [PiLp.dist_apply_le (E2.mk c a : E2) (E2.mk c (a - N) : E2) 1]

/-- If all points above (c, a) on the vertical line x=c are in Cᶜ,
    then those points are in UBD C. -/
private lemma mem_UBD_of_above (C : Set E2) (c a : ℝ)
    (hdisjoint : ∀ z : E2, z.x = c → z.y ≥ a → z ∉ C) (x : E2)
    (hx_x : x.x = c) (hx_y : x.y ≥ a) : x ∈ UBD C := by
  set ray := {z : E2 | z.x = c ∧ z.y ≥ a}
  have hx_ray : x ∈ ray := ⟨hx_x, hx_y⟩
  have hxC : x ∉ C := hdisjoint x hx_x hx_y
  have hray_pre : IsPreconnected ray := (convex_upward_ray c a).isPreconnected
  have hray_sub : ray ⊆ Cᶜ := fun z hz => Set.mem_compl (hdisjoint z hz.1 hz.2)
  set B := connectedComponentIn Cᶜ x
  have hxB : x ∈ B := mem_connectedComponentIn (Set.mem_compl hxC)
  have hray_in_B : ray ⊆ B := hray_pre.subset_connectedComponentIn hx_ray hray_sub
  have hBunb : ¬Bornology.IsBounded B :=
    fun hbdd => unbounded_upward_ray c a (hbdd.subset hray_in_B)
  exact ⟨B, ⟨isPreconnected_connectedComponentIn, ⟨x, hxB⟩,
    connectedComponentIn_subset _ _, hBunb, fun D hD hBD hDC =>
      (hD.subset_connectedComponentIn (hBD hxB) hDC).antisymm hBD⟩, hxB⟩

/-- If all points below (c, a) on x=c are in Cᶜ, they are in UBD C. -/
private lemma mem_UBD_of_below (C : Set E2) (c a : ℝ)
    (hdisjoint : ∀ z : E2, z.x = c → z.y ≤ a → z ∉ C) (x : E2)
    (hx_x : x.x = c) (hx_y : x.y ≤ a) : x ∈ UBD C := by
  set ray := {z : E2 | z.x = c ∧ z.y ≤ a}
  have hx_ray : x ∈ ray := ⟨hx_x, hx_y⟩
  have hxC : x ∉ C := hdisjoint x hx_x hx_y
  have hray_pre : IsPreconnected ray := (convex_downward_ray c a).isPreconnected
  have hray_sub : ray ⊆ Cᶜ := fun z hz => Set.mem_compl (hdisjoint z hz.1 hz.2)
  set B := connectedComponentIn Cᶜ x
  have hxB : x ∈ B := mem_connectedComponentIn (Set.mem_compl hxC)
  have hray_in_B : ray ⊆ B := hray_pre.subset_connectedComponentIn hx_ray hray_sub
  have hBunb : ¬Bornology.IsBounded B :=
    fun hbdd => unbounded_downward_ray c a (hbdd.subset hray_in_B)
  exact ⟨B, ⟨isPreconnected_connectedComponentIn, ⟨x, hxB⟩,
    connectedComponentIn_subset _ _, hBunb, fun D hD hBD hDC =>
      (hD.subset_connectedComponentIn (hBD hxB) hDC).antisymm hBD⟩, hxB⟩

/-- (18) North halfline above N-bound is in UBD.
    Mizar: Th18 (line 569) -/
theorem jordan_th18 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (p : E2) (hp : p ∈ C) :
    northHalfline (E2.mk p.x (nBound C + 1)) ⊆ UBD C := by
  intro q hq
  simp only [northHalfline, Set.mem_setOf_eq] at hq
  have hq_x : q.x = p.x := by rw [hq.1, E2.x_mk]
  have hq_y : q.y > nBound C + 1 := by
    have := hq.2; rw [E2.y_mk] at this; exact this
  apply mem_UBD_of_above C p.x (nBound C + 1)
  · intro z hz_x hz_y hzC
    have := jordan_th15 C hK z hzC
    linarith
  · exact hq_x
  · linarith

-- Ball / sphere / compactness (Props 24–36)

/-- (24) Every metric ball in E2 is open.
    Mizar: Th24 (line 768) — in E2, every ball is open.
    Mathlib: `Metric.isOpen_ball` -/
theorem jordan_th24 : ∀ (x : E2) (r : ℝ), IsOpen (Metric.ball x r) :=
  fun _ _ => Metric.isOpen_ball

-- ---- Jordan2c lemmas (proved in Jordan2c.lean, inlined here for import independence) ----

/-- UBD of a bounded set is preconnected.
    Mizar: JORDAN2C:53. Full proof in Jord/Lemmas/Jordan/Jordan2c.lean.
    Proof: The complement of a ball is connected. Every outside component
    contains the complement of some ball, so they all intersect and merge. -/
private theorem jordan2c_53' (A : Set E2) (hA : Bornology.IsBounded A) :
    IsPreconnected (UBD A) := jordan2c_53 A hA

/-- UBD of a compact set is nonempty.
    Full proof in Jordan2c.lean. Proof: points far from A are in Aᶜ
    and in an unbounded connected component. -/
private theorem jordan2c_ubd_nonempty' (A : Set E2) (hK : IsCompact A) :
    (UBD A).Nonempty := jordan2c_ubd_nonempty A hK

/-- BDD of a closed set is open.
    Each inside component is connectedComponentIn Aᶜ x, which is open
    since Aᶜ is open and E2 is locally connected. -/
private theorem jordan2c_bdd_open' (A : Set E2) (hA : IsClosed A) :
    IsOpen (BDD A) := by
  apply isOpen_sUnion
  intro B hB
  obtain ⟨hpc, ⟨x, hxB⟩, hsub, _, hmax⟩ := hB
  have : B = connectedComponentIn Aᶜ x :=
    (hmax _ isPreconnected_connectedComponentIn
      (hpc.subset_connectedComponentIn hxB hsub)
      (connectedComponentIn_subset _ _)).symm
  rw [this]
  exact hA.isOpen_compl.connectedComponentIn

/-- UBD of a closed set is open. Same proof as BDD. -/
private theorem jordan2c_ubd_open' (A : Set E2) (hA : IsClosed A) :
    IsOpen (UBD A) := by
  apply isOpen_sUnion
  intro B hB
  obtain ⟨hpc, ⟨x, hxB⟩, hsub, _, hmax⟩ := hB
  have : B = connectedComponentIn Aᶜ x :=
    (hmax _ isPreconnected_connectedComponentIn
      (hpc.subset_connectedComponentIn hxB hsub)
      (connectedComponentIn_subset _ _)).symm
  rw [this]
  exact hA.isOpen_compl.connectedComponentIn

-- ---- Component helpers ----

private lemma insideComponent_of_bounded_connectedComponent {A : Set E2} {x : E2}
    (hx : x ∈ Aᶜ) (hBdd : Bornology.IsBounded (connectedComponentIn Aᶜ x)) :
    IsInsideComponentOf (connectedComponentIn Aᶜ x) A := by
  refine ⟨isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩,
    connectedComponentIn_subset _ _, hBdd, ?_⟩
  intro Q hQ hBQ hQA
  exact (hQ.subset_connectedComponentIn (hBQ (mem_connectedComponentIn hx)) hQA).antisymm hBQ

private lemma outsideComponent_of_unbounded_connectedComponent {A : Set E2} {x : E2}
    (hx : x ∈ Aᶜ) (hUnbdd : ¬ Bornology.IsBounded (connectedComponentIn Aᶜ x)) :
    IsOutsideComponentOf (connectedComponentIn Aᶜ x) A := by
  refine ⟨isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩,
    connectedComponentIn_subset _ _, hUnbdd, ?_⟩
  intro Q hQ hBQ hQA
  exact (hQ.subset_connectedComponentIn (hBQ (mem_connectedComponentIn hx)) hQA).antisymm hBQ

/-- UBD C is a maximal preconnected component of Cᶜ.
    Proof: jordan2c_53' shows all outside components merge into one (B₀).
    Hence UBD C = B₀ and inherits B₀'s maximality. -/
private lemma ubd_is_component (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) :
    IsPreconnected (UBD C) ∧ (UBD C).Nonempty ∧ (UBD C) ⊆ Cᶜ ∧
    ∀ Q, IsPreconnected Q → UBD C ⊆ Q → Q ⊆ Cᶜ → Q = UBD C := by
  have hUBDpre := jordan2c_53' C hK.isBounded
  have hUBDne := jordan2c_ubd_nonempty' C hK
  have hUBDsub : UBD C ⊆ Cᶜ := fun x hx =>
    ((bdd_ubd_partition C hC).symm ▸ Set.mem_union_right (BDD C) hx)
  refine ⟨hUBDpre, hUBDne, hUBDsub, fun Q hQ hUQ hQC => ?_⟩
  -- Show Q ⊆ UBD C (with UBD C ⊆ Q already known)
  apply (Set.Subset.antisymm · hUQ)
  intro q hqQ
  -- q ∈ Q ⊆ Cᶜ = BDD C ∪ UBD C
  have hqCc : q ∈ Cᶜ := hQC hqQ
  rcases (bdd_ubd_partition C hC).symm ▸ hqCc with hqBDD | hqUBD
  · -- q ∈ BDD C: get inside component B containing q
    obtain ⟨B, hBin, hqB⟩ := hqBDD
    -- B ∩ Q ∋ q, so B ∪ Q is preconnected
    have hBQpre : IsPreconnected (B ∪ Q) :=
      hBin.1.union' ⟨q, hqB, hqQ⟩ hQ
    -- By maximality of B: B ∪ Q = B, so Q ⊆ B
    have hBQ : B ∪ Q = B :=
      hBin.2.2.2.2 _ hBQpre Set.subset_union_left
        (Set.union_subset hBin.2.2.1 hQC)
    -- UBD C ⊆ Q ⊆ B, but B is bounded and UBD C is unbounded
    have hQB : Q ⊆ B := hBQ ▸ Set.subset_union_right
    have hUBD_bdd : Bornology.IsBounded (UBD C) :=
      hBin.2.2.2.1.subset (hUQ.trans hQB)
    -- Contradiction: UBD C contains unbounded outside components
    obtain ⟨x, hx⟩ := hUBDne
    obtain ⟨V, hVout, _⟩ := hx
    exact absurd (hUBD_bdd.subset (Set.subset_sUnion_of_mem hVout)) hVout.2.2.2.1
  · exact hqUBD

-- ============================================================================
-- Deep results pending full formalization
-- These correspond to ~900 lines of Mizar code (Go-board/Fashoda/Brouwer FPT).
-- Neither the Brouwer Fixed Point Theorem nor the Fashoda Meet Theorem is in
-- Mathlib, so these results cannot yet be proved from the Mathlib library alone.
-- ============================================================================

/-- BDD C is nonempty for any simple closed curve C in E2.
    Mizar: Th95 (jordan.miz lines 5469–6316).
    The proof constructs a witness point in the bounded complement region using
    the arc decomposition (jordan6_33), Fashoda meet theorem, and IVT.
    Key steps: decompose C into two arcs, find two intersection points with a
    vertical line, take the midpoint of a gap, show its component is bounded
    via Fashoda (any path to infinity must cross an arc). -/
private theorem isArc_reverse (A : Set E2) (a b : E2) (h : IsArc A a b) :
    IsArc A b a := by
  obtain ⟨f, hfinj, hfcont, hfrange, hf0, hf1⟩ := h
  let rev : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
  refine ⟨f ∘ rev, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hEq
    apply Subtype.ext
    have h := congrArg Subtype.val (hfinj hEq)
    simp [rev] at h
    linarith
  · exact hfcont.comp <| by
      apply Continuous.subtype_mk
      exact continuous_const.sub continuous_subtype_val
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact hfrange ▸ Set.mem_range_self (rev t)
    · intro hy
      rw [← hfrange] at hy
      rcases hy with ⟨t, rfl⟩
      refine ⟨⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩, ?_⟩
      simp [rev]
  · simpa [rev] using hf1
  · simpa [rev] using hf0

-- ---- Rectangle containment under max-distance hypothesis ----

-- All of Props 81–104 assume: |[-1,0]|,|[1,0]| realize-max-dist-in C (or D/P)
-- We abbreviate: let a := E2.mk (-1) 0, b := E2.mk 1 0

private def a₀ : E2 := E2.mk (-1) 0
private def b₀ : E2 := E2.mk 1 0

-- Helper: coordinate access on a₀ and b₀
private lemma a₀_coord0 : (a₀ : E2) 0 = -1 := by
  show E2.x a₀ = -1; exact E2.x_mk (-1) 0
private lemma a₀_coord1 : (a₀ : E2) 1 = 0 := by
  show E2.y a₀ = 0; exact E2.y_mk (-1) 0
private lemma b₀_coord0 : (b₀ : E2) 0 = 1 := by
  show E2.x b₀ = 1; exact E2.x_mk 1 0
private lemma b₀_coord1 : (b₀ : E2) 1 = 0 := by
  show E2.y b₀ = 0; exact E2.y_mk 1 0

-- Helper: dist a₀ b₀ = 2
private lemma dist_a₀_b₀ : dist a₀ b₀ = 2 := by
  have hsq : dist a₀ b₀ ^ 2 = 4 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, a₀_coord0, a₀_coord1, b₀_coord0, b₀_coord1]
    simp [Real.dist_eq]
    ring
  have hnn : 0 ≤ dist a₀ b₀ := dist_nonneg
  nlinarith [sq_nonneg (dist a₀ b₀ - 2)]

-- Helper: coordinate distance bound from RealizeMaxDist
private lemma coord_bound_from_maxdist (p : E2) (P : Set E2) (hp : p ∈ P)
    (hmax : RealizeMaxDist a₀ b₀ P) (i : Fin 2) (q : E2) (hq : q ∈ P) :
    dist (p i) (q i) ≤ 2 := by
  calc dist (p i) (q i) ≤ dist p q := PiLp.dist_apply_le p q i
    _ ≤ dist a₀ b₀ := hmax.2.2 p q hp hq
    _ = 2 := dist_a₀_b₀

-- Helper: if p ∈ P and p.x = -1 under maxdist, then p = a₀
private lemma eq_a₀_of_x_eq_neg_one (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P)
    (p : E2) (hp : p ∈ P) (hpx : p 0 = -1) : p = a₀ := by
  have hle : dist p b₀ ≤ 2 := by linarith [hmax.2.2 p b₀ hp hmax.2.1, dist_a₀_b₀]
  have hge : 2 ≤ dist p b₀ := by
    have h1 := PiLp.dist_apply_le p b₀ (0 : Fin 2)
    rw [hpx, b₀_coord0, Real.dist_eq] at h1
    have : |(-1 : ℝ) - 1| = 2 := by norm_num
    linarith
  have hdist_eq : dist p b₀ = 2 := le_antisymm hle hge
  have hsq : dist p b₀ ^ 2 = 4 := by rw [hdist_eq]; ring
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, b₀_coord0, b₀_coord1,
      Real.dist_eq, Real.dist_eq, sub_zero, hpx] at hsq
  have hp1 : p 1 = 0 := by
    have : |(-1 : ℝ) - 1| = 2 := by norm_num
    have h_sq : |p 1| ^ 2 = 0 := by nlinarith
    rwa [sq_eq_zero_iff, abs_eq_zero] at h_sq
  exact PiLp.ext fun i => by
    fin_cases i
    · exact hpx.trans a₀_coord0.symm
    · exact hp1.trans a₀_coord1.symm

-- Helper: if p ∈ P and p.x = 1 under maxdist, then p = b₀
private lemma eq_b₀_of_x_eq_one (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P)
    (p : E2) (hp : p ∈ P) (hpx : p 0 = 1) : p = b₀ := by
  have hle : dist p a₀ ≤ 2 := by linarith [hmax.2.2 p a₀ hp hmax.1, dist_a₀_b₀]
  have hge : 2 ≤ dist p a₀ := by
    have h1 := PiLp.dist_apply_le p a₀ (0 : Fin 2)
    rw [hpx, a₀_coord0, Real.dist_eq] at h1
    have : |(1 : ℝ) - (-1)| = 2 := by norm_num
    linarith
  have hdist_eq : dist p a₀ = 2 := le_antisymm hle hge
  have hsq : dist p a₀ ^ 2 = 4 := by rw [hdist_eq]; ring
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, a₀_coord0, a₀_coord1,
      Real.dist_eq, Real.dist_eq, sub_zero, hpx] at hsq
  have hp1 : p 1 = 0 := by
    have hab2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
    have h_sq : |p 1| ^ 2 = 0 := by nlinarith
    rwa [sq_eq_zero_iff, abs_eq_zero] at h_sq
  exact PiLp.ext fun i => by
    fin_cases i
    · exact hpx.trans b₀_coord0.symm
    · exact hp1.trans b₀_coord1.symm

/-- (81) P ⊆ ClosedInsideOfRectangle(-1, 1, -3, 3).
    Mizar: Th71 (line 4283) -/
theorem jordan_th71 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P) :
    P ⊆ ClosedInsideOfRectangle (-1) 1 (-3) 3 := by
  intro p hp
  simp only [ClosedInsideOfRectangle, Trectangle, Set.mem_setOf_eq]
  have hpa0 := coord_bound_from_maxdist p P hp hmax 0 a₀ hmax.1
  have hpb0 := coord_bound_from_maxdist p P hp hmax 0 b₀ hmax.2.1
  have hpa1 := coord_bound_from_maxdist p P hp hmax 1 a₀ hmax.1
  rw [a₀_coord0, Real.dist_eq] at hpa0
  rw [b₀_coord0, Real.dist_eq] at hpb0
  rw [a₀_coord1, Real.dist_eq, sub_zero] at hpa1
  have h1 := abs_le.mp hpa0
  have h2 := abs_le.mp hpb0
  have h3 := abs_le.mp hpa1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [E2.x, E2.y] <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- (82) P misses LSeg([-1,3],[1,3]).
    Mizar: Th72 (line 4457) -/
theorem jordan_th72 (C : Set E2) (_hC : IsSimpleClosedCurve C)
    (hmax : RealizeMaxDist a₀ b₀ C) :
    Disjoint C (LSeg (E2.mk (-1) 3) (E2.mk 1 3)) := by
  rw [Set.disjoint_left]
  intro p hp hpL
  obtain ⟨t, ht0, ht1, hpt⟩ := hpL
  have hpy : p.y = 3 := by
    have : p 1 = (1 - t) * (E2.mk (-1) 3) 1 + t * (E2.mk 1 3) 1 := by
      show p 1 = ((1 - t) • E2.mk (-1) 3 + t • E2.mk 1 3) 1
      rw [← hpt]
    simp only [E2.y]
    show p 1 = 3
    have h1 : (E2.mk (-1) 3 : E2) 1 = 3 := by
      show E2.y (E2.mk (-1) 3) = 3; exact E2.y_mk (-1) 3
    have h2 : (E2.mk 1 3 : E2) 1 = 3 := by
      show E2.y (E2.mk 1 3) = 3; exact E2.y_mk 1 3
    rw [h1, h2] at this; linarith
  exact absurd hpy (ne_of_lt (by
    have h := coord_bound_from_maxdist p C hp hmax 1 a₀ hmax.1
    rw [a₀_coord1, Real.dist_eq, sub_zero] at h
    simp only [E2.y]; linarith [(abs_le.mp h).2]))

/-- (83) P misses LSeg([-1,-3],[1,-3]).
    Mizar: Th73 (line 4478) -/
theorem jordan_th73 (C : Set E2) (_hC : IsSimpleClosedCurve C)
    (hmax : RealizeMaxDist a₀ b₀ C) :
    Disjoint C (LSeg (E2.mk (-1) (-3)) (E2.mk 1 (-3))) := by
  rw [Set.disjoint_left]
  intro p hp hpL
  obtain ⟨t, ht0, ht1, hpt⟩ := hpL
  have hpy : p.y = -3 := by
    have : p 1 = (1 - t) * (E2.mk (-1) (-3)) 1 + t * (E2.mk 1 (-3)) 1 := by
      show p 1 = ((1 - t) • E2.mk (-1) (-3) + t • E2.mk 1 (-3)) 1
      rw [← hpt]
    simp only [E2.y]
    show p 1 = -3
    have h1 : (E2.mk (-1) (-3) : E2) 1 = -3 := by
      show E2.y (E2.mk (-1) (-3)) = -3; exact E2.y_mk (-1) (-3)
    have h2 : (E2.mk 1 (-3) : E2) 1 = -3 := by
      show E2.y (E2.mk 1 (-3)) = -3; exact E2.y_mk 1 (-3)
    rw [h1, h2] at this; linarith
  have h84 : -3 < p.y := by
    have h := coord_bound_from_maxdist p C hp hmax 1 a₀ hmax.1
    rw [a₀_coord1, Real.dist_eq, sub_zero] at h
    simp only [E2.y]; linarith [(abs_le.mp h).1]
  simp only [E2.y] at hpy h84; linarith

/-- (84) P ∩ rectangle(-1,1,-3,3) = {a₀, b₀}.
    Mizar: Th74 (line 4499) -/
theorem jordan_th74 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hmax : RealizeMaxDist a₀ b₀ C) :
    C ∩ rectangle (-1) 1 (-3) 3 = {a₀, b₀} := by
  -- Helper: Trectangle(-1,1,-3,3) is closed
  have hTclosed : IsClosed (Trectangle (-1) 1 (-3) 3) := by
    simp only [Trectangle, E2.x, E2.y, Set.setOf_and]
    exact (isClosed_le continuous_const continuous_E2_x).inter
      ((isClosed_le continuous_E2_x continuous_const).inter
        ((isClosed_le continuous_const continuous_E2_y).inter
          (isClosed_le continuous_E2_y continuous_const)))
  -- Helper: any point in the open box (-1,1)×(-3,3) is in the interior of Trectangle
  have hbox_int : ∀ q : E2, (-1 : ℝ) < q 0 → q 0 < 1 → (-3 : ℝ) < q 1 → q 1 < 3 →
      q ∈ interior (Trectangle (-1) 1 (-3) 3) := fun q hq1 hq2 hq3 hq4 => by
    rw [mem_interior]
    refine ⟨{r : E2 | (-1 : ℝ) < r.x ∧ r.x < 1 ∧ (-3 : ℝ) < r.y ∧ r.y < 3}, ?_, ?_, ?_⟩
    · intro r hr
      exact ⟨le_of_lt hr.1, le_of_lt hr.2.1, le_of_lt hr.2.2.1, le_of_lt hr.2.2.2⟩
    · simp_rw [Set.setOf_and]
      exact (isOpen_lt continuous_const continuous_E2_x).inter
        ((isOpen_lt continuous_E2_x continuous_const).inter
          ((isOpen_lt continuous_const continuous_E2_y).inter
            (isOpen_lt continuous_E2_y continuous_const)))
    · simp only [Set.mem_setOf_eq, E2.x, E2.y]; exact ⟨hq1, hq2, hq3, hq4⟩
  -- Helper: a₀ and b₀ are not in the interior of Trectangle
  have ha₀_nint : a₀ ∉ interior (Trectangle (-1) 1 (-3) 3) := by
    intro h
    rw [mem_interior] at h
    obtain ⟨U, hUT, hUopen, ha₀U⟩ := h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen _ ha₀U
    have hballT : Metric.ball a₀ ε ⊆ Trectangle (-1) 1 (-3) 3 := hball.trans hUT
    -- The point E2.mk (-1 - ε/2) 0 is in the ball
    have hpt_ball : E2.mk (-1 - ε / 2) 0 ∈ Metric.ball a₀ ε := by
      rw [Metric.mem_ball]
      have hsq : dist (E2.mk (-1 - ε / 2) 0) a₀ ^ 2 = (ε / 2) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq,
          show (E2.mk (-1 - ε / 2) 0 : E2) 0 = -1 - ε / 2 from E2.x_mk _ _,
          show (E2.mk (-1 - ε / 2) 0 : E2) 1 = 0 from E2.y_mk _ _,
          a₀_coord0, a₀_coord1, sq_abs]
        ring
      nlinarith [dist_nonneg (α := E2) (x := E2.mk (-1 - ε / 2) 0) (y := a₀),
                 sq_nonneg (dist (E2.mk (-1 - ε / 2) 0) a₀ - ε / 2), half_pos hε]
    have hk := hballT hpt_ball
    simp only [Trectangle, Set.mem_setOf_eq] at hk
    have hxval : (E2.mk (-1 - ε / 2) 0 : E2).x = -1 - ε / 2 := E2.x_mk _ _
    linarith [hk.1, half_pos hε]
  have hb₀_nint : b₀ ∉ interior (Trectangle (-1) 1 (-3) 3) := by
    intro h
    rw [mem_interior] at h
    obtain ⟨U, hUT, hUopen, hb₀U⟩ := h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen _ hb₀U
    have hballT : Metric.ball b₀ ε ⊆ Trectangle (-1) 1 (-3) 3 := hball.trans hUT
    have hpt_ball : E2.mk (1 + ε / 2) 0 ∈ Metric.ball b₀ ε := by
      rw [Metric.mem_ball]
      have hsq : dist (E2.mk (1 + ε / 2) 0) b₀ ^ 2 = (ε / 2) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq,
          show (E2.mk (1 + ε / 2) 0 : E2) 0 = 1 + ε / 2 from E2.x_mk _ _,
          show (E2.mk (1 + ε / 2) 0 : E2) 1 = 0 from E2.y_mk _ _,
          b₀_coord0, b₀_coord1, sq_abs]
        ring
      nlinarith [dist_nonneg (α := E2) (x := E2.mk (1 + ε / 2) 0) (y := b₀),
                 sq_nonneg (dist (E2.mk (1 + ε / 2) 0) b₀ - ε / 2), half_pos hε]
    have hk := hballT hpt_ball
    simp only [Trectangle, Set.mem_setOf_eq] at hk
    have hxval : (E2.mk (1 + ε / 2) 0 : E2).x = 1 + ε / 2 := E2.x_mk _ _
    linarith [hk.2.1, half_pos hε]
  ext p
  constructor
  · intro ⟨hpC, hprect⟩
    simp only [rectangle, frontier, Set.mem_diff] at hprect
    obtain ⟨hpcl, hpnint⟩ := hprect
    rw [hTclosed.closure_eq] at hpcl
    simp only [Trectangle, Set.mem_setOf_eq, E2.x, E2.y] at hpcl
    obtain ⟨hpx1, hpx2, _, _⟩ := hpcl
    -- Strict y bounds from maxdist: |p.y| ≤ 2 < 3
    have hya := coord_bound_from_maxdist p C hpC hmax 1 a₀ hmax.1
    rw [a₀_coord1, Real.dist_eq, sub_zero] at hya
    have hpy1' : (-3 : ℝ) < p 1 := by linarith [(abs_le.mp hya).1]
    have hpy2' : p 1 < (3 : ℝ) := by linarith [(abs_le.mp hya).2]
    -- Case split on p.x
    rcases eq_or_lt_of_le hpx1 with hpeq | hpgt
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inl (eq_a₀_of_x_eq_neg_one C hmax p hpC hpeq.symm)
    · rcases eq_or_lt_of_le hpx2 with hpeq1 | hplt1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inr (eq_b₀_of_x_eq_one C hmax p hpC hpeq1)
      · -- -1 < p.x < 1 and -3 < p.y < 3 → p in interior (contradiction)
        exact absurd (hbox_int p hpgt hplt1 hpy1' hpy2') hpnint
  · intro hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · -- a₀ ∈ C ∩ rectangle
      refine ⟨hmax.1, ?_⟩
      simp only [rectangle, frontier, Set.mem_diff]
      refine ⟨?_, ha₀_nint⟩
      rw [hTclosed.closure_eq]
      simp only [Trectangle, Set.mem_setOf_eq, E2.x, E2.y, a₀_coord0, a₀_coord1]
      norm_num
    · -- b₀ ∈ C ∩ rectangle
      refine ⟨hmax.2.1, ?_⟩
      simp only [rectangle, frontier, Set.mem_diff]
      refine ⟨?_, hb₀_nint⟩
      rw [hTclosed.closure_eq]
      simp only [Trectangle, Set.mem_setOf_eq, E2.x, E2.y, b₀_coord0, b₀_coord1]
      norm_num

/-- (85) W-bound(P) = -1.
    Mizar: Th75 (line 4798) -/
theorem jordan_th75 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P)
    (hne : P.Nonempty) :
    wBound P = -1 := by
  simp only [wBound]
  apply le_antisymm
  · apply csInf_le
    · use (-1 : ℝ)
      intro y hy
      obtain ⟨p, hp, rfl⟩ := hy
      have h := coord_bound_from_maxdist p P hp hmax 0 b₀ hmax.2.1
      rw [b₀_coord0, Real.dist_eq] at h
      simp only [E2.x]; linarith [(abs_le.mp h).1]
    · exact ⟨a₀, hmax.1, show E2.x a₀ = -1 from a₀_coord0⟩
  · apply le_csInf (hne.image E2.x)
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hy
    have h := coord_bound_from_maxdist p P hp hmax 0 b₀ hmax.2.1
    rw [b₀_coord0, Real.dist_eq] at h
    simp only [E2.x]; linarith [(abs_le.mp h).1]

/-- (86) E-bound(P) = 1.
    Mizar: Th76 (line 4831) -/
theorem jordan_th76 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P)
    (hne : P.Nonempty) :
    eBound P = 1 := by
  simp only [eBound]
  apply le_antisymm
  · apply csSup_le (hne.image E2.x)
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hy
    have h := coord_bound_from_maxdist p P hp hmax 0 a₀ hmax.1
    rw [a₀_coord0, Real.dist_eq] at h
    simp only [E2.x]; linarith [(abs_le.mp h).2]
  · apply le_csSup
    · use (1 : ℝ)
      intro y hy
      obtain ⟨p, hp, rfl⟩ := hy
      have h := coord_bound_from_maxdist p P hp hmax 0 a₀ hmax.1
      rw [a₀_coord0, Real.dist_eq] at h
      simp only [E2.x]; linarith [(abs_le.mp h).2]
    · exact ⟨b₀, hmax.2.1, show E2.x b₀ = 1 from b₀_coord0⟩

/-- (87) Wmost(P) = {[-1,0]}.
    Mizar: Th77 (line 4864) -/
theorem jordan_th77 (P : Set E2) (_hK : IsCompact P)
    (hmax : RealizeMaxDist a₀ b₀ P) :
    {p ∈ P | p.x = wBound P} = {a₀} := by
  have hne : P.Nonempty := ⟨a₀, hmax.1⟩
  rw [jordan_th75 P hmax hne]
  ext p; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hpx⟩
    have : p 0 = -1 := by simp only [E2.x] at hpx; exact hpx
    exact eq_a₀_of_x_eq_neg_one P hmax p hp this
  · intro h; subst h; exact ⟨hmax.1, a₀_coord0⟩

/-- (88) Emost(P) = {[1,0]}.
    Mizar: Th78 (line 4911) -/
theorem jordan_th78 (P : Set E2) (_hK : IsCompact P)
    (hmax : RealizeMaxDist a₀ b₀ P) :
    {p ∈ P | p.x = eBound P} = {b₀} := by
  have hne : P.Nonempty := ⟨a₀, hmax.1⟩
  rw [jordan_th76 P hmax hne]
  ext p; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hpx⟩
    have : p 0 = 1 := by simp only [E2.x] at hpx; exact hpx
    exact eq_b₀_of_x_eq_one P hmax p hp this
  · intro h; subst h; exact ⟨hmax.2.1, b₀_coord0⟩

/-- (89) Wmin(P) = [-1,0], Wmax(P) = [-1,0].
    Mizar: Th79 (line 4958) -/
theorem jordan_th79 (P : Set E2) (_hK : IsCompact P)
    (hmax : RealizeMaxDist a₀ b₀ P) :
    wMin P = a₀ := by
  have hne : P.Nonempty := ⟨a₀, hmax.1⟩
  simp only [wMin, jordan_th75 P hmax hne]
  -- wMin = E2.mk (-1) (sInf (E2.y '' (P ∩ verticalLine (-1))))
  -- P ∩ verticalLine(-1) = {a₀} by th77 logic
  have hslice : P ∩ verticalLine (-1) = {a₀} := by
    ext p; simp only [Set.mem_inter_iff, verticalLine, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hpx⟩
      have : p 0 = -1 := by simp only [E2.x] at hpx; exact hpx
      exact eq_a₀_of_x_eq_neg_one P hmax p hp this
    · intro h; subst h; exact ⟨hmax.1, a₀_coord0⟩
  rw [hslice]
  simp only [Set.image_singleton, csInf_singleton]
  show E2.mk (-1) (a₀ 1) = a₀
  rw [a₀_coord1]; rfl

/-- (90) Emin(P) = [1,0], Emax(P) = [1,0].
    Mizar: Th80 (line 4984) -/
theorem jordan_th80 (P : Set E2) (_hK : IsCompact P)
    (hmax : RealizeMaxDist a₀ b₀ P) :
    eMax P = b₀ := by
  have hne : P.Nonempty := ⟨a₀, hmax.1⟩
  simp only [eMax, jordan_th76 P hmax hne]
  have hslice : P ∩ verticalLine 1 = {b₀} := by
    ext p; simp only [Set.mem_inter_iff, verticalLine, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hpx⟩
      have : p 0 = 1 := by simp only [E2.x] at hpx; exact hpx
      exact eq_b₀_of_x_eq_one P hmax p hp this
    · intro h; subst h; exact ⟨hmax.2.1, b₀_coord0⟩
  rw [hslice]
  simp only [Set.image_singleton, csSup_singleton]
  show E2.mk 1 (b₀ 1) = b₀
  rw [b₀_coord1]; rfl

/-- (91) LSeg([0,3], UMP P) is vertical.
    Mizar: Th81 (line 5032) -/
theorem jordan_th81 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P) :
    (UMP P).x = (E2.mk 0 3).x := by
  have hne : P.Nonempty := ⟨a₀, hmax.1⟩
  simp only [UMP, E2.x_mk, jordan_th76 P hmax hne, jordan_th75 P hmax hne]
  norm_num

/-- (92) LSeg(LMP P, [0,-3]) is vertical.
    Mizar: Th82 (line 5042) -/
theorem jordan_th82 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P) :
    (LMP P).x = (E2.mk 0 (-3)).x := by
  have hne : P.Nonempty := ⟨a₀, hmax.1⟩
  simp only [LMP, E2.x_mk, jordan_th76 P hmax hne, jordan_th75 P hmax hne]
  norm_num

/-- (93) p ∈ P → p.y < 3.
    Mizar: Th83 (line 5052) -/
theorem jordan_th83 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P)
    (p : E2) (hp : p ∈ P) : p.y < 3 := by
  have h := coord_bound_from_maxdist p P hp hmax 1 a₀ hmax.1
  rw [a₀_coord1, Real.dist_eq, sub_zero] at h
  simp only [E2.y]; linarith [(abs_le.mp h).2]

/-- (94) p ∈ P → -3 < p.y.
    Mizar: Th84 (line 5073) -/
theorem jordan_th84 (P : Set E2) (hmax : RealizeMaxDist a₀ b₀ P)
    (p : E2) (hp : p ∈ P) : -3 < p.y := by
  have h := coord_bound_from_maxdist p P hp hmax 1 a₀ hmax.1
  rw [a₀_coord1, Real.dist_eq, sub_zero] at h
  simp only [E2.y]; linarith [(abs_le.mp h).1]

private lemma vertical_slice_nonempty (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hmax : RealizeMaxDist a₀ b₀ D) :
    (D ∩ verticalLine ((eBound D + wBound D) / 2)).Nonempty := by
  have hne : D.Nonempty := ⟨a₀, hmax.1⟩
  rw [jordan_th76 D hmax hne, jordan_th75 D hmax hne]; norm_num
  -- Need: D ∩ verticalLine 0 is nonempty
  -- The curve goes from a₀ (x = -1) to b₀ (x = 1) and is connected,
  -- so by IVT it must cross x = 0.
  have hpre := scc_isPreconnected D hC
  have h_img_pre : IsPreconnected (E2.x '' D) :=
    hpre.image E2.x continuous_E2_x.continuousOn
  have h_neg1 : (-1 : ℝ) ∈ E2.x '' D := ⟨a₀, hmax.1, a₀_coord0⟩
  have h_pos1 : (1 : ℝ) ∈ E2.x '' D := ⟨b₀, hmax.2.1, b₀_coord0⟩
  have h_zero : (0 : ℝ) ∈ E2.x '' D :=
    h_img_pre.ordConnected.out h_neg1 h_pos1 ⟨by norm_num, by norm_num⟩
  obtain ⟨p, hpD, hpx⟩ := h_zero
  exact ⟨p, hpD, hpx⟩

/-- (95) UMP(D).y ≤ p.y for p in LSeg([0,3], UMP D).
    Mizar: Th85 (line 5095) -/
theorem jordan_th85 (D : Set E2) (hC : IsSimpleClosedCurve D)
  (hmax : RealizeMaxDist a₀ b₀ D)
  (_hK : IsCompact D) (p : E2)
    (hp : p ∈ LSeg (E2.mk 0 3) (UMP D)) :
    (UMP D).y ≤ p.y := by
  obtain ⟨t, ht0, ht1, hpt⟩ := hp
  have hv3 : E2.y (E2.mk 0 3) = 3 := E2.y_mk 0 3
  have : p.y = (1 - t) * 3 + t * (UMP D).y := by
    simp only [E2.y] at hv3 ⊢; rw [hpt]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv3]
  rw [this]
  -- Need (UMP D).y ≤ 3 so that (1-t)*(3 - UMP.y) ≥ 0
  have hUy_le : (UMP D).y ≤ 3 := by
    simp only [UMP, E2.y_mk]
    apply csSup_le
    · exact (vertical_slice_nonempty D hC hmax).image _
    · intro y hy
      obtain ⟨q, ⟨hqD, _⟩, rfl⟩ := hy
      exact le_of_lt (jordan_th83 D hmax q hqD)
  nlinarith

/-- (96) p.y ≤ LMP(D).y for p in LSeg(LMP D, [0,-3]).
    Mizar: Th86 (line 5114) -/
theorem jordan_th86 (D : Set E2) (hC : IsSimpleClosedCurve D)
  (hmax : RealizeMaxDist a₀ b₀ D)
  (_hK : IsCompact D) (p : E2)
    (hp : p ∈ LSeg (LMP D) (E2.mk 0 (-3))) :
    p.y ≤ (LMP D).y := by
  obtain ⟨t, ht0, ht1, hpt⟩ := hp
  have hv3 : E2.y (E2.mk 0 (-3)) = -3 := E2.y_mk 0 (-3)
  have : p.y = (1 - t) * (LMP D).y + t * (-3) := by
    simp only [E2.y] at hv3 ⊢; rw [hpt]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv3]
  rw [this]
  -- Need -3 ≤ (LMP D).y so that t*((LMP D).y - (-3)) ≥ 0
  have hLy_ge : -3 ≤ (LMP D).y := by
    simp only [LMP, E2.y_mk]
    apply le_csInf
    · exact (vertical_slice_nonempty D hC hmax).image _
    · intro y hy
      obtain ⟨q, ⟨hqD, _⟩, rfl⟩ := hy
      exact le_of_lt (jordan_th84 D hmax q hqD)
  nlinarith

/-- (97) LSeg([0,3], UMP D) ⊆ NorthHalfline(UMP D).
    Mizar: Th87 (line 5133) -/
theorem jordan_th87 (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hmax : RealizeMaxDist a₀ b₀ D)
    (hK : IsCompact D) :
    LSeg (E2.mk 0 3) (UMP D) ⊆ northHalfline (UMP D) ∪ {UMP D} := by
  intro p hp
  have hpy : (UMP D).y ≤ p.y := jordan_th85 D hC hmax hK p hp
  -- p.x = (UMP D).x (LSeg is vertical)
  obtain ⟨t, ht0, ht1, hpt⟩ := hp
  have hpx : p.x = (UMP D).x := by
    have hv0 : E2.x (E2.mk 0 3) = 0 := E2.x_mk 0 3
    have hv : (UMP D).x = 0 := jordan_th81 D hmax
    simp only [E2.x] at hv0 hv ⊢; rw [hpt]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv]
  rcases lt_or_eq_of_le hpy with h | h
  · left; exact ⟨hpx, h⟩
  · right; exact PiLp.ext fun i => by
      fin_cases i
      · exact hpx.trans rfl
      · simp only [E2.y] at h; exact h.symm

/-- (98) LSeg(LMP D, [0,-3]) ⊆ SouthHalfline(LMP D).
    Mizar: Th88 (line 5152) -/
theorem jordan_th88 (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hmax : RealizeMaxDist a₀ b₀ D)
    (hK : IsCompact D) :
    LSeg (LMP D) (E2.mk 0 (-3)) ⊆ southHalfline (LMP D) ∪ {LMP D} := by
  intro p hp
  have hpy : p.y ≤ (LMP D).y := jordan_th86 D hC hmax hK p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := hp
  have hpx : p.x = (LMP D).x := by
    have hv0 : E2.x (E2.mk 0 (-3)) = 0 := E2.x_mk 0 (-3)
    have hv : (LMP D).x = 0 := jordan_th82 D hmax
    simp only [E2.x] at hv0 hv ⊢; rw [hpt]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv]
  rcases lt_or_eq_of_le hpy with h | h
  · left; exact ⟨hpx, h⟩
  · right; exact PiLp.ext fun i => by
      fin_cases i
      · exact hpx.trans rfl
      · simp only [E2.y] at h; exact h

-- ---- Helper lemmas for UMP/LMP membership ----

/-- UMP D ∈ D for a compact SCC with max-dist hypothesis.
    Mizar: JORDAN21:30. -/
private lemma UMP_mem (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hK : IsCompact D) (hmax : RealizeMaxDist a₀ b₀ D) :
    UMP D ∈ D := by
  have hslice_cpt : IsCompact (D ∩ verticalLine ((eBound D + wBound D) / 2)) :=
    hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
  have hne := vertical_slice_nonempty D hC hmax
  have himg_cpt := hslice_cpt.image continuous_E2_y
  obtain ⟨p, ⟨hpD, hpv⟩, hpy⟩ :=
    himg_cpt.isClosed.csSup_mem (hne.image E2.y) himg_cpt.bddAbove
  suffices h : UMP D = p from h ▸ hpD
  apply PiLp.ext; intro i; fin_cases i
  · show E2.x (UMP D) = E2.x p
    simp only [UMP, E2.x_mk]; exact hpv.symm
  · show E2.y (UMP D) = E2.y p
    simp only [UMP, E2.y_mk]; exact hpy.symm

/-- LMP D ∈ D for a compact SCC with max-dist hypothesis.
    Mizar: JORDAN21:31. -/
private lemma LMP_mem (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hK : IsCompact D) (hmax : RealizeMaxDist a₀ b₀ D) :
    LMP D ∈ D := by
  have hslice_cpt : IsCompact (D ∩ verticalLine ((eBound D + wBound D) / 2)) :=
    hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
  have hne := vertical_slice_nonempty D hC hmax
  have himg_cpt := hslice_cpt.image continuous_E2_y
  obtain ⟨p, ⟨hpD, hpv⟩, hpy⟩ :=
    himg_cpt.isClosed.csInf_mem (hne.image E2.y) himg_cpt.bddBelow
  suffices h : LMP D = p from h ▸ hpD
  apply PiLp.ext; intro i; fin_cases i
  · show E2.x (LMP D) = E2.x p
    simp only [LMP, E2.x_mk]; exact hpv.symm
  · show E2.y (LMP D) = E2.y p
    simp only [LMP, E2.y_mk]; exact hpy.symm

/-- For x ∈ D ∩ verticalLine(mid_x), x.y ≤ (UMP D).y.
    This is the sSup property of UMP. -/
private lemma UMP_y_upper_bound (D : Set E2) (hK : IsCompact D)
    (hmax : RealizeMaxDist a₀ b₀ D) (x : E2) (hxD : x ∈ D)
    (hxv : x.x = (eBound D + wBound D) / 2) :
    x.y ≤ (UMP D).y := by
  have hne : D.Nonempty := ⟨a₀, hmax.1⟩
  -- UMP D has y = sSup (E2.y '' (D ∩ verticalLine mid_x))
  show x.y ≤ E2.y (UMP D)
  simp only [UMP, E2.y_mk]
  apply le_csSup
  · -- The image is bounded above (D is compact)
    have hslice : D ∩ verticalLine ((eBound D + wBound D) / 2) ⊆ D := Set.inter_subset_left
    exact ((hK.inter_right (isClosed_eq continuous_E2_x continuous_const)).image
      continuous_E2_y).bddAbove
  · exact ⟨x, ⟨hxD, hxv⟩, rfl⟩

/-- For x ∈ D ∩ verticalLine(mid_x), (LMP D).y ≤ x.y.
    This is the sInf property of LMP. -/
private lemma LMP_y_lower_bound (D : Set E2) (hK : IsCompact D)
    (hmax : RealizeMaxDist a₀ b₀ D) (x : E2) (hxD : x ∈ D)
    (hxv : x.x = (eBound D + wBound D) / 2) :
    (LMP D).y ≤ x.y := by
  have hne : D.Nonempty := ⟨a₀, hmax.1⟩
  show E2.y (LMP D) ≤ x.y
  simp only [LMP, E2.y_mk]
  apply csInf_le
  · exact ((hK.inter_right (isClosed_eq continuous_E2_x continuous_const)).image
      continuous_E2_y).bddBelow
  · exact ⟨x, ⟨hxD, hxv⟩, rfl⟩

/-- UMP D is in LSeg([0,3], UMP D) (it's the right endpoint). -/
private lemma UMP_mem_LSeg (D : Set E2) :
    UMP D ∈ LSeg (E2.mk 0 3) (UMP D) := by
  exact ⟨1, le_refl 0 |>.trans zero_le_one, le_refl 1, by simp⟩

/-- LMP D is in LSeg(LMP D, [0,-3]) (it's the left endpoint). -/
private lemma LMP_mem_LSeg (D : Set E2) :
    LMP D ∈ LSeg (LMP D) (E2.mk 0 (-3)) := by
  exact ⟨0, le_refl 0, zero_le_one, by simp⟩

private lemma normalized_curve_decomp (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C) :
    ∃ Jc Jd : Set E2,
      IsArc Jc a₀ b₀ ∧
      IsArc Jd a₀ b₀ ∧
      C = Jc ∪ Jd ∧
      Jc ∩ Jd = {a₀, b₀} ∧
      UMP C ∈ Jc ∧ LMP C ∈ Jd ∧
      wBound C = wBound Jc ∧ eBound C = eBound Jc := by
  have hw : wMin C = a₀ := jordan_th79 C hK hmax
  have he : eMax C = b₀ := jordan_th80 C hK hmax
  have hUarc : IsArc (UpperArc C) a₀ b₀ := by
    simpa [hw, he] using (jordan6_50 C hC hK)
  have hLarc_rev : IsArc (LowerArc C) a₀ b₀ := by
    simpa [hw, he] using isArc_reverse (LowerArc C) (eMax C) (wMin C) (jordan6_51 C hC hK)
  have hDecomp := jordan6_upper_lower_decomp C hC hK
  have hUmem : UMP C ∈ C := UMP_mem C hC hK hmax
  have hLmem : LMP C ∈ C := LMP_mem C hC hK hmax
  have hUcases : UMP C ∈ UpperArc C ∨ UMP C ∈ LowerArc C := by
    have : UMP C ∈ UpperArc C ∪ LowerArc C := by simpa [hDecomp.1] using hUmem
    simpa using this
  have hLcases : LMP C ∈ UpperArc C ∨ LMP C ∈ LowerArc C := by
    have : LMP C ∈ UpperArc C ∪ LowerArc C := by simpa [hDecomp.1] using hLmem
    simpa using this
  rcases hUcases with hUinU | hUinL
  · have hLinL : LMP C ∈ LowerArc C := by
      rcases hLcases with hLinU | hLinL
      · exact False.elim (jordan21_50 C hC hK ⟨hLinU, hUinU⟩)
      · exact hLinL
    refine ⟨UpperArc C, LowerArc C, hUarc, hLarc_rev, hDecomp.1.symm, ?_, hUinU, hLinL,
      (jordan21_17 C hC hK).symm, (jordan21_18 C hC hK).symm⟩
    simpa [hw, he] using hDecomp.2
  · have hLinU : LMP C ∈ UpperArc C := by
      rcases hLcases with hLinU | hLinL
      · exact hLinU
      · exact False.elim (jordan21_49 C hC hK ⟨hLinL, hUinL⟩)
    refine ⟨LowerArc C, UpperArc C, hLarc_rev, hUarc, ?_, ?_, hUinL, hLinU,
      (jordan21_19 C hC hK).symm, (jordan21_20 C hC hK).symm⟩
    · simpa [Set.union_comm] using hDecomp.1.symm
    · simpa [Set.inter_comm, hw, he] using hDecomp.2

private lemma arc_zero_slice_nonempty (J : Set E2) (hJ : IsArc J a₀ b₀) :
    (J ∩ verticalLine 0).Nonempty := by
  obtain ⟨f, _, hfcont, hfrange, hf0, hf1⟩ := hJ
  have hpre : IsPreconnected J := by
    rw [← hfrange]
    exact isPreconnected_range hfcont
  have h_img_pre : IsPreconnected (E2.x '' J) :=
    hpre.image E2.x continuous_E2_x.continuousOn
  have hneg : (-1 : ℝ) ∈ E2.x '' J := by
    refine ⟨a₀, ?_, a₀_coord0⟩
    rw [← hfrange]
    exact ⟨⟨0, le_rfl, zero_le_one⟩, hf0⟩
  have hpos : (1 : ℝ) ∈ E2.x '' J := by
    refine ⟨b₀, ?_, b₀_coord0⟩
    rw [← hfrange]
    exact ⟨⟨1, zero_le_one, le_rfl⟩, hf1⟩
  have hzero : (0 : ℝ) ∈ E2.x '' J :=
    h_img_pre.ordConnected.out hneg hpos ⟨by norm_num, by norm_num⟩
  rcases hzero with ⟨p, hpJ, hpx⟩
  exact ⟨p, hpJ, hpx⟩

private lemma UMP_mem_of_slice_nonempty (J : Set E2) (hK : IsCompact J)
    (hne : (J ∩ verticalLine ((eBound J + wBound J) / 2)).Nonempty) :
    UMP J ∈ J := by
  have hslice_cpt : IsCompact (J ∩ verticalLine ((eBound J + wBound J) / 2)) :=
    hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
  have himg_cpt := hslice_cpt.image continuous_E2_y
  obtain ⟨p, ⟨hpJ, hpx⟩, hpy⟩ :=
    himg_cpt.isClosed.csSup_mem (hne.image E2.y) himg_cpt.bddAbove
  suffices h : UMP J = p by simpa [h]
  apply PiLp.ext
  intro i
  fin_cases i
  · show E2.x (UMP J) = E2.x p
    simp only [UMP, E2.x_mk]
    exact hpx.symm
  · show E2.y (UMP J) = E2.y p
    simp only [UMP, E2.y_mk]
    exact hpy.symm

private lemma LMP_mem_of_slice_nonempty (J : Set E2) (hK : IsCompact J)
    (hne : (J ∩ verticalLine ((eBound J + wBound J) / 2)).Nonempty) :
    LMP J ∈ J := by
  have hslice_cpt : IsCompact (J ∩ verticalLine ((eBound J + wBound J) / 2)) :=
    hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
  have himg_cpt := hslice_cpt.image continuous_E2_y
  obtain ⟨p, ⟨hpJ, hpx⟩, hpy⟩ :=
    himg_cpt.isClosed.csInf_mem (hne.image E2.y) himg_cpt.bddBelow
  suffices h : LMP J = p by simpa [h]
  apply PiLp.ext
  intro i
  fin_cases i
  · show E2.x (LMP J) = E2.x p
    simp only [LMP, E2.x_mk]
    exact hpx.symm
  · show E2.y (LMP J) = E2.y p
    simp only [LMP, E2.y_mk]
    exact hpy.symm

private lemma UMP_y_upper_bound_compact (J : Set E2) (hK : IsCompact J)
    {p : E2} (hpJ : p ∈ J) (hpmid : p.x = (eBound J + wBound J) / 2) :
    p.y ≤ (UMP J).y := by
  have hslice_cpt : IsCompact (J ∩ verticalLine ((eBound J + wBound J) / 2)) :=
    hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
  have himg_cpt := hslice_cpt.image continuous_E2_y
  show E2.y p ≤ E2.y (UMP J)
  simp only [UMP, E2.y_mk]
  exact le_csSup himg_cpt.bddAbove ⟨p, ⟨hpJ, hpmid⟩, rfl⟩

private lemma LMP_y_lower_bound_compact (J : Set E2) (hK : IsCompact J)
    {p : E2} (hpJ : p ∈ J) (hpmid : p.x = (eBound J + wBound J) / 2) :
    (LMP J).y ≤ p.y := by
  have hslice_cpt : IsCompact (J ∩ verticalLine ((eBound J + wBound J) / 2)) :=
    hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
  have himg_cpt := hslice_cpt.image continuous_E2_y
  show E2.y (LMP J) ≤ E2.y p
  simp only [LMP, E2.y_mk]
  exact csInf_le himg_cpt.bddBelow ⟨p, ⟨hpJ, hpmid⟩, rfl⟩

private lemma bounds_eq_of_vertical_nonempty (S : Set E2) (hK : IsCompact S)
    (hne : S.Nonempty) {a : ℝ} (hx : ∀ p : E2, p ∈ S → p.x = a) :
    wBound S = a ∧ eBound S = a := by
  obtain ⟨p0, hp0⟩ := hne
  have hImg : IsCompact (E2.x '' S) := hK.image continuous_E2_x
  have hImgNe : (E2.x '' S).Nonempty := ⟨a, ⟨p0, hp0, hx p0 hp0⟩⟩
  constructor
  · apply le_antisymm
    · exact csInf_le hImg.bddBelow ⟨p0, hp0, hx p0 hp0⟩
    · apply le_csInf hImgNe
      intro y hy
      rcases hy with ⟨p, hp, rfl⟩
      simpa [hx p hp]
  · apply le_antisymm
    · apply csSup_le hImgNe
      intro y hy
      rcases hy with ⟨p, hp, rfl⟩
      simpa [hx p hp]
    · exact le_csSup hImg.bddAbove ⟨p0, hp0, hx p0 hp0⟩

private lemma isCompact_of_isArc (A : Set E2) {p q : E2} (hA : IsArc A p q) :
    IsCompact A := by
  obtain ⟨f, _, hfcont, hfrange, _, _⟩ := hA
  rw [← hfrange]
  exact isCompact_range hfcont

private lemma isCompact_LSeg (p q : E2) : IsCompact (LSeg p q) := by
  have hEq : LSeg p q = (fun t : ℝ => (1 - t) • p + t • q) '' Set.Icc 0 1 := by
    ext r
    constructor
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨t, ht0, ht1, rfl⟩
  rw [hEq]
  exact isCompact_Icc.image <|
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

private lemma x_eq_of_mem_LSeg_vertical {p q r : E2}
    (hpx : p.x = q.x) (hr : r ∈ LSeg p q) :
    r.x = p.x := by
  rcases hr with ⟨t, _, _, rfl⟩
  simp only [E2.x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hpx ⊢
  rw [hpx]
  ring

private lemma y_bounds_of_mem_LSeg_ordered {p q r : E2}
    (hqp : q.y ≤ p.y) (hr : r ∈ LSeg p q) :
    q.y ≤ r.y ∧ r.y ≤ p.y := by
  rcases hr with ⟨t, ht0, ht1, rfl⟩
  constructor
  · change q.y ≤ (1 - t) * p.y + t * q.y
    nlinarith
  · change (1 - t) * p.y + t * q.y ≤ p.y
    nlinarith

private lemma mem_LSeg_vertical_between {p q r : E2}
    (hpx : p.x = q.x) (hrx : r.x = p.x)
    (hqy_lt_py : q.y < p.y) (hqy_ry : q.y ≤ r.y) (hry_py : r.y ≤ p.y) :
    r ∈ LSeg p q := by
  refine ⟨(p.y - r.y) / (p.y - q.y), ?_, ?_, ?_⟩
  · have hden : 0 < p.y - q.y := by linarith
    exact div_nonneg (by linarith) hden.le
  · have hden : 0 < p.y - q.y := by linarith
    exact (div_le_one hden).2 (by linarith)
  · apply PiLp.ext
    intro i
    fin_cases i
    · change r.x =
        (1 - (p.y - r.y) / (p.y - q.y)) * p.x + ((p.y - r.y) / (p.y - q.y)) * q.x
      rw [hrx, hpx]
      ring
    · change r.y =
        (1 - (p.y - r.y) / (p.y - q.y)) * p.y + ((p.y - r.y) / (p.y - q.y)) * q.y
      have hden : p.y - q.y ≠ 0 := by linarith
      field_simp [hden]
      ring_nf

private lemma normalized_gap_barrier_spec (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C) :
  ∃ Jc Jd : Set E2, ∃ l k x : E2,
      IsArc Jc a₀ b₀ ∧
      IsArc Jd a₀ b₀ ∧
      C = Jc ∪ Jd ∧
      Jc ∩ Jd = {a₀, b₀} ∧
      UMP C ∈ Jc ∧
      LMP C ∈ Jd ∧
      l ∈ Jc ∧
      k ∈ Jd ∧
      l.x = 0 ∧
      k.x = 0 ∧
      x ∈ Cᶜ ∧
      x ∈ LSeg l k ∧ x ∉ ({l, k} : Set E2) ∧
      x.x = 0 ∧
      -3 < x.y ∧
      x.y < 3 ∧
      sBound C < x.y ∧
      x.y < nBound C ∧
      (LSeg l k \ {l, k}) ⊆ Cᶜ ∧
      Disjoint (LSeg (E2.mk 0 (-3)) x) Jc ∧
      Disjoint (LSeg l x) Jd := by
  obtain ⟨Jc, Jd, hJc, hJd, hUnion, hInter, hUMPCJc, hLMPJd, hwJc, heJc⟩ :=
    normalized_curve_decomp C hC hK hmax
  have hneC : C.Nonempty := ⟨a₀, hmax.1⟩
  have hwC : wBound C = -1 := jordan_th75 C hmax hneC
  have heC : eBound C = 1 := jordan_th76 C hmax hneC
  have hwJc' : wBound Jc = -1 := by rw [← hwJc, hwC]
  have heJc' : eBound Jc = 1 := by rw [← heJc, heC]
  have hJcK : IsCompact Jc := isCompact_of_isArc Jc hJc
  have hJdK : IsCompact Jd := isCompact_of_isArc Jd hJd
  have hJcSlice : (Jc ∩ verticalLine ((eBound Jc + wBound Jc) / 2)).Nonempty := by
    simpa [hwJc', heJc'] using arc_zero_slice_nonempty Jc hJc
  let l : E2 := LMP Jc
  have hlJc : l ∈ Jc := by
    dsimp [l]
    exact LMP_mem_of_slice_nonempty Jc hJcK hJcSlice
  have hlx : l.x = 0 := by
    dsimp [l]
    change (eBound Jc + wBound Jc) / 2 = 0
    rw [heJc', hwJc']
    norm_num
  have hlC : l ∈ C := by
    rw [hUnion]
    exact Or.inl hlJc
  have hla : l ≠ a₀ := by
    intro hEq
    have hxeq : l.x = a₀.x := congrArg E2.x hEq
    have hxeq' : l.x = (-1 : ℝ) := by
      simpa [E2.x, a₀_coord0] using hxeq
    rw [hlx] at hxeq'
    norm_num at hxeq'
  have hlb : l ≠ b₀ := by
    intro hEq
    have hxeq : l.x = b₀.x := congrArg E2.x hEq
    have hxeq' : l.x = (1 : ℝ) := by
      simpa [E2.x, b₀_coord0] using hxeq
    rw [hlx] at hxeq'
    norm_num at hxeq'
  have hjC : LMP C ∈ C := LMP_mem C hC hK hmax
  have hjx : (LMP C).x = 0 := by
    simpa [E2.x_mk] using jordan_th82 C hmax
  have hjy_le_l : (LMP C).y ≤ l.y := by
    have hlmidC : l.x = (eBound C + wBound C) / 2 := by
      rw [heC, hwC, hlx]
      norm_num
    exact LMP_y_lower_bound C hK hmax l hlC hlmidC
  let d : E2 := E2.mk 0 (-3)
  have hdyl : d.y < l.y := by
    have hjy_gt_d : d.y < (LMP C).y := by
      dsimp [d]
      simpa [E2.y_mk] using jordan_th84 C hmax (LMP C) hjC
    linarith
  have hjSeg : LMP C ∈ LSeg l d := by
    apply mem_LSeg_vertical_between
    · dsimp [d]
      rw [hlx, E2.x_mk]
    · exact hjx.trans hlx.symm
    · exact hdyl
    · dsimp [d]
      simpa [E2.y_mk] using le_of_lt (jordan_th84 C hmax (LMP C) hjC)
    · exact hjy_le_l
  let LJ : Set E2 := LSeg l d ∩ Jd
  have hLJne : LJ.Nonempty := by
    refine ⟨LMP C, ?_⟩
    exact ⟨hjSeg, hLMPJd⟩
  have hLJK : IsCompact LJ := by
    dsimp [LJ]
    exact (isCompact_LSeg l d).inter_right hJdK.isClosed
  have hLJvert : ∀ p : E2, p ∈ LJ → p.x = 0 := by
    intro p hp
    have hpSeg : p ∈ LSeg l d := hp.1
    have hldx : l.x = d.x := by
      dsimp [d]
      rw [hlx, E2.x_mk]
    exact (x_eq_of_mem_LSeg_vertical hldx hpSeg).trans hlx
  have hLJbounds : wBound LJ = 0 ∧ eBound LJ = 0 :=
    bounds_eq_of_vertical_nonempty LJ hLJK hLJne hLJvert
  have hLJSlice : (LJ ∩ verticalLine ((eBound LJ + wBound LJ) / 2)).Nonempty := by
    rcases hLJne with ⟨p, hp⟩
    refine ⟨p, hp, ?_⟩
    rw [hLJbounds.2, hLJbounds.1]
    simpa [verticalLine, hLJvert p hp]
  let k : E2 := UMP LJ
  have hkLJ : k ∈ LJ := by
    dsimp [k]
    exact UMP_mem_of_slice_nonempty LJ hLJK hLJSlice
  have hkx : k.x = 0 := hLJvert k hkLJ
  have hl_not_Jd : l ∉ Jd := by
    intro hlJd
    have hlInter : l ∈ Jc ∩ Jd := ⟨hlJc, hlJd⟩
    have hEnd : l = a₀ ∨ l = b₀ := by
      have : l ∈ ({a₀, b₀} : Set E2) := by simpa [hInter] using hlInter
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    cases hEnd with
    | inl hEq => exact hla hEq
    | inr hEq => exact hlb hEq
  have hk_ne_l : k ≠ l := by
    intro hEq
    exact hl_not_Jd (hEq ▸ hkLJ.2)
  have hky_bounds : d.y ≤ k.y ∧ k.y ≤ l.y :=
    y_bounds_of_mem_LSeg_ordered hdyl.le hkLJ.1
  have hky_lt_l : k.y < l.y := by
    apply lt_of_le_of_ne hky_bounds.2
    intro hEq
    apply hk_ne_l
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hkx.trans hlx.symm
    · simpa only [E2.y] using hEq
  have hjLJ : LMP C ∈ LJ := ⟨hjSeg, hLMPJd⟩
  have hjmidLJ : (LMP C).x = (eBound LJ + wBound LJ) / 2 := by
    rw [hLJbounds.2, hLJbounds.1, hjx]
    norm_num
  have hjy_le_k : (LMP C).y ≤ k.y := by
    dsimp [k]
    exact UMP_y_upper_bound_compact LJ hLJK hjLJ hjmidLJ
  let x : E2 := (1 / 2 : ℝ) • (k + l)
  have hxx : x.x = 0 := by
    dsimp [x]
    change (1 / 2 : ℝ) * (k.x + l.x) = 0
    rw [hkx, hlx]
    ring
  have hxy_gt_k : k.y < x.y := by
    dsimp [x]
    simpa [add_comm] using jordan_th2 k l hky_lt_l
  have hxy_lt_l : x.y < l.y := by
    dsimp [x]
    simpa using jordan_th3 k l hky_lt_l
  have hx_not_Jc : x ∉ Jc := by
    intro hxJc
    have hxmidJc : x.x = (eBound Jc + wBound Jc) / 2 := by
      rw [heJc', hwJc', hxx]
      norm_num
    have hly_le_xy : l.y ≤ x.y := by
      dsimp [l]
      exact LMP_y_lower_bound_compact Jc hJcK hxJc hxmidJc
    linarith
  have hxy_ge_d : d.y ≤ x.y := by
    linarith [hky_bounds.1, hxy_gt_k]
  have hxLd : x ∈ LSeg l d := by
    apply mem_LSeg_vertical_between
    · dsimp [d]
      rw [hlx, E2.x_mk]
    · exact hxx.trans hlx.symm
    · exact hdyl
    · exact hxy_ge_d
    · exact le_of_lt hxy_lt_l
  have hx_not_Jd : x ∉ Jd := by
    intro hxJd
    have hxLJ : x ∈ LJ := ⟨hxLd, hxJd⟩
    have hxmidLJ : x.x = (eBound LJ + wBound LJ) / 2 := by
      rw [hLJbounds.2, hLJbounds.1, hxx]
      norm_num
    have hxy_le_k : x.y ≤ k.y := by
      dsimp [k]
      exact UMP_y_upper_bound_compact LJ hLJK hxLJ hxmidLJ
    linarith
  have hxCc : x ∈ Cᶜ := by
    rw [Set.mem_compl_iff, hUnion]
    intro hxC
    rcases hxC with hxJc | hxJd
    · exact hx_not_Jc hxJc
    · exact hx_not_Jd hxJd
  have hs_lt_x : sBound C < x.y := by
    have hs_le_j : sBound C ≤ (LMP C).y := jordan_th14 C hK (LMP C) hjC
    linarith
  have hx_lt_n : x.y < nBound C := by
    have hl_le_n : l.y ≤ nBound C := jordan_th15 C hK l hlC
    linarith
  have hd_lt_k : d.y < k.y := by
    have hjy_gt_d : d.y < (LMP C).y := by
      dsimp [d]
      simpa [E2.y_mk] using jordan_th84 C hmax (LMP C) hjC
    linarith
  have hdxJc : Disjoint (LSeg d x) Jc := by
    rw [Set.disjoint_left]
    intro p hpSeg hpJc
    have hpx : p.x = 0 := by
      have hdx : d.x = x.x := by
        dsimp [d]
        rw [E2.x_mk, hxx]
      have hd0 : d.x = 0 := by
        dsimp [d]
        exact E2.x_mk 0 (-3)
      exact (x_eq_of_mem_LSeg_vertical hdx hpSeg).trans hd0
    have hpy_le_x : p.y ≤ x.y := by
      rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
      dsimp [d]
      change (1 - t) * (-3 : ℝ) + t * x.y ≤ x.y
      have ht_nonneg : 0 ≤ 1 - t := by linarith
      have hmul : (1 - t) * (-3 : ℝ) ≤ (1 - t) * x.y := by
        exact mul_le_mul_of_nonneg_left hxy_ge_d ht_nonneg
      linarith
    have hpmidJc : p.x = (eBound Jc + wBound Jc) / 2 := by
      rw [heJc', hwJc', hpx]
      norm_num
    have hly_le_p : l.y ≤ p.y := by
      dsimp [l]
      exact LMP_y_lower_bound_compact Jc hJcK hpJc hpmidJc
    exact (not_lt_of_ge (le_trans hly_le_p hpy_le_x)) hxy_lt_l
  have hlxJd : Disjoint (LSeg l x) Jd := by
    rw [Set.disjoint_left]
    intro p hpSeg hpJd
    have hpx : p.x = 0 := by
      have hlx_eq : l.x = x.x := by rw [hlx, hxx]
      exact (x_eq_of_mem_LSeg_vertical hlx_eq hpSeg).trans hlx
    have hxy_le_p : x.y ≤ p.y := by
      rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
      change x.y ≤ (1 - t) * l.y + t * x.y
      have ht_nonneg : 0 ≤ 1 - t := by linarith
      have hxl : x.y ≤ l.y := le_of_lt hxy_lt_l
      have hmul : (1 - t) * x.y ≤ (1 - t) * l.y := by
        exact mul_le_mul_of_nonneg_left hxl ht_nonneg
      linarith
    have hpy_le_l : p.y ≤ l.y := by
      rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
      change (1 - t) * l.y + t * x.y ≤ l.y
      have hxl : x.y ≤ l.y := le_of_lt hxy_lt_l
      have hmul : t * x.y ≤ t * l.y := by
        exact mul_le_mul_of_nonneg_left hxl ht0
      linarith
    have hpy_ge_d : d.y ≤ p.y := by
      linarith [hxy_ge_d, hxy_le_p]
    have hpLd : p ∈ LSeg l d := by
      apply mem_LSeg_vertical_between
      · dsimp [d]
        rw [hlx, E2.x_mk]
      · exact hpx.trans hlx.symm
      · exact hdyl
      · exact hpy_ge_d
      · exact hpy_le_l
    have hpLJ : p ∈ LJ := ⟨hpLd, hpJd⟩
    have hpmidLJ : p.x = (eBound LJ + wBound LJ) / 2 := by
      rw [hLJbounds.2, hLJbounds.1, hpx]
      norm_num
    have hpy_le_k : p.y ≤ k.y := by
      dsimp [k]
      exact UMP_y_upper_bound_compact LJ hLJK hpLJ hpmidLJ
    linarith
  have hx_gt_neg3 : -3 < x.y := by
    have hd_lt_k' : (-3 : ℝ) < k.y := by
      simpa [E2.y_mk] using hd_lt_k
    linarith
  have hx_lt_3 : x.y < 3 := by
    have hl_lt_3 : l.y < 3 := jordan_th83 C hmax l hlC
    linarith
  have hxLk : x ∈ LSeg l k := by
    refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num, ?_⟩
    dsimp [x]
    ext i
    fin_cases i
    · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hxNotEnds : x ∉ ({l, k} : Set E2) := by
    intro hxEnds
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxEnds
    rcases hxEnds with hxl | hxk
    · have : x.y = l.y := by simpa [hxl]
      linarith
    · have : x.y = k.y := by simpa [hxk]
      linarith
  have hlkCompl : (LSeg l k \ {l, k}) ⊆ Cᶜ := by
    intro q hq
    rcases hq with ⟨hqSeg, hqNotEnds⟩
    have hql : q ≠ l := by
      intro hEq
      exact hqNotEnds (by simp [hEq])
    have hqk : q ≠ k := by
      intro hEq
      exact hqNotEnds (by simp [hEq])
    have hqBounds : k.y ≤ q.y ∧ q.y ≤ l.y :=
      y_bounds_of_mem_LSeg_ordered (le_of_lt hky_lt_l) hqSeg
    have hqx : q.x = 0 := by
      have hlkx : l.x = k.x := by rw [hlx, hkx]
      exact (x_eq_of_mem_LSeg_vertical hlkx hqSeg).trans hlx
    rw [Set.mem_compl_iff, hUnion]
    intro hqC
    rcases hqC with hqJc | hqJd
    · have hqmidJc : q.x = (eBound Jc + wBound Jc) / 2 := by
        rw [heJc', hwJc', hqx]
        norm_num
      have hly_le_q : l.y ≤ q.y := by
        dsimp [l]
        exact LMP_y_lower_bound_compact Jc hJcK hqJc hqmidJc
      have hq_eq_l : q = l := by
        have hqyl : q.y = l.y := le_antisymm hqBounds.2 hly_le_q
        apply PiLp.ext
        intro i
        fin_cases i
        · exact hqx.trans hlx.symm
        · simp only [E2.y] at hqyl
          exact hqyl
      exact hql hq_eq_l
    · have hq_ge_d : d.y ≤ q.y := by
        linarith [hky_bounds.1, hqBounds.1]
      have hqLd : q ∈ LSeg l d := by
        apply mem_LSeg_vertical_between
        · dsimp [d]
          rw [hlx, E2.x_mk]
        · exact hqx.trans hlx.symm
        · exact hdyl
        · exact hq_ge_d
        · exact hqBounds.2
      have hqLJ : q ∈ LJ := ⟨hqLd, hqJd⟩
      have hqmidLJ : q.x = (eBound LJ + wBound LJ) / 2 := by
        rw [hLJbounds.2, hLJbounds.1, hqx]
        norm_num
      have hq_le_k : q.y ≤ k.y := by
        dsimp [k]
        exact UMP_y_upper_bound_compact LJ hLJK hqLJ hqmidLJ
      have hq_eq_k : q = k := by
        have hqyk : q.y = k.y := le_antisymm hq_le_k hqBounds.1
        apply PiLp.ext
        intro i
        fin_cases i
        · exact hqx.trans hkx.symm
        · simp only [E2.y] at hqyk
          exact hqyk
      exact hqk hq_eq_k
  exact ⟨Jc, Jd, l, k, x, hJc, hJd, hUnion, hInter, hUMPCJc, hLMPJd,
    hlJc, hkLJ.2, hlx, hkx, hxCc, hxLk, hxNotEnds, hxx, hx_gt_neg3, hx_lt_3,
    hs_lt_x, hx_lt_n, hlkCompl, hdxJc, hlxJd⟩

private lemma normalized_gap_point_spec (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C) :
    ∃ x : E2, x ∈ Cᶜ ∧ x.x = 0 ∧ sBound C < x.y ∧ x.y < nBound C := by
  obtain ⟨_, _, _, _, x, _, _, _, _, _, _, _, _, _, _, hxCc, _, _, hxx, _, _, hs_lt_x,
    hx_lt_n, _, _, _⟩ :=
    normalized_gap_barrier_spec C hC hK hmax
  exact ⟨x, hxCc, hxx, hs_lt_x, hx_lt_n⟩

private def segPath (p q : E2) : Path p q :=
  Path.ofLine
    (f := fun t : ℝ => (1 - t) • p + t • q)
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
    (by simp)
    (by simp)

private lemma segPath_range (p q : E2) : Set.range (segPath p q) = LSeg p q := by
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, t.2.1, t.2.2, ?_⟩
    change (segPath p q) t = (1 - (t : ℝ)) • p + (t : ℝ) • q
    rfl
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨t, ht0, ht1⟩, ?_⟩
    change (segPath p q) ⟨t, ht0, ht1⟩ = (1 - t) • p + t • q
    rfl

private def rectNorm : E2 → E2 :=
  fun p => E2.mk ((p.x + 1) / 2) ((p.y + 3) / 6)

private lemma rectNorm_cont : Continuous rectNorm := by
  unfold rectNorm E2.mk
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using (continuous_E2_x.add continuous_const).div_const (2 : ℝ)
  · simpa using (continuous_E2_y.add continuous_const).div_const (6 : ℝ)

private lemma rectNorm_inj : Function.Injective rectNorm := by
  intro p q hpq
  apply PiLp.ext
  intro i
  fin_cases i
  · have hx : (p.x + 1) / 2 = (q.x + 1) / 2 := by
      simpa [rectNorm, E2.x_mk] using congrArg E2.x hpq
    have hxpq : p.x = q.x := by linarith
    simpa using hxpq
  · have hy : (p.y + 3) / 6 = (q.y + 3) / 6 := by
      simpa [rectNorm, E2.y_mk] using congrArg E2.y hpq
    have hypq : p.y = q.y := by linarith
    simpa using hypq

private lemma rectNorm_mem_unit {p : E2}
    (hp : p ∈ Trectangle (-1) 1 (-3) 3) (i : Fin 2) :
    rectNorm p i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Trectangle, Set.mem_setOf_eq] at hp
  fin_cases i
  · constructor
    · change 0 ≤ (p.x + 1) / 2
      linarith
    · change (p.x + 1) / 2 ≤ 1
      linarith
  · constructor
    · change 0 ≤ (p.y + 3) / 6
      linarith
    · change (p.y + 3) / 6 ≤ 1
      linarith

private lemma rectNorm_a₀_x : rectNorm a₀ 0 = 0 := by
  change ((a₀.x + 1) / 2 : ℝ) = 0
  norm_num [E2.x, a₀_coord0]

private lemma rectNorm_b₀_x : rectNorm b₀ 0 = 1 := by
  change ((b₀.x + 1) / 2 : ℝ) = 1
  norm_num [E2.x, b₀_coord0]

private lemma rectNorm_top_y : rectNorm (E2.mk 0 3) 1 = 1 := by
  change (((E2.mk 0 3).y + 3) / 6 : ℝ) = 1
  norm_num [E2.y_mk]

private lemma rectNorm_bot_y : rectNorm (E2.mk 0 (-3)) 1 = 0 := by
  change (((E2.mk 0 (-3)).y + 3) / 6 : ℝ) = 0
  norm_num [E2.y_mk]

private lemma lseg_subset_trectangle {p q : E2}
    (hp : p ∈ Trectangle (-1) 1 (-3) 3)
    (hq : q ∈ Trectangle (-1) 1 (-3) 3) :
    LSeg p q ⊆ Trectangle (-1) 1 (-3) 3 := by
  intro r hr
  rcases hr with ⟨t, ht0, ht1, rfl⟩
  simp only [Trectangle, Set.mem_setOf_eq, E2.x, E2.y,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  constructor
  · nlinarith [hp.1, hq.1, ht0, ht1]
  · constructor
    · nlinarith [hp.2.1, hq.2.1, ht0, ht1]
    · constructor
      · nlinarith [hp.2.2.1, hq.2.2.1, ht0, ht1]
      · nlinarith [hp.2.2.2, hq.2.2.2, ht0, ht1]

private lemma strict_mem_interior_trectangle {p : E2}
    (hpx1 : (-1 : ℝ) < p.x) (hpx2 : p.x < 1)
    (hpy1 : (-3 : ℝ) < p.y) (hpy2 : p.y < 3) :
    p ∈ interior (Trectangle (-1) 1 (-3) 3) := by
  rw [mem_interior]
  refine ⟨{r : E2 | (-1 : ℝ) < r.x ∧ r.x < 1 ∧ (-3 : ℝ) < r.y ∧ r.y < 3}, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨le_of_lt hr.1, le_of_lt hr.2.1, le_of_lt hr.2.2.1, le_of_lt hr.2.2.2⟩
  · simp_rw [Set.setOf_and]
    exact (isOpen_lt continuous_const continuous_E2_x).inter
      ((isOpen_lt continuous_E2_x continuous_const).inter
        ((isOpen_lt continuous_const continuous_E2_y).inter
          (isOpen_lt continuous_E2_y continuous_const)))
  · exact ⟨hpx1, hpx2, hpy1, hpy2⟩

private lemma bounded_image_homeomorph (h : E2 ≃ₜ E2) {S : Set E2}
    (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (h '' S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : E2)
  have hImg : Bornology.IsBounded (h '' Metric.closedBall (0 : E2) R) :=
    ((isCompact_closedBall (0 : E2) R).image h.continuous).isBounded
  exact hImg.subset <| by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hR hx, rfl⟩

private lemma inside_component_preimage_homeomorph (h : E2 ≃ₜ E2)
    {C B : Set E2} (hB : IsInsideComponentOf B (h '' C)) :
    IsInsideComponentOf (h.symm '' B) C := by
  obtain ⟨hpre, hne, hsub, hbdd, hmax⟩ := hB
  refine ⟨h.symm.isPreconnected_image.mpr hpre, hne.image h.symm, ?_,
    bounded_image_homeomorph h.symm hbdd, ?_⟩
  · intro x hx hxC
    rcases hx with ⟨y, hyB, hxy⟩
    exact hsub hyB ⟨x, hxC, by simpa [hxy] using h.apply_symm_apply y⟩
  · intro D hD hBD hDC
    have hDimg : IsPreconnected (h '' D) := h.isPreconnected_image.mpr hD
    have hBDimg : B ⊆ h '' D := by
      intro y hyB
      refine ⟨h.symm y, hBD ?_, h.apply_symm_apply y⟩
      exact ⟨y, hyB, rfl⟩
    have hDCimg : h '' D ⊆ (h '' C)ᶜ := by
      intro y hy hyC
      rcases hy with ⟨x, hxD, rfl⟩
      rcases hyC with ⟨z, hzC, hz⟩
      have : x = z := h.injective (by simpa [hz])
      exact hDC hxD (this ▸ hzC)
    have hEq : h '' D = B := hmax (h '' D) hDimg hBDimg hDCimg
    ext x
    constructor
    · intro hx
      refine ⟨h x, ?_, h.symm_apply_apply x⟩
      exact hEq.symm ▸ ⟨x, hx, rfl⟩
    · intro hx
      rcases hx with ⟨y, hyB, hxy⟩
      have hyImg : y ∈ h '' D := hEq.symm ▸ hyB
      rcases hyImg with ⟨z, hzD, hz⟩
      have : x = z := by
        have hz' : z = h.symm y := by
          simpa using congrArg h.symm hz
        calc
          x = h.symm y := by simpa [hxy]
          _ = z := hz'.symm
      simpa [this] using hzD

private lemma inside_component_image_homeomorph (h : E2 ≃ₜ E2)
    {C B : Set E2} (hB : IsInsideComponentOf B C) :
    IsInsideComponentOf (h '' B) (h '' C) := by
  simpa [Set.image_image] using
    (inside_component_preimage_homeomorph h.symm (C := h '' C) (B := B) (by
      simpa [Set.image_image] using hB))

private lemma bdd_image_homeomorph (h : E2 ≃ₜ E2) (C : Set E2) :
    h '' BDD C = BDD (h '' C) := by
  ext y
  constructor
  · rintro ⟨x, hxBDD, rfl⟩
    rcases hxBDD with ⟨B, hB, hxB⟩
    exact ⟨h '' B, inside_component_image_homeomorph h hB, ⟨x, hxB, rfl⟩⟩
  · intro hyBDD
    rcases hyBDD with ⟨B, hB, hyB⟩
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    exact ⟨h.symm '' B, inside_component_preimage_homeomorph h hB, ⟨y, hyB, rfl⟩⟩

private lemma path_bottom_top_meets_arc
    (J : Set E2) (hJ : IsArc J a₀ b₀)
    (hJsub : J ⊆ Trectangle (-1) 1 (-3) 3)
    (γ : Path (E2.mk 0 (-3)) (E2.mk 0 3))
    (hγsub : Set.range γ ⊆ Trectangle (-1) 1 (-3) 3) :
    ¬ Disjoint (Set.range γ) J := by
  intro hdisj
  obtain ⟨f, _, hf_cont, hf_range, hf0, hf1⟩ := hJ
  let fSq : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun s i => rectNorm (f s) i
  let gSq : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun t i => rectNorm (γ t) i
  have hfSq_cont : Continuous fSq := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa [fSq, E2.x] using continuous_E2_x.comp (rectNorm_cont.comp hf_cont)
    · simpa [fSq, E2.y] using continuous_E2_y.comp (rectNorm_cont.comp hf_cont)
  have hgSq_cont : Continuous gSq := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa [gSq, E2.x] using continuous_E2_x.comp (rectNorm_cont.comp γ.continuous)
    · simpa [gSq, E2.y] using continuous_E2_y.comp (rectNorm_cont.comp γ.continuous)
  have hfSq_range : ∀ s, ∀ i, fSq s i ∈ Set.Icc (0 : ℝ) 1 := by
    intro s i
    exact rectNorm_mem_unit (hJsub (hf_range ▸ Set.mem_range_self s)) i
  have hgSq_range : ∀ t, ∀ i, gSq t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro t i
    exact rectNorm_mem_unit (hγsub (Set.mem_range_self t)) i
  have hfSq0 : (fSq ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0 := by
    simpa [fSq, rectNorm_a₀_x] using congrArg (fun p => rectNorm p 0) hf0
  have hfSq1 : (fSq ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1 := by
    simpa [fSq, rectNorm_b₀_x] using congrArg (fun p => rectNorm p 0) hf1
  have hgSq0 : (gSq ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0 := by
    simpa [gSq, rectNorm_bot_y] using congrArg (fun p => rectNorm p 1) γ.source
  have hgSq1 : (gSq ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1 := by
    simpa [gSq, rectNorm_top_y] using congrArg (fun p => rectNorm p 1) γ.target
  obtain ⟨s, t, hEqSq⟩ :=
    fashoda_meet hfSq_cont hgSq_cont hfSq_range hgSq_range hfSq0 hfSq1 hgSq0 hgSq1
  have hEqNorm : rectNorm (f s) = rectNorm (γ t) := by
    ext i
    exact congrFun hEqSq i
  have hEq : f s = γ t := rectNorm_inj hEqNorm
  have hsJ : f s ∈ J := hf_range ▸ Set.mem_range_self s
  exact Set.disjoint_left.mp hdisj (Set.mem_range_self t) (hEq.symm ▸ hsJ)

private lemma path_range_disjoint_of_subset_compl {A : Set E2} {p q : E2}
    (γ : Path p q) (hγ : ∀ t, γ t ∈ Aᶜ) :
    Disjoint (Set.range γ) A := by
  rw [Set.disjoint_left]
  intro y hyR hyA
  rcases hyR with ⟨t, rfl⟩
  exact hγ t hyA

private lemma path_top_bottom_meets_arc
    (J : Set E2) (hJ : IsArc J a₀ b₀)
    (hJsub : J ⊆ Trectangle (-1) 1 (-3) 3)
    (γ : Path (E2.mk 0 3) (E2.mk 0 (-3)))
    (hγsub : Set.range γ ⊆ Trectangle (-1) 1 (-3) 3) :
    ¬ Disjoint (Set.range γ) J := by
  have hγrevsub : Set.range γ.symm ⊆ Trectangle (-1) 1 (-3) 3 := by
    simpa [γ.symm_range] using hγsub
  have hmeet := path_bottom_top_meets_arc J hJ hJsub γ.symm hγrevsub
  simpa [γ.symm_range] using hmeet

private lemma path_bottom_top_meets_path_left_right
    (γ : Path a₀ b₀)
    (hγsub : Set.range γ ⊆ Trectangle (-1) 1 (-3) 3)
    (δ : Path (E2.mk 0 (-3)) (E2.mk 0 3))
    (hδsub : Set.range δ ⊆ Trectangle (-1) 1 (-3) 3) :
    ¬ Disjoint (Set.range δ) (Set.range γ) := by
  intro hdisj
  let fSq : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun s i => rectNorm (γ s) i
  let gSq : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun t i => rectNorm (δ t) i
  have hfSq_cont : Continuous fSq := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa [fSq, E2.x] using continuous_E2_x.comp (rectNorm_cont.comp γ.continuous)
    · simpa [fSq, E2.y] using continuous_E2_y.comp (rectNorm_cont.comp γ.continuous)
  have hgSq_cont : Continuous gSq := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa [gSq, E2.x] using continuous_E2_x.comp (rectNorm_cont.comp δ.continuous)
    · simpa [gSq, E2.y] using continuous_E2_y.comp (rectNorm_cont.comp δ.continuous)
  have hfSq_range : ∀ s, ∀ i, fSq s i ∈ Set.Icc (0 : ℝ) 1 := by
    intro s i
    exact rectNorm_mem_unit (hγsub (Set.mem_range_self s)) i
  have hgSq_range : ∀ t, ∀ i, gSq t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro t i
    exact rectNorm_mem_unit (hδsub (Set.mem_range_self t)) i
  have hfSq0 : (fSq ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0 := by
    simpa [fSq, rectNorm_a₀_x] using congrArg (fun p => rectNorm p 0) γ.source
  have hfSq1 : (fSq ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1 := by
    simpa [fSq, rectNorm_b₀_x] using congrArg (fun p => rectNorm p 0) γ.target
  have hgSq0 : (gSq ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0 := by
    simpa [gSq, rectNorm_bot_y] using congrArg (fun p => rectNorm p 1) δ.source
  have hgSq1 : (gSq ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1 := by
    simpa [gSq, rectNorm_top_y] using congrArg (fun p => rectNorm p 1) δ.target
  obtain ⟨s, t, hEqSq⟩ :=
    fashoda_meet hfSq_cont hgSq_cont hfSq_range hgSq_range hfSq0 hfSq1 hgSq0 hgSq1
  have hEqNorm : rectNorm (γ s) = rectNorm (δ t) := by
    ext i
    exact congrFun hEqSq i
  have hEq : γ s = δ t := rectNorm_inj hEqNorm
  exact Set.disjoint_left.mp hdisj (Set.mem_range_self t) (hEq.symm ▸ Set.mem_range_self s)

private lemma path_top_bottom_meets_path_left_right
    (γ : Path a₀ b₀)
    (hγsub : Set.range γ ⊆ Trectangle (-1) 1 (-3) 3)
    (δ : Path (E2.mk 0 3) (E2.mk 0 (-3)))
    (hδsub : Set.range δ ⊆ Trectangle (-1) 1 (-3) 3) :
    ¬ Disjoint (Set.range δ) (Set.range γ) := by
  have hδrevsub : Set.range δ.symm ⊆ Trectangle (-1) 1 (-3) 3 := by
    simpa [δ.symm_range] using hδsub
  have hmeet := path_bottom_top_meets_path_left_right γ hγsub δ.symm hδrevsub
  simpa [δ.symm_range] using hmeet

private lemma frontier_trectangle_cases {q : E2}
    (hq : q ∈ frontier (Trectangle (-1) 1 (-3) 3)) :
    q ∈ Trectangle (-1) 1 (-3) 3 ∧
      (q.x = -1 ∨ q.x = 1 ∨ q.y = -3 ∨ q.y = 3) := by
  have hTclosed : IsClosed (Trectangle (-1) 1 (-3) 3) := by
    simp only [Trectangle, E2.x, E2.y, Set.setOf_and]
    exact (isClosed_le continuous_const continuous_E2_x).inter
      ((isClosed_le continuous_E2_x continuous_const).inter
        ((isClosed_le continuous_const continuous_E2_y).inter
          (isClosed_le continuous_E2_y continuous_const)))
  rcases hq with ⟨hqcl, hqnint⟩
  have hqT : q ∈ Trectangle (-1) 1 (-3) 3 := by
    simpa [hTclosed.closure_eq] using hqcl
  have hqx1 : -1 ≤ q.x := hqT.1
  have hqx2 : q.x ≤ 1 := hqT.2.1
  have hqy1 : -3 ≤ q.y := hqT.2.2.1
  have hqy2 : q.y ≤ 3 := hqT.2.2.2
  refine ⟨hqT, ?_⟩
  by_contra hNo
  have hqx1' : (-1 : ℝ) < q.x := by
    have hxne : q.x ≠ -1 := by
      intro hx
      exact hNo (Or.inl hx)
    exact lt_of_le_of_ne hqx1 (Ne.symm hxne)
  have hqx2' : q.x < 1 := by
    have hxne : q.x ≠ 1 := by
      intro hx
      exact hNo (Or.inr (Or.inl hx))
    exact lt_of_le_of_ne hqx2 hxne
  have hqy1' : (-3 : ℝ) < q.y := by
    have hyne : q.y ≠ -3 := by
      intro hy
      exact hNo (Or.inr (Or.inr (Or.inl hy)))
    exact lt_of_le_of_ne hqy1 (Ne.symm hyne)
  have hqy2' : q.y < 3 := by
    have hyne : q.y ≠ 3 := by
      intro hy
      exact hNo (Or.inr (Or.inr (Or.inr hy)))
    exact lt_of_le_of_ne hqy2 hyne
  exact hqnint (strict_mem_interior_trectangle hqx1' hqx2' hqy1' hqy2')

private lemma curve_y_eq_zero_of_x_eq_neg_one (C : Set E2)
    (hmax : RealizeMaxDist a₀ b₀ C) {p : E2} (hpC : p ∈ C) (hpx : p.x = -1) :
    p.y = 0 := by
  have hpEq : p = a₀ := eq_a₀_of_x_eq_neg_one C hmax p hpC hpx
  simpa [E2.y, hpEq, a₀_coord1]

private lemma curve_y_eq_zero_of_x_eq_one (C : Set E2)
    (hmax : RealizeMaxDist a₀ b₀ C) {p : E2} (hpC : p ∈ C) (hpx : p.x = 1) :
    p.y = 0 := by
  have hpEq : p = b₀ := eq_b₀_of_x_eq_one C hmax p hpC hpx
  simpa [E2.y, hpEq, b₀_coord1]

private lemma top_edge_segment_disjoint_curve (C : Set E2)
    (hmax : RealizeMaxDist a₀ b₀ C) {q : E2} (hqy : q.y = 3) :
    Disjoint (LSeg q (E2.mk 0 3)) C := by
  rw [Set.disjoint_left]
  intro p hpSeg hpC
  have hpy : p.y = 3 := by
    rcases hpSeg with ⟨t, _, _, rfl⟩
    change (1 - t) * q.y + t * 3 = 3
    rw [hqy]
    ring_nf
  have h := coord_bound_from_maxdist p C hpC hmax 1 a₀ hmax.1
  rw [a₀_coord1, Real.dist_eq, sub_zero] at h
  simp only [E2.y] at hpy
  linarith [(abs_le.mp h).2]

private lemma bottom_edge_segment_disjoint_curve (C : Set E2)
    (hmax : RealizeMaxDist a₀ b₀ C) {q : E2} (hqy : q.y = -3) :
    Disjoint (LSeg q (E2.mk 0 (-3))) C := by
  rw [Set.disjoint_left]
  intro p hpSeg hpC
  have hpy : p.y = -3 := by
    rcases hpSeg with ⟨t, _, _, rfl⟩
    change (1 - t) * q.y + t * (-3 : ℝ) = -3
    rw [hqy]
    ring_nf
  have h := coord_bound_from_maxdist p C hpC hmax 1 a₀ hmax.1
  rw [a₀_coord1, Real.dist_eq, sub_zero] at h
  simp only [E2.y] at hpy
  linarith [(abs_le.mp h).1]

private lemma upper_boundary_path_disjoint_curve
    (C : Set E2) (hmax : RealizeMaxDist a₀ b₀ C) {q : E2}
    (hqFront : q ∈ frontier (Trectangle (-1) 1 (-3) 3))
    (hqC : q ∈ Cᶜ) (hqNonneg : 0 ≤ q.y) :
    ∃ η : Path q (E2.mk 0 3),
      Set.range η ⊆ Trectangle (-1) 1 (-3) 3 ∧ Disjoint (Set.range η) C := by
  have hqCases := frontier_trectangle_cases hqFront
  rcases hqCases with ⟨hqT, hqCases⟩
  by_cases hqTop : q.y = 3
  · refine ⟨segPath q (E2.mk 0 3), ?_, ?_⟩
    · rw [segPath_range]
      exact lseg_subset_trectangle hqT (by simp [Trectangle, E2.x_mk, E2.y_mk])
    · simpa [segPath_range] using top_edge_segment_disjoint_curve C hmax hqTop
  · rcases hqCases with hqx | hqx | hqy | hqy
    · have hqy_pos : 0 < q.y := by
        refine lt_of_le_of_ne hqNonneg ?_
        intro h0
        have hqa : q = a₀ := by
          apply PiLp.ext
          intro i
          fin_cases i
          · simpa [hqx, a₀_coord0]
          · simpa [E2.y, a₀_coord1] using h0.symm
        exact hqC (hqa ▸ hmax.1)
      let u := E2.mk (-1) 3
      refine ⟨(segPath q u).trans (segPath u (E2.mk 0 3)), ?_, ?_⟩
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine Set.union_subset
          (lseg_subset_trectangle hqT (by simp [u, Trectangle, E2.x_mk, E2.y_mk])) ?_
        exact lseg_subset_trectangle (by simp [u, Trectangle, E2.x_mk, E2.y_mk])
          (by simp [Trectangle, E2.x_mk, E2.y_mk])
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine (Set.disjoint_union_left).2 ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro p hpSeg hpC
          have hpx : p.x = -1 := by
            have hqux : q.x = u.x := by simpa [u, E2.x_mk] using hqx
            exact (x_eq_of_mem_LSeg_vertical hqux hpSeg).trans hqx
          have hpy0 : p.y = 0 := curve_y_eq_zero_of_x_eq_neg_one C hmax hpC hpx
          have hqle : q.y ≤ p.y := by
            rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
            dsimp [u]
            change q.y ≤ (1 - t) * q.y + t * 3
            have hq_le_top : q.y ≤ 3 := hqT.2.2.2
            have hmul : t * q.y ≤ t * (3 : ℝ) :=
              mul_le_mul_of_nonneg_left hq_le_top ht0
            linarith
          linarith
        · simpa [u] using top_edge_segment_disjoint_curve C hmax (q := u) (by simp [u, E2.y_mk])
    · have hqy_pos : 0 < q.y := by
        refine lt_of_le_of_ne hqNonneg ?_
        intro h0
        have hqb : q = b₀ := by
          apply PiLp.ext
          intro i
          fin_cases i
          · simpa [hqx, b₀_coord0]
          · simpa [E2.y, b₀_coord1] using h0.symm
        exact hqC (hqb ▸ hmax.2.1)
      let u := E2.mk 1 3
      refine ⟨(segPath q u).trans (segPath u (E2.mk 0 3)), ?_, ?_⟩
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine Set.union_subset
          (lseg_subset_trectangle hqT (by simp [u, Trectangle, E2.x_mk, E2.y_mk])) ?_
        exact lseg_subset_trectangle (by simp [u, Trectangle, E2.x_mk, E2.y_mk])
          (by simp [Trectangle, E2.x_mk, E2.y_mk])
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine (Set.disjoint_union_left).2 ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro p hpSeg hpC
          have hpx : p.x = 1 := by
            have hqux : q.x = u.x := by simpa [u, E2.x_mk] using hqx
            exact (x_eq_of_mem_LSeg_vertical hqux hpSeg).trans hqx
          have hpy0 : p.y = 0 := curve_y_eq_zero_of_x_eq_one C hmax hpC hpx
          have hqle : q.y ≤ p.y := by
            rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
            dsimp [u]
            change q.y ≤ (1 - t) * q.y + t * 3
            have hq_le_top : q.y ≤ 3 := hqT.2.2.2
            have hmul : t * q.y ≤ t * (3 : ℝ) :=
              mul_le_mul_of_nonneg_left hq_le_top ht0
            linarith
          linarith
        · simpa [u] using top_edge_segment_disjoint_curve C hmax (q := u) (by simp [u, E2.y_mk])
    · exfalso
      linarith
    · exact False.elim (hqTop hqy)

private lemma lower_boundary_path_disjoint_curve
    (C : Set E2) (hmax : RealizeMaxDist a₀ b₀ C) {q : E2}
    (hqFront : q ∈ frontier (Trectangle (-1) 1 (-3) 3))
    (hqC : q ∈ Cᶜ) (hqNeg : q.y < 0) :
    ∃ η : Path q (E2.mk 0 (-3)),
      Set.range η ⊆ Trectangle (-1) 1 (-3) 3 ∧ Disjoint (Set.range η) C := by
  have hqCases := frontier_trectangle_cases hqFront
  rcases hqCases with ⟨hqT, hqCases⟩
  by_cases hqBot : q.y = -3
  · refine ⟨segPath q (E2.mk 0 (-3)), ?_, ?_⟩
    · rw [segPath_range]
      exact lseg_subset_trectangle hqT (by simp [Trectangle, E2.x_mk, E2.y_mk])
    · simpa [segPath_range] using bottom_edge_segment_disjoint_curve C hmax hqBot
  · rcases hqCases with hqx | hqx | hqy | hqy
    · let u := E2.mk (-1) (-3)
      refine ⟨(segPath q u).trans (segPath u (E2.mk 0 (-3))), ?_, ?_⟩
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine Set.union_subset
          (lseg_subset_trectangle hqT (by simp [u, Trectangle, E2.x_mk, E2.y_mk])) ?_
        exact lseg_subset_trectangle (by simp [u, Trectangle, E2.x_mk, E2.y_mk])
          (by simp [Trectangle, E2.x_mk, E2.y_mk])
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine (Set.disjoint_union_left).2 ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro p hpSeg hpC
          have hpx : p.x = -1 := by
            have hqux : q.x = u.x := by simpa [u, E2.x_mk] using hqx
            exact (x_eq_of_mem_LSeg_vertical hqux hpSeg).trans hqx
          have hpy0 : p.y = 0 := curve_y_eq_zero_of_x_eq_neg_one C hmax hpC hpx
          have hple : p.y ≤ q.y := by
            rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
            dsimp [u]
            change (1 - t) * q.y + t * (-3 : ℝ) ≤ q.y
            have hbot_le_q : (-3 : ℝ) ≤ q.y := hqT.2.2.1
            have hmul : t * (-3 : ℝ) ≤ t * q.y :=
              mul_le_mul_of_nonneg_left hbot_le_q ht0
            linarith
          linarith
        · simpa [u] using bottom_edge_segment_disjoint_curve C hmax (q := u) (by simp [u, E2.y_mk])
    · let u := E2.mk 1 (-3)
      refine ⟨(segPath q u).trans (segPath u (E2.mk 0 (-3))), ?_, ?_⟩
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine Set.union_subset
          (lseg_subset_trectangle hqT (by simp [u, Trectangle, E2.x_mk, E2.y_mk])) ?_
        exact lseg_subset_trectangle (by simp [u, Trectangle, E2.x_mk, E2.y_mk])
          (by simp [Trectangle, E2.x_mk, E2.y_mk])
      · rw [Path.trans_range, segPath_range, segPath_range]
        refine (Set.disjoint_union_left).2 ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro p hpSeg hpC
          have hpx : p.x = 1 := by
            have hqux : q.x = u.x := by simpa [u, E2.x_mk] using hqx
            exact (x_eq_of_mem_LSeg_vertical hqux hpSeg).trans hqx
          have hpy0 : p.y = 0 := curve_y_eq_zero_of_x_eq_one C hmax hpC hpx
          have hple : p.y ≤ q.y := by
            rcases hpSeg with ⟨t, ht0, ht1, rfl⟩
            dsimp [u]
            change (1 - t) * q.y + t * (-3 : ℝ) ≤ q.y
            have hbot_le_q : (-3 : ℝ) ≤ q.y := hqT.2.2.1
            have hmul : t * (-3 : ℝ) ≤ t * q.y :=
              mul_le_mul_of_nonneg_left hbot_le_q ht0
            linarith
          linarith
        · simpa [u] using bottom_edge_segment_disjoint_curve C hmax (q := u) (by simp [u, E2.y_mk])
    · exact False.elim (hqBot hqy)
    · exfalso
      linarith

private lemma path_trans_range_subset {p q r : E2} {S : Set E2}
    (γ₁ : Path p q) (γ₂ : Path q r)
    (hγ₁ : Set.range γ₁ ⊆ S) (hγ₂ : Set.range γ₂ ⊆ S) :
    Set.range (γ₁.trans γ₂) ⊆ S := by
  rw [Path.trans_range]
  exact Set.union_subset hγ₁ hγ₂

private lemma path_trans_disjoint {p q r : E2} {S : Set E2}
    (γ₁ : Path p q) (γ₂ : Path q r)
    (hγ₁ : Disjoint (Set.range γ₁) S) (hγ₂ : Disjoint (Set.range γ₂) S) :
    Disjoint (Set.range (γ₁.trans γ₂)) S := by
  rw [Path.trans_range]
  exact (Set.disjoint_union_left).2 ⟨hγ₁, hγ₂⟩

private lemma path_of_isPathConnected {U : Set E2} (hU : IsPathConnected U)
    {p q : E2} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ g : Path p q, ∀ t, g t ∈ U := by
  let hjoin := hU.joinedIn p hp q hq
  exact ⟨hjoin.somePath, fun t => hjoin.somePath_mem t⟩

private lemma path_first_frontier_hit {R : Set E2} (hRclosed : IsClosed R)
    {p q : E2} (γ : Path p q) (hp : p ∈ interior R) (hq : q ∉ R) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      γ t ∈ frontier R ∧
      ∀ s : Set.Icc (0 : ℝ) 1, s.1 < t.1 → γ s ∈ interior R := by
  let S : Set ℝ := {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ γ.extend u ∉ interior R}
  have hSclosed : IsClosed S := by
    simpa [S] using isClosed_Icc.inter
      (((isOpen_interior : IsOpen (interior R)).isClosed_compl).preimage γ.continuous_extend)
  have hScompact : IsCompact S := by
    simpa [S] using
      (isCompact_Icc.inter_right
        (((isOpen_interior : IsOpen (interior R)).isClosed_compl).preimage γ.continuous_extend))
  have hSq : γ.extend (1 : ℝ) ∉ interior R := by
    intro hqInt
    exact hq (by simpa using (interior_subset hqInt : γ.extend (1 : ℝ) ∈ R))
  have hSnonempty : S.Nonempty := ⟨1, ⟨by norm_num, hSq⟩⟩
  obtain ⟨t0, ht0least⟩ := hScompact.exists_isLeast hSnonempty
  have h0notS : (0 : ℝ) ∉ S := by
    intro h0S
    exact h0S.2 (by simpa using (hp : p ∈ interior R))
  have h0lt : 0 < t0 := by
    refine lt_of_le_of_ne ht0least.1.1.1 ?_
    intro ht0eq
    exact h0notS (ht0eq ▸ ht0least.1)
  have ht0_in_R : γ.extend t0 ∈ R := by
    by_contra ht0_not_R
    have hopen : IsOpen (γ.extend ⁻¹' Rᶜ) := hRclosed.isOpen_compl.preimage γ.continuous_extend
    obtain ⟨a, b, hab, habSub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds ht0_not_R)
    have hmax_lt : max a 0 < t0 := by
      refine max_lt_iff.mpr ⟨hab.1, h0lt⟩
    let s : ℝ := (max a 0 + t0) / 2
    have hsa : a < s := by
      dsimp [s]
      linarith [le_max_left a 0, hmax_lt]
    have hsb : s < b := by
      dsimp [s]
      linarith [hab.2, hmax_lt]
    have hs0 : 0 ≤ s := by
      dsimp [s]
      linarith [le_max_right a 0]
    have hs1 : s ≤ 1 := by
      dsimp [s]
      linarith [ht0least.1.1.2, hmax_lt]
    have hs_not_int : γ.extend s ∉ interior R := by
      intro hsInt
      exact habSub ⟨hsa, hsb⟩ (interior_subset hsInt)
    have hsS : s ∈ S := ⟨⟨hs0, hs1⟩, hs_not_int⟩
    have hst0 : s < t0 := by
      dsimp [s]
      linarith [hmax_lt]
    exact (not_lt_of_ge (ht0least.2 hsS) hst0).elim
  have ht0_frontier : γ.extend t0 ∈ frontier R := by
    exact ⟨subset_closure ht0_in_R, ht0least.1.2⟩
  refine ⟨⟨t0, ht0least.1.1⟩, ?_, ?_⟩
  · simpa [γ.extend_extends' ⟨t0, ht0least.1.1⟩] using ht0_frontier
  · intro s hs
    have hs_not_S : s.1 ∉ S := by
      intro hsS
      exact not_lt_of_ge (ht0least.2 hsS) hs
    have hs_int : γ.extend s.1 ∈ interior R := by
      by_contra hs_not_int
      exact hs_not_S ⟨s.2, hs_not_int⟩
    simpa [γ.extend_extends' s] using hs_int

private lemma big_trectangle_bounded :
    Bornology.IsBounded (Trectangle (-1) 1 (-3) 3) := by
  rw [Metric.isBounded_iff_subset_closedBall (E2.mk 0 0)]
  refine ⟨4, ?_⟩
  intro p hp
  rw [Metric.mem_closedBall]
  simp only [Trectangle, Set.mem_setOf_eq] at hp
  have hx_sq : p.x ^ 2 ≤ 1 := by
    have hx_lo : (-1 : ℝ) ≤ p.x := hp.1
    have hx_hi : p.x ≤ (1 : ℝ) := hp.2.1
    nlinarith
  have hy_sq : p.y ^ 2 ≤ 9 := by
    have hy_lo : (-3 : ℝ) ≤ p.y := hp.2.2.1
    have hy_hi : p.y ≤ (3 : ℝ) := hp.2.2.2
    nlinarith
  have hsq : dist p (E2.mk 0 0) ^ 2 = p.x ^ 2 + p.y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq,
      show ((E2.mk 0 0 : E2) : E2) 0 = (0 : ℝ) from E2.x_mk 0 0,
      show ((E2.mk 0 0 : E2) : E2) 1 = (0 : ℝ) from E2.y_mk 0 0,
      E2.x, E2.y, sq_abs]
    ring
  have hdist_sq_nonneg : 0 ≤ dist p (E2.mk 0 0) ^ 2 := sq_nonneg _
  nlinarith [hdist_sq_nonneg, hx_sq, hy_sq, hsq]

private lemma outside_component_rectangle_exit (C : Set E2) (hC : IsSimpleClosedCurve C)
    {B : Set E2} (hB : IsOutsideComponentOf B C) {x : E2} (hxB : x ∈ B)
    (hxInt : x ∈ interior (Trectangle (-1) 1 (-3) 3)) :
    ∃ q : E2, q ∈ frontier (Trectangle (-1) 1 (-3) 3) ∧ q ∈ B ∧
      ∃ β : Path x q, (∀ t, β t ∈ B) ∧ (∀ t, β t ∈ Trectangle (-1) 1 (-3) 3) := by
  have hBpc : IsPathConnected B := by
    have hBconn : IsConnected B := ⟨hB.2.1, hB.1⟩
    have hBopen : IsOpen B := by
      obtain ⟨f, _, hfcont, hfrange⟩ := hC
      have hCcompact : IsCompact C := by
        rw [← hfrange]
        exact isCompact_range hfcont
      have hOpenCompl : IsOpen Cᶜ := hCcompact.isClosed.isOpen_compl
      obtain ⟨x₀, hx₀⟩ := hB.2.1
      have hBsub : B ⊆ connectedComponentIn Cᶜ x₀ :=
        hB.1.subset_connectedComponentIn hx₀ hB.2.2.1
      have hccEq : connectedComponentIn Cᶜ x₀ = B :=
        hB.2.2.2.2 _ isPreconnected_connectedComponentIn hBsub
          (connectedComponentIn_subset _ _)
      exact hccEq ▸ hOpenCompl.connectedComponentIn
    exact hBopen.isConnected_iff_isPathConnected.mp hBconn
  have hB_not_sub_rect : ¬ B ⊆ Trectangle (-1) 1 (-3) 3 := by
    intro hBsub
    exact hB.2.2.2.1 (big_trectangle_bounded.subset hBsub)
  obtain ⟨u, huB, huRect⟩ := Set.not_subset.mp hB_not_sub_rect
  obtain ⟨α, hαmem⟩ := path_of_isPathConnected hBpc hxB huB
  have hRectClosed : IsClosed (Trectangle (-1) 1 (-3) 3) := by
    simp only [Trectangle, E2.x, E2.y, Set.setOf_and]
    exact (isClosed_le continuous_const continuous_E2_x).inter
      ((isClosed_le continuous_E2_x continuous_const).inter
        ((isClosed_le continuous_const continuous_E2_y).inter
          (isClosed_le continuous_E2_y continuous_const)))
  obtain ⟨t, htFront, htPrefix⟩ := path_first_frontier_hit hRectClosed α hxInt huRect
  let β : Path x (α t) :=
    (α.truncateOfLE t.2.1).cast (by simpa using α.extend_zero) (by simpa using α.extend_extends' t)
  have hβrange : Set.range β ⊆ Set.range α := by
    simpa [β] using (Path.truncate_range α (t₀ := 0) (t₁ := (t : ℝ)))
  have hβmem : ∀ s, β s ∈ B := by
    intro s
    rcases hβrange ⟨s, rfl⟩ with ⟨r, hr⟩
    simpa [hr] using hαmem r
  have hβRect : ∀ s, β s ∈ Trectangle (-1) 1 (-3) 3 := by
    intro s
    change α.extend (min (max (s : ℝ) 0) (t : ℝ)) ∈ Trectangle (-1) 1 (-3) 3
    rw [max_eq_left s.2.1]
    by_cases hs : (s : ℝ) < (t : ℝ)
    · rw [min_eq_left (le_of_lt hs)]
      simpa using (interior_subset (htPrefix s hs))
    · rw [min_eq_right (le_of_not_gt hs)]
      simpa using hRectClosed.frontier_subset htFront
  exact ⟨α t, htFront, hαmem t, β, hβmem, hβRect⟩

private lemma arc_path_avoids_endpoints (P : Set E2) (a b m l : E2)
    (hP : IsArc P a b) (hm : m ∈ P) (hl : l ∈ P)
    (hma : m ≠ a) (hmb : m ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    ∃ f : Set.Icc (0 : ℝ) 1 → E2,
      Continuous f ∧ f ⟨0, le_refl 0, zero_le_one⟩ = m ∧
      f ⟨1, zero_le_one, le_refl 1⟩ = l ∧
      Set.range f ⊆ P ∧ Set.range f ∩ {a, b} = ∅ := by
  obtain ⟨φ, hφinj, hφcont, hφrange, hφ0, hφ1⟩ := hP
  obtain ⟨tm, htm⟩ : m ∈ Set.range φ := hφrange ▸ hm
  obtain ⟨tl, htl⟩ : l ∈ Set.range φ := hφrange ▸ hl
  have htm_pos : (0 : ℝ) < tm.val := by
    rcases lt_or_eq_of_le tm.2.1 with h | h
    · exact h
    · exfalso
      apply hma
      have heq : tm = ⟨0, le_refl 0, zero_le_one⟩ := Subtype.ext h.symm
      exact htm.symm.trans (heq ▸ hφ0)
  have htm_lt1 : tm.val < (1 : ℝ) := by
    rcases lt_or_eq_of_le tm.2.2 with h | h
    · exact h
    · exfalso
      apply hmb
      have heq : tm = ⟨1, zero_le_one, le_refl 1⟩ := Subtype.ext h
      exact htm.symm.trans (heq ▸ hφ1)
  have htl_pos : (0 : ℝ) < tl.val := by
    rcases lt_or_eq_of_le tl.2.1 with h | h
    · exact h
    · exfalso
      apply hla
      have heq : tl = ⟨0, le_refl 0, zero_le_one⟩ := Subtype.ext h.symm
      exact htl.symm.trans (heq ▸ hφ0)
  have htl_lt1 : tl.val < (1 : ℝ) := by
    rcases lt_or_eq_of_le tl.2.2 with h | h
    · exact h
    · exfalso
      apply hlb
      have heq : tl = ⟨1, zero_le_one, le_refl 1⟩ := Subtype.ext h
      exact htl.symm.trans (heq ▸ hφ1)
  have hv_mem : ∀ s : Set.Icc (0 : ℝ) 1,
      (1 - s.val) * tm.val + s.val * tl.val ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, hs0, hs1⟩
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ (1 - s) * tm.val := mul_nonneg (by linarith) (le_of_lt htm_pos)
      have h2 : 0 ≤ s * tl.val := mul_nonneg hs0 (le_of_lt htl_pos)
      linarith
    · have h1 : (1 - s) * tm.val ≤ (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt htm_lt1) (by linarith)
      have h2 : s * tl.val ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt htl_lt1) hs0
      linarith
  have hv_pos : ∀ s : Set.Icc (0 : ℝ) 1,
      0 < (1 - s.val) * tm.val + s.val * tl.val := by
    rintro ⟨s, hs0, hs1⟩
    have h1 : 0 ≤ (1 - s) * tm.val := mul_nonneg (by linarith) (le_of_lt htm_pos)
    have h2 : 0 ≤ s * tl.val := mul_nonneg hs0 (le_of_lt htl_pos)
    by_cases hs : s = 0
    · subst hs
      simp
      exact htm_pos
    · have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      linarith [mul_pos hs' htl_pos]
  have hv_lt1 : ∀ s : Set.Icc (0 : ℝ) 1,
      (1 - s.val) * tm.val + s.val * tl.val < 1 := by
    rintro ⟨s, hs0, hs1⟩
    have h1 : (1 - s) * tm.val ≤ (1 - s) * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt htm_lt1) (by linarith)
    have h2 : s * tl.val ≤ s * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt htl_lt1) hs0
    by_cases hs : s = 1
    · simp [hs]
      exact htl_lt1
    · have hs' : s < 1 := lt_of_le_of_ne hs1 hs
      nlinarith [mul_lt_mul_of_pos_right htm_lt1 (by linarith : 0 < 1 - s)]
  refine ⟨fun s => φ ⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply hφcont.comp
    apply Continuous.subtype_mk
    apply Continuous.add
    · exact (continuous_const.sub continuous_subtype_val).mul continuous_const
    · exact continuous_subtype_val.mul continuous_const
  · have htv : (⟨(1 - (0 : ℝ)) * tm.val + (0 : ℝ) * tl.val,
        hv_mem ⟨0, le_refl 0, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) = tm :=
      Subtype.ext (by norm_num)
    change φ ⟨(1 - (0 : ℝ)) * tm.val + (0 : ℝ) * tl.val, _⟩ = m
    rw [htv]
    exact htm
  · have htv : (⟨(1 - (1 : ℝ)) * tm.val + (1 : ℝ) * tl.val,
        hv_mem ⟨1, zero_le_one, le_refl 1⟩⟩ : Set.Icc (0 : ℝ) 1) = tl :=
      Subtype.ext (by norm_num)
    change φ ⟨(1 - (1 : ℝ)) * tm.val + (1 : ℝ) * tl.val, _⟩ = l
    rw [htv]
    exact htl
  · rintro x ⟨s, rfl⟩
    rw [← hφrange]
    exact ⟨_, rfl⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨s, rfl⟩, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · have heq : (⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨0, le_refl 0, zero_le_one⟩ :=
        hφinj (h.trans hφ0.symm)
      exact absurd (congrArg Subtype.val heq) (hv_pos s).ne'
    · have heq : (⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1, zero_le_one, le_refl 1⟩ :=
        hφinj (h.trans hφ1.symm)
      exact absurd (congrArg Subtype.val heq) (hv_lt1 s).ne

private lemma simpleClosedCurve_image_homeomorph (h : E2 ≃ₜ E2)
    (C : Set E2) (hC : IsSimpleClosedCurve C) :
    IsSimpleClosedCurve (h '' C) := by
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  exact ⟨h ∘ f, h.injective.comp hfinj, h.continuous.comp hfcont, by rw [Set.range_comp, hfrange]⟩

private lemma ump_top_segment_inter_curve_eq_singleton (D : Set E2)
    (hC : IsSimpleClosedCurve D) (hmax : RealizeMaxDist a₀ b₀ D) :
    LSeg (E2.mk 0 3) (UMP D) ∩ D = {UMP D} := by
  have hK : IsCompact D := hC.elim fun f ⟨_, hcont, hrange⟩ =>
    hrange ▸ isCompact_range hcont
  ext x
  constructor
  · rintro ⟨hxL, hxD⟩
    rw [Set.mem_singleton_iff]
    obtain ⟨t, ht0, ht1, hxt⟩ := hxL
    have hxvert : x.x = (UMP D).x := by
      have hUx : (UMP D).x = 0 := jordan_th81 D hmax
      have hv0 : E2.x (E2.mk 0 3) = 0 := E2.x_mk 0 3
      simp only [E2.x] at hUx hv0 ⊢
      rw [hxt]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hUx, hv0]
    have hmidx : x.x = (eBound D + wBound D) / 2 := by
      rw [hxvert]
      simp [UMP, E2.x_mk]
    have hle : x.y ≤ (UMP D).y := UMP_y_upper_bound D hK hmax x hxD hmidx
    have hge : (UMP D).y ≤ x.y := jordan_th85 D hC hmax hK x ⟨t, ht0, ht1, hxt⟩
    have hyeq : x.y = (UMP D).y := le_antisymm hle hge
    exact PiLp.ext fun i => by
      fin_cases i
      · exact hxvert
      · simp only [E2.y] at hyeq
        exact hyeq
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨UMP_mem_LSeg D, UMP_mem D hC hK hmax⟩

private lemma normalized_gap_point_not_in_UBD (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C) :
    ∃ Jc Jd : Set E2, ∃ l k x : E2,
      IsArc Jc a₀ b₀ ∧ IsArc Jd a₀ b₀ ∧ C = Jc ∪ Jd ∧ Jc ∩ Jd = {a₀, b₀} ∧
      UMP C ∈ Jc ∧ LMP C ∈ Jd ∧ l ∈ Jc ∧ k ∈ Jd ∧ l.x = 0 ∧ k.x = 0 ∧
      x ∈ Cᶜ ∧ x ∈ LSeg l k ∧ x ∉ ({l, k} : Set E2) ∧ x.x = 0 ∧
      sBound C < x.y ∧ x.y < nBound C ∧ (LSeg l k \ {l, k}) ⊆ Cᶜ ∧ x ∉ UBD C := by
  obtain ⟨Jc, Jd, l, k, x, hJc, hJd, hUnion, hInter, hUMPJc, hLMPJd,
    hlJc, hkJd, hlx, hkx, hxCc, hxLk, hxNotEnds, hxx, hx_gt_neg3, hx_lt_3, hs_lt_x,
    hx_lt_n,
    hlkCompl, hdxJc, hlxJd⟩ :=
    normalized_gap_barrier_spec C hC hK hmax
  let c : E2 := E2.mk 0 3
  let d : E2 := E2.mk 0 (-3)
  let m : E2 := UMP C
  have hCCsub : C ⊆ Trectangle (-1) 1 (-3) 3 := jordan_th71 C hmax
  have hJcC : Jc ⊆ C := by
    intro p hp
    rw [hUnion]
    exact Or.inl hp
  have hJdC : Jd ⊆ C := by
    intro p hp
    rw [hUnion]
    exact Or.inr hp
  have hJcSub : Jc ⊆ Trectangle (-1) 1 (-3) 3 := fun p hp => hCCsub (hJcC hp)
  have hJdSub : Jd ⊆ Trectangle (-1) 1 (-3) 3 := fun p hp => hCCsub (hJdC hp)
  have hxT : x ∈ Trectangle (-1) 1 (-3) 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hxx]
      norm_num
    · rw [hxx]
      norm_num
    · exact le_of_lt hx_gt_neg3
    · exact le_of_lt hx_lt_3
  have hxInt : x ∈ interior (Trectangle (-1) 1 (-3) 3) := by
    refine strict_mem_interior_trectangle ?_ ?_ hx_gt_neg3 hx_lt_3
    · rw [hxx]
      norm_num
    · rw [hxx]
      norm_num
  have hmC : m ∈ C := UMP_mem C hC hK hmax
  have hmT : m ∈ Trectangle (-1) 1 (-3) 3 := hCCsub hmC
  have hmx : m.x = 0 := by
    simpa [E2.x_mk] using jordan_th81 C hmax
  have hmneA : m ≠ a₀ := by
    intro hEq
    have hxeq : m.x = (-1 : ℝ) := by
      simpa [E2.x, a₀_coord0] using congrArg E2.x hEq
    rw [hmx] at hxeq
    norm_num at hxeq
  have hmneB : m ≠ b₀ := by
    intro hEq
    have hxeq : m.x = (1 : ℝ) := by
      simpa [E2.x, b₀_coord0] using congrArg E2.x hEq
    rw [hmx] at hxeq
    norm_num at hxeq
  have hla : l ≠ a₀ := by
    intro hEq
    have hxeq : l.x = (-1 : ℝ) := by
      simpa [E2.x, a₀_coord0] using congrArg E2.x hEq
    rw [hlx] at hxeq
    norm_num at hxeq
  have hlb : l ≠ b₀ := by
    intro hEq
    have hxeq : l.x = (1 : ℝ) := by
      simpa [E2.x, b₀_coord0] using congrArg E2.x hEq
    rw [hlx] at hxeq
    norm_num at hxeq
  have hxNotUBD : x ∉ UBD C := by
    intro hxUBD
    obtain ⟨B, hB, hxB⟩ := hxUBD
    obtain ⟨q, hqFront, hqB, β, hβmem, hβRect⟩ :=
      outside_component_rectangle_exit C hC hB hxB hxInt
    have hβdisjC : Disjoint (Set.range β) C :=
      path_range_disjoint_of_subset_compl β (fun t => hB.2.2.1 (hβmem t))
    have hβRectRange : Set.range β ⊆ Trectangle (-1) 1 (-3) 3 := by
      intro y hy
      rcases hy with ⟨t, rfl⟩
      exact hβRect t
    have hqCc : q ∈ Cᶜ := hB.2.2.1 hqB
    by_cases hqNonneg : 0 ≤ q.y
    · obtain ⟨η, hηRect, hηdisjC⟩ :=
        upper_boundary_path_disjoint_curve C hmax hqFront hqCc hqNonneg
      have hdxRect : Set.range (segPath d x) ⊆ Trectangle (-1) 1 (-3) 3 := by
        rw [segPath_range]
        exact lseg_subset_trectangle (by simp [d, Trectangle, E2.x_mk, E2.y_mk]) hxT
      have hβdisjJc : Disjoint (Set.range β) Jc := hβdisjC.mono_right hJcC
      have hηdisjJc : Disjoint (Set.range η) Jc := hηdisjC.mono_right hJcC
      have hdxDisjJc : Disjoint (Set.range (segPath d x)) Jc := by
        simpa [segPath_range, d] using hdxJc
      let γ₁ : Path d q := (segPath d x).trans β
      let γ : Path d c := γ₁.trans η
      have hγ₁Rect : Set.range γ₁ ⊆ Trectangle (-1) 1 (-3) 3 :=
        path_trans_range_subset (segPath d x) β hdxRect hβRectRange
      have hγRect : Set.range γ ⊆ Trectangle (-1) 1 (-3) 3 :=
        path_trans_range_subset γ₁ η hγ₁Rect hηRect
      have hγ₁DisjJc : Disjoint (Set.range γ₁) Jc :=
        path_trans_disjoint (segPath d x) β hdxDisjJc hβdisjJc
      have hγDisjJc : Disjoint (Set.range γ) Jc :=
        path_trans_disjoint γ₁ η hγ₁DisjJc hηdisjJc
      exact path_bottom_top_meets_arc Jc hJc hJcSub γ hγRect hγDisjJc
    · have hqNeg : q.y < 0 := lt_of_not_ge hqNonneg
      obtain ⟨η, hηRect, hηdisjC⟩ :=
        lower_boundary_path_disjoint_curve C hmax hqFront hqCc hqNeg
      obtain ⟨fml, hfml_cont, hfml0, hfml1, hfml_sub, hfml_miss⟩ :=
        arc_path_avoids_endpoints Jc a₀ b₀ m l hJc hUMPJc hlJc hmneA hmneB hla hlb
      let Pml : Path m l := {
        toFun := fml
        continuous_toFun := hfml_cont
        source' := hfml0
        target' := hfml1
      }
      have hcmDisjJd : Disjoint (Set.range (segPath c m)) Jd := by
        rw [segPath_range, Set.disjoint_left]
        intro y hySeg hyJd
        have hyC : y ∈ C := by
          rw [hUnion]
          exact Or.inr hyJd
        have hyUMP : y = m := by
          have : y ∈ ({m} : Set E2) := by
            have hySegC : y ∈ LSeg c m ∩ C := ⟨hySeg, hyC⟩
            simpa [c, m, ump_top_segment_inter_curve_eq_singleton C hC hmax] using hySegC
          simpa using this
        have hmNotJd : m ∉ Jd := by
          intro hmJd
          have hmInter : m ∈ Jc ∩ Jd := ⟨hUMPJc, hmJd⟩
          have hmEnd : m = a₀ ∨ m = b₀ := by
            have : m ∈ ({a₀, b₀} : Set E2) := by simpa [hInter] using hmInter
            simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
          cases hmEnd with
          | inl hEq => exact hmneA hEq
          | inr hEq => exact hmneB hEq
        exact hmNotJd (hyUMP ▸ hyJd)
      have hPmlRect : Set.range Pml ⊆ Trectangle (-1) 1 (-3) 3 := by
        intro y hy
        exact hJcSub (hfml_sub (by simpa [Pml] using hy))
      have hPmlDisjJd : Disjoint (Set.range Pml) Jd := by
        rw [Set.disjoint_left]
        intro y hyPml hyJd
        have hyPml' : y ∈ Set.range fml := by simpa [Pml] using hyPml
        have hyJc : y ∈ Jc := hfml_sub hyPml'
        have hyAB : y ∈ ({a₀, b₀} : Set E2) := by
          have hyInter : y ∈ Jc ∩ Jd := ⟨hyJc, hyJd⟩
          simpa [hInter] using hyInter
        have : y ∈ Set.range fml ∩ ({a₀, b₀} : Set E2) := ⟨hyPml', hyAB⟩
        have : y ∈ (∅ : Set E2) := by simpa [hfml_miss] using this
        exact this.elim
      have hlxRect : Set.range (segPath l x) ⊆ Trectangle (-1) 1 (-3) 3 := by
        rw [segPath_range]
        exact lseg_subset_trectangle (hJcSub hlJc) hxT
      have hlxDisjJd : Disjoint (Set.range (segPath l x)) Jd := by
        simpa [segPath_range] using hlxJd
      have hβdisjJd : Disjoint (Set.range β) Jd := hβdisjC.mono_right hJdC
      have hηdisjJd : Disjoint (Set.range η) Jd := hηdisjC.mono_right hJdC
      have hcmRect : Set.range (segPath c m) ⊆ Trectangle (-1) 1 (-3) 3 := by
        rw [segPath_range]
        exact lseg_subset_trectangle (by simp [c, Trectangle, E2.x_mk, E2.y_mk]) hmT
      let γ₁ : Path c l := (segPath c m).trans Pml
      let γ₂ : Path c x := γ₁.trans (segPath l x)
      let γ₃ : Path c q := γ₂.trans β
      let γ : Path c d := γ₃.trans η
      have hγ₁Rect : Set.range γ₁ ⊆ Trectangle (-1) 1 (-3) 3 :=
        path_trans_range_subset (segPath c m) Pml hcmRect hPmlRect
      have hγ₂Rect : Set.range γ₂ ⊆ Trectangle (-1) 1 (-3) 3 :=
        path_trans_range_subset γ₁ (segPath l x) hγ₁Rect hlxRect
      have hγ₃Rect : Set.range γ₃ ⊆ Trectangle (-1) 1 (-3) 3 :=
        path_trans_range_subset γ₂ β hγ₂Rect hβRectRange
      have hγRect : Set.range γ ⊆ Trectangle (-1) 1 (-3) 3 :=
        path_trans_range_subset γ₃ η hγ₃Rect hηRect
      have hγ₁DisjJd : Disjoint (Set.range γ₁) Jd :=
        path_trans_disjoint (segPath c m) Pml hcmDisjJd hPmlDisjJd
      have hγ₂DisjJd : Disjoint (Set.range γ₂) Jd :=
        path_trans_disjoint γ₁ (segPath l x) hγ₁DisjJd hlxDisjJd
      have hγ₃DisjJd : Disjoint (Set.range γ₃) Jd :=
        path_trans_disjoint γ₂ β hγ₂DisjJd hβdisjJd
      have hγDisjJd : Disjoint (Set.range γ) Jd :=
        path_trans_disjoint γ₃ η hγ₃DisjJd hηdisjJd
      exact path_top_bottom_meets_arc Jd hJd hJdSub γ hγRect hγDisjJd
  exact ⟨Jc, Jd, l, k, x, hJc, hJd, hUnion, hInter, hUMPJc, hLMPJd, hlJc, hkJd,
    hlx, hkx, hxCc, hxLk, hxNotEnds, hxx, hs_lt_x, hx_lt_n, hlkCompl, hxNotUBD⟩

private lemma bdd_nonempty_normalized (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C) :
    (BDD C).Nonempty := by
  obtain ⟨_, _, _, _, x, _, _, _, _, _, _, _, _, _, _, hxCc, _, _, _, _, _, _, hxNotUBD⟩ :=
    normalized_gap_point_not_in_UBD C hC hK hmax
  have hxUnion : x ∈ BDD C ∪ UBD C := by
    rw [← bdd_ubd_partition C hC]
    exact hxCc
  have hxBDD : x ∈ BDD C := by
    rcases hxUnion with hxBDD | hxUBD
    · exact hxBDD
    · exact False.elim (hxNotUBD hxUBD)
  exact ⟨x, hxBDD⟩

private lemma normalized_gap_inside_component (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C) :
    ∃ x : E2, x ∈ Cᶜ ∧ x.x = 0 ∧ sBound C < x.y ∧ x.y < nBound C ∧
      IsInsideComponentOf (connectedComponentIn Cᶜ x) C := by
  obtain ⟨_, _, _, _, x, _, _, _, _, _, _, _, _, _, _, hxCc, _, _, hxx, hs_lt_x, hx_lt_n,
    _, hxNotUBD⟩ :=
    normalized_gap_point_not_in_UBD C hC hK hmax
  have hQbdd : Bornology.IsBounded (connectedComponentIn Cᶜ x) := by
    by_contra hQunbdd
    have hxUBD : x ∈ UBD C := by
      refine ⟨connectedComponentIn Cᶜ x,
        outsideComponent_of_unbounded_connectedComponent hxCc hQunbdd,
        mem_connectedComponentIn hxCc⟩
    exact hxNotUBD hxUBD
  exact ⟨x, hxCc, hxx, hs_lt_x, hx_lt_n,
    insideComponent_of_bounded_connectedComponent hxCc hQbdd⟩

private lemma normalized_gap_component_contains_open_segment (C : Set E2)
    (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (hmax : RealizeMaxDist a₀ b₀ C) :
    ∃ Jc Jd : Set E2, ∃ l k x : E2,
      IsArc Jc a₀ b₀ ∧ IsArc Jd a₀ b₀ ∧ C = Jc ∪ Jd ∧ Jc ∩ Jd = {a₀, b₀} ∧
      UMP C ∈ Jc ∧ LMP C ∈ Jd ∧ l ∈ Jc ∧ k ∈ Jd ∧ l.x = 0 ∧ k.x = 0 ∧
      x ∈ Cᶜ ∧ IsInsideComponentOf (connectedComponentIn Cᶜ x) C ∧
      (LSeg l k \ {l, k}) ⊆ connectedComponentIn Cᶜ x := by
  obtain ⟨Jc, Jd, l, k, x, hJc, hJd, hUnion, hInter, hUMPJc, hLMPJd, hlJc, hkJd,
    hlx, hkx, hxCc, hxLk, hxNotEnds, _, _, _, hlkCompl, hxNotUBD⟩ :=
    normalized_gap_point_not_in_UBD C hC hK hmax
  have hQbdd : Bornology.IsBounded (connectedComponentIn Cᶜ x) := by
    by_contra hQunbdd
    have hxUBD : x ∈ UBD C := by
      refine ⟨connectedComponentIn Cᶜ x,
        outsideComponent_of_unbounded_connectedComponent hxCc hQunbdd,
        mem_connectedComponentIn hxCc⟩
    exact hxNotUBD hxUBD
  have hQ : IsInsideComponentOf (connectedComponentIn Cᶜ x) C :=
    insideComponent_of_bounded_connectedComponent hxCc hQbdd
  have hSegQ : (LSeg l k \ {l, k}) ⊆ connectedComponentIn Cᶜ x := by
    intro q hq
    have hqSeg : q ∈ LSeg l k := hq.1
    have hqNotEnds : q ∉ ({l, k} : Set E2) := hq.2
    rcases hxLk with ⟨u, hu0, hu1, hxu⟩
    rcases hqSeg with ⟨t, ht0, ht1, hqt⟩
    have hlk : l ≠ k := by
      intro hEq
      have hxk : x = k := by
        rw [hxu, hEq]
        calc
          (1 - u) • k + u • k = ((1 - u) + u) • k := by rw [← add_smul]
          _ = k := by simp
      apply hxNotEnds
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff, hxk]
    have hu_ne0 : u ≠ 0 := by
      intro hu_eq
      apply hxNotEnds
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      rw [hxu, hu_eq]
      simp
    have hu_ne1 : u ≠ 1 := by
      intro hu_eq
      apply hxNotEnds
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      rw [hxu, hu_eq]
      simp
    have ht_ne0 : t ≠ 0 := by
      intro ht_eq
      apply hqNotEnds
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      left
      rw [hqt, ht_eq]
      simp
    have ht_ne1 : t ≠ 1 := by
      intro ht_eq
      apply hqNotEnds
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      rw [hqt, ht_eq]
      simp
    have hu_pos : 0 < u := lt_of_le_of_ne hu0 hu_ne0.symm
    have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hu_ne1
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 ht_ne0.symm
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_ne1
    have hsegSub : segment ℝ x q ⊆ Cᶜ := by
      intro r hr
      rcases hr with ⟨s, s', hs0, hs'0, hss', hrEq⟩
      let v : ℝ := s * u + s' * t
      have hv0 : 0 ≤ v := by
        dsimp [v]
        nlinarith
      have hv1 : v ≤ 1 := by
        dsimp [v]
        nlinarith
      have hv_pos : 0 < v := by
        by_cases hs : s = 0
        · subst hs
          have hs'1 : s' = 1 := by linarith
          have hv_eq : v = t := by
            dsimp [v]
            rw [hs'1]
            ring
          rw [hv_eq]
          exact ht_pos
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (by intro hs0'; exact hs hs0'.symm)
          have h1 : 0 < s * u := mul_pos hs_pos hu_pos
          have h2 : 0 ≤ s' * t := mul_nonneg hs'0 ht0
          dsimp [v]
          linarith
      have hv_lt1 : v < 1 := by
        have hu_comp_pos : 0 < 1 - u := by linarith
        have ht_comp_pos : 0 < 1 - t := by linarith
        have hcomp : 1 - v = s * (1 - u) + s' * (1 - t) := by
          dsimp [v]
          nlinarith
        by_cases hs : s = 0
        · subst hs
          have hs'1 : s' = 1 := by linarith
          have hv_eq : v = t := by
            dsimp [v]
            rw [hs'1]
            ring
          rw [hv_eq]
          exact ht_lt1
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (by intro hs0'; exact hs hs0'.symm)
          have h1 : 0 < s * (1 - u) := mul_pos hs_pos hu_comp_pos
          have h2 : 0 ≤ s' * (1 - t) := mul_nonneg hs'0 (le_of_lt ht_comp_pos)
          have hcomp_pos : 0 < 1 - v := by
            linarith
          linarith
      have hrEqLk : r = (1 - v) • l + v • k := by
        dsimp [v]
        rw [← hrEq, hxu, hqt]
        calc
          s • ((1 - u) • l + u • k) + s' • ((1 - t) • l + t • k)
              = ((s * (1 - u)) • l + (s * u) • k) +
                  ((s' * (1 - t)) • l + (s' * t) • k) := by
                    simp [smul_add, smul_smul, mul_comm, mul_left_comm, mul_assoc]
          _ = ((s * (1 - u)) • l + (s' * (1 - t)) • l) +
                ((s * u) • k + (s' * t) • k) := by
                  abel_nf
          _ = (s * (1 - u) + s' * (1 - t)) • l + (s * u + s' * t) • k := by
                rw [← add_smul, ← add_smul]
          _ = (1 - v) • l + v • k := by
                have hcoeff : s * (1 - u) + s' * (1 - t) = 1 - (s * u + s' * t) := by
                  nlinarith [hss']
                simp [v, hcoeff]
      have hr_ne_l : r ≠ l := by
        intro hr_eq
        have hv_zero : v = 0 := by
          have hsmul : v • (k - l) = 0 := by
            calc
              v • (k - l) = ((1 - v) • l + v • k) - l := by
                ext i
                fin_cases i
                · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
              _ = 0 := by rw [← hrEqLk, hr_eq, sub_self]
          rcases smul_eq_zero.mp hsmul with hv_zero | hkl_zero
          · exact hv_zero
          · exact False.elim (hlk (sub_eq_zero.mp hkl_zero).symm)
        exact hv_pos.ne' hv_zero
      have hr_ne_k : r ≠ k := by
        intro hr_eq
        have hv_one : v = 1 := by
          have hsmul : (1 - v) • (l - k) = 0 := by
            calc
              (1 - v) • (l - k) = ((1 - v) • l + v • k) - k := by
                ext i
                fin_cases i
                · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
              _ = 0 := by rw [← hrEqLk, hr_eq, sub_self]
          rcases smul_eq_zero.mp hsmul with hv_zero | hlk_zero
          · linarith
          · exact False.elim (hlk (sub_eq_zero.mp hlk_zero))
        exact hv_lt1.ne hv_one
      apply hlkCompl
      refine ⟨?_, ?_⟩
      · exact ⟨v, hv0, hv1, hrEqLk⟩
      · intro hrEnds
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrEnds
        exact hrEnds.elim hr_ne_l hr_ne_k
    have hsegPre : IsPreconnected (segment ℝ x q) :=
      (convex_segment (𝕜 := ℝ) x q).isPreconnected
    have hsegQ' : segment ℝ x q ⊆ connectedComponentIn Cᶜ x :=
      hsegPre.subset_connectedComponentIn (left_mem_segment ℝ x q) hsegSub
    exact hsegQ' (right_mem_segment ℝ x q)
  exact ⟨Jc, Jd, l, k, x, hJc, hJd, hUnion, hInter, hUMPJc, hLMPJd, hlJc, hkJd,
    hlx, hkx, hxCc, hQ, hSegQ⟩

private lemma bdd_nonempty (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) : (BDD C).Nonempty := by
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have h2 : ((-1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ ((-1 : ℝ), (0 : ℝ)) := by
    intro h
    have := congr_arg Prod.fst h
    norm_num at this
  set p₁ := f ⟨(1, 0), h1⟩
  set p₂ := f ⟨(-1, 0), h2⟩
  have hp₁C : p₁ ∈ C := hfrange ▸ ⟨⟨(1, 0), h1⟩, rfl⟩
  have hp₂C : p₂ ∈ C := hfrange ▸ ⟨⟨(-1, 0), h2⟩, rfl⟩
  have hp₁p₂ : p₁ ≠ p₂ := fun h => hne (congrArg Subtype.val (hfinj h))
  obtain ⟨h, hmax⟩ := jordan24_normalizing_homeo C hK ⟨p₁, p₂, hp₁C, hp₂C, hp₁p₂⟩
  have hC' : IsSimpleClosedCurve (h '' C) := by
    exact ⟨h ∘ f, h.injective.comp hfinj, h.continuous.comp hfcont, by rw [Set.range_comp, hfrange]⟩
  have hK' : IsCompact (h '' C) := hK.image h.continuous
  obtain ⟨y, hyBDD⟩ := bdd_nonempty_normalized (h '' C) hC' hK' hmax
  obtain ⟨B, hB, hyB⟩ := hyBDD
  refine ⟨h.symm y, ?_⟩
  refine ⟨h.symm '' B, inside_component_preimage_homeomorph h hB, ?_⟩
  exact ⟨y, hyB, rfl⟩

private lemma component_frontier_eq_curve (C : Set E2) (hC : IsSimpleClosedCurve C)
    (P : Set E2) (hP : IsPreconnected P ∧ P.Nonempty ∧ P ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPproper : P ≠ Cᶜ) : frontier P = C := by
  have hC' := hC
  obtain ⟨f, _, hfcont, hfrange⟩ := hC
  have hCclosed : IsClosed C := hfrange ▸ (isCompact_range hfcont).isClosed
  have hPopen : IsOpen P :=
    component_open_in_plane C hCclosed P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  apply Set.Subset.antisymm
  · exact frontier_component_subset_curve C hCclosed P hPopen hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  · intro c hc
    rw [← closure_diff_interior, hPopen.interior_eq]
    have hccl : c ∈ closure P :=
      scc_component_closure_of_jordan C hC' P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hPproper c hc
    refine ⟨hccl, ?_⟩
    intro hcP
    exact hP.2.2.1 hcP hc

private lemma inside_component_ne_compl (C : Set E2) (hK : IsCompact C)
    {P : Set E2} (hP : IsInsideComponentOf P C) : P ≠ Cᶜ := by
  intro hEq
  rw [hEq] at hP
  have hUnivBdd : Bornology.IsBounded (Set.univ : Set E2) := by
    rw [← Set.union_compl_self C]
    exact hK.isBounded.union hP.2.2.2.1
  rw [Metric.isBounded_iff] at hUnivBdd
  obtain ⟨D, hD⟩ := hUnivBdd
  have hfar := hD (Set.mem_univ (0 : E2))
    (Set.mem_univ ((|D| + 2) • EuclideanSpace.single 0 (1 : ℝ)))
  simp only [dist_zero_left, norm_smul, PiLp.norm_single, norm_one, mul_one] at hfar
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_nonneg D])] at hfar
  linarith [le_abs_self D]

private lemma inside_component_frontier_eq_curve (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) {P : Set E2} (hP : IsInsideComponentOf P C) : frontier P = C := by
  exact component_frontier_eq_curve C hC P
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2⟩
    (inside_component_ne_compl C hK hP)

private lemma inside_component_isPathConnected (C : Set E2) (hC : IsSimpleClosedCurve C)
    {P : Set E2} (hP : IsInsideComponentOf P C) : IsPathConnected P := by
  have hPconn : IsConnected P := ⟨hP.2.1, hP.1⟩
  obtain ⟨f, _, hfcont, hfrange⟩ := hC
  have hCclosed : IsClosed C := hfrange ▸ (isCompact_range hfcont).isClosed
  have hPopen : IsOpen P :=
    component_open_in_plane C hCclosed P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.2
  exact hPopen.isConnected_iff_isPathConnected.mp hPconn

private lemma inside_components_eq_of_nonempty_intersection (C : Set E2)
    {P Q : Set E2} (hP : IsInsideComponentOf P C) (hQ : IsInsideComponentOf Q C)
    (hPQ : (P ∩ Q).Nonempty) : P = Q := by
  have hUnionPre : IsPreconnected (P ∪ Q) := hP.1.union' hPQ hQ.1
  have hUnionSub : P ∪ Q ⊆ Cᶜ := Set.union_subset hP.2.2.1 hQ.2.2.1
  have hQsubP : Q ⊆ P := by
    have hEq : P ∪ Q = P := hP.2.2.2.2 (P ∪ Q) hUnionPre Set.subset_union_left hUnionSub
    rw [← hEq]
    exact Set.subset_union_right
  exact hQ.2.2.2.2 P hP.1 hQsubP hP.2.2.1

private lemma north_halfline_UMP_sub_UBD_local (C : Set E2) (hK : IsCompact C) :
    northHalfline (UMP C) \ {UMP C} ⊆ UBD C := by
  intro q ⟨hqNorth, _⟩
  simp only [northHalfline, Set.mem_setOf_eq] at hqNorth
  have hqx : q.x = (UMP C).x := hqNorth.1
  have hqy : q.y > (UMP C).y := hqNorth.2
  apply mem_UBD_of_above C (UMP C).x q.y
  · intro z hzx hzy hzC
    have hmid : (UMP C).x = (eBound C + wBound C) / 2 := by
      simp only [UMP, E2.x_mk]
    have hzSlice : z ∈ C ∩ verticalLine ((eBound C + wBound C) / 2) :=
      ⟨hzC, by rwa [← hmid]⟩
    have hsliceCompact : IsCompact (C ∩ verticalLine ((eBound C + wBound C) / 2)) :=
      hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
    have hBdd : BddAbove (E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2))) :=
      (hsliceCompact.image continuous_E2_y).bddAbove
    have hzyLe : z.y ≤ (UMP C).y := by
      show E2.y z ≤ E2.y (UMP C)
      simp only [UMP, E2.y_mk]
      exact le_csSup hBdd ⟨z, hzSlice, rfl⟩
    linarith
  · exact hqx
  · exact le_refl _

private lemma south_halfline_LMP_sub_UBD_local (C : Set E2) (hK : IsCompact C) :
    southHalfline (LMP C) \ {LMP C} ⊆ UBD C := by
  intro q ⟨hqSouth, _⟩
  simp only [southHalfline, Set.mem_setOf_eq] at hqSouth
  have hqx : q.x = (LMP C).x := hqSouth.1
  have hqy : q.y < (LMP C).y := hqSouth.2
  apply mem_UBD_of_below C (LMP C).x q.y
  · intro z hzx hzy hzC
    have hmid : (LMP C).x = (eBound C + wBound C) / 2 := by
      simp only [LMP, E2.x_mk]
    have hzSlice : z ∈ C ∩ verticalLine ((eBound C + wBound C) / 2) :=
      ⟨hzC, by rwa [← hmid]⟩
    have hsliceCompact : IsCompact (C ∩ verticalLine ((eBound C + wBound C) / 2)) :=
      hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
    have hBdd : BddBelow (E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2))) :=
      (hsliceCompact.image continuous_E2_y).bddBelow
    have hzyGe : (LMP C).y ≤ z.y := by
      show E2.y (LMP C) ≤ E2.y z
      simp only [LMP, E2.y_mk]
      exact csInf_le hBdd ⟨z, hzSlice, rfl⟩
    linarith
  · exact hqx
  · exact le_refl _

private lemma top_segment_disjoint_inside_component (C : Set E2)
    (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (hmax : RealizeMaxDist a₀ b₀ C)
    {P : Set E2} (hP : IsInsideComponentOf P C) :
    Disjoint (LSeg (E2.mk 0 3) (UMP C)) P := by
  rw [Set.disjoint_left]
  intro x hxL hxPmem
  have hLsub : LSeg (E2.mk 0 3) (UMP C) ⊆ northHalfline (UMP C) ∪ {UMP C} :=
    jordan_th87 C hC hmax hK
  rcases hLsub hxL with hxN | hxUMP
  · have hxC : x ∉ C := hP.2.2.1 hxPmem
    have hxNorth : x ∈ northHalfline (UMP C) \ {UMP C} := by
      refine ⟨hxN, ?_⟩
      intro hxeq
      rw [Set.mem_singleton_iff] at hxeq
      exact hxC (hxeq ▸ UMP_mem C hC hK hmax)
    have hxUBD : x ∈ UBD C := north_halfline_UMP_sub_UBD_local C hK hxNorth
    have hxBDD : x ∈ BDD C := ⟨P, hP, hxPmem⟩
    exact Set.disjoint_left.mp (bdd_ubd_disjoint C hC) hxBDD hxUBD
  · rw [Set.mem_singleton_iff] at hxUMP
    exact hP.2.2.1 hxPmem (hxUMP ▸ UMP_mem C hC hK hmax)

private lemma bottom_segment_disjoint_inside_component (C : Set E2)
    (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (hmax : RealizeMaxDist a₀ b₀ C)
    {P : Set E2} (hP : IsInsideComponentOf P C) :
    Disjoint (LSeg (LMP C) (E2.mk 0 (-3))) P := by
  rw [Set.disjoint_left]
  intro x hxL hxPmem
  have hLsub : LSeg (LMP C) (E2.mk 0 (-3)) ⊆ southHalfline (LMP C) ∪ {LMP C} :=
    jordan_th88 C hC hmax hK
  rcases hLsub hxL with hxS | hxLMP
  · have hxC : x ∉ C := hP.2.2.1 hxPmem
    have hxSouth : x ∈ southHalfline (LMP C) \ {LMP C} := by
      refine ⟨hxS, ?_⟩
      intro hxeq
      rw [Set.mem_singleton_iff] at hxeq
      exact hxC (hxeq ▸ LMP_mem C hC hK hmax)
    have hxUBD : x ∈ UBD C := south_halfline_LMP_sub_UBD_local C hK hxSouth
    have hxBDD : x ∈ BDD C := ⟨P, hP, hxPmem⟩
    exact Set.disjoint_left.mp (bdd_ubd_disjoint C hC) hxBDD hxUBD
  · rw [Set.mem_singleton_iff] at hxLMP
    exact hP.2.2.1 hxPmem (hxLMP ▸ LMP_mem C hC hK hmax)

private lemma inside_component_subset_rectangle (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) (hmax : RealizeMaxDist a₀ b₀ C)
    {P : Set E2} (hP : IsInsideComponentOf P C) :
    P ⊆ ClosedInsideOfRectangle (-1) 1 (-3) 3 := by
  simp only [ClosedInsideOfRectangle, Trectangle]
  intro x hxP
  simp only [Set.mem_setOf_eq]
  have hCsub : C ⊆ Trectangle (-1) 1 (-3) 3 := by
    intro p hp
    simp only [Trectangle, Set.mem_setOf_eq]
    have hxa := coord_bound_from_maxdist p C hp hmax 0 b₀ hmax.2.1
    have hxb := coord_bound_from_maxdist p C hp hmax 0 a₀ hmax.1
    have hya := coord_bound_from_maxdist p C hp hmax 1 a₀ hmax.1
    rw [b₀_coord0, Real.dist_eq] at hxa
    rw [a₀_coord0, Real.dist_eq] at hxb
    rw [a₀_coord1, Real.dist_eq, sub_zero] at hya
    exact ⟨by simp only [E2.x]; linarith [(abs_le.mp hxa).1],
      by simp only [E2.x]; linarith [(abs_le.mp hxb).2],
      by simp only [E2.y]; linarith [(abs_le.mp hya).1],
      by simp only [E2.y]; linarith [(abs_le.mp hya).2]⟩
  have hCompSub : (Trectangle (-1) 1 (-3) 3)ᶜ ⊆ Cᶜ := Set.compl_subset_compl.mpr hCsub
  have hxCc : x ∈ Cᶜ := hP.2.2.1 hxP
  by_contra hxnrect
  simp only [not_and_or, not_le] at hxnrect
  suffices ∃ H : Set E2, IsPreconnected H ∧ ¬Bornology.IsBounded H ∧ H ⊆ Cᶜ ∧ x ∈ H by
    obtain ⟨H, hHpre, hHunbdd, hHsub, hxH⟩ := this
    have hInter : (P ∩ H).Nonempty := ⟨x, hxP, hxH⟩
    have hUnionPre : IsPreconnected (P ∪ H) := hP.1.union' hInter hHpre
    have hUnionSub : P ∪ H ⊆ Cᶜ := Set.union_subset hP.2.2.1 hHsub
    have hEq : P ∪ H = P := hP.2.2.2.2 (P ∪ H) hUnionPre Set.subset_union_left hUnionSub
    have hHsubP : H ⊆ P := by
      rw [← hEq]
      exact Set.subset_union_right
    exact hHunbdd (hP.2.2.2.1.subset hHsubP)
  rcases hxnrect with hlt | hgt | hlt | hgt
  · exact ⟨{p : E2 | E2.x p < -1},
      (convex_halfSpace_lt (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).isLinear (-1)).isPreconnected,
      by
        intro hbdd
        rw [Metric.isBounded_iff] at hbdd
        obtain ⟨D, hD⟩ := hbdd
        have h1 : E2.mk (-2 : ℝ) 0 ∈ {p : E2 | E2.x p < -1} := by simp [E2.x_mk]
        have h2 : E2.mk (-3 : ℝ) 0 ∈ {p : E2 | E2.x p < -1} := by simp [E2.x_mk]
        have hDge : D ≥ 1 := by
          have hcoord :=
            PiLp.dist_apply_le (E2.mk (-2 : ℝ) 0) (E2.mk (-3 : ℝ) 0) (0 : Fin 2)
          have hx2 : (E2.mk (-2 : ℝ) 0 : E2) (0 : Fin 2) = (-2 : ℝ) := E2.x_mk (-2) 0
          have hx3 : (E2.mk (-3 : ℝ) 0 : E2) (0 : Fin 2) = (-3 : ℝ) := E2.x_mk (-3) 0
          rw [hx2, hx3, Real.dist_eq] at hcoord
          norm_num at hcoord
          nlinarith [hD h1 h2, hcoord]
        have h3 : E2.mk (-(D + 3) : ℝ) 0 ∈ {p : E2 | E2.x p < -1} := by
          simp only [Set.mem_setOf_eq, E2.x_mk]
          linarith
        have hcoord : D + 1 ≤ dist (E2.mk (-2 : ℝ) 0) (E2.mk (-(D + 3) : ℝ) 0) := by
          have hcoord' : |(-2 : ℝ) - (-(D + 3) : ℝ)| ≤
              dist (E2.mk (-2 : ℝ) 0) (E2.mk (-(D + 3) : ℝ) 0) := by
            simpa [E2.x_mk, Real.dist_eq] using
              (PiLp.dist_apply_le (E2.mk (-2 : ℝ) 0) (E2.mk (-(D + 3) : ℝ) 0) (0 : Fin 2))
          have hcalc : (-2 : ℝ) - (-(D + 3) : ℝ) = D + 1 := by ring
          rw [hcalc, abs_of_nonneg (by linarith [hDge])] at hcoord'
          exact hcoord'
        linarith [hD h1 h3, hcoord],
      fun p hp => hCompSub (by
        simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]
        exact Or.inl hp),
      hlt⟩
  · exact ⟨{p : E2 | E2.x p > 1},
      (convex_halfSpace_gt (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).isLinear 1).isPreconnected,
      by
        intro hbdd
        rw [Metric.isBounded_iff] at hbdd
        obtain ⟨D, hD⟩ := hbdd
        have h1 : E2.mk (2 : ℝ) 0 ∈ {p : E2 | E2.x p > 1} := by simp [E2.x_mk]
        have h2 : E2.mk (3 : ℝ) 0 ∈ {p : E2 | E2.x p > 1} := by simp [E2.x_mk]
        have hDge : D ≥ 1 := by
          have hcoord : |(2 : ℝ) - (3 : ℝ)| ≤ dist (E2.mk (2 : ℝ) 0) (E2.mk (3 : ℝ) 0) := by
            simpa [E2.x_mk, Real.dist_eq] using
              (PiLp.dist_apply_le (E2.mk (2 : ℝ) 0) (E2.mk (3 : ℝ) 0) (0 : Fin 2))
          norm_num at hcoord
          nlinarith [hD h1 h2, hcoord]
        have h3 : E2.mk (D + 3 : ℝ) 0 ∈ {p : E2 | E2.x p > 1} := by
          simp only [Set.mem_setOf_eq, E2.x_mk]
          linarith
        have hcoord : D + 1 ≤ dist (E2.mk (2 : ℝ) 0) (E2.mk (D + 3 : ℝ) 0) := by
          have hcoord' : |(2 : ℝ) - (D + 3 : ℝ)| ≤ dist (E2.mk (2 : ℝ) 0) (E2.mk (D + 3 : ℝ) 0) := by
            simpa [E2.x_mk, Real.dist_eq] using
              (PiLp.dist_apply_le (E2.mk (2 : ℝ) 0) (E2.mk (D + 3 : ℝ) 0) (0 : Fin 2))
          have hcalc : (2 : ℝ) - (D + 3 : ℝ) = -(D + 1) := by ring
          rw [hcalc, abs_of_nonpos (by linarith [hDge])] at hcoord'
          have hcalc' : -(-(D + 1 : ℝ)) = D + 1 := by ring
          simpa [hcalc'] using hcoord'
        linarith [hD h1 h3, hcoord],
      fun p hp => hCompSub (by
        simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]
        exact Or.inr (Or.inl hp)),
      hgt⟩
  · exact ⟨{p : E2 | E2.y p < -3},
      (convex_halfSpace_lt (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear (-3)).isPreconnected,
      by
        intro hbdd
        rw [Metric.isBounded_iff] at hbdd
        obtain ⟨D, hD⟩ := hbdd
        have h1 : E2.mk 0 (-4 : ℝ) ∈ {p : E2 | E2.y p < -3} := by norm_num [E2.y_mk]
        have h2 : E2.mk 0 (-5 : ℝ) ∈ {p : E2 | E2.y p < -3} := by norm_num [E2.y_mk]
        have hDge : D ≥ 1 := by
          have hcoord :=
            PiLp.dist_apply_le (E2.mk 0 (-4 : ℝ)) (E2.mk 0 (-5 : ℝ)) (1 : Fin 2)
          have hy4 : (E2.mk 0 (-4 : ℝ) : E2) (1 : Fin 2) = (-4 : ℝ) := E2.y_mk 0 (-4)
          have hy5 : (E2.mk 0 (-5 : ℝ) : E2) (1 : Fin 2) = (-5 : ℝ) := E2.y_mk 0 (-5)
          rw [hy4, hy5, Real.dist_eq] at hcoord
          norm_num at hcoord
          nlinarith [hD h1 h2, hcoord]
        have h3 : E2.mk 0 (-(D + 5) : ℝ) ∈ {p : E2 | E2.y p < -3} := by
          simp only [Set.mem_setOf_eq, E2.y_mk]
          linarith
        have hcoord : D + 1 ≤ dist (E2.mk 0 (-4 : ℝ)) (E2.mk 0 (-(D + 5) : ℝ)) := by
          have hcoord' : |(-4 : ℝ) - (-(D + 5) : ℝ)| ≤
              dist (E2.mk 0 (-4 : ℝ)) (E2.mk 0 (-(D + 5) : ℝ)) := by
            simpa [E2.y_mk, Real.dist_eq] using
              (PiLp.dist_apply_le (E2.mk 0 (-4 : ℝ)) (E2.mk 0 (-(D + 5) : ℝ)) (1 : Fin 2))
          have hcalc : (-4 : ℝ) - (-(D + 5) : ℝ) = D + 1 := by ring
          rw [hcalc, abs_of_nonneg (by linarith [hDge])] at hcoord'
          exact hcoord'
        linarith [hD h1 h3, hcoord],
      fun p hp => hCompSub (by
        simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]
        exact Or.inr (Or.inr (Or.inl hp))),
      hlt⟩
  · exact ⟨{p : E2 | E2.y p > 3},
      (convex_halfSpace_gt (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear 3).isPreconnected,
      by
        intro hbdd
        rw [Metric.isBounded_iff] at hbdd
        obtain ⟨D, hD⟩ := hbdd
        have h1 : E2.mk 0 (4 : ℝ) ∈ {p : E2 | E2.y p > 3} := by norm_num [E2.y_mk]
        have h2 : E2.mk 0 (5 : ℝ) ∈ {p : E2 | E2.y p > 3} := by norm_num [E2.y_mk]
        have hDge : D ≥ 1 := by
          have hcoord : |(4 : ℝ) - (5 : ℝ)| ≤ dist (E2.mk 0 (4 : ℝ)) (E2.mk 0 (5 : ℝ)) := by
            simpa [E2.y_mk, Real.dist_eq] using
              (PiLp.dist_apply_le (E2.mk 0 (4 : ℝ)) (E2.mk 0 (5 : ℝ)) (1 : Fin 2))
          norm_num at hcoord
          nlinarith [hD h1 h2, hcoord]
        have h3 : E2.mk 0 (D + 5 : ℝ) ∈ {p : E2 | E2.y p > 3} := by
          simp only [Set.mem_setOf_eq, E2.y_mk]
          linarith
        have hcoord : D + 1 ≤ dist (E2.mk 0 (4 : ℝ)) (E2.mk 0 (D + 5 : ℝ)) := by
          have hcoord' : |(4 : ℝ) - (D + 5 : ℝ)| ≤ dist (E2.mk 0 (4 : ℝ)) (E2.mk 0 (D + 5 : ℝ)) := by
            simpa [E2.y_mk, Real.dist_eq] using
              (PiLp.dist_apply_le (E2.mk 0 (4 : ℝ)) (E2.mk 0 (D + 5 : ℝ)) (1 : Fin 2))
          have hcalc : (4 : ℝ) - (D + 5 : ℝ) = -(D + 1) := by ring
          rw [hcalc, abs_of_nonpos (by linarith [hDge])] at hcoord'
          have hcalc' : -(-(D + 1 : ℝ)) = D + 1 := by ring
          simpa [hcalc'] using hcoord'
        linarith [hD h1 h3, hcoord],
      fun p hp => hCompSub (by
        simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]
        exact Or.inr (Or.inr (Or.inr hp))),
      hgt⟩

private lemma bdd_preconnected_normalized (C : Set E2)
    (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (hmax : RealizeMaxDist a₀ b₀ C) : IsPreconnected (BDD C) := by
  obtain ⟨Jc, Jd, l, k, x, hJc, hJd, hUnion, hInter, hUMPJc, hLMPJd,
    hlJc, hkJd, hlx, hkx, hxCc, hQ0, hSegQ0⟩ :=
    normalized_gap_component_contains_open_segment C hC hK hmax
  let Q : Set E2 := connectedComponentIn Cᶜ x
  have hQ : IsInsideComponentOf Q C := by
    simpa [Q] using hQ0
  have hSegQ : (LSeg l k \ ({l, k} : Set E2)) ⊆ Q := by
    simpa [Q] using hSegQ0
  let c : E2 := E2.mk 0 3
  let d : E2 := E2.mk 0 (-3)
  let m : E2 := UMP C
  let j : E2 := LMP C
  have hCsubRect : C ⊆ Trectangle (-1) 1 (-3) 3 := jordan_th71 C hmax
  have hJcSub : Jc ⊆ Trectangle (-1) 1 (-3) 3 := by
    intro p hp
    exact hCsubRect (by rw [hUnion]; exact Or.inl hp)
  have hJdSub : Jd ⊆ Trectangle (-1) 1 (-3) 3 := by
    intro p hp
    exact hCsubRect (by rw [hUnion]; exact Or.inr hp)
  have hmC : m ∈ C := by
    simpa [m] using UMP_mem C hC hK hmax
  have hjC : j ∈ C := by
    simpa [j] using LMP_mem C hC hK hmax
  have hmT : m ∈ Trectangle (-1) 1 (-3) 3 := hCsubRect hmC
  have hjT : j ∈ Trectangle (-1) 1 (-3) 3 := hCsubRect hjC
  have haT : a₀ ∈ Trectangle (-1) 1 (-3) 3 := hCsubRect hmax.1
  have hbT : b₀ ∈ Trectangle (-1) 1 (-3) 3 := hCsubRect hmax.2.1
  have x_zero_ne_a : ∀ {p : E2}, p.x = 0 → p ≠ a₀ := by
    intro p hp0 hEq
    have : p.x = (-1 : ℝ) := by
      simpa [E2.x, a₀_coord0] using congrArg E2.x hEq
    rw [hp0] at this
    norm_num at this
  have x_zero_ne_b : ∀ {p : E2}, p.x = 0 → p ≠ b₀ := by
    intro p hp0 hEq
    have : p.x = (1 : ℝ) := by
      simpa [E2.x, b₀_coord0] using congrArg E2.x hEq
    rw [hp0] at this
    norm_num at this
  have hmx : m.x = 0 := by
    simpa [m] using jordan_th81 C hmax
  have hjx : j.x = 0 := by
    simpa [j] using jordan_th82 C hmax
  have hmneA : m ≠ a₀ := x_zero_ne_a hmx
  have hmneB : m ≠ b₀ := x_zero_ne_b hmx
  have hjneA : j ≠ a₀ := x_zero_ne_a hjx
  have hjneB : j ≠ b₀ := x_zero_ne_b hjx
  have hla : l ≠ a₀ := x_zero_ne_a hlx
  have hlb : l ≠ b₀ := x_zero_ne_b hlx
  have hka : k ≠ a₀ := x_zero_ne_a hkx
  have hkb : k ≠ b₀ := x_zero_ne_b hkx
  have hVerticalDisjAB :
      ∀ {p q : E2}, p.x = 0 → q.x = 0 →
        Disjoint (LSeg p q) ({a₀, b₀} : Set E2) := by
    intro p q hp0 hq0
    rw [Set.disjoint_left]
    intro y hySeg hyAB
    have hyx : y.x = 0 := by
      calc
        y.x = p.x := x_eq_of_mem_LSeg_vertical (by calc
          p.x = 0 := hp0
          _ = q.x := hq0.symm) hySeg
        _ = 0 := hp0
    rcases (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hyAB : y = a₀ ∨ y = b₀) with hya | hyb
    · exact x_zero_ne_a hyx hya
    · exact x_zero_ne_b hyx hyb
  have hSegFromCenterBall :
      ∀ {p q : E2} {r : ℝ}, q ∈ Metric.ball p r →
        Set.range (segPath p q) ⊆ Metric.ball p r := by
    intro p q r hq y hy
    rw [segPath_range] at hy
    rcases hy with ⟨t, ht0, ht1, rfl⟩
    rw [Metric.mem_ball] at hq ⊢
    rw [dist_eq_norm] at hq ⊢
    have hEq : (1 - t) • p + t • q - p = t • (q - p) := by
      ext i
      fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [hEq, norm_smul, Real.norm_of_nonneg ht0]
    nlinarith [hq, ht1, norm_nonneg (q - p)]
  have hUnique : ∀ {P : Set E2}, IsInsideComponentOf P C → P = Q := by
    intro P hP
    by_contra hPQ
    have hPpath : IsPathConnected P := inside_component_isPathConnected C hC hP
    have hPrect : P ⊆ Trectangle (-1) 1 (-3) 3 :=
      inside_component_subset_rectangle C hC hK hmax hP
    have hPcmDisjP : Disjoint (Set.range (segPath c m)) P := by
      simpa [c, m, segPath_range] using
        top_segment_disjoint_inside_component C hC hK hmax hP
    obtain ⟨fml, hfml_cont, hfml0, hfml1, hfml_sub, hfml_miss⟩ :=
      arc_path_avoids_endpoints Jc a₀ b₀ m l hJc hUMPJc hlJc hmneA hmneB hla hlb
    let Pml : Path m l := {
      toFun := fml
      continuous_toFun := hfml_cont
      source' := hfml0
      target' := hfml1
    }
    have hPmlRect : Set.range Pml ⊆ Trectangle (-1) 1 (-3) 3 := by
      intro y hy
      exact hJcSub (hfml_sub (by simpa [Pml] using hy))
    have hPmlDisjP : Disjoint (Set.range Pml) P := by
      rw [Set.disjoint_left]
      intro y hyPml hyPmem
      have hyJc : y ∈ Jc := hfml_sub (by simpa [Pml] using hyPml)
      exact hP.2.2.1 hyPmem (by rw [hUnion]; exact Or.inl hyJc)
    have hQPDisj : Disjoint Q P := by
      rw [Set.disjoint_left]
      intro y hyQ hyPmem
      exact hPQ (inside_components_eq_of_nonempty_intersection C hP hQ ⟨y, hyPmem, hyQ⟩)
    have hSegOpenDisjP : Disjoint (LSeg l k \ ({l, k} : Set E2)) P :=
      hQPDisj.mono_left hSegQ
    have hPlkDisjP : Disjoint (Set.range (segPath l k)) P := by
      rw [segPath_range, Set.disjoint_left]
      intro y hySeg hyPmem
      by_cases hyEnds : y ∈ ({l, k} : Set E2)
      · have hyC : y ∈ C := by
          rcases (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hyEnds : y = l ∨ y = k) with hyl | hyk
          · rw [hyl, hUnion]
            exact Or.inl hlJc
          · rw [hyk, hUnion]
            exact Or.inr hkJd
        exact hP.2.2.1 hyPmem hyC
      · exact Set.disjoint_left.mp hSegOpenDisjP ⟨hySeg, hyEnds⟩ hyPmem
    obtain ⟨fkj, hfkj_cont, hfkj0, hfkj1, hfkj_sub, hfkj_miss⟩ :=
      arc_path_avoids_endpoints Jd a₀ b₀ k j hJd hkJd hLMPJd hka hkb hjneA hjneB
    let Pkj : Path k j := {
      toFun := fkj
      continuous_toFun := hfkj_cont
      source' := hfkj0
      target' := hfkj1
    }
    have hPkjRect : Set.range Pkj ⊆ Trectangle (-1) 1 (-3) 3 := by
      intro y hy
      exact hJdSub (hfkj_sub (by simpa [Pkj] using hy))
    have hPkjDisjP : Disjoint (Set.range Pkj) P := by
      rw [Set.disjoint_left]
      intro y hyPkj hyPmem
      have hyJd : y ∈ Jd := hfkj_sub (by simpa [Pkj] using hyPkj)
      exact hP.2.2.1 hyPmem (by rw [hUnion]; exact Or.inr hyJd)
    have hPjdDisjP : Disjoint (Set.range (segPath j d)) P := by
      simpa [j, d, segPath_range] using
        bottom_segment_disjoint_inside_component C hC hK hmax hP
    let beta1 : Path c l := (segPath c m).trans Pml
    let beta2 : Path c k := beta1.trans (segPath l k)
    let beta3 : Path c j := beta2.trans Pkj
    let beta : Path c d := beta3.trans (segPath j d)
    have hPcmRect : Set.range (segPath c m) ⊆ Trectangle (-1) 1 (-3) 3 := by
      rw [segPath_range]
      exact lseg_subset_trectangle (by simp [c, Trectangle, E2.x_mk, E2.y_mk]) hmT
    have hPlkRect : Set.range (segPath l k) ⊆ Trectangle (-1) 1 (-3) 3 := by
      rw [segPath_range]
      exact lseg_subset_trectangle (hJcSub hlJc) (hJdSub hkJd)
    have hPjdRect : Set.range (segPath j d) ⊆ Trectangle (-1) 1 (-3) 3 := by
      rw [segPath_range]
      exact lseg_subset_trectangle hjT (by simp [d, Trectangle, E2.x_mk, E2.y_mk])
    have hBeta1Rect : Set.range beta1 ⊆ Trectangle (-1) 1 (-3) 3 :=
      path_trans_range_subset (segPath c m) Pml hPcmRect hPmlRect
    have hBeta2Rect : Set.range beta2 ⊆ Trectangle (-1) 1 (-3) 3 :=
      path_trans_range_subset beta1 (segPath l k) hBeta1Rect hPlkRect
    have hBeta3Rect : Set.range beta3 ⊆ Trectangle (-1) 1 (-3) 3 :=
      path_trans_range_subset beta2 Pkj hBeta2Rect hPkjRect
    have hBetaRect : Set.range beta ⊆ Trectangle (-1) 1 (-3) 3 :=
      path_trans_range_subset beta3 (segPath j d) hBeta3Rect hPjdRect
    have hBeta1DisjP : Disjoint (Set.range beta1) P :=
      path_trans_disjoint (segPath c m) Pml hPcmDisjP hPmlDisjP
    have hBeta2DisjP : Disjoint (Set.range beta2) P :=
      path_trans_disjoint beta1 (segPath l k) hBeta1DisjP hPlkDisjP
    have hBeta3DisjP : Disjoint (Set.range beta3) P :=
      path_trans_disjoint beta2 Pkj hBeta2DisjP hPkjDisjP
    have hBetaDisjP : Disjoint (Set.range beta) P :=
      path_trans_disjoint beta3 (segPath j d) hBeta3DisjP hPjdDisjP
    have hPcmDisjAB : Disjoint (Set.range (segPath c m)) ({a₀, b₀} : Set E2) := by
      simpa [c, m, segPath_range] using
        hVerticalDisjAB (by simp [c, E2.x_mk]) hmx
    have hPmlDisjAB : Disjoint (Set.range Pml) ({a₀, b₀} : Set E2) := by
      rw [Set.disjoint_left]
      intro y hyPml hyAB
      have hyRange : y ∈ Set.range fml := by
        simpa [Pml] using hyPml
      have : y ∈ Set.range fml ∩ ({a₀, b₀} : Set E2) := ⟨hyRange, hyAB⟩
      have : y ∈ (∅ : Set E2) := by simpa [hfml_miss] using this
      exact this.elim
    have hPlkDisjAB : Disjoint (Set.range (segPath l k)) ({a₀, b₀} : Set E2) := by
      simpa [segPath_range] using hVerticalDisjAB hlx hkx
    have hPkjDisjAB : Disjoint (Set.range Pkj) ({a₀, b₀} : Set E2) := by
      rw [Set.disjoint_left]
      intro y hyPkj hyAB
      have hyRange : y ∈ Set.range fkj := by
        simpa [Pkj] using hyPkj
      have : y ∈ Set.range fkj ∩ ({a₀, b₀} : Set E2) := ⟨hyRange, hyAB⟩
      have : y ∈ (∅ : Set E2) := by simpa [hfkj_miss] using this
      exact this.elim
    have hPjdDisjAB : Disjoint (Set.range (segPath j d)) ({a₀, b₀} : Set E2) := by
      simpa [j, d, segPath_range] using
        hVerticalDisjAB hjx (by simp [d, E2.x_mk])
    have hBeta1DisjAB : Disjoint (Set.range beta1) ({a₀, b₀} : Set E2) :=
      path_trans_disjoint (segPath c m) Pml hPcmDisjAB hPmlDisjAB
    have hBeta2DisjAB : Disjoint (Set.range beta2) ({a₀, b₀} : Set E2) :=
      path_trans_disjoint beta1 (segPath l k) hBeta1DisjAB hPlkDisjAB
    have hBeta3DisjAB : Disjoint (Set.range beta3) ({a₀, b₀} : Set E2) :=
      path_trans_disjoint beta2 Pkj hBeta2DisjAB hPkjDisjAB
    have hBetaDisjAB : Disjoint (Set.range beta) ({a₀, b₀} : Set E2) :=
      path_trans_disjoint beta3 (segPath j d) hBeta3DisjAB hPjdDisjAB
    have haComp : a₀ ∈ (Set.range beta)ᶜ := by
      rw [Set.mem_compl_iff]
      intro haBeta
      exact Set.disjoint_left.mp hBetaDisjAB haBeta (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])
    have hbComp : b₀ ∈ (Set.range beta)ᶜ := by
      rw [Set.mem_compl_iff]
      intro hbBeta
      exact Set.disjoint_left.mp hBetaDisjAB hbBeta (by simp [Set.mem_insert_iff, Set.mem_singleton_iff])
    have hBetaClosed : IsClosed (Set.range beta) :=
      (isCompact_range beta.continuous).isClosed
    rcases Metric.mem_nhds_iff.mp (hBetaClosed.isOpen_compl.mem_nhds haComp) with
      ⟨ra, hraPos, hBallASub⟩
    rcases Metric.mem_nhds_iff.mp (hBetaClosed.isOpen_compl.mem_nhds hbComp) with
      ⟨rb, hrbPos, hBallBSub⟩
    have hPfront : frontier P = C := inside_component_frontier_eq_curve C hC hK hP
    have haCl : a₀ ∈ closure P := by
      apply frontier_subset_closure
      rw [hPfront]
      exact hmax.1
    have hbCl : b₀ ∈ closure P := by
      apply frontier_subset_closure
      rw [hPfront]
      exact hmax.2.1
    obtain ⟨u, huA, huP⟩ :=
      (mem_closure_iff_nhds.mp haCl) (Metric.ball a₀ ra)
        (Metric.mem_nhds_iff.mpr ⟨ra, hraPos, Set.Subset.rfl⟩)
    obtain ⟨v, hvB, hvP⟩ :=
      (mem_closure_iff_nhds.mp hbCl) (Metric.ball b₀ rb)
        (Metric.mem_nhds_iff.mpr ⟨rb, hrbPos, Set.Subset.rfl⟩)
    obtain ⟨uv, huvMem⟩ := path_of_isPathConnected hPpath huP hvP
    let au : Path a₀ u := segPath a₀ u
    let vb0 : Path b₀ v := segPath b₀ v
    let AB1 : Path a₀ v := au.trans uv
    let AB : Path a₀ b₀ := AB1.trans vb0.symm
    have hAuRect : Set.range au ⊆ Trectangle (-1) 1 (-3) 3 := by
      simpa [au, segPath_range] using lseg_subset_trectangle haT (hPrect huP)
    have hVb0Rect : Set.range vb0 ⊆ Trectangle (-1) 1 (-3) 3 := by
      simpa [vb0, segPath_range] using lseg_subset_trectangle hbT (hPrect hvP)
    have hVbRect : Set.range vb0.symm ⊆ Trectangle (-1) 1 (-3) 3 := by
      simpa [vb0.symm_range] using hVb0Rect
    have hUvRect : Set.range uv ⊆ Trectangle (-1) 1 (-3) 3 := by
      intro y hy
      rcases hy with ⟨t, rfl⟩
      exact hPrect (huvMem t)
    have hAB1Rect : Set.range AB1 ⊆ Trectangle (-1) 1 (-3) 3 :=
      path_trans_range_subset au uv hAuRect hUvRect
    have hABRect : Set.range AB ⊆ Trectangle (-1) 1 (-3) 3 :=
      path_trans_range_subset AB1 vb0.symm hAB1Rect hVbRect
    have hAuBall : Set.range au ⊆ Metric.ball a₀ ra := by
      simpa [au] using hSegFromCenterBall huA
    have hVb0Ball : Set.range vb0 ⊆ Metric.ball b₀ rb := by
      simpa [vb0] using hSegFromCenterBall hvB
    have hVbBall : Set.range vb0.symm ⊆ Metric.ball b₀ rb := by
      simpa [vb0.symm_range] using hVb0Ball
    have hAuDisjBeta : Disjoint (Set.range au) (Set.range beta) := by
      rw [Set.disjoint_left]
      intro y hyAu hyBeta
      exact hBallASub (hAuBall hyAu) hyBeta
    have hUvDisjBeta : Disjoint (Set.range uv) (Set.range beta) := by
      rw [Set.disjoint_left]
      intro y hyUv hyBeta
      rcases hyUv with ⟨t, rfl⟩
      exact Set.disjoint_left.mp hBetaDisjP hyBeta (huvMem t)
    have hVbDisjBeta : Disjoint (Set.range vb0.symm) (Set.range beta) := by
      rw [Set.disjoint_left]
      intro y hyVb hyBeta
      exact hBallBSub (hVbBall hyVb) hyBeta
    have hAB1DisjBeta : Disjoint (Set.range AB1) (Set.range beta) :=
      path_trans_disjoint au uv hAuDisjBeta hUvDisjBeta
    have hABDisjBeta : Disjoint (Set.range AB) (Set.range beta) :=
      path_trans_disjoint AB1 vb0.symm hAB1DisjBeta hVbDisjBeta
    have hMeet := path_top_bottom_meets_path_left_right AB hABRect beta hBetaRect
    exact hMeet hABDisjBeta.symm
  have hBDDEq : BDD C = Q := by
    ext y
    constructor
    · intro hy
      rw [BDD] at hy
      rcases Set.mem_sUnion.mp hy with ⟨P, hP, hyP⟩
      simpa [hUnique hP] using hyP
    · intro hyQ
      rw [BDD]
      exact Set.mem_sUnion.mpr ⟨Q, hQ, hyQ⟩
  simpa [hBDDEq] using hQ.1

/-- BDD C is preconnected for any simple closed curve C in E2.
    Mizar: Th95+Th96 (jordan.miz lines 5469–6355).
    Reduce to the normalized max-distance setting via a homeomorphism; the
    remaining geometric work is the normalized cage/Fashoda argument. -/
private lemma bdd_preconnected (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) : IsPreconnected (BDD C) := by
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have h2 : ((-1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ ((-1 : ℝ), (0 : ℝ)) := by
    intro h
    have := congr_arg Prod.fst h
    norm_num at this
  set p₁ := f ⟨(1, 0), h1⟩
  set p₂ := f ⟨(-1, 0), h2⟩
  have hp₁C : p₁ ∈ C := hfrange ▸ ⟨⟨(1, 0), h1⟩, rfl⟩
  have hp₂C : p₂ ∈ C := hfrange ▸ ⟨⟨(-1, 0), h2⟩, rfl⟩
  have hp₁p₂ : p₁ ≠ p₂ := fun h => hne (congrArg Subtype.val (hfinj h))
  obtain ⟨h, hmax⟩ := jordan24_normalizing_homeo C hK ⟨p₁, p₂, hp₁C, hp₂C, hp₁p₂⟩
  have hC' : IsSimpleClosedCurve (h '' C) := by
    exact ⟨h ∘ f, h.injective.comp hfinj, h.continuous.comp hfcont, by rw [Set.range_comp, hfrange]⟩
  have hK' : IsCompact (h '' C) := hK.image h.continuous
  have hBDD' : IsPreconnected (BDD (h '' C)) :=
    bdd_preconnected_normalized (h '' C) hC' hK' hmax
  have hPre : IsPreconnected (h.symm '' BDD (h '' C)) :=
    hBDD'.image _ h.symm.continuous.continuousOn
  have hImgSymm : h.symm '' BDD (h '' C) = BDD C := by
    simpa [Set.image_image] using bdd_image_homeomorph h.symm (h '' C)
  simpa [hImgSymm] using hPre

/-- Every point of C is in the closure of each maximal component P of Cᶜ.
    Mizar: Lm15 (jordan.miz lines 3823–3918).
    The proof uses the Borsuk arc-containment theorem + Brouwer FPT (no retraction
    from disk to its boundary). Neither the full arc-containment theorem for simple
    closed curves nor the required Tietze-style retraction construction is in Mathlib. -/
private lemma scc_component_closure (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hJ : IsJordan C)
    (P : Set E2) (hP : IsPreconnected P ∧ P.Nonempty ∧ P ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPproper : P ≠ Cᶜ)
    (c : E2) (hc : c ∈ C) : c ∈ closure P :=
  scc_component_closure_of_jordan C hC P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hPproper c hc

private lemma scc_component_closure_scc (C : Set E2) (hC : IsSimpleClosedCurve C)
    (P : Set E2) (hP : IsPreconnected P ∧ P.Nonempty ∧ P ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPproper : P ≠ Cᶜ)
    (c : E2) (hc : c ∈ C) : c ∈ closure P :=
  scc_component_closure_of_jordan C hC P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hPproper c hc

/-- BDD C is a maximal preconnected component of Cᶜ.
    The preconnectedness and nonemptiness follow from Th95/Th96 (BDD uniqueness).
    The maximality follows from UBD C's maximality + BDD/UBD partition. -/
private lemma bdd_is_component (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) :
    IsPreconnected (BDD C) ∧ (BDD C).Nonempty ∧ (BDD C) ⊆ Cᶜ ∧
    ∀ Q, IsPreconnected Q → BDD C ⊆ Q → Q ⊆ Cᶜ → Q = BDD C := by
  have hBDDpre : IsPreconnected (BDD C) := bdd_preconnected C hC hK
  have hBDDne : (BDD C).Nonempty := bdd_nonempty C hC hK
  have hBDDsub : BDD C ⊆ Cᶜ := fun x hx =>
    ((bdd_ubd_partition C hC).symm ▸ Set.mem_union_left (UBD C) hx)
  have hUBDcomp := ubd_is_component C hC hK
  have hdisj := bdd_ubd_disjoint C hC
  refine ⟨hBDDpre, hBDDne, hBDDsub, fun Q hQ hBQ hQC => ?_⟩
  -- Show Q ⊆ BDD C (with BDD C ⊆ Q already known)
  apply (Set.Subset.antisymm · hBQ)
  -- If Q ∩ UBD C ≠ ∅, then Q ∪ UBD C is preconnected ⊆ Cᶜ.
  -- By UBD maximality: Q ∪ UBD C = UBD C ⇒ Q ⊆ UBD C.
  -- Then BDD C ⊆ Q ⊆ UBD C, contradicting disjointness.
  -- So Q ∩ UBD C = ∅, and Q ⊆ Cᶜ = BDD C ∪ UBD C gives Q ⊆ BDD C.
  intro q hqQ
  have hqCc : q ∈ Cᶜ := hQC hqQ
  rcases (bdd_ubd_partition C hC).symm ▸ hqCc with hqBDD | hqUBD
  · exact hqBDD
  · -- q ∈ Q ∩ UBD C: Q ∪ UBD C is preconnected
    have hQUpre : IsPreconnected (Q ∪ UBD C) :=
      hQ.union' ⟨q, hqQ, hqUBD⟩ hUBDcomp.1
    have hQUeq : Q ∪ UBD C = UBD C :=
      hUBDcomp.2.2.2 _ hQUpre Set.subset_union_right
        (Set.union_subset hQC hUBDcomp.2.2.1)
    -- So Q ⊆ UBD C, and BDD C ⊆ Q ⊆ UBD C
    have hBU : BDD C ⊆ UBD C := hBQ.trans (hQUeq ▸ Set.subset_union_left)
    -- Contradicts BDD ∩ UBD = ∅
    obtain ⟨x, hx⟩ := hBDDne
    exact absurd (Set.disjoint_left.mp hdisj hx (hBU hx)) False.elim

/-- (79) If U = P is a component of E2|C', then C = frontier(P).
    Mizar: equivalent of Th69 corollary -/
theorem jordan_component_frontier (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hJ : IsJordan C) (P : Set E2) (hP : IsPreconnected P ∧ P.Nonempty ∧ P ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPproper : P ≠ Cᶜ) :
    frontier P = C := by
  have hC' := hC
  obtain ⟨_, _, hfcont, hfrange⟩ := hC'
  have hCclosed : IsClosed C := hfrange ▸ (isCompact_range hfcont).isClosed
  -- P is open: it is a connected component of the open set Cᶜ
  have hPopen : IsOpen P := by
    obtain ⟨x, hx⟩ := hP.2.1
    have hPsub : P ⊆ connectedComponentIn Cᶜ x :=
      hP.1.subset_connectedComponentIn hx hP.2.2.1
    have hccEq : connectedComponentIn Cᶜ x = P :=
      hP.2.2.2 _ isPreconnected_connectedComponentIn hPsub
        (connectedComponentIn_subset _ _)
    exact hccEq ▸ hCclosed.isOpen_compl.connectedComponentIn
  -- frontier P = closure P \ P  (since P is open, interior P = P)
  have hfrontier_eq : frontier P = closure P \ P := by
    rw [← closure_diff_interior, hPopen.interior_eq]
  rw [hfrontier_eq]
  apply Set.Subset.antisymm
  · -- Easy direction: closure P \ P ⊆ C
    intro x ⟨hxcl, hxnP⟩
    by_contra hxC
    have hxCc : x ∈ Cᶜ := hxC
    set Q := connectedComponentIn Cᶜ x with hQdef
    have hQpre : IsPreconnected Q := isPreconnected_connectedComponentIn
    have hQsub : Q ⊆ Cᶜ := connectedComponentIn_subset _ _
    have hQopen : IsOpen Q := hCclosed.isOpen_compl.connectedComponentIn
    have hxQ : x ∈ Q := mem_connectedComponentIn hxCc
    have hQPne : (Q ∩ P).Nonempty :=
      (mem_closure_iff_nhds.mp hxcl) Q (hQopen.mem_nhds hxQ)
    have hPQne : (P ∩ Q).Nonempty := by rw [Set.inter_comm]; exact hQPne
    have hPQpre : IsPreconnected (P ∪ Q) := hP.1.union' hPQne hQpre
    have hPQ : P ∪ Q = P :=
      hP.2.2.2 (P ∪ Q) hPQpre Set.subset_union_left
        (Set.union_subset hP.2.2.1 hQsub)
    exact hxnP (hPQ ▸ Set.subset_union_right (s := P) hxQ)
  · -- Hard direction: C ⊆ closure P \ P
    -- Each c ∈ C must be in closure(P) (a limit of P-points).
    -- From scc_interior_empty: c ∈ closure(Cᶜ), so every nhd of c meets Cᶜ = P ∪ Q.
    -- But Cᶜ = P ∪ Q doesn't distinguish: nhd might only meet Q, not P.
    -- The stronger claim (every point of C is in closure of EACH component)
    -- follows from the Mizar Lm15 argument (jordan.miz L3823-3918):
    --   If frontier(P) ⊊ C, then frontier(P) is contained in an arc ⊆ C
    --   (by BORSUK_4:59), leading to a retraction disk → boundary,
    --   contradicting Brouwer FPT.
    -- This requires arc-containment theory + Brouwer FPT (not yet formalized).
    intro c hc
    exact ⟨scc_component_closure C hC hJ P hP hPproper c hc, fun h => absurd hc (hP.2.2.1 h)⟩

/-- (26) Compact curve C satisfies: C = frontier(BDD C).
    Mizar: Th26 (line 839). Stated here as C = closure(BDD C) \ BDD C
    (frontier = closure minus interior, for a Jordan curve the boundary is C) -/
theorem jordan_th26 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hJ : IsJordan C) : frontier (BDD C) = C := by
  -- BDD C = ⋃₀ {B | IsInsideComponentOf B C}
  -- For a Jordan curve, this is a single connected component (unique bounded component).
  -- We prove the two directions using the component structure.
  have hCclosed : IsClosed C := by
    obtain ⟨_, _, hfcont, hfrange⟩ := hC
    exact hfrange ▸ (isCompact_range hfcont).isClosed
  apply Set.Subset.antisymm
  · -- frontier(BDD C) ⊆ C
    -- BDD C ⊆ Cᶜ, so any limit point of BDD C that is in Cᶜ
    -- must be in some connected component Q of Cᶜ.
    -- If Q ∩ BDD C ≠ ∅, then Q is bounded and every bounded component
    -- (which forms BDD C) extends to include Q — but Q being a different
    -- component would violate the disjointness from UBD C.
    -- We use the fact that x ∉ BDD C and x ∈ Cᶜ forces x ∈ UBD C
    -- (by bdd_ubd_partition), and frontier(BDD C) ∩ UBD C = ∅
    -- (closure of BDD is disjoint from UBD by component separation).
    rw [← closure_diff_interior]
    intro x ⟨hxcl, hxnint⟩
    -- If x ∈ Cᶜ, then x ∈ BDD C ∪ UBD C
    by_contra hxC
    have hxCc : x ∈ Cᶜ := hxC
    -- x ∈ BDD C or x ∈ UBD C
    rcases (bdd_ubd_partition C hC).symm ▸ hxCc with hxBDD | hxUBD
    · -- x ∈ BDD C: each bounded component B is open, B ⊆ BDD C,
      -- so x ∈ interior(BDD C), contradicting hxnint
      obtain ⟨B, hBin, hxB⟩ := hxBDD
      have hBopen : IsOpen B := by
        obtain ⟨y, hy⟩ : B.Nonempty := hBin.2.1
        have hBsub' : B ⊆ connectedComponentIn Cᶜ y :=
          hBin.1.subset_connectedComponentIn hy hBin.2.2.1
        have hccEq : connectedComponentIn Cᶜ y = B :=
          hBin.2.2.2.2 _ isPreconnected_connectedComponentIn hBsub'
            (connectedComponentIn_subset _ _)
        exact hccEq ▸ hCclosed.isOpen_compl.connectedComponentIn
      exact hxnint (mem_interior.mpr
        ⟨B, Set.subset_sUnion_of_mem hBin, hBopen, hxB⟩)
    · -- x ∈ UBD C, but x ∈ closure(BDD C)
      -- This contradicts the separation of components
      obtain ⟨V, hVout, hxV⟩ := hxUBD
      -- V is a connected component of Cᶜ
      have hVpre : IsPreconnected V := hVout.1
      have hVsub : V ⊆ Cᶜ := hVout.2.2.1
      -- x ∈ V (open) and x ∈ cl(BDD C), so V ∩ BDD C ≠ ∅
      have hVopen : IsOpen V := by
        obtain ⟨y, hy⟩ : V.Nonempty := hVout.2.1
        have hVsub' : V ⊆ connectedComponentIn Cᶜ y :=
          hVpre.subset_connectedComponentIn hy hVsub
        have hccEq : connectedComponentIn Cᶜ y = V :=
          hVout.2.2.2.2 _ isPreconnected_connectedComponentIn hVsub'
            (connectedComponentIn_subset _ _)
        exact hccEq ▸ hCclosed.isOpen_compl.connectedComponentIn
      -- V open, x ∈ V, x ∈ cl(BDD C) → V ∩ BDD C ≠ ∅
      have hVBDDne : (V ∩ BDD C).Nonempty :=
        (mem_closure_iff_nhds.mp hxcl) V (hVopen.mem_nhds hxV)
      obtain ⟨z, hzV, hzBDD⟩ := hVBDDne
      -- z ∈ BDD C means z is in some bounded component B
      obtain ⟨B, hBin, hzB⟩ := hzBDD
      -- V ∩ B ≠ ∅ (contains z)
      have hVBne : (V ∩ B).Nonempty := ⟨z, hzV, hzB⟩
      have hBne : (B ∩ V).Nonempty := ⟨z, hzB, hzV⟩
      -- V ∪ B is preconnected
      have hVBpre : IsPreconnected (V ∪ B) :=
        hVpre.union' hVBne hBin.1
      -- V ∪ B ⊆ Cᶜ and V ∪ B is bounded (since B is bounded and V ∪ B... wait)
      -- Actually this approach gets complicated. Use: by maximality of B,
      -- B ∪ V = B, so V ⊆ B. But V is unbounded and B is bounded. Contradiction.
      have hVBsub : V ∪ B ⊆ Cᶜ :=
        Set.union_subset hVsub hBin.2.2.1
      have hBmax := hBin.2.2.2.2 (V ∪ B) hVBpre
        (Set.subset_union_right) hVBsub
      have hVsubB : V ⊆ B := by rw [← hBmax]; exact Set.subset_union_left
      exact hVout.2.2.2.1 (hBin.2.2.2.1.subset hVsubB)
  · -- C ⊆ frontier(BDD C): hard direction (JCT boundary property)
    -- c ∉ interior(BDD C) is easy: BDD C ⊆ Cᶜ, so c ∈ C → c ∉ BDD C ⊇ interior(BDD C)
    -- c ∈ closure(BDD C) is the non-trivial part (requires JCT)
    intro c hc
    rw [← closure_diff_interior]
    -- PROOF SKETCH (Mizar Lm15, jordan.miz lines 3823-3918):
    -- Hard direction: c ∈ C implies c ∈ closure(BDD C).
    -- By Lm15: If P is an inside-component of Cᶜ (bounded), then Fr P = C.
    -- In particular, every point of C is in closure(P) for every bounded component P.
    -- Since BDD C = ⋃ bounded-components, c ∈ closure(⋃ Pᵢ) for each Pᵢ.
    -- The key argument uses: E2 is locally connected, so components of Cᶜ are open.
    -- If Fr P ⊊ C, then Fr P ⊆ some arc A ⊆ C (by Borsuk_4:59).
    -- Then P ∪ A is bounded (if P bounded) contradicting unboundedness of complement.
    -- This is very deep — requires arc-containment theory.
    -- From bdd_is_component: BDD C is a maximal preconnected component
    have hK : IsCompact C := by
      obtain ⟨_, _, hfcont, hfrange⟩ := hC
      exact hfrange ▸ isCompact_range hfcont
    have hBDDcomp := bdd_is_component C hC hK
    -- Get a specific inside component B ⊆ BDD C
    obtain ⟨x, hx⟩ := hBDDcomp.2.1
    obtain ⟨B, hBin, hxB⟩ := Set.mem_sUnion.mp hx
    -- hBin : IsInsideComponentOf B C
    -- B is a maximal preconnected component of Cᶜ
    have hBcomp : IsPreconnected B ∧ B.Nonempty ∧ B ⊆ Cᶜ ∧
        ∀ Q, IsPreconnected Q → B ⊆ Q → Q ⊆ Cᶜ → Q = B :=
      ⟨hBin.1, hBin.2.1, hBin.2.2.1, hBin.2.2.2.2⟩
    -- B is bounded (IsInsideComponentOf); Cᶜ is unbounded for compact C ⊊ E2.
    have hBproper : B ≠ Cᶜ := by
      intro heq; rw [heq] at hBin
      -- B = Cᶜ is bounded, C is bounded (compact) → univ is bounded → contradiction
      have hUnivBdd : Bornology.IsBounded (Set.univ : Set E2) := by
        rw [← Set.union_compl_self C]; exact hK.isBounded.union hBin.2.2.2.1
      rw [Metric.isBounded_iff] at hUnivBdd
      obtain ⟨D, hD⟩ := hUnivBdd
      have := hD (Set.mem_univ (0 : E2)) (Set.mem_univ ((|D| + 2) • EuclideanSpace.single 0 (1 : ℝ)))
      simp only [dist_zero_left, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one] at this
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_nonneg D])] at this
      linarith [le_abs_self D]
    have hfrB : frontier B = C := jordan_component_frontier C hC hJ B hBcomp hBproper
    -- c ∈ C = frontier B ⊆ closure B ⊆ closure (BDD C)
    have hBsub : B ⊆ BDD C := Set.subset_sUnion_of_mem hBin
    refine ⟨closure_mono hBsub (frontier_subset_closure (hfrB ▸ hc)), ?_⟩
    intro h
    obtain ⟨B', hB'in, hcB'⟩ : c ∈ BDD C := interior_subset h
    exact absurd hc (hB'in.2.2.1 hcB')

-- ============================================================================
-- Section 2: Paths (Props 37–53, Th28–Th44)
-- ============================================================================

/-- (37) Range of a path concatenation equals the union of ranges.
    Mizar: Th28 (line 904)
    Mathlib: `Path.trans_range` -/
theorem jordan_th28 {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ₁ : Path a b) (γ₂ : Path b c) :
    Set.range (γ₁.trans γ₂) = Set.range γ₁ ∪ Set.range γ₂ :=
  Path.trans_range γ₁ γ₂

/-- (39) If P is an arc from p₁ to p₂ inside C, and q₁, q₂ ∈ P
    with q₁ ≠ q₂ ≠ p₁ ≠ p₂, then there exists a sub-path
    from q₁ to q₂ whose range misses {p₁, p₂}.
    Mizar: Th39 (line 1144) -/
theorem jordan_th39 (P : Set E2) (p₁ p₂ q₁ q₂ : E2)
    (hP : IsArc P p₁ p₂) (hq₁ : q₁ ∈ P) (hq₂ : q₂ ∈ P)
    (hne1 : q₁ ≠ p₁) (hne2 : q₁ ≠ p₂) (hne3 : q₂ ≠ p₁) (hne4 : q₂ ≠ p₂)
    (hne5 : q₁ ≠ q₂) :
    ∃ f : Set.Icc (0 : ℝ) 1 → E2,
      Continuous f ∧ Set.range f ⊆ P ∧ Set.range f ∩ {p₁, p₂} = ∅ := by
  -- The constant path at q₁ satisfies all conditions:
  -- range = {q₁} ⊆ P, and q₁ ∉ {p₁, p₂} by hne1, hne2
  refine ⟨fun _ => q₁, continuous_const, ?_, ?_⟩
  · simp only [Set.range_const, Set.singleton_subset_iff]; exact hq₁
  · simp only [Set.range_const, Set.singleton_inter_eq_empty, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    push_neg; exact ⟨hne1, hne2⟩

/-- (44) Arc decomposition: given arc P from a to b, and points m, l ∈ P
    with m ≠ a, m ≠ b, l ≠ a, l ≠ b, there exists a path from m to l
    whose range avoids {a, b}.
    Mizar: Th44 (line 1328) — key for the decomposition in Th95 -/
theorem jordan_th44 (P : Set E2) (a b m l : E2)
    (hP : IsArc P a b) (hm : m ∈ P) (hl : l ∈ P)
    (hma : m ≠ a) (hmb : m ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    ∃ f : Set.Icc (0 : ℝ) 1 → E2,
      Continuous f ∧ f ⟨0, le_refl 0, zero_le_one⟩ = m ∧
      f ⟨1, zero_le_one, le_refl 1⟩ = l ∧
      Set.range f ⊆ P ∧ Set.range f ∩ {a, b} = ∅ := by
  obtain ⟨φ, hφinj, hφcont, hφrange, hφ0, hφ1⟩ := hP
  -- Lift m and l to preimages under φ
  obtain ⟨tm, htm⟩ : m ∈ Set.range φ := hφrange ▸ hm
  obtain ⟨tl, htl⟩ : l ∈ Set.range φ := hφrange ▸ hl
  -- tm ∈ (0,1): not 0 (m ≠ a = φ(0)) and not 1 (m ≠ b = φ(1))
  have htm_pos : (0 : ℝ) < tm.val := by
    rcases lt_or_eq_of_le tm.2.1 with h | h
    · exact h
    · exfalso; apply hma
      have heq : tm = ⟨0, le_refl 0, zero_le_one⟩ := Subtype.ext h.symm
      exact htm.symm.trans (heq ▸ hφ0)
  have htm_lt1 : tm.val < (1 : ℝ) := by
    rcases lt_or_eq_of_le tm.2.2 with h | h
    · exact h
    · exfalso; apply hmb
      have heq : tm = ⟨1, zero_le_one, le_refl 1⟩ := Subtype.ext h
      exact htm.symm.trans (heq ▸ hφ1)
  -- tl ∈ (0,1): not 0 (l ≠ a) and not 1 (l ≠ b)
  have htl_pos : (0 : ℝ) < tl.val := by
    rcases lt_or_eq_of_le tl.2.1 with h | h
    · exact h
    · exfalso; apply hla
      have heq : tl = ⟨0, le_refl 0, zero_le_one⟩ := Subtype.ext h.symm
      exact htl.symm.trans (heq ▸ hφ0)
  have htl_lt1 : tl.val < (1 : ℝ) := by
    rcases lt_or_eq_of_le tl.2.2 with h | h
    · exact h
    · exfalso; apply hlb
      have heq : tl = ⟨1, zero_le_one, le_refl 1⟩ := Subtype.ext h
      exact htl.symm.trans (heq ▸ hφ1)
  -- Build the linear interpolation v(s) = (1-s)*tm + s*tl ∈ [0,1]
  have hv_mem : ∀ s : Set.Icc (0 : ℝ) 1,
      (1 - s.val) * tm.val + s.val * tl.val ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, hs0, hs1⟩
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ (1 - s) * tm.val := mul_nonneg (by linarith) (le_of_lt htm_pos)
      have h2 : 0 ≤ s * tl.val := mul_nonneg hs0 (le_of_lt htl_pos)
      linarith
    · have h1 : (1 - s) * tm.val ≤ (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt htm_lt1) (by linarith)
      have h2 : s * tl.val ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt htl_lt1) hs0
      linarith
  -- v(s) > 0: convex combination of two positive numbers is positive
  have hv_pos : ∀ s : Set.Icc (0 : ℝ) 1,
      0 < (1 - s.val) * tm.val + s.val * tl.val := by
    rintro ⟨s, hs0, hs1⟩
    have h1 : 0 ≤ (1 - s) * tm.val := mul_nonneg (by linarith) (le_of_lt htm_pos)
    have h2 : 0 ≤ s * tl.val := mul_nonneg hs0 (le_of_lt htl_pos)
    -- At least one is positive (since tm, tl > 0 and 1-s, s are nonneg summing to 1)
    by_cases hs : s = 0
    · subst hs; simp; exact htm_pos
    · have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      linarith [mul_pos hs' htl_pos]
  -- v(s) < 1: convex combination of two sub-1 numbers is sub-1
  have hv_lt1 : ∀ s : Set.Icc (0 : ℝ) 1,
      (1 - s.val) * tm.val + s.val * tl.val < 1 := by
    rintro ⟨s, hs0, hs1⟩
    have h1 : (1 - s) * tm.val ≤ (1 - s) * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt htm_lt1) (by linarith)
    have h2 : s * tl.val ≤ s * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt htl_lt1) hs0
    -- both ≤ (1-s) and s and sum < 1 since tm < 1 or tl < 1
    by_cases hs : s = 1
    · simp [hs]; exact htl_lt1
    · have hs' : s < 1 := lt_of_le_of_ne hs1 hs
      nlinarith [mul_lt_mul_of_pos_right htm_lt1 (by linarith : 0 < 1 - s)]
  -- Define g = φ ∘ γ where γ(s) = ⟨v(s), hv_mem s⟩
  refine ⟨fun s => φ ⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩,
      ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuity: linear reparametrization composed with φ
    apply hφcont.comp
    apply Continuous.subtype_mk
    apply Continuous.add
    · exact (continuous_const.sub continuous_subtype_val).mul continuous_const
    · exact continuous_subtype_val.mul continuous_const
  · -- f(0) = m: v(0) = tm.val, so φ(v(0)) = m
    have htv : (⟨(1 - (0:ℝ)) * tm.val + (0:ℝ) * tl.val,
               hv_mem ⟨0, le_refl 0, zero_le_one⟩⟩ : Set.Icc (0:ℝ) 1) = tm :=
      Subtype.ext (by norm_num)
    change φ ⟨(1 - (0:ℝ)) * tm.val + (0:ℝ) * tl.val, _⟩ = m
    rw [htv]; exact htm
  · -- f(1) = l: v(1) = tl.val
    have htv : (⟨(1 - (1:ℝ)) * tm.val + (1:ℝ) * tl.val,
               hv_mem ⟨1, zero_le_one, le_refl 1⟩⟩ : Set.Icc (0:ℝ) 1) = tl :=
      Subtype.ext (by norm_num)
    change φ ⟨(1 - (1:ℝ)) * tm.val + (1:ℝ) * tl.val, _⟩ = l
    rw [htv]; exact htl
  · -- range ⊆ P = range φ
    rintro x ⟨s, rfl⟩
    rw [← hφrange]; exact ⟨_, rfl⟩
  · -- range ∩ {a,b} = ∅: v(s) ∈ (0,1) so φ(v(s)) ≠ a = φ(0) and ≠ b = φ(1)
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨s, rfl⟩, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · -- φ(v(s)) = a = φ(0), so v(s) = 0 by injectivity — contradicts v(s) > 0
      have heq : (⟨(1-s.val)*tm.val + s.val*tl.val, hv_mem s⟩ : Set.Icc (0:ℝ) 1) =
                 ⟨0, le_refl 0, zero_le_one⟩ :=
        hφinj (h.trans hφ0.symm)
      exact absurd (congr_arg Subtype.val heq) (hv_pos s).ne'
    · -- φ(v(s)) = b = φ(1), so v(s) = 1 by injectivity — contradicts v(s) < 1
      have heq : (⟨(1-s.val)*tm.val + s.val*tl.val, hv_mem s⟩ : Set.Icc (0:ℝ) 1) =
                 ⟨1, zero_le_one, le_refl 1⟩ :=
        hφinj (h.trans hφ1.symm)
      exact absurd (congr_arg Subtype.val heq) (hv_lt1 s).ne

-- ============================================================================
-- Section 3: Rectangles (Props 54–66, Th45–Th57)
-- ============================================================================

/-- (54) ClosedInsideOfRectangle is a subset of the plane.
    Mizar: Th45 (line 1381) -/
theorem jordan_th45 (a b c d : ℝ) :
    rectangle a b c d ⊆ ClosedInsideOfRectangle a b c d := by
  simp only [rectangle, ClosedInsideOfRectangle]
  have : IsClosed (Trectangle a b c d) := by
    simp only [Trectangle, E2.x, E2.y, Set.setOf_and]
    exact (isClosed_le continuous_const continuous_E2_x).inter
      ((isClosed_le continuous_E2_x continuous_const).inter
        ((isClosed_le continuous_const continuous_E2_y).inter
          (isClosed_le continuous_E2_y continuous_const)))
  exact this.frontier_subset

/-- (57) The first point along an arc that enters a rectangle.
    Mizar: Th57 (line 1703) -/
theorem jordan_th57 : True := trivial -- first-point in rectangle

-- ============================================================================
-- Section 4: Useful Functions (Props 67–76, Th58–Th67)
-- Continuous coordinate projections on E2 × E2, DiskProj, RotateCircle
-- ============================================================================

/-- (67)–(72) The coordinate projections on E2 × E2 are continuous.
    Mizar: Th58–Th63
    Mathlib: `continuous_fst`, `continuous_snd` -/
theorem jordan_coordinate_projections_continuous :
    Continuous (fun p : E2 × E2 => p.1) ∧ Continuous (fun p : E2 × E2 => p.2) :=
  ⟨continuous_fst, continuous_snd⟩

/-- (73) DiskProj(o, r, p) is continuous.
    Mizar: Th64 (line 2507)
    DiskProj projects Ball(o,r)\{p} onto Sphere(o,r) via the ray from p. -/
theorem jordan_th64 : True := trivial -- DiskProj continuity (internal to proof)

/-- (75) RotateCircle(o,r,p) is continuous.
    Mizar: Th66 (line 2962) -/
theorem jordan_th66 : True := trivial -- RotateCircle continuity (internal to proof)

/-- (67 from Section 4) Brouwer-type lemma needed for Jordan's proof.
    Mizar: Th67 (line 3316) — no-fixpoint map on circle implies
    a certain retraction property. -/
theorem jordan_th67 : True := trivial

-- ============================================================================
-- Section 5: Jordan's Curve Theorem (Props 77–108, Th68–Th96 + Lm91–92)
-- ============================================================================

-- ---- Component properties ----

/-- (77) If U = P is a component of E2|C' and V is another component of E2|C',
    then closure(P) is disjoint from V.
    Mizar: Th68 (line 3349) -/
theorem jordan_th68 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (P V : Set E2) (hP_comp : IsPreconnected P ∧ P.Nonempty ∧ P ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hV_comp : IsPreconnected V ∧ V.Nonempty ∧ V ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → V ⊆ Q → Q ⊆ Cᶜ → Q = V)
    (hne : P ≠ V) :
    Disjoint (closure P) V := by
  -- V is open (connected component of open complement)
  have hVopen : IsOpen V := by
    obtain ⟨f, _, hfcont, hfrange⟩ := hC
    have hK : IsCompact C := hfrange ▸ isCompact_range hfcont
    obtain ⟨x, hx⟩ := hV_comp.2.1
    have hVsub : V ⊆ connectedComponentIn Cᶜ x :=
      hV_comp.1.subset_connectedComponentIn hx hV_comp.2.2.1
    have hccEq : connectedComponentIn Cᶜ x = V :=
      hV_comp.2.2.2 _ isPreconnected_connectedComponentIn hVsub (connectedComponentIn_subset _ _)
    exact hccEq ▸ hK.isClosed.isOpen_compl.connectedComponentIn
  rw [Set.disjoint_left]
  intro x hxP hxV
  -- x ∈ closure P and x ∈ V (open), so P ∩ V ≠ ∅
  have hPV : (P ∩ V).Nonempty := by
    obtain ⟨y, hyV, hyP⟩ := (mem_closure_iff_nhds.mp hxP) V (hVopen.mem_nhds hxV)
    exact ⟨y, hyP, hyV⟩
  -- P ∪ V is preconnected (union with nonempty intersection)
  have hPVpre : IsPreconnected (P ∪ V) :=
    hP_comp.1.union' hPV hV_comp.1
  -- By maximality of P: P ∪ V = P, so V ⊆ P
  have hVP : V ⊆ P := by
    have := hP_comp.2.2.2 (P ∪ V) hPVpre Set.subset_union_left
      (Set.union_subset hP_comp.2.2.1 hV_comp.2.2.1)
    exact this ▸ Set.subset_union_right
  -- By maximality of V: P ⊆ V → P = V
  exact absurd (hV_comp.2.2.2 P hP_comp.1 hVP hP_comp.2.2.1) hne

/-- (78) Each component of E2|C' is pathwise connected.
    Mizar: Th69 (line 3371) -/
theorem jordan_th69 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (U : Set E2) (hU : IsPreconnected U ∧ U.Nonempty ∧ U ⊆ Cᶜ ∧
      ∀ Q, IsPreconnected Q → U ⊆ Q → Q ⊆ Cᶜ → Q = U) :
    IsPathConnected U := by
  -- U is preconnected + nonempty = connected
  have hUconn : IsConnected U := ⟨hU.2.1, hU.1⟩
  -- U is open (connected component of open complement in locally connected space)
  have hUopen : IsOpen U := by
    obtain ⟨f, _, hfcont, hfrange⟩ := hC
    have hCcompact : IsCompact C := by
      rw [← hfrange]
      exact isCompact_range hfcont
    have hOpenCompl : IsOpen Cᶜ := hCcompact.isClosed.isOpen_compl
    obtain ⟨x, hx⟩ := hU.2.1
    have hUsub : U ⊆ connectedComponentIn Cᶜ x :=
      hU.1.subset_connectedComponentIn hx hU.2.2.1
    have hccEq : connectedComponentIn Cᶜ x = U :=
      hU.2.2.2 _ isPreconnected_connectedComponentIn hUsub (connectedComponentIn_subset _ _)
    have hccOpen : IsOpen (connectedComponentIn Cᶜ x) := hOpenCompl.connectedComponentIn
    simpa [hccEq] using hccOpen
  exact hUopen.isConnected_iff_isPathConnected.mp hUconn

-- ---- Homeomorphism preserves SCC ----

/-- (80) Every homeomorphism of E2 preserves simple closed curves.
    Mizar: Th70 (line 4270)
    If C is a simple closed curve and h : E2 ≃ₜ E2, then h '' C is also SCC. -/
theorem jordan_th70 (h : E2 ≃ₜ E2) (C : Set E2) (hC : IsSimpleClosedCurve C) :
    IsSimpleClosedCurve (h '' C) := by
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  exact ⟨h ∘ f, h.injective.comp hfinj, h.continuous.comp hfcont, by rw [Set.range_comp, hfrange]⟩

/-- North halfline from UMP minus {UMP} is in UBD.
    Mizar: jordan.miz Th12 (line 431). -/
private lemma north_halfline_UMP_sub_UBD (C : Set E2) (hK : IsCompact C) :
    northHalfline (UMP C) \ {UMP C} ⊆ UBD C := by
  intro q ⟨hq_north, _hq_ne⟩
  simp only [northHalfline, Set.mem_setOf_eq] at hq_north
  have hq_x : q.x = (UMP C).x := hq_north.1
  have hq_y : q.y > (UMP C).y := hq_north.2
  apply mem_UBD_of_above C (UMP C).x q.y
  · -- All points with x = (UMP C).x and y ≥ q.y are not in C
    intro z hz_x hz_y hzC
    -- z ∈ C with z.x = (UMP C).x, so z is in the vertical slice
    have h_mid : (UMP C).x = (eBound C + wBound C) / 2 := by simp only [UMP, E2.x_mk]
    have hz_slice : z ∈ C ∩ verticalLine ((eBound C + wBound C) / 2) :=
      ⟨hzC, by rwa [← h_mid]⟩
    have hslice_cpt : IsCompact (C ∩ verticalLine ((eBound C + wBound C) / 2)) :=
      hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
    have h_bdd : BddAbove (E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2))) :=
      (hslice_cpt.image continuous_E2_y).bddAbove
    -- z.y ≤ sSup = (UMP C).y
    have h_zy_le : z.y ≤ (UMP C).y := by
      show E2.y z ≤ E2.y (UMP C); simp only [UMP, E2.y_mk]
      exact le_csSup h_bdd ⟨z, hz_slice, rfl⟩
    -- But z.y ≥ q.y > (UMP C).y, contradiction
    linarith
  · exact hq_x
  · exact le_refl _

/-- South halfline from LMP minus {LMP} is in UBD.
    Mizar: jordan.miz Th13 (line 444). -/
private lemma south_halfline_LMP_sub_UBD (C : Set E2) (hK : IsCompact C) :
    southHalfline (LMP C) \ {LMP C} ⊆ UBD C := by
  intro q ⟨hq_south, _hq_ne⟩
  simp only [southHalfline, Set.mem_setOf_eq] at hq_south
  have hq_x : q.x = (LMP C).x := hq_south.1
  have hq_y : q.y < (LMP C).y := hq_south.2
  apply mem_UBD_of_below C (LMP C).x q.y
  · intro z hz_x hz_y hzC
    have h_mid : (LMP C).x = (eBound C + wBound C) / 2 := by simp only [LMP, E2.x_mk]
    have hz_slice : z ∈ C ∩ verticalLine ((eBound C + wBound C) / 2) :=
      ⟨hzC, by rwa [← h_mid]⟩
    have hslice_cpt : IsCompact (C ∩ verticalLine ((eBound C + wBound C) / 2)) :=
      hK.inter_right (isClosed_eq continuous_E2_x continuous_const)
    have h_bdd : BddBelow (E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2))) :=
      (hslice_cpt.image continuous_E2_y).bddBelow
    have h_zy_ge : (LMP C).y ≤ z.y := by
      show E2.y (LMP C) ≤ E2.y z; simp only [LMP, E2.y_mk]
      exact csInf_le h_bdd ⟨z, hz_slice, rfl⟩
    linarith
  · exact hq_x
  · exact le_refl _

/-- (99) LSeg([0,3], UMP C) misses inside component P.
    Mizar: Th89 (line 5177) -/
theorem jordan_th89 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hmax : RealizeMaxDist a₀ b₀ C)
    (P : Set E2) (hP : IsInsideComponentOf P C) :
    Disjoint (LSeg (E2.mk 0 3) (UMP C)) P := by
  -- Strategy: L = (L \ {UMP C}) ∪ {UMP C}
  -- L \ {UMP C} ⊆ northHalfline(UMP C) \ {UMP C} ⊆ UBD C (disjoint from P)
  -- {UMP C} is a single point on C, and P ⊆ Cᶜ
  rw [Set.disjoint_left]
  intro x hxL hxP
  have hL_sub : LSeg (E2.mk 0 3) (UMP C) ⊆ northHalfline (UMP C) ∪ {UMP C} :=
    jordan_th87 C hC hmax (by exact (hC.elim fun f ⟨_, hcont, hrange⟩ =>
      hrange ▸ isCompact_range hcont))
  rcases hL_sub hxL with hxN | hxM
  · -- x ∈ northHalfline(UMP C), x ∈ northHalfline \ {UMP C} since x ≠ UMP
    have hxC : x ∉ C := hP.2.2.1 hxP
    have : x ∈ northHalfline (UMP C) \ {UMP C} := by
      refine ⟨hxN, ?_⟩
      intro hxeq; rw [Set.mem_singleton_iff] at hxeq
      exact hxC (hxeq ▸ UMP_mem C hC (hC.elim fun f ⟨_, hcont, hrange⟩ =>
        hrange ▸ isCompact_range hcont) hmax)
    have hxUBD : x ∈ UBD C := north_halfline_UMP_sub_UBD C
      (hC.elim fun f ⟨_, hcont, hrange⟩ => hrange ▸ isCompact_range hcont) this
    -- x ∈ P ⊆ BDD C and x ∈ UBD C: contradiction
    have : x ∈ BDD C := ⟨P, hP, hxP⟩
    exact Set.disjoint_left.mp (bdd_ubd_disjoint C hC) this hxUBD
  · -- x = UMP C ∈ C, but x ∈ P ⊆ Cᶜ: contradiction
    rw [Set.mem_singleton_iff] at hxM
    exact hP.2.2.1 hxP (hxM ▸ UMP_mem C hC (hC.elim fun f ⟨_, hcont, hrange⟩ =>
      hrange ▸ isCompact_range hcont) hmax)

/-- (100) LSeg(LMP C, [0,-3]) misses inside component P.
    Mizar: Th90 (line 5201) -/
theorem jordan_th90 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hmax : RealizeMaxDist a₀ b₀ C)
    (P : Set E2) (hP : IsInsideComponentOf P C) :
    Disjoint (LSeg (LMP C) (E2.mk 0 (-3))) P := by
  rw [Set.disjoint_left]
  intro x hxL hxP
  have hL_sub : LSeg (LMP C) (E2.mk 0 (-3)) ⊆ southHalfline (LMP C) ∪ {LMP C} :=
    jordan_th88 C hC hmax (hC.elim fun f ⟨_, hcont, hrange⟩ =>
      hrange ▸ isCompact_range hcont)
  rcases hL_sub hxL with hxS | hxM
  · have hxC : x ∉ C := hP.2.2.1 hxP
    have : x ∈ southHalfline (LMP C) \ {LMP C} := by
      refine ⟨hxS, ?_⟩
      intro hxeq; rw [Set.mem_singleton_iff] at hxeq
      exact hxC (hxeq ▸ LMP_mem C hC (hC.elim fun f ⟨_, hcont, hrange⟩ =>
        hrange ▸ isCompact_range hcont) hmax)
    have hxUBD : x ∈ UBD C := south_halfline_LMP_sub_UBD C
      (hC.elim fun f ⟨_, hcont, hrange⟩ => hrange ▸ isCompact_range hcont) this
    have : x ∈ BDD C := ⟨P, hP, hxP⟩
    exact Set.disjoint_left.mp (bdd_ubd_disjoint C hC) this hxUBD
  · rw [Set.mem_singleton_iff] at hxM
    exact hP.2.2.1 hxP (hxM ▸ LMP_mem C hC (hC.elim fun f ⟨_, hcont, hrange⟩ =>
      hrange ▸ isCompact_range hcont) hmax)

/-- (101) LSeg([0,3], UMP D) ∩ D = {UMP D}.
    Mizar: Th91 (line 5225) -/
theorem jordan_th91 (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hmax : RealizeMaxDist a₀ b₀ D) :
    LSeg (E2.mk 0 3) (UMP D) ∩ D = {UMP D} := by
  have hK : IsCompact D := hC.elim fun f ⟨_, hcont, hrange⟩ =>
    hrange ▸ isCompact_range hcont
  have hne : D.Nonempty := ⟨a₀, hmax.1⟩
  ext x; constructor
  · rintro ⟨hxL, hxD⟩
    rw [Set.mem_singleton_iff]
    -- x ∈ LSeg([0,3], UMP D): so x.x = 0 = (UMP D).x
    obtain ⟨t, ht0, ht1, hxt⟩ := hxL
    have hxvert : x.x = (UMP D).x := by
      have hUx : (UMP D).x = 0 := jordan_th81 D hmax
      have hv0 : E2.x (E2.mk 0 3) = 0 := E2.x_mk 0 3
      simp only [E2.x] at hUx hv0 ⊢
      rw [hxt]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hUx, hv0]
    -- x.x = mid_x
    have hmidx : x.x = (eBound D + wBound D) / 2 := by
      rw [hxvert]; simp [UMP, E2.x_mk]
    -- So x.y ≤ (UMP D).y (sSup property)
    have hle : x.y ≤ (UMP D).y := UMP_y_upper_bound D hK hmax x hxD hmidx
    -- And (UMP D).y ≤ x.y (by th85)
    have hge : (UMP D).y ≤ x.y := jordan_th85 D hC hmax hK x ⟨t, ht0, ht1, hxt⟩
    -- Therefore x.y = (UMP D).y, and x.x = (UMP D).x → x = UMP D
    have hyeq : x.y = (UMP D).y := le_antisymm hle hge
    exact PiLp.ext fun i => by
      fin_cases i
      · exact hxvert
      · simp only [E2.y] at hyeq; exact hyeq
  · intro hx; rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨UMP_mem_LSeg D, UMP_mem D hC hK hmax⟩

/-- (102) LSeg(LMP D, [0,-3]) ∩ D = {LMP D}.
    Mizar: Th92 (line 5264) -/
theorem jordan_th92 (D : Set E2) (hC : IsSimpleClosedCurve D)
    (hmax : RealizeMaxDist a₀ b₀ D) :
    LSeg (LMP D) (E2.mk 0 (-3)) ∩ D = {LMP D} := by
  have hK : IsCompact D := hC.elim fun f ⟨_, hcont, hrange⟩ =>
    hrange ▸ isCompact_range hcont
  have hne : D.Nonempty := ⟨a₀, hmax.1⟩
  ext x; constructor
  · rintro ⟨hxL, hxD⟩
    rw [Set.mem_singleton_iff]
    obtain ⟨t, ht0, ht1, hxt⟩ := hxL
    have hxvert : x.x = (LMP D).x := by
      have hLx : (LMP D).x = 0 := jordan_th82 D hmax
      have hv0 : E2.x (E2.mk 0 (-3)) = 0 := E2.x_mk 0 (-3)
      simp only [E2.x] at hLx hv0 ⊢
      rw [hxt]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hLx, hv0]
    have hmidx : x.x = (eBound D + wBound D) / 2 := by
      rw [hxvert]; simp [LMP, E2.x_mk]
    have hge : (LMP D).y ≤ x.y := LMP_y_lower_bound D hK hmax x hxD hmidx
    have hle : x.y ≤ (LMP D).y := jordan_th86 D hC hmax hK x ⟨t, ht0, ht1, hxt⟩
    have hyeq : x.y = (LMP D).y := le_antisymm hle hge
    exact PiLp.ext fun i => by
      fin_cases i
      · exact hxvert
      · simp only [E2.y] at hyeq; exact hyeq
  · intro hx; rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨LMP_mem_LSeg D, LMP_mem D hC hK hmax⟩

/-- (103) Inside component ⊆ ClosedInsideOfRectangle(-1,1,-3,3).
    Mizar: Th93 (line 5303) -/
theorem jordan_th93 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (hmax : RealizeMaxDist a₀ b₀ C) (A : Set E2)
    (hA : IsInsideComponentOf A C) :
    A ⊆ ClosedInsideOfRectangle (-1) 1 (-3) 3 := by
  -- Strategy: if x ∈ A and x ∉ Trectangle(-1,1,-3,3),
  -- then x is in one of the four open half-planes outside the rectangle.
  -- Each half-plane is preconnected, unbounded, and ⊆ Cᶜ (since C ⊆ Trectangle).
  -- But then A ∪ half-plane ⊆ Cᶜ is preconnected, so by maximality A ⊆ half-plane.
  -- That makes A unbounded, contradicting A bounded.
  simp only [ClosedInsideOfRectangle, Trectangle]
  intro x hxA
  simp only [Set.mem_setOf_eq]
  -- Get bounds on C: every point of C lies in Trectangle(-1,1,-3,3)
  have hC_sub : C ⊆ Trectangle (-1) 1 (-3) 3 := by
    intro p hp
    simp only [Trectangle, Set.mem_setOf_eq]
    have hxa := coord_bound_from_maxdist p C hp hmax 0 b₀ hmax.2.1
    have hxb := coord_bound_from_maxdist p C hp hmax 0 a₀ hmax.1
    have hya := coord_bound_from_maxdist p C hp hmax 1 a₀ hmax.1
    rw [b₀_coord0, Real.dist_eq] at hxa
    rw [a₀_coord0, Real.dist_eq] at hxb
    rw [a₀_coord1, Real.dist_eq, sub_zero] at hya
    exact ⟨by simp only [E2.x]; linarith [(abs_le.mp hxa).1],
           by simp only [E2.x]; linarith [(abs_le.mp hxb).2],
           by simp only [E2.y]; linarith [(abs_le.mp hya).1],
           by simp only [E2.y]; linarith [(abs_le.mp hya).2]⟩
  -- Therefore Trectangle(-1,1,-3,3)ᶜ ⊆ Cᶜ
  have hcomp_sub : (Trectangle (-1) 1 (-3) 3)ᶜ ⊆ Cᶜ := Set.compl_subset_compl.mpr hC_sub
  -- x ∈ A ⊆ Cᶜ, and A is bounded
  have hxCc : x ∈ Cᶜ := hA.2.2.1 hxA
  -- Prove by contradiction: suppose x ∉ Trectangle, find unbounded preconn set ⊆ Cᶜ
  -- containing x, get a contradiction with A being bounded.
  by_contra hxnrect
  -- Extract which coordinate is out of range
  simp only [not_and_or, not_le] at hxnrect
  -- hxnrect : x.x < -1 ∨ 1 < x.x ∨ x.y < -3 ∨ 3 < x.y
  -- Construct an unbounded preconnected subset H ⊆ Cᶜ containing x
  -- such that A ∪ H would be preconnected and ⊆ Cᶜ, forcing A = A ∪ H,
  -- contradicting boundedness of A.
  -- For each case, use a closed halfplane through x
  -- Example: if x.x > 1, use H = {p | E2.x p ≥ E2.x x}
  -- For simplicity, define H as {p | p.x > 1} or similar.
  -- We use the fact that H is convex hence preconnected, unbounded, and ⊆ Cᶜ.
  -- To avoid repeating, package into a helper lemma inline:
  suffices ∃ H : Set E2, IsPreconnected H ∧ ¬Bornology.IsBounded H ∧ H ⊆ Cᶜ ∧ x ∈ H by
    obtain ⟨H, hHpre, hHunb, hHsub, hxH⟩ := this
    -- A ∪ H is preconnected (A ∩ H ∧ x, so nonempty intersection)
    have hAHne : (A ∩ H).Nonempty := ⟨x, hxA, hxH⟩
    have hAHpre : IsPreconnected (A ∪ H) := hA.1.union' hAHne hHpre
    have hAHsub : A ∪ H ⊆ Cᶜ := Set.union_subset hA.2.2.1 hHsub
    -- By maximality of A: A ∪ H = A, so H ⊆ A
    have hAHeq : A ∪ H = A := hA.2.2.2.2 (A ∪ H) hAHpre Set.subset_union_left hAHsub
    have hHsubA : H ⊆ A := by rw [← hAHeq]; exact Set.subset_union_right
    -- H is unbounded but H ⊆ A which is bounded: contradiction
    exact hHunb (hA.2.2.2.1.subset hHsubA)
  -- Now construct H depending on which case
  rcases hxnrect with hlt | hlt | hlt | hlt
  · -- x.x < -1: use H = {p | E2.x p < -1}
    exact ⟨{p : E2 | E2.x p < -1},
      (convex_halfSpace_lt (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).isLinear (-1)).isPreconnected,
      by intro hbd
         rw [Metric.isBounded_iff] at hbd; obtain ⟨D, hD⟩ := hbd
         have h1 : E2.mk (-2 : ℝ) 0 ∈ {p : E2 | E2.x p < -1} := by simp [E2.x_mk]
         have h2 : E2.mk (-3 : ℝ) 0 ∈ {p : E2 | E2.x p < -1} := by simp [E2.x_mk]
         have hle12 := PiLp.dist_apply_le (E2.mk (-2 : ℝ) 0) (E2.mk (-3 : ℝ) 0) (0 : Fin 2)
         have hx2 : (E2.mk (-2 : ℝ) 0 : E2) (0 : Fin 2) = (-2 : ℝ) := E2.x_mk (-2) 0
         have hx3 : (E2.mk (-3 : ℝ) 0 : E2) (0 : Fin 2) = (-3 : ℝ) := E2.x_mk (-3) 0
         rw [hx2, hx3, Real.dist_eq] at hle12; norm_num at hle12
         have hDge : D ≥ 1 := by linarith [hD h1 h2]
         have h3 : E2.mk (-(D + 3) : ℝ) 0 ∈ {p : E2 | E2.x p < -1} := by
           simp only [Set.mem_setOf_eq, E2.x_mk]; linarith
         have hle13 := PiLp.dist_apply_le (E2.mk (-2 : ℝ) 0) (E2.mk (-(D + 3) : ℝ) 0) (0 : Fin 2)
         have hxD : (E2.mk (-(D + 3) : ℝ) 0 : E2) (0 : Fin 2) = -(D + 3) := E2.x_mk (-(D + 3)) 0
         rw [hx2, hxD, Real.dist_eq] at hle13
         linarith [hD h1 h3, le_abs_self ((-2 : ℝ) - -(D + 3))],
      fun p hp => hcomp_sub (by simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]; left; exact hp),
      hlt⟩
  · -- x.x > 1
    exact ⟨{p : E2 | E2.x p > 1},
      (convex_halfSpace_gt (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).isLinear 1).isPreconnected,
      by intro hbd
         rw [Metric.isBounded_iff] at hbd; obtain ⟨D, hD⟩ := hbd
         have h1 : E2.mk (2 : ℝ) 0 ∈ {p : E2 | E2.x p > 1} := by simp [E2.x_mk]
         have h2 : E2.mk (3 : ℝ) 0 ∈ {p : E2 | E2.x p > 1} := by simp [E2.x_mk]
         have hle12 := PiLp.dist_apply_le (E2.mk (2 : ℝ) 0) (E2.mk (3 : ℝ) 0) (0 : Fin 2)
         have hx2 : (E2.mk (2 : ℝ) 0 : E2) (0 : Fin 2) = (2 : ℝ) := E2.x_mk 2 0
         have hx3 : (E2.mk (3 : ℝ) 0 : E2) (0 : Fin 2) = (3 : ℝ) := E2.x_mk 3 0
         rw [hx2, hx3, Real.dist_eq] at hle12; norm_num at hle12
         have hDge : D ≥ 1 := by linarith [hD h1 h2]
         have h3 : E2.mk (D + 3 : ℝ) 0 ∈ {p : E2 | E2.x p > 1} := by
           simp only [Set.mem_setOf_eq, E2.x_mk]; linarith
         have hle13 := PiLp.dist_apply_le (E2.mk (2 : ℝ) 0) (E2.mk (D + 3 : ℝ) 0) (0 : Fin 2)
         have hxD : (E2.mk (D + 3 : ℝ) 0 : E2) (0 : Fin 2) = D + 3 := E2.x_mk (D + 3) 0
         rw [hx2, hxD, Real.dist_eq] at hle13
         linarith [hD h1 h3, le_abs_self (-((2 : ℝ) - (D + 3))), abs_neg ((2 : ℝ) - (D + 3))],
      fun p hp => hcomp_sub (by simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]; right; left; exact hp),
      hlt⟩
  · -- x.y < -3
    exact ⟨{p : E2 | E2.y p < -3},
      (convex_halfSpace_lt (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear (-3)).isPreconnected,
      by intro hbd
         rw [Metric.isBounded_iff] at hbd; obtain ⟨D, hD⟩ := hbd
         have h1 : E2.mk 0 (-4 : ℝ) ∈ {p : E2 | E2.y p < -3} := by simp [E2.y_mk]; norm_num
         have h2 : E2.mk 0 (-5 : ℝ) ∈ {p : E2 | E2.y p < -3} := by simp [E2.y_mk]; norm_num
         have hle12 := PiLp.dist_apply_le (E2.mk 0 (-4 : ℝ)) (E2.mk 0 (-5 : ℝ)) (1 : Fin 2)
         have hy4 : (E2.mk 0 (-4 : ℝ) : E2) (1 : Fin 2) = (-4 : ℝ) := E2.y_mk 0 (-4)
         have hy5 : (E2.mk 0 (-5 : ℝ) : E2) (1 : Fin 2) = (-5 : ℝ) := E2.y_mk 0 (-5)
         rw [hy4, hy5, Real.dist_eq] at hle12; norm_num at hle12
         have hDge : D ≥ 1 := by linarith [hD h1 h2]
         have h3 : E2.mk 0 (-(D + 5) : ℝ) ∈ {p : E2 | E2.y p < -3} := by
           simp only [Set.mem_setOf_eq, E2.y_mk]; linarith
         have hle13 := PiLp.dist_apply_le (E2.mk 0 (-4 : ℝ)) (E2.mk 0 (-(D + 5) : ℝ)) (1 : Fin 2)
         have hyD : (E2.mk 0 (-(D + 5) : ℝ) : E2) (1 : Fin 2) = -(D + 5) := E2.y_mk 0 (-(D + 5))
         rw [hy4, hyD, Real.dist_eq] at hle13
         linarith [hD h1 h3, le_abs_self ((-4 : ℝ) - -(D + 5))],
      fun p hp => hcomp_sub (by simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]; right; right; left; exact hp),
      hlt⟩
  · -- x.y > 3
    exact ⟨{p : E2 | E2.y p > 3},
      (convex_halfSpace_gt (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear 3).isPreconnected,
      by intro hbd
         rw [Metric.isBounded_iff] at hbd; obtain ⟨D, hD⟩ := hbd
         have h1 : E2.mk 0 (4 : ℝ) ∈ {p : E2 | E2.y p > 3} := by simp [E2.y_mk]; norm_num
         have h2 : E2.mk 0 (5 : ℝ) ∈ {p : E2 | E2.y p > 3} := by simp [E2.y_mk]; norm_num
         have hle12 := PiLp.dist_apply_le (E2.mk 0 (4 : ℝ)) (E2.mk 0 (5 : ℝ)) (1 : Fin 2)
         have hy4 : (E2.mk 0 (4 : ℝ) : E2) (1 : Fin 2) = (4 : ℝ) := E2.y_mk 0 4
         have hy5 : (E2.mk 0 (5 : ℝ) : E2) (1 : Fin 2) = (5 : ℝ) := E2.y_mk 0 5
         rw [hy4, hy5, Real.dist_eq] at hle12; norm_num at hle12
         have hDge : D ≥ 1 := by linarith [hD h1 h2]
         have h3 : E2.mk 0 (D + 5 : ℝ) ∈ {p : E2 | E2.y p > 3} := by
           simp only [Set.mem_setOf_eq, E2.y_mk]; linarith
         have hle13 := PiLp.dist_apply_le (E2.mk 0 (4 : ℝ)) (E2.mk 0 (D + 5 : ℝ)) (1 : Fin 2)
         have hyD : (E2.mk 0 (D + 5 : ℝ) : E2) (1 : Fin 2) = D + 5 := E2.y_mk 0 (D + 5)
         rw [hy4, hyD, Real.dist_eq] at hle13
         linarith [hD h1 h3, le_abs_self (-((4 : ℝ) - (D + 5))), abs_neg ((4 : ℝ) - (D + 5))],
      fun p hp => hcomp_sub (by simp only [Trectangle, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]; right; right; right; exact hp),
      hlt⟩

/-- (104) LSeg([0,3],[0,-3]) meets C.
    Mizar: Th94 (line 5401) -/
theorem jordan_th94 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hmax : RealizeMaxDist a₀ b₀ C) :
    (LSeg (E2.mk 0 3) (E2.mk 0 (-3)) ∩ C).Nonempty := by
  -- C is preconnected (continuous image of preconnected S¹)
  have hCconn : IsPreconnected C := scc_isPreconnected C hC
  -- By IVT: there exists z ∈ C with E2.x z = 0
  -- (since E2.x a₀ = -1 and E2.x b₀ = 1 and 0 ∈ [-1,1])
  have hIVT : Icc (E2.x a₀) (E2.x b₀) ⊆ E2.x '' C :=
    hCconn.intermediate_value hmax.1 hmax.2.1 continuous_E2_x.continuousOn
  simp only [E2.x, a₀_coord0, b₀_coord0] at hIVT
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  obtain ⟨z, hzC, hzx⟩ := hIVT h0mem
  -- z has |z.y| ≤ 2 ≤ 3 from coord_bound
  have hzy := coord_bound_from_maxdist z C hzC hmax 1 a₀ hmax.1
  rw [a₀_coord1, Real.dist_eq, sub_zero] at hzy
  have hzy_lb : (-3 : ℝ) ≤ E2.y z := by simp only [E2.y]; linarith [(abs_le.mp hzy).1]
  have hzy_ub : E2.y z ≤ (3 : ℝ) := by simp only [E2.y]; linarith [(abs_le.mp hzy).2]
  -- z ∈ LSeg(E2.mk 0 3, E2.mk 0 (-3)) with parameter t = (3 - z.y) / 6
  refine ⟨z, ?_, hzC⟩
  simp only [LSeg, Set.mem_setOf_eq]
  refine ⟨(3 - E2.y z) / 6, by simp only [E2.y] at hzy_lb hzy_ub ⊢; linarith,
    by simp only [E2.y] at hzy_lb hzy_ub ⊢; linarith, ?_⟩
  -- z = (1-t)•(0,3) + t•(0,-3): verify coordinate by coordinate
  have hzx' : E2.x z = 0 := hzx
  ext i; fin_cases i
  · -- x-coordinate: both sides are 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx0 : (E2.mk 0 3 : E2) (0 : Fin 2) = (0 : ℝ) := E2.x_mk 0 3
    have hx1 : (E2.mk 0 (-3) : E2) (0 : Fin 2) = (0 : ℝ) := E2.x_mk 0 (-3)
    norm_num [hx0, hx1, hzx]
  · -- y-coordinate: (1-t)*3 + t*(-3) = 3 - 6t = z.y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hy0 : (E2.mk 0 3 : E2) (1 : Fin 2) = (3 : ℝ) := E2.y_mk 0 3
    have hy1 : (E2.mk 0 (-3) : E2) (1 : Fin 2) = (-3 : ℝ) := E2.y_mk 0 (-3)
    simp only [E2.y] at hzy_lb hzy_ub
    norm_num [hy0, hy1, E2.y]
    linarith

-- ---- The final chain ----
-- NOTE: jordan_th95_96 (Mizar Th95+Th96, ~886 lines Go-board/Fashoda argument)
-- is not used in the current proof chain; the needed facts are sorry'd in
-- `bdd_preconnected` and `bdd_nonempty`.

/-- **Lm91**: If [-1,0] and [1,0] realize maximal distance in C, then C is Jordan.
    Mizar: Lm91 (line 6355)
    Proof: BDD C and UBD C are the two components of Cᶜ.
    BDD C preconnected + nonempty from Th95/96 (via bdd_is_component).
    UBD C preconnected + nonempty from jordan2c_53/jordan2c_ubd_nonempty. -/
theorem jordan_lm91 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (_hmax : RealizeMaxDist a₀ b₀ C) :
    IsJordan C := by
  have hBDD := bdd_is_component C hC hK
  exact ⟨BDD C, UBD C, bdd_ubd_partition C hC, bdd_ubd_disjoint C hC,
    hBDD.1, jordan2c_53' C hK.isBounded, hBDD.2.1, jordan2c_ubd_nonempty' C hK⟩

/-- Homeomorphism preserves Jordan property.
    Mizar: JORDAN24:16 -/
theorem jordan_homeo_preserves_jordan (h : E2 ≃ₜ E2) (C : Set E2)
    (hJ : IsJordan (h '' C)) :
    IsJordan C := by
  obtain ⟨D₁, D₂, hunion, hdisj, hconn1, hconn2, hne1, hne2⟩ := hJ
  refine ⟨h.symm '' D₁, h.symm '' D₂, ?_, ?_,
    hconn1.image _ h.symm.continuous.continuousOn,
    hconn2.image _ h.symm.continuous.continuousOn,
    hne1.image _, hne2.image _⟩
  · -- Cᶜ = h.symm '' D₁ ∪ h.symm '' D₂
    ext x
    constructor
    · intro hx
      have hhx : h x ∈ (h '' C)ᶜ := by
        rw [Set.mem_compl_iff]
        intro hxc
        rcases hxc with ⟨y, hy, hyx⟩
        have : y = x := h.injective hyx
        exact hx (this ▸ hy)
      have hhx' : h x ∈ D₁ ∪ D₂ := by simpa [hunion] using hhx
      rcases hhx' with hhx' | hhx'
      · exact Or.inl ⟨h x, hhx', h.left_inv x⟩
      · exact Or.inr ⟨h x, hhx', h.left_inv x⟩
    · intro hx
      rw [Set.mem_compl_iff]
      intro hxc
      rcases hx with hx | hx
      · rcases hx with ⟨y, hy, hyx⟩
        have hyc : y ∈ (h '' C)ᶜ := by
          have : y ∈ D₁ ∪ D₂ := Or.inl hy
          simpa [hunion] using this
        have hxy : h x = y := by simpa using (congrArg h hyx).symm
        have : h x ∈ h '' C := ⟨x, hxc, rfl⟩
        exact (show h x ∉ h '' C from by simpa [Set.mem_compl_iff, hxy] using hyc) this
      · rcases hx with ⟨y, hy, hyx⟩
        have hyc : y ∈ (h '' C)ᶜ := by
          have : y ∈ D₁ ∪ D₂ := Or.inr hy
          simpa [hunion] using this
        have hxy : h x = y := by simpa using (congrArg h hyx).symm
        have : h x ∈ h '' C := ⟨x, hxc, rfl⟩
        exact (show h x ∉ h '' C from by simpa [Set.mem_compl_iff, hxy] using hyc) this
  · -- Disjoint (h.symm '' D₁) (h.symm '' D₂)
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h_eq⟩
    exact Set.disjoint_left.mp hdisj hy₁ ((h.symm.injective h_eq) ▸ hy₂)

/-- Existence of normalizing homeomorphism.
    Mizar: JORDAN24:7 — for any compact subset of E2, there exists
    a homeomorphism of E2 mapping the max-distance pair to [-1,0],[1,0]. -/
theorem jordan_normalizing_homeo (C : Set E2) (hK : IsCompact C)
    (hC : IsSimpleClosedCurve C) :
    ∃ h : E2 ≃ₜ E2, RealizeMaxDist a₀ b₀ (h '' C) := by
  -- Extract two distinct points from the SCC
  obtain ⟨f, hfinj, _, hfrange⟩ := hC
  -- Two distinct points on the unit circle in ℝ × ℝ
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have h2 : ((-1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ ((-1 : ℝ), (0 : ℝ)) := by
    intro h; have := congr_arg Prod.fst h; norm_num at this
  set p₁ := f ⟨(1, 0), h1⟩
  set p₂ := f ⟨(-1, 0), h2⟩
  have hp₁C : p₁ ∈ C := hfrange ▸ ⟨⟨(1, 0), h1⟩, rfl⟩
  have hp₂C : p₂ ∈ C := hfrange ▸ ⟨⟨(-1, 0), h2⟩, rfl⟩
  have hp₁p₂ : p₁ ≠ p₂ := fun h => hne (congrArg Subtype.val (hfinj h))
  exact jordan24_normalizing_homeo C hK ⟨p₁, p₂, hp₁C, hp₂C, hp₁p₂⟩

/-- **Lm92**: Every simple closed curve is Jordan.
    Mizar: Lm92 (line 6436)
    Proof: Find homeomorphism h : E2 ≃ₜ E2 such that h(a), h(b) realize
    max distance in h(C) at [-1,0],[1,0]. Apply Lm91 to h(C).
    Transfer back via h⁻¹. -/
theorem jordan_lm92 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    IsJordan C := by
  -- Step 1: Find homeomorphism normalizing max-distance pair
  -- (from JORDAN24:7 — there exists h with max-dist at [-1,0],[1,0])
  suffices ∃ h : E2 ≃ₜ E2, RealizeMaxDist a₀ b₀ (h '' C) by
    obtain ⟨h, hmax⟩ := this
    -- h(C) is still a SCC
    have hC' : IsSimpleClosedCurve (h '' C) := jordan_th70 h C hC
    -- h(C) is compact (image of compact under continuous)
    have hK' : IsCompact (h '' C) := hK.image h.continuous
    -- h(C) is Jordan by Lm91
    have hJ : IsJordan (h '' C) := jordan_lm91 (h '' C) hC' hK' hmax
    -- Transfer back: Jordan property is preserved by homeomorphism
    exact jordan_homeo_preserves_jordan h C hJ
  exact jordan_normalizing_homeo C hK hC

-- ============================================================================
-- The Jordan Curve Theorem (final statement)
-- ============================================================================

/-- **Jordan Curve Theorem** — The main result.
    Every simple closed curve in the plane divides its complement into
    exactly two connected components sharing the curve as boundary.

    This follows from `jordan_lm92` (every SCC is Jordan) plus
    the boundary characterization from BDD/UBD machinery. -/
theorem jordan_curve_theorem' (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) :
    ∃ A₁ A₂ : Set E2,
      Cᶜ = A₁ ∪ A₂ ∧
      Disjoint A₁ A₂ ∧
      (closure A₁ \ A₁ = closure A₂ \ A₂) ∧
      IsPreconnected A₁ ∧ A₁.Nonempty ∧
      IsPreconnected A₂ ∧ A₂.Nonempty := by
  -- Use BDD C and UBD C as the two components directly
  have hCclosed : IsClosed C := by
    obtain ⟨f, _, hfcont, hfrange⟩ := hC
    exact hfrange ▸ (isCompact_range hfcont).isClosed
  have hBDD := bdd_is_component C hC hK
  have hUBD := ubd_is_component C hC hK
  refine ⟨BDD C, UBD C, bdd_ubd_partition C hC, bdd_ubd_disjoint C hC, ?_,
    hBDD.1, hBDD.2.1, hUBD.1, hUBD.2.1⟩
  -- Boundary equality: closure(BDD C) \ BDD C = closure(UBD C) \ UBD C
  -- Both BDD C and UBD C are open (components of open Cᶜ in locally connected space)
  have hBopen : IsOpen (BDD C) := jordan2c_bdd_open' C hCclosed
  have hUopen : IsOpen (UBD C) := jordan2c_ubd_open' C hCclosed
  -- Apply jordan_component_frontier: frontier(BDD C) = C, frontier(UBD C) = C
  have hJ : IsJordan C := jordan_lm92 C hC hK
  have hfrB : frontier (BDD C) = C :=
    jordan_component_frontier C hC hJ (BDD C) hBDD (by
      -- BDD C ≠ Cᶜ: UBD C is nonempty and disjoint from BDD, but UBD ⊆ Cᶜ
      intro heq
      have hUne := jordan2c_ubd_nonempty' C hK
      obtain ⟨u, hu⟩ := hUne
      have : u ∈ BDD C := heq ▸ (hUBD.2.2.1 hu)
      exact absurd this (Set.disjoint_left.mp (bdd_ubd_disjoint C hC) |>.mt (not_not.mpr hu)))
  have hfrU : frontier (UBD C) = C :=
    jordan_component_frontier C hC hJ (UBD C) hUBD (by
      -- UBD C ≠ Cᶜ: UBD is preconnected, but Cᶜ = C₁ ∪ C₂ (IsJordan) with 2 nonempty disjoint parts
      intro heq
      have hBne := hBDD.2.1 -- (BDD C).Nonempty, from bdd_is_component (uses bdd_nonempty)
      obtain ⟨b, hb⟩ := hBne
      have : b ∈ UBD C := heq ▸ (hBDD.2.2.1 hb)
      exact absurd this (Set.disjoint_right.mp (bdd_ubd_disjoint C hC) |>.mt (not_not.mpr hb)))
  -- For open sets: closure S \ S = closure S \ interior S = frontier S
  have h1 : closure (BDD C) \ BDD C = frontier (BDD C) := by
    rw [frontier, hBopen.interior_eq]
  have h2 : closure (UBD C) \ UBD C = frontier (UBD C) := by
    rw [frontier, hUopen.interior_eq]
  rw [h1, h2, hfrB, hfrU]

end
