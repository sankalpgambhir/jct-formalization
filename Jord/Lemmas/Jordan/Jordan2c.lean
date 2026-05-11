import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank


/-! # Bounded Domains and Unbounded Domains

Mizar article: JORDAN2C (Nakamura, Trybulec, Byliński)
Source: ~116 theorems about BDD, UBD, inside/outside components.

## Key results
- BDD and UBD partition the complement of a curve
- Complement of closed ball is connected (n ≥ 2)
- Open connected subsets of ℝⁿ are path-connected
- LeftComp = UBD, RightComp = BDD for special polygons
- Jordan ↔ complement splits into exactly 2 components with equal frontiers
-/
open Set Topology Filter

noncomputable section

-- ---- Basic component properties (Th1–Th18) ----

/-- Mizar Th1: An inside component is a subset of the complement. -/
theorem jordan2c_1 (B A : Set E2) (h : IsInsideComponentOf B A) : B ⊆ Aᶜ :=
  h.2.2.1

/-- Mizar Th2: An outside component is a subset of the complement. -/
theorem jordan2c_2 (B A : Set E2) (h : IsOutsideComponentOf B A) : B ⊆ Aᶜ :=
  h.2.2.1

/-- Mizar Th3: Inside components are bounded. -/
theorem jordan2c_3 (B A : Set E2) (h : IsInsideComponentOf B A) :
    Bornology.IsBounded B :=
  h.2.2.2.1

/-- Mizar Th4: Outside components are unbounded. -/
theorem jordan2c_4 (B A : Set E2) (h : IsOutsideComponentOf B A) :
    ¬Bornology.IsBounded B :=
  h.2.2.2.1

/-- Mizar Th5: Inside components are connected. -/
theorem jordan2c_5 (B A : Set E2) (h : IsInsideComponentOf B A) :
    IsPreconnected B :=
  h.1

/-- Mizar Th6: Outside components are connected. -/
theorem jordan2c_6 (B A : Set E2) (h : IsOutsideComponentOf B A) :
    IsPreconnected B :=
  h.1

/-- Mizar Th7: Inside components are nonempty. -/
theorem jordan2c_7 (B A : Set E2) (h : IsInsideComponentOf B A) :
    B.Nonempty :=
  h.2.1

/-- Mizar Th8: Outside components are nonempty. -/
theorem jordan2c_8 (B A : Set E2) (h : IsOutsideComponentOf B A) :
    B.Nonempty :=
  h.2.1

/-- Mizar Th9: An inside component is maximal connected in the complement. -/
theorem jordan2c_9 (B A : Set E2) (h : IsInsideComponentOf B A) (C : Set E2)
    (hC : IsPreconnected C) (hBC : B ⊆ C) (hCA : C ⊆ Aᶜ) :
    C = B :=
  h.2.2.2.2 C hC hBC hCA

/-- Mizar Th10: An outside component is maximal connected in the complement. -/
theorem jordan2c_10 (B A : Set E2) (h : IsOutsideComponentOf B A) (C : Set E2)
    (hC : IsPreconnected C) (hBC : B ⊆ C) (hCA : C ⊆ Aᶜ) :
    C = B :=
  h.2.2.2.2 C hC hBC hCA

/-- Mizar Th11: BDD A ⊆ Aᶜ. -/
theorem jordan2c_11 (A : Set E2) : BDD A ⊆ Aᶜ := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := hx
  exact hB.2.2.1 hxB

/-- Mizar Th12: UBD A ⊆ Aᶜ. -/
theorem jordan2c_12 (A : Set E2) : UBD A ⊆ Aᶜ := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := hx
  exact hB.2.2.1 hxB

/-- Mizar Th15: BDD A and UBD A are disjoint. -/
theorem jordan2c_15 (A : Set E2) : Disjoint (BDD A) (UBD A) := by
  rw [Set.disjoint_left]
  intro x ⟨Bi, hBi, hxBi⟩ ⟨Bo, hBo, hxBo⟩
  -- Bi is an inside (bounded) component, Bo is an outside (unbounded) component
  -- Both contain x, so their union is preconnected
  have hunion : IsPreconnected (Bi ∪ Bo) :=
    hBi.1.union' ⟨x, hxBi, hxBo⟩ hBo.1
  -- By maximality of Bi: Bi ∪ Bo = Bi (since Bi ⊆ Bi ∪ Bo ⊆ Aᶜ)
  have hBi_eq : Bi ∪ Bo = Bi :=
    hBi.2.2.2.2 _ hunion Set.subset_union_left
      (Set.union_subset hBi.2.2.1 hBo.2.2.1)
  -- Therefore Bo ⊆ Bi, contradicting Bo unbounded + Bi bounded
  have hBo_sub : Bo ⊆ Bi := hBi_eq ▸ Set.subset_union_right
  exact hBo.2.2.2.1 (hBi.2.2.2.1.subset hBo_sub)

/-- Mizar Th18: BDD A ∪ UBD A = Aᶜ. -/
theorem jordan2c_18 (A : Set E2) : BDD A ∪ UBD A = Aᶜ := by
  ext x
  constructor
  · rintro (⟨B, hB, hxB⟩ | ⟨B, hB, hxB⟩)
    · exact hB.2.2.1 hxB
    · exact hB.2.2.1 hxB
  · intro hx
    set B := connectedComponentIn Aᶜ x with hBdef
    have hpc : IsPreconnected B := isPreconnected_connectedComponentIn
    have hne : B.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hsub : B ⊆ Aᶜ := connectedComponentIn_subset _ _
    have hmax : ∀ D : Set E2, IsPreconnected D → B ⊆ D → D ⊆ Aᶜ → D = B := by
      intro D hD hBD hDC
      exact (hD.subset_connectedComponentIn (hBD (mem_connectedComponentIn hx)) hDC).antisymm hBD
    by_cases hbdd : Bornology.IsBounded B
    · left; exact ⟨B, ⟨hpc, hne, hsub, hbdd, hmax⟩, mem_connectedComponentIn hx⟩
    · right; exact ⟨B, ⟨hpc, hne, hsub, hbdd, hmax⟩, mem_connectedComponentIn hx⟩

-- ---- Complements of balls (Th20–Th40) ----

/-- Mizar Th38: The complement of a closed ball in ℝⁿ (n ≥ 2) is connected.
    Mathlib match: exact — `isConnected_compl_of_isClosed_of_subset_sphere` -/
theorem jordan2c_38 (c : E2) (r : ℝ) :
    IsConnected (Metric.closedBall c r)ᶜ := by
  have hrank : 1 < Module.rank ℝ E2 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ E2)
  rcases le_or_gt r 0 with hr | hr
  · rcases eq_or_lt_of_le hr with rfl | hr'
    · rw [Metric.closedBall_zero]
      exact isConnected_compl_singleton_of_one_lt_rank hrank c
    · rw [Metric.closedBall_eq_empty.mpr hr', Set.compl_empty]
      exact isConnected_univ
  · -- r > 0
    have hRle : (0 : ℝ) ≤ r + 1 := by linarith
    have hsph_pc : IsPreconnected (Metric.sphere c (r + 1)) :=
      isPreconnected_sphere hrank c (r + 1)
    have hsph_sub : Metric.sphere c (r + 1) ⊆ (Metric.closedBall c r)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
      linarith [Metric.mem_sphere.mp hx]
    obtain ⟨x₀, hx₀⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr hRle
    refine ⟨⟨x₀, hsph_sub hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    have hyc_pos : (0 : ℝ) < ‖y - c‖ := by linarith
    set y' := c + ((r + 1) / ‖y - c‖) • (y - c) with hy'_def
    have hy'_sph : y' ∈ Metric.sphere c (r + 1) := by
      rw [Metric.mem_sphere, dist_eq_norm, hy'_def]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (div_nonneg hRle hyc_pos.le)]
      exact div_mul_cancel₀ _ hyc_pos.ne'
    refine ⟨segment ℝ y y' ∪ Metric.sphere c (r + 1),
      Set.union_subset ?seg_sub hsph_sub,
      Set.mem_union_right _ hx₀,
      Set.mem_union_left _ (left_mem_segment ℝ y y'),
      (convex_segment (𝕜 := ℝ) y y').isPreconnected.union'
        ⟨y', right_mem_segment ℝ y y', hy'_sph⟩ hsph_pc⟩
    case seg_sub =>
      intro p hp
      rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm]
      rw [segment_eq_image ℝ y y'] at hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
      have key : (1 - t) • y + t • y' - c = ((1 - t) + t * ((r + 1) / ‖y - c‖)) • (y - c) := by
        simp only [hy'_def, smul_add, smul_sub, sub_smul, add_smul, one_smul, mul_smul]
        abel
      have hnn := add_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (mul_nonneg ht0 (div_nonneg (by linarith : (0:ℝ) ≤ r + 1) hyc_pos.le))
      rw [key, norm_smul, Real.norm_of_nonneg hnn]
      nlinarith [mul_le_mul_of_nonneg_left hy.le (by linarith : (0:ℝ) ≤ 1 - t), div_mul_cancel₀ (r + 1) hyc_pos.ne']

/-- Mizar Th40: The complement of an open ball in ℝⁿ (n ≥ 2) is connected. -/
theorem jordan2c_40 (c : E2) (r : ℝ) :
    IsConnected (Metric.ball c r)ᶜ := by
  have hrank : 1 < Module.rank ℝ E2 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ E2)
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr, Set.compl_empty]
    exact isConnected_univ
  · -- r > 0
    have hRle : (0 : ℝ) ≤ r := hr.le
    have hsph_pc : IsPreconnected (Metric.sphere c r) :=
      isPreconnected_sphere hrank c r
    have hsph_sub : Metric.sphere c r ⊆ (Metric.ball c r)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]
      exact (Metric.mem_sphere.mp hx).ge
    obtain ⟨x₀, hx₀⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr hRle
    refine ⟨⟨x₀, hsph_sub hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm] at hy
    have hyc_pos : (0 : ℝ) < ‖y - c‖ := by linarith
    set y' := c + (r / ‖y - c‖) • (y - c) with hy'_def
    have hy'_sph : y' ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, dist_eq_norm, hy'_def]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (div_nonneg hRle hyc_pos.le)]
      exact div_mul_cancel₀ _ hyc_pos.ne'
    refine ⟨segment ℝ y y' ∪ Metric.sphere c r,
      Set.union_subset ?seg_sub hsph_sub,
      Set.mem_union_right _ hx₀,
      Set.mem_union_left _ (left_mem_segment ℝ y y'),
      (convex_segment (𝕜 := ℝ) y y').isPreconnected.union'
        ⟨y', right_mem_segment ℝ y y', hy'_sph⟩ hsph_pc⟩
    case seg_sub =>
      intro p hp
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
      rw [segment_eq_image ℝ y y'] at hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
      have key : (1 - t) • y + t • y' - c = ((1 - t) + t * (r / ‖y - c‖)) • (y - c) := by
        simp only [hy'_def, smul_add, smul_sub, sub_smul, add_smul, one_smul, mul_smul]
        abel
      have hnn := add_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (mul_nonneg ht0 (div_nonneg hRle hyc_pos.le))
      rw [key, norm_smul, Real.norm_of_nonneg hnn]
      nlinarith [mul_le_mul_of_nonneg_left hy (by linarith : (0:ℝ) ≤ 1 - t), div_mul_cancel₀ r hyc_pos.ne']

-- ---- Connected/unbounded sets and components (Th41–Th53) ----

/-- Mizar Th48: A connected unbounded set disjoint from Q lies in an outside
    component of Q.
    Proof: Take x ∈ W, let B = connectedComponentIn Qᶜ x. W ⊆ B since
    W preconnected. B unbounded since W ⊆ B. B is an outside component. -/
theorem jordan2c_48 (Q W : Set E2) (hW_conn : IsConnected W)
    (hW_unbd : ¬Bornology.IsBounded W) (hW_disj : Disjoint W Q) :
    ∃ B, IsOutsideComponentOf B Q ∧ W ⊆ B := by
  have hWQ : W ⊆ Qᶜ := hW_disj.subset_compl_right
  obtain ⟨x, hxW⟩ := hW_conn.nonempty
  have hxQ : x ∈ Qᶜ := hWQ hxW
  let B := connectedComponentIn Qᶜ x
  have hWB : W ⊆ B := hW_conn.isPreconnected.subset_connectedComponentIn hxW hWQ
  have hBunbd : ¬Bornology.IsBounded B := fun hb => hW_unbd (hb.subset hWB)
  have hBmax : ∀ D, IsPreconnected D → B ⊆ D → D ⊆ Qᶜ → D = B :=
    fun D hD hBD hDQ =>
      (hD.subset_connectedComponentIn (hBD (mem_connectedComponentIn hxQ)) hDQ).antisymm hBD
  exact ⟨B,
    ⟨isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hxQ⟩,
     connectedComponentIn_subset _ _, hBunbd, hBmax⟩,
    hWB⟩

/-- Mizar Th53: For A bounded (n ≥ 2), UBD A is itself a single outside
    component (and is connected).
    Proof: Let W = (closedBall 0 R)ᶜ ⊇ complement of A. W is connected (Th38)
    and unbounded, so by Th48, W ⊆ some outside component B₀. Any other outside
    component B is unbounded, hence meets W, hence B = B₀. -/
theorem jordan2c_53 (A : Set E2) (hA : Bornology.IsBounded A) :
    IsPreconnected (UBD A) := by
  -- Get R such that A ⊆ closedBall 0 R
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : E2)
  -- W = (closedBall 0 R)ᶜ is connected
  have hWconn : IsConnected (Metric.closedBall (0 : E2) R)ᶜ := jordan2c_38 0 R
  -- W ⊆ Aᶜ
  have hWsub : (Metric.closedBall (0 : E2) R)ᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr hR
  -- W is unbounded
  have hWunbd : ¬Bornology.IsBounded (Metric.closedBall (0 : E2) R)ᶜ := by
    intro hb
    have : Bornology.IsBounded ((Metric.closedBall (0 : E2) R)ᶜ ∪ Metric.closedBall (0 : E2) R) :=
      hb.union Metric.isBounded_closedBall
    rw [Set.compl_union_self] at this
    exact NormedSpace.unbounded_univ ℝ E2 this
  -- W disjoint from A
  have hWdisj : Disjoint (Metric.closedBall (0 : E2) R)ᶜ A :=
    disjoint_compl_left.mono_right hR
  -- By Th48, W ⊆ some outside component B₀
  obtain ⟨B₀, hB₀out, hWB₀⟩ := jordan2c_48 A _ hWconn hWunbd hWdisj
  -- Show B₀ = UBD A (all outside components equal B₀)
  suffices h : UBD A = B₀ from h ▸ hB₀out.1
  ext x; constructor
  · rintro ⟨B, hBout, hxB⟩
    -- B is an outside component containing x
    -- B is unbounded, hence not ⊆ closedBall 0 R
    have : ¬B ⊆ Metric.closedBall (0 : E2) R :=
      fun hsub => hBout.2.2.2.1 (Metric.isBounded_closedBall.subset hsub)
    -- So ∃ z ∈ B ∩ W
    rw [Set.not_subset] at this; obtain ⟨z, hzB, hzW⟩ := this
    -- z ∈ B ∩ B₀ (since z ∈ W ⊆ B₀)
    have hzB₀ : z ∈ B₀ := hWB₀ hzW
    -- B ∪ B₀ is preconnected (both preconnected, share z)
    have hunion : IsPreconnected (B ∪ B₀) :=
      hBout.1.union' ⟨z, hzB, hzB₀⟩ hB₀out.1
    -- By maximality of B: B ∪ B₀ = B, i.e., B₀ ⊆ B
    have hB₀B : B₀ ⊆ B := by
      have := hBout.2.2.2.2 _ hunion Set.subset_union_left
        (Set.union_subset hBout.2.2.1 hB₀out.2.2.1)
      exact this ▸ Set.subset_union_right
    -- By maximality of B₀: B ∪ B₀ = B₀, i.e., B ⊆ B₀
    have hBB₀ : B ⊆ B₀ := by
      have := hB₀out.2.2.2.2 _ hunion Set.subset_union_right
        (Set.union_subset hBout.2.2.1 hB₀out.2.2.1)
      exact this ▸ Set.subset_union_left
    exact hBB₀ hxB
  · intro hx
    exact ⟨B₀, hB₀out, hx⟩

-- ---- Open sets are path-connected (Th62–Th65) ----

/-- Mizar Th62–63: A connected open subset of ℝⁿ is path-connected.
    Mathlib match: exact — `IsOpen.isConnected_iff_isPathConnected` -/
theorem jordan2c_62 (U : Set E2) (hU : IsOpen U) (hC : IsConnected U) :
    IsPathConnected U :=
  hU.isConnected_iff_isPathConnected.mp hC

/-- Mizar Th65: Open subspace of ℝⁿ is locally connected.
    Mathlib match: exact — `isLocPathConnected_of_isOpen` -/
theorem jordan2c_65 (U : Set E2) (hU : IsOpen U) :
    ∀ x ∈ U, ∀ V ∈ nhdsWithin x U, ∃ W ∈ nhdsWithin x U,
      W ⊆ V ∧ IsPathConnected W := by
  intro x hx V hV
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hV ⊢
  obtain ⟨W, ⟨hWnhds, hWpc, _⟩, hWV⟩ := (pathConnected_subset_basis hU hx).mem_iff.mp hV
  exact ⟨W, hWnhds, hWV, hWpc⟩

-- ---- LeftComp / RightComp (Th72–Th79) ----
-- jordan2c_79a, jordan2c_79b moved to Jordan2c_GoBoard.lean
-- (LeftComp/RightComp ↔ UBD/BDD for special polygons; requires Go-board machinery)

-- ---- Jordan characterization (Th80–Th86) ----
-- jordan2c_82 moved to Jordan2c_GoBoard.lean
-- (frontier characterization from IsJordan; proved directly in JordanProof.lean)

/-- Mizar Th86: L~f is boundary of ℝ² for any FinSequence of points. -/
theorem jordan2c_86 (f : List E2) (hf : f.length ≥ 2) :
    IsClosed (polyline f) := by
  unfold polyline
  apply isClosed_biUnion_finset
  intro i hi
  simp only [LSeg']
  split
  · -- Each segment is the continuous image of [0,1], hence compact, hence closed
    rename_i h
    have : LSeg (f[i]'h.1) (f[i + 1]'h.2) =
        (fun t : ℝ => (1 - t) • (f[i]'h.1) + t • (f[i + 1]'h.2)) '' Set.Icc 0 1 := by
      ext r; simp only [LSeg, Set.mem_setOf, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ht0, ht1, rfl⟩; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨t, ht0, ht1, rfl⟩
    rw [this]
    exact (IsCompact.image isCompact_Icc
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).isClosed
  · exact isClosed_empty

-- ---- BDD properties (Th87–Th100) ----

/-- Mizar Th90: A bounded → BDD A is bounded.
    Proof by contradiction: if BDD A unbounded, take q ∈ BDD A outside a ball
    containing A. q is in some inside component B (bounded). But the complement
    of the ball is connected and unbounded, and meets B at q. By maximality,
    the complement ⊆ B, making B unbounded — contradiction. -/
theorem jordan2c_90 (A : Set E2) (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (BDD A) := by
  -- Get R such that A ⊆ closedBall 0 R
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : E2)
  -- BDD A ⊆ Aᶜ ⊆ (closedBall 0 R)ᶜ ∪ closedBall 0 R, but actually BDD A ⊆ Aᶜ
  -- We show BDD A ⊆ closedBall 0 R by contradiction
  rw [Metric.isBounded_iff_subset_closedBall 0]
  by_contra h
  simp only [not_exists, Set.not_subset] at h
  -- For any radius, BDD A escapes; take radius R
  obtain ⟨q, hqBDD, hqR⟩ := h R
  -- q ∈ BDD A means q is in some inside component B
  obtain ⟨B, hBin, hqB⟩ := hqBDD
  -- B is bounded (inside component)
  have hBbdd : Bornology.IsBounded B := hBin.2.2.2.1
  -- q ∉ closedBall 0 R, so q ∈ (closedBall 0 R)ᶜ
  -- (closedBall 0 R)ᶜ is connected (Th38) and unbounded
  have hWconn := jordan2c_38 (0 : E2) R
  -- (closedBall 0 R)ᶜ ⊆ Aᶜ
  have hWsub : (Metric.closedBall (0 : E2) R)ᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr hR
  -- q ∈ (closedBall 0 R)ᶜ ∩ B
  have hqW : q ∈ (Metric.closedBall (0 : E2) R)ᶜ := hqR
  -- B ∪ (closedBall 0 R)ᶜ is preconnected, in Aᶜ, contains B
  have hunion : IsPreconnected (B ∪ (Metric.closedBall (0 : E2) R)ᶜ) :=
    hBin.1.union' ⟨q, hqB, hqW⟩ hWconn.isPreconnected
  -- By maximality of B: B ∪ W = B
  have hBW := hBin.2.2.2.2 _ hunion Set.subset_union_left
    (Set.union_subset hBin.2.2.1 hWsub)
  -- So W ⊆ B, making B unbounded
  have : (Metric.closedBall (0 : E2) R)ᶜ ⊆ B := hBW ▸ Set.subset_union_right
  -- But W is unbounded
  have hWunbd : ¬Bornology.IsBounded (Metric.closedBall (0 : E2) R)ᶜ := by
    intro hb
    have : Bornology.IsBounded ((Metric.closedBall (0 : E2) R)ᶜ ∪ Metric.closedBall (0 : E2) R) :=
      hb.union Metric.isBounded_closedBall
    rw [Set.compl_union_self] at this
    exact NormedSpace.unbounded_univ ℝ E2 this
  exact hWunbd (hBbdd.subset this)

-- jordan2c_92 moved to Jordan2c_GoBoard.lean
-- (BDD is inside component for Jordan set; proved directly in JordanProof.lean)

-- ---- Halflines/registrations (Th100–Th109) ----

/-- Mizar Th109: C compact, W connected unbounded, W ∩ C = ∅ → W ⊆ UBD C.
    Proof: W ⊆ Cᶜ. Take x ∈ W, let B = connectedComponentIn Cᶜ x.
    Then W ⊆ B (by preconnectedness), B is unbounded, so B is an outside component. -/
theorem jordan2c_109 (C W : Set E2) (hK : IsCompact C) (hW : IsConnected W)
    (hU : ¬Bornology.IsBounded W) (hd : Disjoint W C) :
    W ⊆ UBD C := by
  have hWC : W ⊆ Cᶜ := hd.subset_compl_right
  obtain ⟨x, hxW⟩ := hW.nonempty
  have hxC : x ∈ Cᶜ := hWC hxW
  let B := connectedComponentIn Cᶜ x
  have hWB : W ⊆ B := hW.isPreconnected.subset_connectedComponentIn hxW hWC
  have hBunbd : ¬Bornology.IsBounded B := fun hb => hU (hb.subset hWB)
  have hBmax : ∀ D, IsPreconnected D → B ⊆ D → D ⊆ Cᶜ → D = B :=
    fun D hD hBD hDC =>
      (hD.subset_connectedComponentIn (hBD (mem_connectedComponentIn hxC)) hDC).antisymm hBD
  have hBout : IsOutsideComponentOf B C :=
    ⟨isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hxC⟩,
     connectedComponentIn_subset _ _, hBunbd, hBmax⟩
  intro w hw
  exact ⟨B, hBout, hWB hw⟩

-- ---- Registrations: BDD/UBD of closed are open, UBD of compact is connected ----

/-- BDD of a closed set is open. (Mizar cluster registration)
    Each inside component is connectedComponentIn Aᶜ x, which is open
    since Aᶜ is open and E2 is locally connected. -/
theorem jordan2c_bdd_open (A : Set E2) (hA : IsClosed A) :
    IsOpen (BDD A) := by
  apply isOpen_sUnion
  intro B hB
  obtain ⟨hpc, ⟨x, hxB⟩, hsub, _, hmax⟩ := hB
  have hxAc : x ∈ Aᶜ := hsub hxB
  have : B = connectedComponentIn Aᶜ x :=
    (hmax _ isPreconnected_connectedComponentIn
      (hpc.subset_connectedComponentIn hxB hsub)
      (connectedComponentIn_subset _ _)).symm
  rw [this]
  exact hA.isOpen_compl.connectedComponentIn

/-- UBD of a closed set is open. (Mizar cluster registration)
    Same proof as BDD: each outside component = connectedComponentIn Aᶜ x. -/
theorem jordan2c_ubd_open (A : Set E2) (hA : IsClosed A) :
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

/-- UBD of a compact set is nonempty. (Mizar cluster registration) -/
theorem jordan2c_ubd_nonempty (A : Set E2) (hK : IsCompact A) :
    (UBD A).Nonempty := by
  have hbdd : Bornology.IsBounded A := hK.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E2)
  -- Use the upward ray S = {z | z.x = 0 ∧ z.y ≥ R + 1}
  -- as a preconnected unbounded subset of Aᶜ
  let S : Set E2 := {z | E2.x z = 0 ∧ E2.y z ≥ R + 1}
  let q : E2 := E2.mk 0 (R + 1)
  have hqS : q ∈ S := ⟨E2.x_mk 0 (R + 1), ge_of_eq (E2.y_mk 0 (R + 1))⟩
  -- S ⊆ Aᶜ: any z ∈ S has z.y ≥ R + 1,
  -- so ‖z 1‖ ≥ z 1 ≥ R + 1 > R ≥ ‖z‖ (if z ∈ A), contradiction
  have hSsub : S ⊆ Aᶜ := by
    intro z hz hzA
    have hball := hR hzA
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hle : ‖(z : E2) 1‖ ≤ ‖z‖ := PiLp.norm_apply_le z 1
    have hzy : (z : E2) 1 ≥ R + 1 := hz.2
    simp only [Real.norm_eq_abs] at hzy hle
    nlinarith [le_abs_self (z 1)]
  -- S is preconnected (S is a convex set)
  have hSpre : IsPreconnected S := by
    apply Convex.isPreconnected
    intro p hp q' hq' s t hs ht hst
    obtain ⟨hp0 : (p : E2) 0 = 0, hp1 : (p : E2) 1 ≥ R + 1⟩ := hp
    obtain ⟨hq'0 : (q' : E2) 0 = 0, hq'1 : (q' : E2) 1 ≥ R + 1⟩ := hq'
    refine ⟨show (s • p + t • q') 0 = 0 from ?_, show (s • p + t • q') 1 ≥ R + 1 from ?_⟩
    · simp [hp0, hq'0]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : s * (R + 1) ≤ s * (p : E2) 1 := mul_le_mul_of_nonneg_left hp1 hs
      have h2 : t * (R + 1) ≤ t * (q' : E2) 1 := mul_le_mul_of_nonneg_left hq'1 ht
      linarith [show s * (R + 1) + t * (R + 1) = R + 1 from by rw [← add_mul, hst, one_mul]]
  -- S is unbounded (same argument as `unbounded_upward_ray`)
  have hSunbd : ¬Bornology.IsBounded S := by
    rw [Metric.isBounded_iff]; push Not; intro C
    set N := max C 0 + 1 with hNdef
    have hN_pos : 0 < N := by simp [hNdef]; linarith [le_max_right C (0 : ℝ)]
    have hN_gt : C < N := by simp [hNdef]; linarith [le_max_left C (0 : ℝ)]
    refine ⟨E2.mk 0 (R + 1), ⟨E2.x_mk 0 _, ge_of_eq (E2.y_mk 0 (R + 1))⟩,
            E2.mk 0 (R + 1 + N), ⟨E2.x_mk 0 _, by rw [E2.y_mk]; linarith⟩, ?_⟩
    have h_coord :
        dist ((E2.mk 0 (R + 1) : E2) 1) ((E2.mk 0 (R + 1 + N) : E2) 1) = N := by
      rw [show (E2.mk 0 (R + 1) : E2) 1 = R + 1 from E2.y_mk 0 _,
          show (E2.mk 0 (R + 1 + N) : E2) 1 = R + 1 + N from E2.y_mk 0 _,
          Real.dist_eq, show R + 1 - (R + 1 + N) = -N by ring,
          abs_neg, abs_of_nonneg (le_of_lt hN_pos)]
    linarith [PiLp.dist_apply_le (E2.mk 0 (R + 1) : E2) (E2.mk 0 (R + 1 + N) : E2) 1]
  -- Build the outside component B = connectedComponentIn Aᶜ q
  let B := connectedComponentIn Aᶜ q
  have hqAc : q ∈ Aᶜ := hSsub hqS
  have hBpre : IsPreconnected B := isPreconnected_connectedComponentIn
  have hBne : B.Nonempty := ⟨q, mem_connectedComponentIn hqAc⟩
  have hBsub : B ⊆ Aᶜ := connectedComponentIn_subset _ _
  -- S ⊆ B since S is preconnected, q ∈ S, and S ⊆ Aᶜ
  have hSB : S ⊆ B := hSpre.subset_connectedComponentIn hqS hSsub
  have hBunbd : ¬Bornology.IsBounded B := fun hb => hSunbd (hb.subset hSB)
  have hBmax : ∀ D : Set E2, IsPreconnected D → B ⊆ D → D ⊆ Aᶜ → D = B :=
    fun D hD hBD hDC =>
      (hD.subset_connectedComponentIn
        (hBD (mem_connectedComponentIn hqAc)) hDC).antisymm hBD
  exact ⟨q, B, ⟨hBpre, hBne, hBsub, hBunbd, hBmax⟩, mem_connectedComponentIn hqAc⟩

/-- UBD of a compact set is connected. (Mizar cluster registration) -/
theorem jordan2c_ubd_connected (A : Set E2) (hK : IsCompact A) :
    IsConnected (UBD A) :=
  ⟨jordan2c_ubd_nonempty A hK, jordan2c_53 A hK.isBounded⟩

end
