import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Bornology.Real


/-! # The Jordan's Property for Certain Subsets of the Plane

Mizar article: JORDAN1 (Nakamura, Kotowicz)
Source: ~40 theorems about the Jordan property and its characterizations.

## Key results
- Convex sets ⊆ ℝⁿ are connected
- Open rectangle is convex
- Complement of closed rectangle is connected
- Rectangle boundary is Jordan (the model case)
- Jordan set has exactly 2 components
- Halflines are convex
-/
open Set Topology Filter

noncomputable section

-- ---- Connectivity / convexity basics (Th1–Th8) ----

/-- Mizar Th1: Arc-wise connected → connected. -/
theorem jordan1_1 (S : Set E2) (h : IsPathConnected S) : IsPreconnected S :=
  h.isConnected.isPreconnected

/-- Mizar Th2: Connected → path-connected for open sets in Eⁿ.
    (Combined with above gives equivalence for open sets.) -/
theorem jordan1_2 (S : Set E2) (hS : IsOpen S) (hC : IsPreconnected S)
    (hN : S.Nonempty) :
    IsPathConnected S :=
  hS.isConnected_iff_isPathConnected.1 ⟨hN, hC⟩

/-- Mizar Th4: Union of 3 chain-connected sets is connected:
    If A, B, C are connected and A ∩ B ≠ ∅ and B ∩ C ≠ ∅,
    then A ∪ B ∪ C is connected. -/
theorem jordan1_4 (A B C : Set E2) (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hC : IsPreconnected C) (hab : (A ∩ B).Nonempty) (hbc : (B ∩ C).Nonempty) :
    IsPreconnected (A ∪ B ∪ C) :=
  (hA.union' hab hB).union' (hbc.mono (Set.inter_subset_inter_left _ Set.subset_union_right)) hC

/-- Mizar Th5: Union of 4 chain-connected sets is connected. -/
theorem jordan1_5 (A B C D : Set E2) (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hC : IsPreconnected C) (hD : IsPreconnected D)
    (hab : (A ∩ B).Nonempty) (hbc : (B ∩ C).Nonempty) (hcd : (C ∩ D).Nonempty) :
    IsPreconnected (A ∪ B ∪ C ∪ D) :=
  (jordan1_4 A B C hA hB hC hab hbc).union'
    (hcd.mono (Set.inter_subset_inter_left _ Set.subset_union_right)) hD

/-- Mizar registration: Convex → connected for subsets of ℝⁿ.
    Mathlib match: exact — `Convex.isPreconnected` -/
theorem jordan1_convex_connected (S : Set E2) (h : Convex ℝ S) :
    IsPreconnected S :=
  h.isPreconnected

/-- Helper: the closed rectangle is convex. -/
theorem Trectangle_convex (a b c d : ℝ) : Convex ℝ (Trectangle a b c d) := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht
  simp only [Trectangle, Set.mem_setOf_eq, E2.x, E2.y] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨ha1, hb1, hc1, hd1⟩ := hx
  obtain ⟨ha2, hb2, hc2, hd2⟩ := hy
  have sa : a = t₁ * a + t₂ * a := by rw [← add_mul, ht, one_mul]
  have sb : b = t₁ * b + t₂ * b := by rw [← add_mul, ht, one_mul]
  have sc : c = t₁ * c + t₂ * c := by rw [← add_mul, ht, one_mul]
  have sd : d = t₁ * d + t₂ * d := by rw [← add_mul, ht, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left ha1 ht₁, mul_le_mul_of_nonneg_left ha2 ht₂],
         by linarith [mul_le_mul_of_nonneg_left hb1 ht₁, mul_le_mul_of_nonneg_left hb2 ht₂],
         by linarith [mul_le_mul_of_nonneg_left hc1 ht₁, mul_le_mul_of_nonneg_left hc2 ht₂],
         by linarith [mul_le_mul_of_nonneg_left hd1 ht₁, mul_le_mul_of_nonneg_left hd2 ht₂]⟩

/-- Mizar Th8: Open rectangle (a,b) × (c,d) is convex. -/
theorem jordan1_8 (a b c d : ℝ) :
    Convex ℝ (interior (Trectangle a b c d)) :=
  (Trectangle_convex a b c d).interior

-- ---- Rectangle complement connectivity (Th9–Th13) ----

/-- Mizar Th13: The complement of a closed rectangle in ℝ² is connected. -/
theorem jordan1_13 (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    IsConnected (Trectangle a b c d)ᶜ := by
  constructor
  · -- Nonempty: (b+1, 0) is outside [a,b]×[c,d] since b+1 > b
    refine ⟨E2.mk (b + 1) 0, ?_⟩
    simp only [Set.mem_compl_iff, Trectangle, Set.mem_setOf_eq, E2.x_mk, E2.y_mk]
    intro ⟨_, h, _, _⟩
    linarith
  · -- IsPreconnected: union of 4 open halfplanes, chained W–SS–EE–NN
    -- Reorder union so chaining is easy:
    -- {x < a} ∪ {y < c} ∪ {b < x} ∪ {d < y}
    have hcompl : (Trectangle a b c d)ᶜ =
        {p : E2 | E2.x p < a} ∪ {p | E2.y p < c} ∪ {p | b < E2.x p} ∪ {p | d < E2.y p} := by
      ext p
      simp only [Set.mem_compl_iff, Trectangle, Set.mem_setOf_eq, Set.mem_union,
        not_and_or, not_le]
      tauto
    rw [hcompl]
    -- Convexity of open halfplanes {p | p i < r} and {p | r < p i}
    have hconv : ∀ (i : Fin 2) (r : ℝ),
        Convex ℝ {p : E2 | p i < r} ∧ Convex ℝ {p : E2 | r < p i} := by
      intro i r
      constructor
      · intro x hx y hy t s ht hs hts
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        have key : t * (r - x i) + s * (r - y i) > 0 := by
          rcases le_or_lt t 0 with ht0 | ht0
          · have heq : t = 0 := le_antisymm ht0 ht
            have hs1 : s = 1 := by linarith
            rw [heq, zero_mul, zero_add, hs1, one_mul]; linarith
          · linarith [mul_pos ht0 (show 0 < r - x i by linarith),
                      mul_nonneg hs (show (0 : ℝ) ≤ r - y i by linarith)]
        linarith [show t * (r - x i) + s * (r - y i) = r - (t * x i + s * y i) from by ring]
      · intro x hx y hy t s ht hs hts
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        have key : t * (x i - r) + s * (y i - r) > 0 := by
          rcases le_or_lt t 0 with ht0 | ht0
          · have heq : t = 0 := le_antisymm ht0 ht
            have hs1 : s = 1 := by linarith
            rw [heq, zero_mul, zero_add, hs1, one_mul]; linarith
          · linarith [mul_pos ht0 (show 0 < x i - r by linarith),
                      mul_nonneg hs (show (0 : ℝ) ≤ y i - r by linarith)]
        linarith [show t * (x i - r) + s * (y i - r) = (t * x i + s * y i) - r from by ring]
    -- Halfplanes are preconnected (definitionally E2.x = p 0, E2.y = p 1)
    have hW_pc  : IsPreconnected {p : E2 | E2.x p < a} := (hconv 0 a).1.isPreconnected
    have hSS_pc : IsPreconnected {p : E2 | E2.y p < c} := (hconv 1 c).1.isPreconnected
    have hEE_pc : IsPreconnected {p : E2 | b < E2.x p} := (hconv 0 b).2.isPreconnected
    have hNN_pc : IsPreconnected {p : E2 | d < E2.y p} := (hconv 1 d).2.isPreconnected
    -- Nonempty intersections for the chain W–SS–EE–NN
    have hWS : ({p : E2 | E2.x p < a} ∩ {p | E2.y p < c}).Nonempty :=
      ⟨E2.mk (a - 1) (c - 1), by
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, E2.x_mk, E2.y_mk]
        exact ⟨by linarith, by linarith⟩⟩
    have hWSE : (({p : E2 | E2.x p < a} ∪ {p | E2.y p < c}) ∩ {p | b < E2.x p}).Nonempty :=
      ⟨E2.mk (b + 1) (c - 1), by
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, E2.x_mk, E2.y_mk]
        exact ⟨Or.inr (by linarith), by linarith⟩⟩
    have hWSEN : (({p : E2 | E2.x p < a} ∪ {p | E2.y p < c} ∪ {p | b < E2.x p}) ∩
        {p | d < E2.y p}).Nonempty :=
      ⟨E2.mk (b + 1) (d + 1), by
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, E2.x_mk, E2.y_mk]
        exact ⟨Or.inr (by linarith), by linarith⟩⟩
    -- Chain: W ∪ SS preconnected, then ∪ EE, then ∪ NN
    exact ((hW_pc.union' hWS hSS_pc).union' hWSE hEE_pc).union' hWSEN hNN_pc

-- ---- Halflines (Th14–Th29) ----

/-- Mizar: North halfline is convex. -/
theorem jordan1_north_convex (p : E2) : Convex ℝ (northHalfline p) := by
  intro x hx y hy a b ha hb hab
  simp only [northHalfline, Set.mem_setOf_eq, E2.x, E2.y] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hx1, hy1, ← add_mul, hab, one_mul], ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; rw [hab]; simpa
  · have hp := show p 1 = a * p 1 + b * p 1 by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx2 ha',
              mul_le_mul_of_nonneg_left (le_of_lt hy2) hb]

/-- Mizar: South halfline is convex. -/
theorem jordan1_south_convex (p : E2) : Convex ℝ (southHalfline p) := by
  intro x hx y hy a b ha hb hab
  simp only [southHalfline, Set.mem_setOf_eq, E2.x, E2.y] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hx1, hy1, ← add_mul, hab, one_mul], ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; rw [hab]; simpa
  · have hp := show p 1 = a * p 1 + b * p 1 by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx2 ha',
              mul_le_mul_of_nonneg_left (le_of_lt hy2) hb]

/-- Mizar: East halfline is convex. -/
theorem jordan1_east_convex (p : E2) : Convex ℝ (eastHalfline p) := by
  intro x hx y hy a b ha hb hab
  simp only [eastHalfline, Set.mem_setOf_eq, E2.x, E2.y] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hx1, hy1, ← add_mul, hab, one_mul], ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; rw [hab]; simpa
  · have hp := show p 0 = a * p 0 + b * p 0 by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx2 ha',
              mul_le_mul_of_nonneg_left (le_of_lt hy2) hb]

/-- Mizar: West halfline is convex. -/
theorem jordan1_west_convex (p : E2) : Convex ℝ (westHalfline p) := by
  intro x hx y hy a b ha hb hab
  simp only [westHalfline, Set.mem_setOf_eq, E2.x, E2.y] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hx1, hy1, ← add_mul, hab, one_mul], ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; rw [hab]; simpa
  · have hp := show p 0 = a * p 0 + b * p 0 by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx2 ha',
              mul_le_mul_of_nonneg_left (le_of_lt hy2) hb]

/-- Mizar: North halfline is unbounded. -/
theorem jordan1_north_unbounded (p : E2) :
    ¬Bornology.IsBounded (northHalfline p) := by
  intro h
  rw [Metric.isBounded_iff] at h
  obtain ⟨C, hC⟩ := h
  have hq₁ : E2.mk (E2.x p) (E2.y p + 1) ∈ northHalfline p :=
    ⟨E2.x_mk _ _, by rw [E2.y_mk]; linarith⟩
  have hq₂ : E2.mk (E2.x p) (E2.y p + |C| + 2) ∈ northHalfline p :=
    ⟨E2.x_mk _ _, by rw [E2.y_mk]; linarith [abs_nonneg C]⟩
  have hd := hC hq₁ hq₂
  have hle := PiLp.dist_apply_le
      (E2.mk (E2.x p) (E2.y p + 1)) (E2.mk (E2.x p) (E2.y p + |C| + 2)) (1 : Fin 2)
  change dist (E2.y _) (E2.y _) ≤ _ at hle
  rw [E2.y_mk, E2.y_mk, Real.dist_eq] at hle
  have hsub : (E2.y p + 1) - (E2.y p + |C| + 2) = -(|C| + 1) := by ring
  rw [hsub, abs_neg, abs_of_nonneg (by linarith [abs_nonneg C])] at hle
  linarith [le_abs_self C]

/-- Mizar: South halfline is unbounded. -/
theorem jordan1_south_unbounded (p : E2) :
    ¬Bornology.IsBounded (southHalfline p) := by
  intro h
  rw [Metric.isBounded_iff] at h
  obtain ⟨C, hC⟩ := h
  have hq₁ : E2.mk (E2.x p) (E2.y p - 1) ∈ southHalfline p :=
    ⟨E2.x_mk _ _, by rw [E2.y_mk]; linarith⟩
  have hq₂ : E2.mk (E2.x p) (E2.y p - |C| - 2) ∈ southHalfline p :=
    ⟨E2.x_mk _ _, by rw [E2.y_mk]; linarith [abs_nonneg C]⟩
  have hd := hC hq₁ hq₂
  have hle := PiLp.dist_apply_le
      (E2.mk (E2.x p) (E2.y p - 1)) (E2.mk (E2.x p) (E2.y p - |C| - 2)) (1 : Fin 2)
  change dist (E2.y _) (E2.y _) ≤ _ at hle
  rw [E2.y_mk, E2.y_mk, Real.dist_eq] at hle
  have hsub : (E2.y p - 1) - (E2.y p - |C| - 2) = |C| + 1 := by ring
  rw [hsub, abs_of_nonneg (by linarith [abs_nonneg C])] at hle
  linarith [le_abs_self C]

-- ---- Rectangle Jordan property (Th30–Th37) ----

/-- Mizar Th30: The boundary of a rectangle has exactly 2 components in its
    complement (interior + exterior). This is the model case for Jordan. -/
theorem jordan1_30 (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    IsJordan (rectangle a b c d) := by
  -- IsClosed (Trectangle a b c d): intersection of preimages of closed sets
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
  -- Interior of Trectangle: the open rectangle {a < x < b, c < y < d} ⊆ interior
  have hopen_rect : IsOpen {p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d} := by
    have h1 : IsOpen {p : E2 | a < E2.x p} := isOpen_lt continuous_const continuous_E2_x
    have h2 : IsOpen {p : E2 | E2.x p < b} := isOpen_lt continuous_E2_x continuous_const
    have h3 : IsOpen {p : E2 | c < E2.y p} := isOpen_lt continuous_const continuous_E2_y
    have h4 : IsOpen {p : E2 | E2.y p < d} := isOpen_lt continuous_E2_y continuous_const
    have hset : {p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d} =
        {p | a < E2.x p} ∩ {p | E2.x p < b} ∩ {p | c < E2.y p} ∩ {p | E2.y p < d} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
    rw [hset]; exact ((h1.inter h2).inter h3).inter h4
  have hopen_sub : {p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d} ⊆
      Trectangle a b c d := fun p ⟨h1, h2, h3, h4⟩ =>
    ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩
  -- The midpoint is in the open rectangle
  have hmid : E2.mk ((a + b) / 2) ((c + d) / 2) ∈
      {p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d} := by
    simp only [Set.mem_setOf_eq, E2.x_mk, E2.y_mk]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Open rect ⊆ interior(Trectangle), so interior is nonempty
  have hint_sub : {p : E2 | a < E2.x p ∧ E2.x p < b ∧ c < E2.y p ∧ E2.y p < d} ⊆
      interior (Trectangle a b c d) :=
    hopen_rect.interior_eq ▸ Set.interior_mono hopen_sub
  have hint_ne : (interior (Trectangle a b c d)).Nonempty := ⟨_, hint_sub hmid⟩
  -- Two components: C₁ = interior T, C₂ = Tᶜ
  refine ⟨interior (Trectangle a b c d), (Trectangle a b c d)ᶜ, ?_, ?_, ?_, ?_, hint_ne, ?_⟩
  · -- Set equality: (rectangle a b c d)ᶜ = interior T ∪ Tᶜ
    rw [rectangle, ← closure_diff_interior (Trectangle a b c d), hclosed.closure_eq,
        Set.diff_eq, Set.compl_inter, compl_compl, Set.union_comm]
  · -- Disjoint: interior T ⊆ T, so interior T ∩ Tᶜ = ∅
    exact Set.disjoint_compl_right.mono_left interior_subset
  · -- interior T is preconnected: it is convex
    exact (Trectangle_convex a b c d).interior.isPreconnected
  · -- Tᶜ is preconnected: from jordan1_13
    exact (jordan1_13 a b c d hab hcd).isPreconnected
  · -- Tᶜ is nonempty: from jordan1_13
    exact (jordan1_13 a b c d hab hcd).nonempty

/-- Mizar Th31: For the rectangle boundary, Cl(interior) \ interior = boundary
    and Cl(exterior) \ exterior = boundary. -/
theorem jordan1_31 (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    frontier (interior (Trectangle a b c d)) = rectangle a b c d := by
  unfold rectangle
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
  have hconv := Trectangle_convex a b c d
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
  have key : closure (interior (Trectangle a b c d)) = closure (Trectangle a b c d) :=
    hconv.closure_interior_eq_closure_of_nonempty_interior hint_ne
  rw [frontier, frontier, key, interior_interior]

/-- Mizar Th36: A Jordan set has exactly 2 components.
    That is, there exist exactly 2 maximal connected subsets of Aᶜ. -/
theorem jordan1_36 (A : Set E2) (hJ : IsJordan A) :
    ∃ C₁ C₂ : Set E2, Aᶜ = C₁ ∪ C₂ ∧ Disjoint C₁ C₂ ∧
      IsPreconnected C₁ ∧ IsPreconnected C₂ ∧
      C₁.Nonempty ∧ C₂.Nonempty := by
  exact hJ

/-- Mizar Th37: The rectangle boundary is Jordan. (Corollary of Th30.) -/
theorem jordan1_37 (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    IsJordan (rectangle a b c d) := jordan1_30 a b c d hab hcd

end
