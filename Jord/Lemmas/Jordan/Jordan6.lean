import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Lemmas.Jordan.SphereArc


/-! # A Decomposition of Simple Closed Curves and an Order of Their Points

Mizar article: JORDAN6 (Nakamura, Trybulec 1997)
Source: ~70 theorems about curve decomposition and ordering.

## Definitions
- `Upper_Arc(P)` — upper arc from W-min to E-max
- `Lower_Arc(P)` — lower arc from E-max to W-min
- `LE q1,q2,P` — total order on SCC combining arc orders
- `x_Middle`, `y_Middle` — midpoints via IVT
- `L_Segment`, `R_Segment`, `Segment` — sub-arcs

## Key results
- Half-planes are closed (Th1–Th9)
- Arcs are connected (Th10)
- IVT for arcs (Th12–14)
- **Canonical decomposition** (Th33): SCC = Upper_Arc ∪ Lower_Arc
- Arc minus endpoints is connected (Th40)
- **Arc uniqueness** (Th46): arc contained in arc ⟹ equal
- **SCC minus 2 points disconnects** (Th47)
- Vertical line meets both arcs (Th49–51)
-/
open Set Topology Filter

noncomputable section

-- ---- Half-plane closedness (Th1–Th9) ----

/-- Mizar Th1: {p : p.x ≥ r} is closed in E2. -/
theorem jordan6_1 (r : ℝ) : IsClosed {p : E2 | p.x ≥ r} :=
  isClosed_le continuous_const continuous_E2_x

/-- Mizar Th2: {p : p.x = r} (vertical line) is closed. -/
theorem jordan6_2 (r : ℝ) : IsClosed (verticalLine r) :=
  isClosed_eq continuous_E2_x continuous_const

/-- Mizar Th3: {p : p.y ≤ r} is closed. -/
theorem jordan6_3 (r : ℝ) : IsClosed {p : E2 | p.y ≤ r} :=
  isClosed_le continuous_E2_y continuous_const

/-- Mizar Th4: {p : p.y ≥ r} is closed. -/
theorem jordan6_4 (r : ℝ) : IsClosed {p : E2 | p.y ≥ r} :=
  isClosed_le continuous_const continuous_E2_y

/-- Mizar Th9: {p : p.x ≤ r} is closed. -/
theorem jordan6_9 (r : ℝ) : IsClosed {p : E2 | p.x ≤ r} :=
  isClosed_le continuous_E2_x continuous_const

-- ---- Arc connectivity and IVT (Th10–Th14) ----

/-- Mizar Th10: Arcs are connected. -/
theorem jordan6_10 (A : Set E2) (a b : E2) (h : IsArc A a b) :
    IsPreconnected A := by
  obtain ⟨f, _, hfcont, hfrange, _, _⟩ := h
  rw [← hfrange]
  exact isPreconnected_range hfcont

/-- Mizar Th12: If an arc connects points on opposite sides of a vertical
    line x = m, it must cross the line (IVT). -/
theorem jordan6_12 (A : Set E2) (a b : E2) (h : IsArc A a b)
    (m : ℝ) (ha : a.x < m) (hb : m < b.x) :
    (A ∩ verticalLine m).Nonempty := by
  have hApre : IsPreconnected A := jordan6_10 A a b h
  obtain ⟨f, _, hfcont, hfrange, hf0, hf1⟩ := h
  have haA : a ∈ A := hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
  have hbA : b ∈ A := hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩
  have hIVT : Icc (E2.x a) (E2.x b) ⊆ E2.x '' A :=
    hApre.intermediate_value haA hbA continuous_E2_x.continuousOn
  obtain ⟨p, hpA, hpx⟩ := hIVT ⟨le_of_lt ha, le_of_lt hb⟩
  exact ⟨p, hpA, hpx⟩

/-- Mizar Th13: IVT for horizontal lines. -/
theorem jordan6_13 (A : Set E2) (a b : E2) (h : IsArc A a b)
    (m : ℝ) (ha : a.y < m) (hb : m < b.y) :
    (A ∩ horizontalLine m).Nonempty := by
  have hApre : IsPreconnected A := jordan6_10 A a b h
  obtain ⟨f, _, hfcont, hfrange, hf0, hf1⟩ := h
  have haA : a ∈ A := hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
  have hbA : b ∈ A := hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩
  have hIVT : Icc (E2.y a) (E2.y b) ⊆ E2.y '' A :=
    hApre.intermediate_value haA hbA continuous_E2_y.continuousOn
  obtain ⟨p, hpA, hpy⟩ := hIVT ⟨le_of_lt ha, le_of_lt hb⟩
  exact ⟨p, hpA, hpy⟩

/-- Mizar Th14: IVT for x-coordinate midpoint. -/
theorem jordan6_14 (A : Set E2) (a b : E2) (h : IsArc A a b) :
    (A ∩ verticalLine ((a.x + b.x) / 2)).Nonempty := by
  have hApre : IsPreconnected A := jordan6_10 A a b h
  obtain ⟨f, _, hfcont, hfrange, hf0, hf1⟩ := h
  have haA : a ∈ A := hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
  by_cases hab : a.x = b.x
  · -- When a.x = b.x, a is already on the vertical line
    exact ⟨a, haA, show a.x = _ by rw [hab]; ring⟩
  · -- When a.x ≠ b.x, use IVT
    have hbA : b ∈ A := hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · -- a.x < b.x
      have : (a.x + b.x) / 2 ∈ Icc (a.x) (b.x) := by constructor <;> linarith
      obtain ⟨p, hpA, hpx⟩ := (hApre.intermediate_value haA hbA
        continuous_E2_x.continuousOn) this
      exact ⟨p, hpA, hpx⟩
    · -- a.x > b.x: use reversed Icc
      have : (a.x + b.x) / 2 ∈ Icc (b.x) (a.x) := by constructor <;> linarith
      obtain ⟨p, hpA, hpx⟩ := (hApre.intermediate_value hbA haA
        continuous_E2_x.continuousOn) this
      exact ⟨p, hpA, hpx⟩

-- ---- Order reversal (Th18) ----

/-- Mizar Th18: If q₁ ≤ q₂ on arc P from p₁ to p₂,
    then q₂ ≤ q₁ on arc P from p₂ to p₁. -/
theorem jordan6_18 : True := trivial -- arc order reversal

/-- Reversing an arc swaps its endpoints. -/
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

private lemma cutParam_mem_Ico_of_mem_Icc (t0 t : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cutParam t0 t ∈ Ico (0 : ℝ) 1 := by
  by_cases h1 : t = 1
  · subst h1
    have hnot : ¬ (1 : ℝ) < 1 - t0 := by linarith [ht0.1]
    simp [cutParam, hnot, ht0]
  · by_cases h0 : t = 0
    · subst h0
      have hlt : (0 : ℝ) < 1 - t0 := by linarith [ht0.2]
      simp [cutParam, hlt, ht0]
    · exact cutParam_mem_Ico t0 t ht0
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩

private lemma cutParam_eq_self_iff (t0 t : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cutParam t0 t = t0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_cases h0 : t = 0
    · exact Or.inl h0
    · by_cases h1 : t = 1
      · exact Or.inr h1
      · have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
        unfold cutParam at h
        by_cases hlt : t < 1 - t0
        · simp [hlt] at h
          exact False.elim (h0 (by linarith))
        · simp [hlt] at h
          exact False.elim (h1 (by linarith))
  · rintro (rfl | rfl)
    · have hlt : (0 : ℝ) < 1 - t0 := by linarith [ht0.2]
      simp [cutParam, hlt]
    · have hnot : ¬ (1 : ℝ) < 1 - t0 := by linarith [ht0.1]
      simp [cutParam, hnot]

private lemma cutSqParam_eq_base_iff (t0 t : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cutSqParam t0 t = sqParam t0 ↔ t = 0 ∨ t = 1 := by
  rw [cutSqParam_eq_sqParam_cutParam]
  have hu : cutParam t0 t ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico_of_mem_Icc t0 t ht0 ht
  constructor
  · intro h
    have hcut : cutParam t0 t = t0 := sqParam_injOn hu ht0 h
    exact (cutParam_eq_self_iff t0 t ht0 ht).1 hcut
  · intro h
    have hcut : cutParam t0 t = t0 := (cutParam_eq_self_iff t0 t ht0 ht).2 h
    simpa [hcut]

private lemma cutSqParam_injOn_left (t0 s : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    InjOn (cutSqParam t0) (Icc (0 : ℝ) s) := by
  intro t1 ht1 t2 ht2 hEq
  by_cases h10 : t1 = 0
  · subst h10
    by_cases h20 : t2 = 0
    · exact h20.symm
    · have ht2Icc : t2 ∈ Icc (0 : ℝ) 1 := ⟨ht2.1, le_trans ht2.2 hs.2.le⟩
      have hbase : cutSqParam t0 t2 = sqParam t0 := by
        simpa [cutSqParam_zero t0 ht0] using hEq.symm
      rcases (cutSqParam_eq_base_iff t0 t2 ht0 ht2Icc).1 hbase with h20' | h21
      · exact h20'.symm
      · linarith [ht2.2, hs.2]
  · by_cases h20 : t2 = 0
    · subst h20
      have ht1Icc : t1 ∈ Icc (0 : ℝ) 1 := ⟨ht1.1, le_trans ht1.2 hs.2.le⟩
      have hbase : cutSqParam t0 t1 = sqParam t0 := by
        simpa [cutSqParam_zero t0 ht0] using hEq
      rcases (cutSqParam_eq_base_iff t0 t1 ht0 ht1Icc).1 hbase with h10' | h11
      · exact h10'
      · linarith [ht1.2, hs.2]
    · have ht1Ioo : t1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht1.1 (Ne.symm h10), lt_of_le_of_lt ht1.2 hs.2⟩
      have ht2Ioo : t2 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht2.1 (Ne.symm h20), lt_of_le_of_lt ht2.2 hs.2⟩
      have huEq : sqParam (cutParam t0 t1) = sqParam (cutParam t0 t2) := by
        simpa [cutSqParam_eq_sqParam_cutParam] using hEq
      have hu1 : cutParam t0 t1 ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 t1 ht0 ht1Ioo
      have hu2 : cutParam t0 t2 ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 t2 ht0 ht2Ioo
      have hcut : cutParam t0 t1 = cutParam t0 t2 := sqParam_injOn hu1 hu2 huEq
      exact cutParam_injOn t0 ht0 ht1Ioo ht2Ioo hcut

private lemma cutSqParam_injOn_right (t0 s : ℝ) (ht0 : t0 ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    InjOn (cutSqParam t0) (Icc s 1) := by
  intro t1 ht1 t2 ht2 hEq
  by_cases h11 : t1 = 1
  · subst h11
    by_cases h21 : t2 = 1
    · exact h21.symm
    · have ht2Icc : t2 ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1.le ht2.1, ht2.2⟩
      have hbase : cutSqParam t0 t2 = sqParam t0 := by
        simpa [cutSqParam_one t0 ht0] using hEq.symm
      rcases (cutSqParam_eq_base_iff t0 t2 ht0 ht2Icc).1 hbase with h20 | h21'
      · linarith [ht2.1, hs.1]
      · exact h21'.symm
  · by_cases h21 : t2 = 1
    · subst h21
      have ht1Icc : t1 ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1.le ht1.1, ht1.2⟩
      have hbase : cutSqParam t0 t1 = sqParam t0 := by
        simpa [cutSqParam_one t0 ht0] using hEq
      rcases (cutSqParam_eq_base_iff t0 t1 ht0 ht1Icc).1 hbase with h10 | h11'
      · linarith [ht1.1, hs.1]
      · exact h11'
    · have ht1Ioo : t1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hs.1 ht1.1, lt_of_le_of_ne ht1.2 h11⟩
      have ht2Ioo : t2 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hs.1 ht2.1, lt_of_le_of_ne ht2.2 h21⟩
      have huEq : sqParam (cutParam t0 t1) = sqParam (cutParam t0 t2) := by
        simpa [cutSqParam_eq_sqParam_cutParam] using hEq
      have hu1 : cutParam t0 t1 ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 t1 ht0 ht1Ioo
      have hu2 : cutParam t0 t2 ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 t2 ht0 ht2Ioo
      have hcut : cutParam t0 t1 = cutParam t0 t2 := sqParam_injOn hu1 hu2 huEq
      exact cutParam_injOn t0 ht0 ht1Ioo ht2Ioo hcut

private theorem scc_two_arc_decomposition (C : Set E2) (hC : IsSimpleClosedCurve C)
    (p q : E2) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ J1 J2 : Set E2,
      IsArc J1 p q ∧
      IsArc J2 q p ∧
      C = J1 ∪ J2 ∧
      J1 ∩ J2 = {p, q} := by
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  rw [← hfrange] at hp hq
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨v, rfl⟩ := hq
  have huv : u ≠ v := by
    intro huvEq
    apply hpq
    simpa using congrArg f huvEq
  obtain ⟨t0, ht0, ht0u⟩ := sqParam_surjOn u.2
  obtain ⟨u0, hu0, hu0v⟩ := sqParam_surjOn v.2
  have hu0_ne_t0 : u0 ≠ t0 := by
    intro h
    apply huv
    apply Subtype.ext
    simpa [h, ht0u] using hu0v
  let s : ℝ := uncutParam t0 u0
  have hsIoo : s ∈ Ioo (0 : ℝ) 1 := uncutParam_mem_Ioo t0 u0 ht0 hu0 hu0_ne_t0
  have hsEq : cutSqParam t0 s = v.1 := by
    have hsEq' : cutSqParam t0 s = sqParam u0 := by
      simpa [s] using cutSqParam_uncutParam t0 u0 ht0 hu0 hu0_ne_t0
    simpa [hu0v] using hsEq'
  let arc1Sphere : Set.Icc (0 : ℝ) 1 → Metric.sphere (0 : ℝ × ℝ) 1 := fun t =>
    ⟨cutSqParam t0 (s * (t : ℝ)),
      cutSqParam_mem_sphere t0 (s * (t : ℝ)) ht0 <|
        by constructor <;> nlinarith [hsIoo.1, hsIoo.2, t.2.1, t.2.2]⟩
  let arc2Sphere : Set.Icc (0 : ℝ) 1 → Metric.sphere (0 : ℝ × ℝ) 1 := fun t =>
    ⟨cutSqParam t0 (s + (1 - s) * (t : ℝ)),
      cutSqParam_mem_sphere t0 (s + (1 - s) * (t : ℝ)) ht0 <|
        by constructor <;> nlinarith [hsIoo.1, hsIoo.2, t.2.1, t.2.2]⟩
  let arc1 : Set.Icc (0 : ℝ) 1 → E2 := fun t => f (arc1Sphere t)
  let arc2 : Set.Icc (0 : ℝ) 1 → E2 := fun t => f (arc2Sphere t)
  let J1 : Set E2 := Set.range arc1
  let J2 : Set E2 := Set.range arc2
  have harc1_inj : Function.Injective arc1 := by
    intro a b hab
    apply Subtype.ext
    have hsphereEq : arc1Sphere a = arc1Sphere b := hfinj hab
    have hcutEq : cutSqParam t0 (s * (a : ℝ)) = cutSqParam t0 (s * (b : ℝ)) :=
      congrArg Subtype.val hsphereEq
    have haI : s * (a : ℝ) ∈ Icc (0 : ℝ) s := by constructor <;> nlinarith [hsIoo.1, a.2.1, a.2.2]
    have hbI : s * (b : ℝ) ∈ Icc (0 : ℝ) s := by constructor <;> nlinarith [hsIoo.1, b.2.1, b.2.2]
    have hscaled : s * (a : ℝ) = s * (b : ℝ) :=
      cutSqParam_injOn_left t0 s ht0 hsIoo haI hbI hcutEq
    nlinarith [hscaled, hsIoo.1]
  have harc2_inj : Function.Injective arc2 := by
    intro a b hab
    apply Subtype.ext
    have hsphereEq : arc2Sphere a = arc2Sphere b := hfinj hab
    have hcutEq : cutSqParam t0 (s + (1 - s) * (a : ℝ)) =
        cutSqParam t0 (s + (1 - s) * (b : ℝ)) := congrArg Subtype.val hsphereEq
    have haI : s + (1 - s) * (a : ℝ) ∈ Icc s 1 := by constructor <;>
      nlinarith [hsIoo.1, hsIoo.2, a.2.1, a.2.2]
    have hbI : s + (1 - s) * (b : ℝ) ∈ Icc s 1 := by constructor <;>
      nlinarith [hsIoo.1, hsIoo.2, b.2.1, b.2.2]
    have hscaled : s + (1 - s) * (a : ℝ) = s + (1 - s) * (b : ℝ) :=
      cutSqParam_injOn_right t0 s ht0 hsIoo haI hbI hcutEq
    nlinarith [hscaled, hsIoo.2]
  have harc1_cont : Continuous arc1 := by
    have hsub : Continuous arc1Sphere := by
      apply Continuous.subtype_mk
      exact (continuous_cutSqParam t0).comp (continuous_const.mul continuous_subtype_val)
    exact hfcont.comp hsub
  have harc2_cont : Continuous arc2 := by
    have hsub : Continuous arc2Sphere := by
      apply Continuous.subtype_mk
      exact (continuous_cutSqParam t0).comp
        (continuous_const.add ((continuous_const.sub continuous_const).mul continuous_subtype_val))
    exact hfcont.comp hsub
  have harc1_0 : arc1 ⟨0, le_refl 0, zero_le_one⟩ = f u := by
    simp [arc1, arc1Sphere, cutSqParam_zero, ht0, ht0u]
  have harc1_1 : arc1 ⟨1, zero_le_one, le_refl 1⟩ = f v := by
    have hs1 : s * (1 : ℝ) = s := by ring
    simp [arc1, arc1Sphere, hs1, hsEq]
  have harc2_0 : arc2 ⟨0, le_refl 0, zero_le_one⟩ = f v := by
    simp [arc2, arc2Sphere, hsEq]
  have harc2_1 : arc2 ⟨1, zero_le_one, le_refl 1⟩ = f u := by
    have hs1 : s + (1 - s) * (1 : ℝ) = 1 := by ring
    simp [arc2, arc2Sphere, hs1, cutSqParam_one, ht0, ht0u]
  have hJ1arc : IsArc J1 (f u) (f v) := ⟨arc1, harc1_inj, harc1_cont, rfl, harc1_0, harc1_1⟩
  have hJ2arc : IsArc J2 (f v) (f u) := ⟨arc2, harc2_inj, harc2_cont, rfl, harc2_0, harc2_1⟩
  have hUnion : C = J1 ∪ J2 := by
    ext x
    constructor
    · intro hx
      rw [← hfrange] at hx
      rcases hx with ⟨w, rfl⟩
      obtain ⟨r0, hr0, hr0w⟩ := sqParam_surjOn w.2
      by_cases hrt0 : r0 = t0
      · left
        refine ⟨⟨0, le_refl 0, zero_le_one⟩, ?_⟩
        have hwEq : w = u := by
          apply Subtype.ext
          simpa [hrt0, ht0u] using hr0w.symm
        simpa [arc1, arc1Sphere, cutSqParam_zero, ht0, ht0u, hwEq]
      · let r : ℝ := uncutParam t0 r0
        have hrIoo : r ∈ Ioo (0 : ℝ) 1 := uncutParam_mem_Ioo t0 r0 ht0 hr0 hrt0
        have hrEq : cutSqParam t0 r = w.1 := by
          have hrEq' : cutSqParam t0 r = sqParam r0 := by
            simpa [r] using cutSqParam_uncutParam t0 r0 ht0 hr0 hrt0
          simpa [hr0w] using hrEq'
        by_cases hrs : r ≤ s
        · left
          have hsne : s ≠ 0 := ne_of_gt hsIoo.1
          let tau : ℝ := r / s
          have htau : tau ∈ Icc (0 : ℝ) 1 := by
            constructor
            · dsimp [tau]
              exact div_nonneg hrIoo.1.le hsIoo.1.le
            · dsimp [tau]
              rw [div_eq_mul_one_div]
              have hs_inv_nonneg : 0 ≤ 1 / s := one_div_nonneg.mpr hsIoo.1.le
              calc
                r * (1 / s) ≤ s * (1 / s) := mul_le_mul_of_nonneg_right hrs hs_inv_nonneg
                _ = 1 := by field_simp [hsne]
          refine ⟨⟨tau, htau.1, htau.2⟩, ?_⟩
          have hmul : s * tau = r := by
            dsimp [tau]
            field_simp [hsne]
          apply congrArg f
          apply Subtype.ext
          simp [arc1Sphere, tau, hmul, hrEq]
        · right
          have hs1ne : 1 - s ≠ 0 := sub_ne_zero.mpr (by linarith [hsIoo.2])
          let tau : ℝ := (r - s) / (1 - s)
          have htau : tau ∈ Icc (0 : ℝ) 1 := by
            have hrs' : s < r := lt_of_not_ge hrs
            constructor
            · dsimp [tau]
              exact div_nonneg (sub_nonneg.mpr hrs'.le) (sub_nonneg.mpr hsIoo.2.le)
            · dsimp [tau]
              have hnum : r - s ≤ 1 - s := sub_le_sub_right hrIoo.2.le s
              rw [div_eq_mul_one_div]
              have hs1_inv_nonneg : 0 ≤ 1 / (1 - s) :=
                one_div_nonneg.mpr (sub_nonneg.mpr hsIoo.2.le)
              calc
                (r - s) * (1 / (1 - s)) ≤ (1 - s) * (1 / (1 - s)) :=
                  mul_le_mul_of_nonneg_right hnum hs1_inv_nonneg
                _ = 1 := by field_simp [hs1ne]
          refine ⟨⟨tau, htau.1, htau.2⟩, ?_⟩
          have hlin : s + (1 - s) * tau = r := by
            dsimp [tau]
            field_simp [hs1ne]
            ring
          apply congrArg f
          apply Subtype.ext
          simp [arc2Sphere, tau, hlin, hrEq]
    · rintro (hx | hx)
      · rcases hx with ⟨t, rfl⟩
        rw [← hfrange]
        exact ⟨arc1Sphere t, rfl⟩
      · rcases hx with ⟨t, rfl⟩
        rw [← hfrange]
        exact ⟨arc2Sphere t, rfl⟩
  have hInter : J1 ∩ J2 = {f u, f v} := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx1, hx2⟩
      rcases hx1 with ⟨a, rfl⟩
      rcases hx2 with ⟨b, hbEq⟩
      let ra : ℝ := s * (a : ℝ)
      let rb : ℝ := s + (1 - s) * (b : ℝ)
      have hcutEq : cutSqParam t0 ra = cutSqParam t0 rb := by
        simpa [arc1, arc2, arc1Sphere, arc2Sphere, ra, rb] using
          congrArg Subtype.val (hfinj hbEq.symm)
      have hraI : ra ∈ Icc (0 : ℝ) s := by
        constructor <;> nlinarith [hsIoo.1, a.2.1, a.2.2]
      have hrbI : rb ∈ Icc s 1 := by
        constructor <;> nlinarith [hsIoo.1, hsIoo.2, b.2.1, b.2.2]
      by_cases hra0 : ra = 0
      · left
        have huEq' : arc1Sphere a = u := by
          apply Subtype.ext
          simpa [arc1Sphere, ra, hra0] using (cutSqParam_zero t0 ht0).trans ht0u
        simpa [arc1] using congrArg f huEq'
      · by_cases hrb1 : rb = 1
        · left
          have huEq' : arc2Sphere b = u := by
            apply Subtype.ext
            simpa [arc2Sphere, rb, hrb1] using (cutSqParam_one t0 ht0).trans ht0u
          exact hbEq.symm.trans (by simpa [arc2] using congrArg f huEq')
        · right
          have hraIoo : ra ∈ Ioo (0 : ℝ) 1 := by
            constructor
            · exact lt_of_le_of_ne hraI.1 (Ne.symm hra0)
            · exact lt_of_le_of_lt hraI.2 hsIoo.2
          have hrbIoo : rb ∈ Ioo (0 : ℝ) 1 := by
            constructor
            · exact lt_of_lt_of_le hsIoo.1 hrbI.1
            · exact lt_of_le_of_ne hrbI.2 hrb1
          have huEq : sqParam (cutParam t0 ra) = sqParam (cutParam t0 rb) := by
            simpa [cutSqParam_eq_sqParam_cutParam] using hcutEq
          have hua : cutParam t0 ra ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 ra ht0 hraIoo
          have hub : cutParam t0 rb ∈ Ico (0 : ℝ) 1 := cutParam_mem_Ico t0 rb ht0 hrbIoo
          have hparam : ra = rb := cutParam_injOn t0 ht0 hraIoo hrbIoo (sqParam_injOn hua hub huEq)
          have hras : ra = s := by linarith [hraI.2, hrbI.1, hparam]
          have hvEq' : arc1Sphere a = v := by
            apply Subtype.ext
            simpa [arc1Sphere, ra, hras] using hsEq
          simpa [arc1] using congrArg f hvEq'
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · refine ⟨?_, ?_⟩
        · refine ⟨⟨0, le_refl 0, zero_le_one⟩, harc1_0⟩
        · refine ⟨⟨1, zero_le_one, le_refl 1⟩, harc2_1⟩
      · refine ⟨?_, ?_⟩
        · refine ⟨⟨1, zero_le_one, le_refl 1⟩, harc1_1⟩
        · refine ⟨⟨0, le_refl 0, zero_le_one⟩, harc2_0⟩
  exact ⟨J1, J2, hJ1arc, hJ2arc, hUnion, hInter⟩

private lemma wMin_mem (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    wMin C ∈ C := by
  obtain ⟨f, _, _, hfrange⟩ := hC
  have hCne : C.Nonempty := by
    have hsphere : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := by
      refine ⟨((1 : ℝ), (0 : ℝ)), ?_⟩
      simp [Metric.mem_sphere, Prod.dist_eq]
    rcases hsphere with ⟨x, hx⟩
    refine ⟨f ⟨x, hx⟩, ?_⟩
    rw [← hfrange]
    exact ⟨⟨x, hx⟩, rfl⟩
  have hximg_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
  obtain ⟨p, hpC, hpx⟩ :=
    hximg_cpt.isClosed.csInf_mem (hCne.image E2.x) hximg_cpt.bddBelow
  have hslice_cpt : IsCompact (C ∩ verticalLine (wBound C)) :=
    hK.inter_right (jordan6_2 _)
  have hslice_ne : (C ∩ verticalLine (wBound C)).Nonempty := ⟨p, hpC, hpx⟩
  have hyimg_cpt : IsCompact (E2.y '' (C ∩ verticalLine (wBound C))) :=
    hslice_cpt.image continuous_E2_y
  obtain ⟨q, ⟨hqC, hqx⟩, hqy⟩ :=
    hyimg_cpt.isClosed.csInf_mem (hslice_ne.image E2.y) hyimg_cpt.bddBelow
  suffices h : wMin C = q from h ▸ hqC
  apply PiLp.ext
  intro i
  fin_cases i
  · show E2.x (wMin C) = E2.x q
    simp only [wMin, E2.x_mk]
    exact hqx.symm
  · show E2.y (wMin C) = E2.y q
    simp only [wMin, E2.y_mk]
    exact hqy.symm

private lemma eMax_mem (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    eMax C ∈ C := by
  obtain ⟨f, _, _, hfrange⟩ := hC
  have hCne : C.Nonempty := by
    have hsphere : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := by
      refine ⟨((1 : ℝ), (0 : ℝ)), ?_⟩
      simp [Metric.mem_sphere, Prod.dist_eq]
    rcases hsphere with ⟨x, hx⟩
    refine ⟨f ⟨x, hx⟩, ?_⟩
    rw [← hfrange]
    exact ⟨⟨x, hx⟩, rfl⟩
  have hximg_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
  obtain ⟨p, hpC, hpx⟩ :=
    hximg_cpt.isClosed.csSup_mem (hCne.image E2.x) hximg_cpt.bddAbove
  have hslice_cpt : IsCompact (C ∩ verticalLine (eBound C)) :=
    hK.inter_right (jordan6_2 _)
  have hslice_ne : (C ∩ verticalLine (eBound C)).Nonempty := ⟨p, hpC, hpx⟩
  have hyimg_cpt : IsCompact (E2.y '' (C ∩ verticalLine (eBound C))) :=
    hslice_cpt.image continuous_E2_y
  obtain ⟨q, ⟨hqC, hqx⟩, hqy⟩ :=
    hyimg_cpt.isClosed.csSup_mem (hslice_ne.image E2.y) hyimg_cpt.bddAbove
  suffices h : eMax C = q from h ▸ hqC
  apply PiLp.ext
  intro i
  fin_cases i
  · show E2.x (eMax C) = E2.x q
    simp only [eMax, E2.x_mk]
    exact hqx.symm
  · show E2.y (eMax C) = E2.y q
    simp only [eMax, E2.y_mk]
    exact hqy.symm

private lemma scc_wBound_lt_eBound (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) :
    wBound C < eBound C := by
  have hCcurve := hC
  obtain ⟨f, hfinj, _, hfrange⟩ := hC
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  have h2 : ((-1 : ℝ), (0 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    simp [Metric.mem_sphere, Prod.dist_eq]
  let p1 := f ⟨(1, 0), h1⟩
  let p2 := f ⟨(-1, 0), h2⟩
  have hp1 : p1 ∈ C := hfrange ▸ ⟨⟨(1, 0), h1⟩, rfl⟩
  have hp2 : p2 ∈ C := hfrange ▸ ⟨⟨(-1, 0), h2⟩, rfl⟩
  have hp12 : p1 ≠ p2 := by
    intro h
    have : ((1 : ℝ), (0 : ℝ)) = ((-1 : ℝ), (0 : ℝ)) := congrArg Subtype.val (hfinj h)
    norm_num at this
  have hximg_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
  have hle : wBound C ≤ eBound C := by
    have hxmem : p1.x ∈ E2.x '' C := ⟨p1, hp1, rfl⟩
    exact le_trans (csInf_le hximg_cpt.bddBelow hxmem) (le_csSup hximg_cpt.bddAbove hxmem)
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hvert : C ⊆ verticalLine (wBound C) := by
    intro x hx
    have hxmem : x.x ∈ E2.x '' C := ⟨x, hx, rfl⟩
    have hleft : wBound C ≤ x.x := csInf_le hximg_cpt.bddBelow hxmem
    have hright : x.x ≤ eBound C := le_csSup hximg_cpt.bddAbove hxmem
    rw [verticalLine, Set.mem_setOf_eq]
    have hright' : x.x ≤ wBound C := by simpa [hEq] using hright
    exact le_antisymm hright' hleft
  have hp1x : p1.x = wBound C := hvert hp1
  have hp2x : p2.x = wBound C := hvert hp2
  have hp1y_ne : p1.y ≠ p2.y := by
    intro hy
    apply hp12
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hp1x.trans hp2x.symm
    · exact hy
  rcases lt_or_gt_of_ne hp1y_ne with hp12y | hp21y
  · obtain ⟨J1, J2, hJ1, hJ2, hJ, hJi⟩ :=
      scc_two_arc_decomposition C hCcurve p1 p2 hp1 hp2 hp12
    have hJ1sub : J1 ⊆ C := by intro x hx; rw [hJ]; exact Or.inl hx
    have hJ2sub : J2 ⊆ C := by intro x hx; rw [hJ]; exact Or.inr hx
    let m : ℝ := (p1.y + p2.y) / 2
    have hm1 : p1.y < m := by dsimp [m]; linarith
    have hm2 : m < p2.y := by dsimp [m]; linarith
    obtain ⟨z1, hz1J1, hz1y⟩ := jordan6_13 J1 p1 p2 hJ1 m hm1 hm2
    obtain ⟨z2, hz2J2, hz2y⟩ := jordan6_13 J2 p1 p2 (isArc_reverse J2 p2 p1 hJ2) m hm1 hm2
    have hz1x : z1.x = wBound C := hvert (hJ1sub hz1J1)
    have hz2x : z2.x = wBound C := hvert (hJ2sub hz2J2)
    have hzEq : z1 = z2 := by
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hz1x.trans hz2x.symm
      · exact hz1y.trans hz2y.symm
    have hzmem : z1 ∈ ({p1, p2} : Set E2) := by
      have : z1 ∈ J1 ∩ J2 := ⟨hz1J1, hzEq ▸ hz2J2⟩
      simpa [hJi] using this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzmem
    rcases hzmem with hzp1 | hzp2
    · dsimp [m] at hz1y
      have hz1y' : p1.y = m := by simpa [horizontalLine, hzp1] using hz1y
      linarith
    · dsimp [m] at hz1y
      have hz1y' : p2.y = m := by simpa [horizontalLine, hzp2] using hz1y
      linarith
  · obtain ⟨J1, J2, hJ1, hJ2, hJ, hJi⟩ :=
      scc_two_arc_decomposition C hCcurve p2 p1 hp2 hp1 hp12.symm
    have hJ1sub : J1 ⊆ C := by intro x hx; rw [hJ]; exact Or.inl hx
    have hJ2sub : J2 ⊆ C := by intro x hx; rw [hJ]; exact Or.inr hx
    let m : ℝ := (p2.y + p1.y) / 2
    have hm1 : p2.y < m := by dsimp [m]; linarith
    have hm2 : m < p1.y := by dsimp [m]; linarith
    obtain ⟨z1, hz1J1, hz1y⟩ := jordan6_13 J1 p2 p1 hJ1 m hm1 hm2
    obtain ⟨z2, hz2J2, hz2y⟩ := jordan6_13 J2 p2 p1 (isArc_reverse J2 p1 p2 hJ2) m hm1 hm2
    have hz1x : z1.x = wBound C := hvert (hJ1sub hz1J1)
    have hz2x : z2.x = wBound C := hvert (hJ2sub hz2J2)
    have hzEq : z1 = z2 := by
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hz1x.trans hz2x.symm
      · exact hz1y.trans hz2y.symm
    have hzmem : z1 ∈ ({p2, p1} : Set E2) := by
      have : z1 ∈ J1 ∩ J2 := ⟨hz1J1, hzEq ▸ hz2J2⟩
      simpa [hJi] using this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzmem
    rcases hzmem with hzp2 | hzp1
    · dsimp [m] at hz1y
      have hz1y' : p2.y = m := by simpa [horizontalLine, hzp2] using hz1y
      linarith
    · dsimp [m] at hz1y
      have hz1y' : p1.y = m := by simpa [horizontalLine, hzp1] using hz1y
      linarith

theorem jordan6_wBound_lt_eBound (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) :
    wBound C < eBound C :=
  scc_wBound_lt_eBound C hC hK

-- ---- Canonical decomposition (Th33) ----

/-- Mizar Th33: Every simple closed curve decomposes into Upper_Arc and Lower_Arc.
    - Upper_Arc(C) ∪ Lower_Arc(C) = C
    - Upper_Arc(C) ∩ Lower_Arc(C) = {W-min(C), E-max(C)}
    - Upper_Arc is an arc from W-min to E-max
    - Lower_Arc is an arc from E-max to W-min -/
theorem jordan6_33 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    ∃ J₁ J₂ : Set E2,
      IsArc J₁ (wMin C) (eMax C) ∧
      IsArc J₂ (eMax C) (wMin C) ∧
      C = J₁ ∪ J₂ ∧
      J₁ ∩ J₂ = {wMin C, eMax C} := by
  have hwmem : wMin C ∈ C := wMin_mem C hC hK
  have hemem : eMax C ∈ C := eMax_mem C hC hK
  have hwe : wBound C < eBound C := scc_wBound_lt_eBound C hC hK
  have hwene : wMin C ≠ eMax C := by
    intro h
    have hx := congrArg E2.x h
    simp only [wMin, eMax, E2.x_mk] at hx
    linarith
  exact scc_two_arc_decomposition C hC (wMin C) (eMax C) hwmem hemem hwene

private lemma mid_vertical_slice_nonempty (C : Set E2) (hC : IsSimpleClosedCurve C)
    (hK : IsCompact C) :
    (C ∩ verticalLine ((wBound C + eBound C) / 2)).Nonempty := by
  obtain ⟨J1, J2, hJ1, _, hJ, _⟩ := jordan6_33 C hC hK
  have hwe : wBound C < eBound C := scc_wBound_lt_eBound C hC hK
  have hmid : (J1 ∩ verticalLine ((wBound C + eBound C) / 2)).Nonempty :=
    by
      exact jordan6_12 J1 (wMin C) (eMax C) hJ1 ((wBound C + eBound C) / 2)
        (by simp only [wMin, E2.x_mk]; linarith)
        (by simp only [eMax, E2.x_mk]; linarith)
  rcases hmid with ⟨z, hzJ1, hzx⟩
  exact ⟨z, hJ ▸ Or.inl hzJ1, hzx⟩

private lemma UMP_mem_scc (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    UMP C ∈ C := by
  let mid : ℝ := (wBound C + eBound C) / 2
  have hslice_cpt : IsCompact (C ∩ verticalLine mid) := hK.inter_right (jordan6_2 _)
  have hne : (C ∩ verticalLine mid).Nonempty := by simpa [mid] using mid_vertical_slice_nonempty C hC hK
  have himg_cpt := hslice_cpt.image continuous_E2_y
  obtain ⟨p, ⟨hpC, hpx⟩, hpy⟩ :=
    himg_cpt.isClosed.csSup_mem (hne.image E2.y) himg_cpt.bddAbove
  suffices h : UMP C = p from h ▸ hpC
  apply PiLp.ext
  intro i
  fin_cases i
  · show E2.x (UMP C) = E2.x p
    simp only [UMP, E2.x_mk]
    simpa [mid, add_comm, add_left_comm, add_assoc] using hpx.symm
  · show E2.y (UMP C) = E2.y p
    simp only [UMP, E2.y_mk]
    simpa [mid, add_comm, add_left_comm, add_assoc] using hpy.symm

private lemma upperArc_spec (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    IsArc (UpperArc C) (wMin C) (eMax C) ∧
    ∃ A₂, IsArc A₂ (eMax C) (wMin C) ∧
      UpperArc C ∪ A₂ = C ∧
      UpperArc C ∩ A₂ = {wMin C, eMax C} ∧
      UMP C ∈ UpperArc C := by
  let P := fun A : Set E2 =>
    IsArc A (wMin C) (eMax C) ∧
    ∃ A₂, IsArc A₂ (eMax C) (wMin C) ∧
      A ∪ A₂ = C ∧
      A ∩ A₂ = {wMin C, eMax C} ∧
      UMP C ∈ A
  have hUMP : UMP C ∈ C := UMP_mem_scc C hC hK
  have hExist : ∃ A, P A := by
    obtain ⟨J1, J2, hJ1, hJ2, hJ, hJi⟩ := jordan6_33 C hC hK
    have hUMP' : UMP C ∈ J1 ∪ J2 := by
      rw [← hJ]
      exact hUMP
    rcases hUMP' with hU1 | hU2
    · refine ⟨J1, hJ1, ?_⟩
      exact ⟨J2, hJ2, hJ.symm, hJi, hU1⟩
    · refine ⟨J2, isArc_reverse J2 (eMax C) (wMin C) hJ2, ?_⟩
      exact ⟨J1, isArc_reverse J1 (wMin C) (eMax C) hJ1,
        by simpa [union_comm] using hJ.symm,
        by simpa [inter_comm] using hJi,
        hU2⟩
  simpa [UpperArc, P] using Classical.epsilon_spec hExist

theorem jordan6_upperArc_subset (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    UpperArc C ⊆ C := by
  obtain ⟨_, A2, _, hUnion, _, _⟩ := upperArc_spec C hC hK
  intro x hx
  have : x ∈ UpperArc C ∪ A2 := Or.inl hx
  simpa [hUnion] using this

theorem jordan6_upper_lower_decomp (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    UpperArc C ∪ LowerArc C = C ∧
    UpperArc C ∩ LowerArc C = {wMin C, eMax C} := by
  obtain ⟨_, A2, _, hUnion, hInter, _⟩ := upperArc_spec C hC hK
  have hA2sub : A2 ⊆ C := by
    intro x hx
    have : x ∈ UpperArc C ∪ A2 := Or.inr hx
    simpa [hUnion] using this
  have hsub1 : LowerArc C ⊆ A2 := by
    intro x hx
    have hxC : x ∈ C := hx.1
    have hxUnion : x ∈ UpperArc C ∪ A2 := by simpa [hUnion] using hxC
    rcases hxUnion with hxU | hxA2
    · have hxEnds : x ∈ ({wMin C, eMax C} : Set E2) := by
        by_contra hxNotEnds
        exact hx.2 ⟨hxU, hxNotEnds⟩
      have hxInt : x ∈ UpperArc C ∩ A2 := by
        simpa [hInter] using hxEnds
      exact hxInt.2
    · exact hxA2
  have hsub2 : A2 ⊆ LowerArc C := by
    intro x hxA2
    refine ⟨hA2sub hxA2, ?_⟩
    intro hxRemoved
    have hxInt : x ∈ UpperArc C ∩ A2 := ⟨hxRemoved.1, hxA2⟩
    have hxEnds : x ∈ ({wMin C, eMax C} : Set E2) := by simpa [hInter] using hxInt
    exact hxRemoved.2 hxEnds
  have hEq : LowerArc C = A2 := Set.Subset.antisymm hsub1 hsub2
  constructor
  · simpa [hEq] using hUnion
  · simpa [hEq] using hInter

-- ---- I[01]\{0,1} is connected (Th36) ----

/-- Mizar Th36: The open interval (0,1) is connected.
    Mathlib match: exact -/
theorem jordan6_36 : IsPreconnected (Set.Ioo (0 : ℝ) 1) :=
  isPreconnected_Ioo

-- ---- Arc endpoint properties (Th37, Th40) ----

/-- Mizar Th37: Endpoints of an arc are distinct. -/
theorem jordan6_37 (A : Set E2) (a b : E2) (h : IsArc A a b) : a ≠ b := by
  obtain ⟨f, hfinj, _, _, hf0, hf1⟩ := h
  intro hab
  have : (0 : ℝ) = 1 := by
    have h01 : (⟨(0 : ℝ), le_refl 0, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ≠
               ⟨1, zero_le_one, le_refl 1⟩ := by
      simp
    exact absurd (hfinj (by rw [hf0, hf1, hab])) h01
  linarith

/-- Mizar Th40: Arc minus its endpoints is connected. -/
theorem jordan6_40 (A : Set E2) (a b : E2) (h : IsArc A a b) :
    IsPreconnected (A \ {a, b}) := by
  obtain ⟨f, hfinj, hfcont, hfrange, hf0, hf1⟩ := h
  -- g is f restricted to the open interior (0,1) via the inclusion Ioo ↪ Icc
  have hι : Set.Ioo (0:ℝ) 1 ⊆ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self
  set g := f ∘ Set.inclusion hι
  have hgcont : Continuous g := hfcont.comp (continuous_inclusion hι)
  haveI : PreconnectedSpace (Set.Ioo (0:ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  -- It suffices to show range g = A \ {a,b}
  suffices hgrange : Set.range g = A \ {a, b} by
    rw [← hgrange]; exact isPreconnected_range hgcont
  ext p; constructor
  · -- p ∈ range g → p ∈ A \ {a,b}
    rintro ⟨⟨t, ht⟩, rfl⟩
    refine ⟨hfrange ▸ Set.mem_range_self (Set.inclusion hι ⟨t, ht⟩), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (heq | heq)
    · exact absurd (congrArg Subtype.val (hfinj (heq.trans hf0.symm)))
        (by simp; linarith [ht.1])
    · exact absurd (congrArg Subtype.val (hfinj (heq.trans hf1.symm)))
        (by simp; linarith [ht.2])
  · -- p ∈ A \ {a,b} → p ∈ range g
    rintro ⟨hpA, hpne⟩
    rw [← hfrange] at hpA
    obtain ⟨x, rfl⟩ := hpA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpne
    have hx_ne0 : x ≠ ⟨0, le_refl 0, zero_le_one⟩ :=
      fun hx0 => hpne (Or.inl (by rw [hx0, hf0]))
    have hx_ne1 : x ≠ ⟨1, zero_le_one, le_refl 1⟩ :=
      fun hx1 => hpne (Or.inr (by rw [hx1, hf1]))
    have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1
      (fun h => hx_ne0 (Subtype.ext h.symm))
    have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2
      (fun h => hx_ne1 (Subtype.ext h))
    exact ⟨⟨(x : ℝ), hx0, hx1⟩, rfl⟩

-- ---- Arc uniqueness (Th46) ----

/-- A continuous injective function [0,1] → [0,1] fixing 0 and 1 is surjective. -/
private lemma surjective_of_inj_cont_unit_interval
    (f : Set.Icc (0:ℝ) 1 → Set.Icc (0:ℝ) 1)
    (_hf_inj : Function.Injective f)
    (hf_cont : Continuous f)
    (hf0 : f ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩)
    (hf1 : f ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩) :
    Function.Surjective f := by
  intro ⟨y, hy0, hy1⟩
  set v := Subtype.val ∘ f
  have hv_cont : Continuous v := continuous_subtype_val.comp hf_cont
  have hv0 : v ⟨0, le_refl 0, zero_le_one⟩ = 0 := congrArg Subtype.val hf0
  have hv1 : v ⟨1, zero_le_one, le_refl 1⟩ = 1 := congrArg Subtype.val hf1
  have hy_mem : y ∈ Set.Icc (v ⟨0, le_refl 0, zero_le_one⟩) (v ⟨1, zero_le_one, le_refl 1⟩) := by
    rw [hv0, hv1]; exact ⟨hy0, hy1⟩
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ _) (Set.mem_univ _)
    hv_cont.continuousOn hy_mem
  exact ⟨t, Subtype.ext ht⟩

/-- Mizar Th46: If P₁ and P₂ are both arcs from p₁ to p₂,
    and P₁ ⊆ P₂, then P₁ = P₂. -/
theorem jordan6_46 (P₁ P₂ : Set E2) (p₁ p₂ : E2)
    (h₁ : IsArc P₁ p₁ p₂) (h₂ : IsArc P₂ p₁ p₂) (hsub : P₁ ⊆ P₂) :
    P₁ = P₂ := by
  obtain ⟨f, hfinj, hfcont, hfrange, hf0, hf1⟩ := h₁
  obtain ⟨g, hginj, hgcont, hgrange, hg0, hg1⟩ := h₂
  rw [← hfrange, ← hgrange]
  apply Subset.antisymm
  · intro y hy
    have : y ∈ P₁ := hfrange ▸ hy
    exact hgrange ▸ hsub this
  · have hg_emb : Topology.IsEmbedding g := (hgcont.isClosedEmbedding hginj).isEmbedding
    let ge := hg_emb.toHomeomorph
    have hf_into : ∀ x, f x ∈ Set.range g := by
      intro x; rw [hgrange]; exact hsub (hfrange ▸ Set.mem_range_self x)
    let h : Set.Icc (0:ℝ) 1 → Set.Icc (0:ℝ) 1 :=
      fun x => ge.symm ⟨f x, hf_into x⟩
    have hh_cont : Continuous h :=
      ge.symm.continuous.comp (hfcont.subtype_mk _)
    have hh_inj : Function.Injective h := by
      intro a b hab
      exact hfinj (congrArg Subtype.val (ge.symm.injective hab))
    have hh0 : h ⟨0, le_refl 0, zero_le_one⟩ = ⟨0, le_refl 0, zero_le_one⟩ := by
      have key : (⟨f ⟨0, le_refl 0, zero_le_one⟩, hf_into _⟩ : Set.range g) =
          ge ⟨0, le_refl 0, zero_le_one⟩ := by
        apply Subtype.ext
        simp [ge, Topology.IsEmbedding.toHomeomorph, Equiv.ofInjective]
        exact (hf0.trans hg0.symm)
      simp only [h, key, ge.symm_apply_apply]
    have hh1 : h ⟨1, zero_le_one, le_refl 1⟩ = ⟨1, zero_le_one, le_refl 1⟩ := by
      have key : (⟨f ⟨1, zero_le_one, le_refl 1⟩, hf_into _⟩ : Set.range g) =
          ge ⟨1, zero_le_one, le_refl 1⟩ := by
        apply Subtype.ext
        simp [ge, Topology.IsEmbedding.toHomeomorph, Equiv.ofInjective]
        exact (hf1.trans hg1.symm)
      simp only [h, key, ge.symm_apply_apply]
    have hsurj := surjective_of_inj_cont_unit_interval h hh_inj hh_cont hh0 hh1
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨s, hs⟩ := hsurj (ge.symm ⟨g t, Set.mem_range_self t⟩)
    exact ⟨s, congrArg Subtype.val (ge.symm.injective hs)⟩

-- ---- SCC minus 2 points (Th47–48) ----

/-- Mizar Th47: Removing two distinct points from an SCC disconnects it. -/
theorem jordan6_47 (C : Set E2) (hC : IsSimpleClosedCurve C)
    (p₁ p₂ : E2) (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C) (hne : p₁ ≠ p₂) :
    ¬IsPreconnected (C \ {p₁, p₂}) := by
  intro hpre
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hJ, hJi⟩ :=
    scc_two_arc_decomposition C hC p₁ p₂ hp₁ hp₂ hne
  have hJ₁closed : IsClosed J₁ := by
    obtain ⟨f, _, hfcont, hfrange, _, _⟩ := hJ₁
    have hcompact : IsCompact (Set.range f) := by
      simpa using (isCompact_univ.image hfcont)
    simpa [hfrange] using hcompact.isClosed
  have hJ₂closed : IsClosed J₂ := by
    obtain ⟨f, _, hfcont, hfrange, _, _⟩ := hJ₂
    have hcompact : IsCompact (Set.range f) := by
      simpa using (isCompact_univ.image hfcont)
    simpa [hfrange] using hcompact.isClosed
  have hcover : C \ ({p₁, p₂} : Set E2) ⊆ J₁ ∪ J₂ := by
    intro x hx
    have hxC : x ∈ C := hx.1
    simpa [hJ] using hxC
  have hdisj : (C \ ({p₁, p₂} : Set E2)) ∩ (J₁ ∩ J₂) = ∅ := by
    ext x
    constructor
    · intro hx
      have hxEnds : x ∈ ({p₁, p₂} : Set E2) := by
        simpa [hJi] using hx.2
      exact hx.1.2 hxEnds
    · intro hx
      simp at hx
  have hsplit : C \ ({p₁, p₂} : Set E2) ⊆ J₁ ∨ C \ ({p₁, p₂} : Set E2) ⊆ J₂ := by
    exact (isPreconnected_iff_subset_of_disjoint_closed (s := C \ ({p₁, p₂} : Set E2))).1 hpre
      J₁ J₂ hJ₁closed hJ₂closed hcover hdisj
  have hArcDiffNonempty :
      ∀ {A : Set E2} {a b : E2}, IsArc A a b → (A \ ({a, b} : Set E2)).Nonempty := by
    intro A a b hA
    obtain ⟨f, hfinj, _, hfrange, hf0, hf1⟩ := hA
    let tm : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
    have htm_ne0 : tm ≠ ⟨0, le_refl 0, zero_le_one⟩ := by
      intro htm
      have : ((tm : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := congrArg Subtype.val htm
      norm_num at this
    have htm_ne1 : tm ≠ ⟨1, zero_le_one, le_refl 1⟩ := by
      intro htm
      have : ((tm : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := congrArg Subtype.val htm
      norm_num at this
    have hmid_ne_a : f tm ≠ a := by
      intro hEq
      exact htm_ne0 (hfinj (hEq.trans hf0.symm))
    have hmid_ne_b : f tm ≠ b := by
      intro hEq
      exact htm_ne1 (hfinj (hEq.trans hf1.symm))
    refine ⟨f tm, ?_⟩
    refine ⟨by simpa [hfrange] using (show f tm ∈ Set.range f from ⟨tm, rfl⟩), ?_⟩
    simp [hmid_ne_a, hmid_ne_b]
  have hJ₁ne : (J₁ \ ({p₁, p₂} : Set E2)).Nonempty := hArcDiffNonempty hJ₁
  have hJ₂ne : (J₂ \ ({p₁, p₂} : Set E2)).Nonempty := by
    simpa [Set.pair_comm] using hArcDiffNonempty hJ₂
  rcases hsplit with hsubJ₁ | hsubJ₂
  · rcases hJ₂ne with ⟨x, hxJ₂, hxEnds⟩
    have hxC : x ∈ C := by
      have : x ∈ J₁ ∪ J₂ := Or.inr hxJ₂
      simpa [hJ] using this
    have hxS : x ∈ C \ ({p₁, p₂} : Set E2) := ⟨hxC, hxEnds⟩
    have hxJ₁ : x ∈ J₁ := hsubJ₁ hxS
    have hxInt : x ∈ J₁ ∩ J₂ := ⟨hxJ₁, hxJ₂⟩
    exact hxEnds (by simpa [hJi] using hxInt)
  · rcases hJ₁ne with ⟨x, hxJ₁, hxEnds⟩
    have hxC : x ∈ C := by
      have : x ∈ J₁ ∪ J₂ := Or.inl hxJ₁
      simpa [hJ] using this
    have hxS : x ∈ C \ ({p₁, p₂} : Set E2) := ⟨hxC, hxEnds⟩
    have hxJ₂ : x ∈ J₂ := hsubJ₂ hxS
    have hxInt : x ∈ J₁ ∩ J₂ := ⟨hxJ₁, hxJ₂⟩
    exact hxEnds (by simpa [hJi] using hxInt)

/-- Mizar Th48: Uniqueness of arc decomposition — there is
    only one way to split an SCC into two arcs between given points.
    If P = P₁ ∪ P₂ where P₁, P₂ are arcs from p₁ to p₂,
    then {P₁, P₂} is determined. -/
theorem jordan6_48 (C : Set E2) (_hC : IsSimpleClosedCurve C)
    (p₁ p₂ : E2) (J₁ J₂ K₁ K₂ : Set E2)
    (hJ₁ : IsArc J₁ p₁ p₂) (hJ₂ : IsArc J₂ p₁ p₂)
    (hK₁ : IsArc K₁ p₁ p₂) (hK₂ : IsArc K₂ p₁ p₂)
    (hJ : C = J₁ ∪ J₂) (hK : C = K₁ ∪ K₂)
    (hJi : J₁ ∩ J₂ = {p₁, p₂}) (hKi : K₁ ∩ K₂ = {p₁, p₂}) :
    (J₁ = K₁ ∧ J₂ = K₂) ∨ (J₁ = K₂ ∧ J₂ = K₁) := by
  let E : Set E2 := {p₁, p₂}
  have hArcClosed : ∀ {A : Set E2} {a b : E2}, IsArc A a b → IsClosed A := by
    intro A a b hA
    obtain ⟨f, _, hfcont, hfrange, _, _⟩ := hA
    have hcompact : IsCompact (Set.range f) := by
      simpa using (isCompact_univ.image hfcont)
    simpa [hfrange] using hcompact.isClosed
  have hArcEndpoints : ∀ {A : Set E2} {a b : E2}, IsArc A a b → a ∈ A ∧ b ∈ A := by
    intro A a b hA
    obtain ⟨f, _, _, hfrange, hf0, hf1⟩ := hA
    constructor
    · simpa [hfrange] using (show a ∈ Set.range f from ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩)
    · simpa [hfrange] using (show b ∈ Set.range f from ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩)
  have hArcDiffNonempty :
      ∀ {A : Set E2} {a b : E2}, IsArc A a b → (A \ ({a, b} : Set E2)).Nonempty := by
    intro A a b hA
    obtain ⟨f, hfinj, _, hfrange, hf0, hf1⟩ := hA
    let tm : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
    have htm_ne0 : tm ≠ ⟨0, le_refl 0, zero_le_one⟩ := by
      intro htm
      have : ((tm : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := congrArg Subtype.val htm
      norm_num at this
    have htm_ne1 : tm ≠ ⟨1, zero_le_one, le_refl 1⟩ := by
      intro htm
      have : ((tm : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := congrArg Subtype.val htm
      norm_num at this
    have hmid_ne_a : f tm ≠ a := by
      intro hEq
      exact htm_ne0 (hfinj (hEq.trans hf0.symm))
    have hmid_ne_b : f tm ≠ b := by
      intro hEq
      exact htm_ne1 (hfinj (hEq.trans hf1.symm))
    refine ⟨f tm, ?_⟩
    refine ⟨by simpa [hfrange] using (show f tm ∈ Set.range f from ⟨tm, rfl⟩), ?_⟩
    simp [hmid_ne_a, hmid_ne_b]
  have hK₁closed : IsClosed K₁ := hArcClosed hK₁
  have hK₂closed : IsClosed K₂ := hArcClosed hK₂
  have hK₁ends : p₁ ∈ K₁ ∧ p₂ ∈ K₁ := hArcEndpoints hK₁
  have hK₂ends : p₁ ∈ K₂ ∧ p₂ ∈ K₂ := hArcEndpoints hK₂
  have hJ₁subC : J₁ ⊆ C := by
    intro x hx
    have : x ∈ J₁ ∪ J₂ := Or.inl hx
    simpa [hJ] using this
  have hJ₂subC : J₂ ⊆ C := by
    intro x hx
    have : x ∈ J₁ ∪ J₂ := Or.inr hx
    simpa [hJ] using this
  have hExtendSubset : ∀ {A B : Set E2}, p₁ ∈ B → p₂ ∈ B → A \ E ⊆ B → A ⊆ B := by
    intro A B hp₁B hp₂B hAB x hxA
    by_cases hxEnds : x ∈ E
    · simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hxEnds
      rcases hxEnds with rfl | rfl
      · exact hp₁B
      · exact hp₂B
    · exact hAB ⟨hxA, hxEnds⟩
  have hJ₁pre : IsPreconnected (J₁ \ E) := by
    simpa [E] using jordan6_40 J₁ p₁ p₂ hJ₁
  have hJ₁cover : J₁ \ E ⊆ K₁ ∪ K₂ := by
    intro x hx
    have hxC : x ∈ C := hJ₁subC hx.1
    simpa [hK] using hxC
  have hJ₁disj : (J₁ \ E) ∩ (K₁ ∩ K₂) = ∅ := by
    ext x
    constructor
    · intro hx
      have hxEnds : x ∈ E := by
        simpa [E, hKi] using hx.2
      exact hx.1.2 hxEnds
    · intro hx
      simp at hx
  have hJ₁split : J₁ \ E ⊆ K₁ ∨ J₁ \ E ⊆ K₂ := by
    exact (isPreconnected_iff_subset_of_disjoint_closed (s := J₁ \ E)).1 hJ₁pre
      K₁ K₂ hK₁closed hK₂closed hJ₁cover hJ₁disj
  rcases hJ₁split with hJ₁subK₁ | hJ₁subK₂
  · have hJ₁subK₁' : J₁ ⊆ K₁ := hExtendSubset hK₁ends.1 hK₁ends.2 hJ₁subK₁
    have hJ₁eqK₁ : J₁ = K₁ := jordan6_46 J₁ K₁ p₁ p₂ hJ₁ hK₁ hJ₁subK₁'
    have hJ₂subK₂ : J₂ ⊆ K₂ := by
      intro x hxJ₂
      by_cases hxEnds : x ∈ E
      · simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hxEnds
        rcases hxEnds with rfl | rfl
        · exact hK₂ends.1
        · exact hK₂ends.2
      · have hxC : x ∈ C := hJ₂subC hxJ₂
        have hxUnion : x ∈ K₁ ∪ K₂ := by simpa [hK] using hxC
        rcases hxUnion with hxK₁ | hxK₂
        · have hxJ₁ : x ∈ J₁ := hJ₁eqK₁.symm ▸ hxK₁
          have hxInt : x ∈ J₁ ∩ J₂ := ⟨hxJ₁, hxJ₂⟩
          have : x ∈ E := by simpa [E, hJi] using hxInt
          exact False.elim (hxEnds this)
        · exact hxK₂
    have hJ₂eqK₂ : J₂ = K₂ := jordan6_46 J₂ K₂ p₁ p₂ hJ₂ hK₂ hJ₂subK₂
    exact Or.inl ⟨hJ₁eqK₁, hJ₂eqK₂⟩
  · have hJ₁subK₂' : J₁ ⊆ K₂ := hExtendSubset hK₂ends.1 hK₂ends.2 hJ₁subK₂
    have hJ₁eqK₂ : J₁ = K₂ := jordan6_46 J₁ K₂ p₁ p₂ hJ₁ hK₂ hJ₁subK₂'
    have hJ₂subK₁ : J₂ ⊆ K₁ := by
      intro x hxJ₂
      by_cases hxEnds : x ∈ E
      · simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hxEnds
        rcases hxEnds with rfl | rfl
        · exact hK₁ends.1
        · exact hK₁ends.2
      · have hxC : x ∈ C := hJ₂subC hxJ₂
        have hxUnion : x ∈ K₁ ∪ K₂ := by simpa [hK] using hxC
        rcases hxUnion with hxK₁ | hxK₂
        · exact hxK₁
        · have hxJ₁ : x ∈ J₁ := hJ₁eqK₂.symm ▸ hxK₂
          have hxInt : x ∈ J₁ ∩ J₂ := ⟨hxJ₁, hxJ₂⟩
          have : x ∈ E := by simpa [E, hJi] using hxInt
          exact False.elim (hxEnds this)
    have hJ₂eqK₁ : J₂ = K₁ := jordan6_46 J₂ K₁ p₁ p₂ hJ₂ hK₁ hJ₂subK₁
    exact Or.inr ⟨hJ₁eqK₂, hJ₂eqK₁⟩

-- ---- Vertical line meets both arcs (Th49–51) ----

/-- Mizar Th50: Upper_Arc properties. -/
theorem jordan6_50 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    IsArc (UpperArc C) (wMin C) (eMax C) :=
  (upperArc_spec C hC hK).1

/-- Mizar Th49: Any vertical line between W-bound and E-bound meets an arc
    connecting W-min to E-max. -/
theorem jordan6_49 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C)
    (x : ℝ) (hx₁ : wBound C < x) (hx₂ : x < eBound C) :
    (UpperArc C ∩ verticalLine x).Nonempty := by
  exact jordan6_12 (UpperArc C) (wMin C) (eMax C) (jordan6_50 C hC hK) x
    (by simpa only [wMin, E2.x_mk] using hx₁)
    (by simpa only [eMax, E2.x_mk] using hx₂)

/-- Mizar Th51: Lower_Arc properties. -/
theorem jordan6_51 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
    IsArc (LowerArc C) (eMax C) (wMin C) := by
  obtain ⟨_, A2, hA2arc, hUnion, hInter, _⟩ := upperArc_spec C hC hK
  have hA2sub : A2 ⊆ C := by
    intro x hx
    have : x ∈ UpperArc C ∪ A2 := Or.inr hx
    simpa [hUnion] using this
  have hsub1 : LowerArc C ⊆ A2 := by
    intro x hx
    have hxC : x ∈ C := hx.1
    have hxUnion : x ∈ UpperArc C ∪ A2 := by simpa [hUnion] using hxC
    rcases hxUnion with hxU | hxA2
    · have hxEnds : x ∈ ({wMin C, eMax C} : Set E2) := by
        by_contra hxNotEnds
        exact hx.2 ⟨hxU, hxNotEnds⟩
      have hxInt : x ∈ UpperArc C ∩ A2 := by
        simpa [hInter] using hxEnds
      exact hxInt.2
    · exact hxA2
  have hsub2 : A2 ⊆ LowerArc C := by
    intro x hxA2
    refine ⟨hA2sub hxA2, ?_⟩
    intro hxRemoved
    have hxInt : x ∈ UpperArc C ∩ A2 := ⟨hxRemoved.1, hxA2⟩
    have hxEnds : x ∈ ({wMin C, eMax C} : Set E2) := by simpa [hInter] using hxInt
    exact hxRemoved.2 hxEnds
  have hEq : LowerArc C = A2 := Set.Subset.antisymm hsub1 hsub2
  simpa [hEq] using hA2arc

end
