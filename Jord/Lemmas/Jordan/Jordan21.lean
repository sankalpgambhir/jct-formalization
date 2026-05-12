import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Brouwer.Fashoda
import Jord.Lemmas.Jordan.Jordan6
import Mathlib.Topology.Piecewise


/-! # On Some Points of a Simple Closed Curve

Mizar article: JORDAN21 (Korniłowicz 2004)
Source: ~50 theorems about UMP, LMP, and max-arc properties.

## Definitions
- `with_the_max_arc` attribute for compact sets
- `UMP(C)`, `LMP(C)` — upper/lower middle points of an SCC

## Key results
- LMP.y ≠ UMP.y (Th15)
- W-bound/E-bound of arcs = W-bound/E-bound of curve (Th17–20)
- LMP.y < UMP.y (Th36) — **key inequality**
- LMP and UMP cannot both be on the same arc (Th49–50)
-/
open Set Topology Filter

noncomputable section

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

private lemma x_between_bounds (C : Set E2) (hK : IsCompact C)
        {p : E2} (hp : p ∈ C) :
        wBound C ≤ p.x ∧ p.x ≤ eBound C := by
        have hImg : IsCompact (E2.x '' C) := hK.image continuous_E2_x
        constructor
        · exact csInf_le hImg.bddBelow ⟨p, hp, rfl⟩
        · exact le_csSup hImg.bddAbove ⟨p, hp, rfl⟩

private lemma y_between_bounds (C : Set E2) (hK : IsCompact C)
        {p : E2} (hp : p ∈ C) :
        sBound C ≤ p.y ∧ p.y ≤ nBound C := by
        have hImg : IsCompact (E2.y '' C) := hK.image continuous_E2_y
        constructor
        · exact csInf_le hImg.bddBelow ⟨p, hp, rfl⟩
        · exact le_csSup hImg.bddAbove ⟨p, hp, rfl⟩

private lemma mid_vertical_slice_nonempty (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        (C ∩ verticalLine ((wBound C + eBound C) / 2)).Nonempty := by
        obtain ⟨u, huU, hux⟩ := jordan6_49 C hC hK ((wBound C + eBound C) / 2)
            (by have hwe := jordan6_wBound_lt_eBound C hC hK; linarith)
            (by have hwe := jordan6_wBound_lt_eBound C hC hK; linarith)
        exact ⟨u, jordan6_upperArc_subset C hC hK huU, hux⟩

private lemma UMP_mem (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        UMP C ∈ C := by
    let mid : ℝ := (wBound C + eBound C) / 2
    have hslice_cpt : IsCompact (C ∩ verticalLine mid) :=
        hK.inter_right (jordan6_2 _)
    have hne : (C ∩ verticalLine mid).Nonempty := by
        simpa [mid] using mid_vertical_slice_nonempty C hC hK
    have himg_cpt := hslice_cpt.image continuous_E2_y
    obtain ⟨p, ⟨hpC, hpx⟩, hpy⟩ :=
        himg_cpt.isClosed.csSup_mem (hne.image E2.y) himg_cpt.bddAbove
    suffices h : UMP C = p by simpa [h]
    apply PiLp.ext
    intro i
    fin_cases i
    · show E2.x (UMP C) = E2.x p
      simp only [UMP, E2.x_mk]
      simpa [mid, add_comm, add_left_comm, add_assoc] using hpx.symm
    · show E2.y (UMP C) = E2.y p
      simp only [UMP, E2.y_mk]
      simpa [mid, add_comm, add_left_comm, add_assoc] using hpy.symm

private lemma LMP_mem (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        LMP C ∈ C := by
    let mid : ℝ := (wBound C + eBound C) / 2
    have hslice_cpt : IsCompact (C ∩ verticalLine mid) :=
        hK.inter_right (jordan6_2 _)
    have hne : (C ∩ verticalLine mid).Nonempty := by
        simpa [mid] using mid_vertical_slice_nonempty C hC hK
    have himg_cpt := hslice_cpt.image continuous_E2_y
    obtain ⟨p, ⟨hpC, hpx⟩, hpy⟩ :=
        himg_cpt.isClosed.csInf_mem (hne.image E2.y) himg_cpt.bddBelow
    suffices h : LMP C = p by simpa [h]
    apply PiLp.ext
    intro i
    fin_cases i
    · show E2.x (LMP C) = E2.x p
      simp only [LMP, E2.x_mk]
      simpa [mid, add_comm, add_left_comm, add_assoc] using hpx.symm
    · show E2.y (LMP C) = E2.y p
      simp only [LMP, E2.y_mk]
      simpa [mid, add_comm, add_left_comm, add_assoc] using hpy.symm

private lemma UMP_y_upper_bound (C : Set E2) (hK : IsCompact C)
        (x : E2) (hxC : x ∈ C)
        (hxmid : x.x = (wBound C + eBound C) / 2) :
        x.y ≤ (UMP C).y := by
    have hslice_cpt : IsCompact (C ∩ verticalLine ((eBound C + wBound C) / 2)) :=
        hK.inter_right (jordan6_2 _)
    have himg_cpt := hslice_cpt.image continuous_E2_y
    have hxmid' : x.x = (eBound C + wBound C) / 2 := by linarith
    have hxSlice : x ∈ C ∩ verticalLine ((eBound C + wBound C) / 2) := ⟨hxC, hxmid'⟩
    simp only [UMP, E2.y_mk]
    exact le_csSup himg_cpt.bddAbove ⟨x, hxSlice, rfl⟩

private lemma LMP_y_lower_bound (C : Set E2) (hK : IsCompact C)
        (x : E2) (hxC : x ∈ C)
        (hxmid : x.x = (wBound C + eBound C) / 2) :
        (LMP C).y ≤ x.y := by
    have hslice_cpt : IsCompact (C ∩ verticalLine ((eBound C + wBound C) / 2)) :=
        hK.inter_right (jordan6_2 _)
    have himg_cpt := hslice_cpt.image continuous_E2_y
    have hxmid' : x.x = (eBound C + wBound C) / 2 := by linarith
    have hxSlice : x ∈ C ∩ verticalLine ((eBound C + wBound C) / 2) := ⟨hxC, hxmid'⟩
    simp only [LMP, E2.y_mk]
    exact csInf_le himg_cpt.bddBelow ⟨x, hxSlice, rfl⟩

private lemma topSeg_UMP_inter_curve (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        LSeg (E2.mk ((wBound C + eBound C) / 2) (nBound C)) (UMP C) ∩ C = {UMP C} := by
    ext x
    constructor
    ·
        intro hx
        rcases hx with ⟨hxSeg, hxC⟩
        rw [Set.mem_singleton_iff]
        rcases hxSeg with ⟨t, ht0, ht1, rfl⟩
        have hTop0 : (E2.mk ((wBound C + eBound C) / 2) (nBound C) : E2) 0 =
                (wBound C + eBound C) / 2 := by
            simpa [E2.x_eq] using E2.x_mk ((wBound C + eBound C) / 2) (nBound C)
        have hTop1 : (E2.mk ((wBound C + eBound C) / 2) (nBound C) : E2) 1 = nBound C := by
            simpa [E2.y_eq] using E2.y_mk ((wBound C + eBound C) / 2) (nBound C)
        have hU0 : (UMP C : E2) 0 = (wBound C + eBound C) / 2 := by
            simpa [E2.x_eq] using (show (UMP C).x = (wBound C + eBound C) / 2 by
                simp [UMP, E2.x_mk]
                ring)
        have hxmid :
                (((1 - t) • E2.mk ((wBound C + eBound C) / 2) (nBound C) + t • UMP C).x =
                    (wBound C + eBound C) / 2) := by
            change (1 - t) * ((E2.mk ((wBound C + eBound C) / 2) (nBound C) : E2) 0) +
                    t * (UMP C : E2) 0 =
                (wBound C + eBound C) / 2
            rw [hTop0, hU0]
            ring
        have hxle :
                ((1 - t) • E2.mk ((wBound C + eBound C) / 2) (nBound C) + t • UMP C).y ≤ (UMP C).y :=
            UMP_y_upper_bound C hK _ hxC hxmid
        have hUy_le :
                (UMP C).y ≤ ((1 - t) • E2.mk ((wBound C + eBound C) / 2) (nBound C) + t • UMP C).y := by
            have hn_ge : (UMP C).y ≤ nBound C := (y_between_bounds C hK (UMP_mem C hC hK)).2
            change (UMP C).y ≤ (1 - t) * ((E2.mk ((wBound C + eBound C) / 2) (nBound C) : E2) 1) +
                t * (UMP C).y
            rw [hTop1]
            have h1 : (1 - t) * (UMP C).y ≤ (1 - t) * nBound C := by
                apply mul_le_mul_of_nonneg_left hn_ge
                linarith
            have h2 : (UMP C).y = (1 - t) * (UMP C).y + t * (UMP C).y := by ring
            linarith
        have hyeq :
                ((1 - t) • E2.mk ((wBound C + eBound C) / 2) (nBound C) + t • UMP C).y = (UMP C).y :=
            le_antisymm hxle hUy_le
        apply PiLp.ext
        intro i
        fin_cases i
        ·
            change (1 - t) * ((E2.mk ((wBound C + eBound C) / 2) (nBound C) : E2) 0) +
                    t * (UMP C : E2) 0 =
                (UMP C : E2) 0
            rw [hTop0, hU0]
            ring
        ·
            simpa [E2.y_eq] using hyeq
    ·
        intro hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        constructor
        ·
            refine ⟨1, zero_le_one, le_rfl, ?_⟩
            simp
        · exact UMP_mem C hC hK

private lemma LMP_botSeg_inter_curve (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        LSeg (LMP C) (E2.mk ((wBound C + eBound C) / 2) (sBound C)) ∩ C = {LMP C} := by
    ext x
    constructor
    ·
        intro hx
        rcases hx with ⟨hxSeg, hxC⟩
        rw [Set.mem_singleton_iff]
        rcases hxSeg with ⟨t, ht0, ht1, rfl⟩
        have hL0 : (LMP C : E2) 0 = (wBound C + eBound C) / 2 := by
            simpa [E2.x_eq] using (show (LMP C).x = (wBound C + eBound C) / 2 by
                simp [LMP, E2.x_mk]
                ring)
        have hBot0 : (E2.mk ((wBound C + eBound C) / 2) (sBound C) : E2) 0 =
                (wBound C + eBound C) / 2 := by
            simpa [E2.x_eq] using E2.x_mk ((wBound C + eBound C) / 2) (sBound C)
        have hBot1 : (E2.mk ((wBound C + eBound C) / 2) (sBound C) : E2) 1 = sBound C := by
            simpa [E2.y_eq] using E2.y_mk ((wBound C + eBound C) / 2) (sBound C)
        have hxmid :
                (((1 - t) • LMP C + t • E2.mk ((wBound C + eBound C) / 2) (sBound C)).x =
                    (wBound C + eBound C) / 2) := by
            change (1 - t) * (LMP C : E2) 0 +
                    t * ((E2.mk ((wBound C + eBound C) / 2) (sBound C) : E2) 0) =
                (wBound C + eBound C) / 2
            rw [hL0, hBot0]
            ring
        have hL_le :
                (LMP C).y ≤ ((1 - t) • LMP C + t • E2.mk ((wBound C + eBound C) / 2) (sBound C)).y :=
            LMP_y_lower_bound C hK _ hxC hxmid
        have hx_le :
                ((1 - t) • LMP C + t • E2.mk ((wBound C + eBound C) / 2) (sBound C)).y ≤ (LMP C).y := by
            have hs_le : sBound C ≤ (LMP C).y := (y_between_bounds C hK (LMP_mem C hC hK)).1
            change (1 - t) * (LMP C).y +
                    t * ((E2.mk ((wBound C + eBound C) / 2) (sBound C) : E2) 1) ≤
                (LMP C).y
            rw [hBot1]
            have h1 : t * sBound C ≤ t * (LMP C).y := by
                apply mul_le_mul_of_nonneg_left hs_le
                exact ht0
            have h2 : (LMP C).y = (1 - t) * (LMP C).y + t * (LMP C).y := by ring
            linarith
        have hyeq :
                ((1 - t) • LMP C + t • E2.mk ((wBound C + eBound C) / 2) (sBound C)).y = (LMP C).y :=
            le_antisymm hx_le hL_le
        apply PiLp.ext
        intro i
        fin_cases i
        ·
            change (1 - t) * (LMP C : E2) 0 +
                    t * ((E2.mk ((wBound C + eBound C) / 2) (sBound C) : E2) 0) =
                (LMP C : E2) 0
            rw [hL0, hBot0]
            ring
        ·
            simpa [E2.y_eq] using hyeq
    ·
        intro hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        constructor
        ·
            refine ⟨0, le_rfl, zero_le_one, ?_⟩
            simp
        · exact LMP_mem C hC hK

private lemma UMP_ne_wMin (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        UMP C ≠ wMin C := by
    intro hEq
    have hwe := jordan6_wBound_lt_eBound C hC hK
    have hx := congrArg E2.x hEq
    simp only [UMP, wMin, E2.x_mk] at hx
    linarith

private lemma UMP_ne_eMax (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        UMP C ≠ eMax C := by
    intro hEq
    have hwe := jordan6_wBound_lt_eBound C hC hK
    have hx := congrArg E2.x hEq
    simp only [UMP, eMax, E2.x_mk] at hx
    linarith

private lemma LMP_ne_wMin (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        LMP C ≠ wMin C := by
    intro hEq
    have hwe := jordan6_wBound_lt_eBound C hC hK
    have hx := congrArg E2.x hEq
    simp only [LMP, wMin, E2.x_mk] at hx
    linarith

private lemma LMP_ne_eMax (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        LMP C ≠ eMax C := by
    intro hEq
    have hwe := jordan6_wBound_lt_eBound C hC hK
    have hx := congrArg E2.x hEq
    simp only [LMP, eMax, E2.x_mk] at hx
    linarith

private theorem jordan21_36_aux (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        (LMP C).y < (UMP C).y := by
    let mid : ℝ := (wBound C + eBound C) / 2
    have hwe : wBound C < eBound C := jordan6_wBound_lt_eBound C hC hK
    obtain ⟨u, huU, hux⟩ :=
        jordan6_49 C hC hK mid (by dsimp [mid]; linarith) (by dsimp [mid]; linarith)
    have hLowerRev : IsArc (LowerArc C) (wMin C) (eMax C) :=
        isArc_reverse (LowerArc C) (eMax C) (wMin C) (jordan6_51 C hC hK)
    obtain ⟨l, hlL, hlx⟩ :=
        jordan6_12 (LowerArc C) (wMin C) (eMax C) hLowerRev mid
            (by dsimp [mid]; simp only [wMin, E2.x_mk]; linarith)
            (by dsimp [mid]; simp only [eMax, E2.x_mk]; linarith)
    have hnequl : u ≠ l := by
        intro hul
        have hInt : UpperArc C ∩ LowerArc C = {wMin C, eMax C} :=
            (jordan6_upper_lower_decomp C hC hK).2
        have huInt : u ∈ UpperArc C ∩ LowerArc C := ⟨huU, hul ▸ hlL⟩
        have huEnds : u ∈ ({wMin C, eMax C} : Set E2) := by
            simpa [hInt] using huInt
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huEnds
        rcases huEnds with huW | huE
        · have hwmid : wBound C = mid := by
            simpa [verticalLine, huW, wMin, E2.x_mk] using hux
          dsimp [mid] at hwmid
          linarith
        · have hemid : eBound C = mid := by
            simpa [verticalLine, huE, eMax, E2.x_mk] using hux
          dsimp [mid] at hemid
          linarith
    have huyl : u.y ≠ l.y := by
        intro hy
        apply hnequl
        apply PiLp.ext
        intro i
        fin_cases i
        · exact hux.trans hlx.symm
        · exact hy
    have hslice_cpt : IsCompact (C ∩ verticalLine mid) := hK.inter_right (jordan6_2 _)
    have hyimg_cpt : IsCompact (E2.y '' (C ∩ verticalLine mid)) := hslice_cpt.image continuous_E2_y
    have huSlice : u ∈ C ∩ verticalLine mid := ⟨jordan6_upperArc_subset C hC hK huU, hux⟩
    have hlSlice : l ∈ C ∩ verticalLine mid := ⟨hlL.1, hlx⟩
    have huMem : u.y ∈ E2.y '' (C ∩ verticalLine mid) := ⟨u, huSlice, rfl⟩
    have hlMem : l.y ∈ E2.y '' (C ∩ verticalLine mid) := ⟨l, hlSlice, rfl⟩
    have hyimg_cpt' : IsCompact (E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2))) := by
        simpa [mid, add_comm] using hyimg_cpt
    have huMem' : u.y ∈ E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2)) := by
        simpa [mid, add_comm] using huMem
    have hlMem' : l.y ∈ E2.y '' (C ∩ verticalLine ((eBound C + wBound C) / 2)) := by
        simpa [mid, add_comm] using hlMem
    have hInfLeU : (LMP C).y ≤ u.y := by
        simp only [LMP, E2.y_mk]
        exact csInf_le hyimg_cpt'.bddBelow huMem'
    have hInfLeL : (LMP C).y ≤ l.y := by
        simp only [LMP, E2.y_mk]
        exact csInf_le hyimg_cpt'.bddBelow hlMem'
    have hUSup : u.y ≤ (UMP C).y := by
        simp only [UMP, E2.y_mk]
        exact le_csSup hyimg_cpt'.bddAbove huMem'
    have hLSup : l.y ≤ (UMP C).y := by
        simp only [UMP, E2.y_mk]
        exact le_csSup hyimg_cpt'.bddAbove hlMem'
    rcases lt_or_gt_of_ne huyl with hul | hlu
    · linarith
    · linarith

private lemma sBound_lt_nBound (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) :
        sBound C < nBound C := by
    have hL := y_between_bounds C hK (LMP_mem C hC hK)
    have hU := y_between_bounds C hK (UMP_mem C hC hK)
    linarith [jordan21_36_aux C hC hK]

private theorem arc_subpath_avoiding_endpoints (P : Set E2) (a b m l : E2)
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
        ·
            exfalso
            apply hma
            have heq : tm = ⟨0, le_refl 0, zero_le_one⟩ := Subtype.ext h.symm
            exact htm.symm.trans (heq ▸ hφ0)
    have htm_lt1 : tm.val < (1 : ℝ) := by
        rcases lt_or_eq_of_le tm.2.2 with h | h
        · exact h
        ·
            exfalso
            apply hmb
            have heq : tm = ⟨1, zero_le_one, le_refl 1⟩ := Subtype.ext h
            exact htm.symm.trans (heq ▸ hφ1)
    have htl_pos : (0 : ℝ) < tl.val := by
        rcases lt_or_eq_of_le tl.2.1 with h | h
        · exact h
        ·
            exfalso
            apply hla
            have heq : tl = ⟨0, le_refl 0, zero_le_one⟩ := Subtype.ext h.symm
            exact htl.symm.trans (heq ▸ hφ0)
    have htl_lt1 : tl.val < (1 : ℝ) := by
        rcases lt_or_eq_of_le tl.2.2 with h | h
        · exact h
        ·
            exfalso
            apply hlb
            have heq : tl = ⟨1, zero_le_one, le_refl 1⟩ := Subtype.ext h
            exact htl.symm.trans (heq ▸ hφ1)
    have hv_mem : ∀ s : Set.Icc (0 : ℝ) 1,
            (1 - s.val) * tm.val + s.val * tl.val ∈ Set.Icc (0 : ℝ) 1 := by
        rintro ⟨s, hs0, hs1⟩
        refine ⟨?_, ?_⟩
        ·
            have h1 : 0 ≤ (1 - s) * tm.val := mul_nonneg (by linarith) (le_of_lt htm_pos)
            have h2 : 0 ≤ s * tl.val := mul_nonneg hs0 (le_of_lt htl_pos)
            linarith
        ·
            have h1 : (1 - s) * tm.val ≤ (1 - s) * 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt htm_lt1) (by linarith)
            have h2 : s * tl.val ≤ s * 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt htl_lt1) hs0
            linarith
    have hv_pos : ∀ s : Set.Icc (0 : ℝ) 1,
            0 < (1 - s.val) * tm.val + s.val * tl.val := by
        rintro ⟨s, hs0, hs1⟩
        by_cases hs : s = 0
        · subst hs
          simpa using htm_pos
        ·
            have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
            nlinarith [mul_pos hs' htl_pos]
    have hv_lt1 : ∀ s : Set.Icc (0 : ℝ) 1,
            (1 - s.val) * tm.val + s.val * tl.val < 1 := by
        rintro ⟨s, hs0, hs1⟩
        by_cases hs : s = 1
        · subst hs
          simpa using htl_lt1
        ·
            have hs' : s < 1 := lt_of_le_of_ne hs1 hs
            nlinarith [mul_lt_mul_of_pos_right htm_lt1 (by linarith : 0 < 1 - s)]
    refine ⟨fun s => φ ⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩, ?_, ?_, ?_, ?_, ?_⟩
    ·
        apply hφcont.comp
        apply Continuous.subtype_mk
        apply Continuous.add
        · exact (continuous_const.sub continuous_subtype_val).mul continuous_const
        · exact continuous_subtype_val.mul continuous_const
    ·
        have htv :
                (⟨(1 - (0 : ℝ)) * tm.val + (0 : ℝ) * tl.val,
                    hv_mem ⟨0, le_refl 0, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) = tm :=
            Subtype.ext (by norm_num)
        change φ ⟨(1 - (0 : ℝ)) * tm.val + (0 : ℝ) * tl.val, _⟩ = m
        rw [htv]
        exact htm
    ·
        have htv :
                (⟨(1 - (1 : ℝ)) * tm.val + (1 : ℝ) * tl.val,
                    hv_mem ⟨1, zero_le_one, le_refl 1⟩⟩ : Set.Icc (0 : ℝ) 1) = tl :=
            Subtype.ext (by norm_num)
        change φ ⟨(1 - (1 : ℝ)) * tm.val + (1 : ℝ) * tl.val, _⟩ = l
        rw [htv]
        exact htl
    ·
        rintro x ⟨s, rfl⟩
        rw [← hφrange]
        exact ⟨_, rfl⟩
    ·
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨s, rfl⟩, hx⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h
        ·
            have heq :
                    (⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩ : Set.Icc (0 : ℝ) 1) =
                        ⟨0, le_refl 0, zero_le_one⟩ :=
                hφinj (h.trans hφ0.symm)
            exact absurd (congrArg Subtype.val heq) (hv_pos s).ne'
        ·
            have heq :
                    (⟨(1 - s.val) * tm.val + s.val * tl.val, hv_mem s⟩ : Set.Icc (0 : ℝ) 1) =
                        ⟨1, zero_le_one, le_refl 1⟩ :=
                hφinj (h.trans hφ1.symm)
            exact absurd (congrArg Subtype.val heq) (hv_lt1 s).ne

private lemma norm_x_mem_unit {w e x : ℝ} (hwe : w < e)
        (hx : w ≤ x ∧ x ≤ e) :
        (x - w) / (e - w) ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < e - w := sub_pos.mpr hwe
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hden)
    · exact (div_le_one hden).2 (by linarith)

private lemma norm_y_mem_unit {s n y : ℝ} (hsn : s < n)
        (hy : s ≤ y ∧ y ≤ n) :
        (y - s) / (n - s) ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < n - s := sub_pos.mpr hsn
    constructor
    · exact div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hden)
    · exact (div_le_one hden).2 (by linarith)

private lemma convex_combo_mem_Icc {a b t : ℝ}
        (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
        (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        (1 - t) * a + t * b ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, ht.1, ht.2]

private lemma LSeg_swap (a b : E2) : LSeg a b = LSeg b a := by
    ext x
    constructor
    ·
        rintro ⟨t, ht0, ht1, rfl⟩
        change ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - t) • a + t • b = (1 - s) • b + s • a
        refine ⟨1 - t, ?_, ?_, ?_⟩
        · linarith
        · linarith
        ·
            ext i
            fin_cases i <;>
                simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    ·
        rintro ⟨t, ht0, ht1, rfl⟩
        change ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - t) • b + t • a = (1 - s) • a + s • b
        refine ⟨1 - t, ?_, ?_, ?_⟩
        · linarith
        · linarith
        ·
            ext i
            fin_cases i <;>
                simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

set_option maxHeartbeats 1000000 in
theorem same_arc_fashoda_contra (C : Set E2) (hC : IsSimpleClosedCurve C)
        (hK : IsCompact C) (A B : Set E2)
        (hAarc : IsArc A (wMin C) (eMax C))
        (hBarc : IsArc B (wMin C) (eMax C))
        (hAsub : A ⊆ C) (hBsub : B ⊆ C)
        (hInter : A ∩ B = {wMin C, eMax C})
        (hL : LMP C ∈ B) (hU : UMP C ∈ B) : False := by
        let mid : ℝ := (wBound C + eBound C) / 2
        let bot : E2 := E2.mk mid (sBound C)
        let top : E2 := E2.mk mid (nBound C)
        have hwe := jordan6_wBound_lt_eBound C hC hK
        have hsn := sBound_lt_nBound C hC hK
        have hLneW := LMP_ne_wMin C hC hK
        have hLneE := LMP_ne_eMax C hC hK
        have hUneW := UMP_ne_wMin C hC hK
        have hUneE := UMP_ne_eMax C hC hK
        have hLnotA : LMP C ∉ A := by
                intro hLA
                have hInt : LMP C ∈ A ∩ B := ⟨hLA, hL⟩
                have hEnds : LMP C ∈ ({wMin C, eMax C} : Set E2) := by simpa [hInter] using hInt
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hEnds
                exact hEnds.elim hLneW hLneE
        have hUnotA : UMP C ∉ A := by
                intro hUA
                have hInt : UMP C ∈ A ∩ B := ⟨hUA, hU⟩
                have hEnds : UMP C ∈ ({wMin C, eMax C} : Set E2) := by simpa [hInter] using hInt
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hEnds
                exact hEnds.elim hUneW hUneE
        obtain ⟨sub, hsubcont, hsub0, hsub1, hsubsub, hsubmiss⟩ :=
                arc_subpath_avoiding_endpoints B (wMin C) (eMax C) (LMP C) (UMP C)
                    hBarc hL hU hLneW hLneE hUneW hUneE
        have hbot_missA : Disjoint (LSeg (LMP C) bot) A := by
                rw [Set.disjoint_left]
                intro x hxSeg hxA
                have hxC : x ∈ C := hAsub hxA
                have hxIn : x ∈ LSeg (LMP C) bot ∩ C := ⟨hxSeg, hxC⟩
                have hxEq : x = LMP C := by
                    have hxSingleton : x ∈ ({LMP C} : Set E2) := by
                        rw [← LMP_botSeg_inter_curve C hC hK]
                        simpa [bot] using hxIn
                    exact Set.mem_singleton_iff.mp hxSingleton
                exact hLnotA (hxEq ▸ hxA)
        have htop_missA : Disjoint (LSeg top (UMP C)) A := by
                rw [Set.disjoint_left]
                intro x hxSeg hxA
                have hxC : x ∈ C := hAsub hxA
                have hxIn : x ∈ LSeg top (UMP C) ∩ C := ⟨hxSeg, hxC⟩
                have hxEq : x = UMP C := by
                    have hxSingleton : x ∈ ({UMP C} : Set E2) := by
                        rw [← topSeg_UMP_inter_curve C hC hK]
                        simpa [top] using hxIn
                    exact Set.mem_singleton_iff.mp hxSingleton
                exact hUnotA (hxEq ▸ hxA)
        have hsub_missA : Disjoint (Set.range sub) A := by
                rw [Set.disjoint_left]
                intro x hxSub hxA
                have hxB : x ∈ B := hsubsub hxSub
                have hxEnds : x ∈ ({wMin C, eMax C} : Set E2) := by
                        have : x ∈ A ∩ B := ⟨hxA, hxB⟩
                        simpa [hInter] using this
                have hxNotEnds : x ∉ ({wMin C, eMax C} : Set E2) := by
                        intro hxEnds'
                        have : x ∈ Set.range sub ∩ {wMin C, eMax C} := ⟨hxSub, hxEnds'⟩
                        simp [hsubmiss] at this
                exact hxNotEnds hxEnds
        let norm : E2 → E2 := fun p =>
                E2.mk ((p.x - wBound C) / (eBound C - wBound C))
                    ((p.y - sBound C) / (nBound C - sBound C))
        have hnorm_cont : Continuous norm := by
            unfold norm E2.mk
            refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
            apply continuous_pi
            intro i
            fin_cases i
            · simpa using
                (continuous_E2_x.sub continuous_const).div_const (eBound C - wBound C)
            · simpa using
                (continuous_E2_y.sub continuous_const).div_const (nBound C - sBound C)
        have hnorm_inj : Function.Injective norm := by
            intro p q hpq
            have hx : (p.x - wBound C) / (eBound C - wBound C) = (q.x - wBound C) / (eBound C - wBound C) := by
                simpa [norm, E2.x_mk] using congrArg E2.x hpq
            have hy : (p.y - sBound C) / (nBound C - sBound C) = (q.y - sBound C) / (nBound C - sBound C) := by
                simpa [norm, E2.y_mk] using congrArg E2.y hpq
            have hdenx : eBound C - wBound C ≠ 0 := sub_ne_zero.mpr (ne_of_gt hwe)
            have hdeny : nBound C - sBound C ≠ 0 := sub_ne_zero.mpr (ne_of_gt hsn)
            apply PiLp.ext
            intro i
            fin_cases i
            · have hx' := congrArg (fun z : ℝ => z * (eBound C - wBound C)) hx
              field_simp [hdenx] at hx'
              have hxeq : p.x = q.x := by linarith
              simpa [E2.x] using hxeq
            · have hy' := congrArg (fun z : ℝ => z * (nBound C - sBound C)) hy
              field_simp [hdeny] at hy'
              have hyeq : p.y = q.y := by linarith
              simpa [E2.y] using hyeq
        have hnorm_mem_C : ∀ {p : E2}, p ∈ C → ∀ i : Fin 2, norm p i ∈ Set.Icc (0 : ℝ) 1 := by
            intro p hp i
            fin_cases i
            · exact norm_x_mem_unit hwe (x_between_bounds C hK hp)
            · exact norm_y_mem_unit hsn (y_between_bounds C hK hp)
        have hnorm_bot0 : norm bot 0 = (1 / 2 : ℝ) := by
            change (mid - wBound C) / (eBound C - wBound C) = (1 / 2 : ℝ)
            dsimp [mid]
            field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
            ring_nf
        have hnorm_bot1 : norm bot 1 = (0 : ℝ) := by
            change (bot.y - sBound C) / (nBound C - sBound C) = (0 : ℝ)
            rw [show bot.y = sBound C by simp [bot, E2.y_mk]]
            field_simp [sub_ne_zero.mpr (ne_of_gt hsn)]
            ring_nf
        have hnorm_top0 : norm top 0 = (1 / 2 : ℝ) := by
            change (top.x - wBound C) / (eBound C - wBound C) = (1 / 2 : ℝ)
            rw [show top.x = mid by simp [top, E2.x_mk]]
            dsimp [mid]
            field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
            ring_nf
        have hnorm_top1 : norm top 1 = (1 : ℝ) := by
            change (nBound C - sBound C) / (nBound C - sBound C) = (1 : ℝ)
            field_simp [sub_ne_zero.mpr (ne_of_gt hsn)]
        have hLx : (LMP C).x = mid := by
            simp [LMP, mid, E2.x_mk]
            ring
        have hUx : (UMP C).x = mid := by
            simp [UMP, mid, E2.x_mk]
            ring
        have hnorm_L0 : norm (LMP C) 0 = (1 / 2 : ℝ) := by
            change ((LMP C).x - wBound C) / (eBound C - wBound C) = (1 / 2 : ℝ)
            rw [hLx]
            dsimp [mid]
            field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
            ring_nf
        have hnorm_U0 : norm (UMP C) 0 = (1 / 2 : ℝ) := by
            change ((UMP C).x - wBound C) / (eBound C - wBound C) = (1 / 2 : ℝ)
            rw [hUx]
            dsimp [mid]
            field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
            ring_nf
        obtain ⟨α, _, hαcont, hαrange, hα0, hα1⟩ := hAarc
        let f : Set.Icc (0 : ℝ) 1 → E2 := fun t => norm (α t)
        have hf_cont : Continuous f := hnorm_cont.comp hαcont
        have hf_range : ∀ s, ∀ i, f s i ∈ Set.Icc (0 : ℝ) 1 := by
                intro s i
                exact hnorm_mem_C (hAsub (hαrange ▸ Set.mem_range_self s)) i
        have hf0 : (f ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0 := by
            change (norm (α ⟨0, left_mem_Icc.mpr (by norm_num)⟩)) 0 = 0
            rw [hα0]
            change ((wMin C).x - wBound C) / (eBound C - wBound C) = (0 : ℝ)
            rw [show (wMin C).x = wBound C by simp [wMin, E2.x_mk]]
            field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
            ring
        have hf1 : (f ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1 := by
            change (norm (α ⟨1, right_mem_Icc.mpr (by norm_num)⟩)) 0 = 1
            rw [hα1]
            change ((eMax C).x - wBound C) / (eBound C - wBound C) = (1 : ℝ)
            rw [show (eMax C).x = eBound C by simp [eMax, E2.x_mk]]
            field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
        let g1r : ℝ → E2 := fun t => (1 - 3 * t) • bot + (3 * t) • (LMP C)
        let g2r : ℝ → E2 := fun t => Set.IccExtend (show (0 : ℝ) ≤ 1 by norm_num) sub (3 * t - 1)
        let g3r : ℝ → E2 := fun t => (1 - (3 * t - 2)) • (UMP C) + (3 * t - 2) • top
        have hg1_cont : Continuous g1r := by
                dsimp [g1r]
                exact ((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const).add
                    ((continuous_const.mul continuous_id).smul continuous_const)
        have hg2_cont : Continuous g2r := by
                dsimp [g2r]
                exact (hsubcont.Icc_extend').comp ((continuous_const.mul continuous_id).sub continuous_const)
        have hg3_cont : Continuous g3r := by
                dsimp [g3r]
                exact ((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul continuous_const).add
                    (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
        let g1n : ℝ → E2 := fun t => norm (g1r t)
        let g2n : ℝ → E2 := fun t => norm (g2r t)
        let g3n : ℝ → E2 := fun t => norm (g3r t)
        have hg1n_cont : Continuous g1n := hnorm_cont.comp hg1_cont
        have hg2n_cont : Continuous g2n := hnorm_cont.comp hg2_cont
        have hg3n_cont : Continuous g3n := hnorm_cont.comp hg3_cont
        let g12n : ℝ → E2 := Set.piecewise (Set.Iic (1 / 3 : ℝ)) g1n g2n
        have hs0 : sub 0 = LMP C := by
            simpa using hsub0
        have hs1 : sub 1 = UMP C := by
            simpa using hsub1
        have hg12_eq : EqOn g1n g2n (frontier (Set.Iic (1 / 3 : ℝ))) := by
            intro t ht
            have ht' : t = (1 / 3 : ℝ) := by
                have : t ∈ ({(1 / 3 : ℝ)} : Set ℝ) := by simpa [frontier_Iic] using ht
                simpa using this
            subst ht'
            have hg1_at : g1r (1 / 3 : ℝ) = LMP C := by
                simp [g1r, bot]
            have hg2_at : g2r (1 / 3 : ℝ) = LMP C := by
                have hthird : 3 * (1 / 3 : ℝ) - 1 = 0 := by norm_num
                simp [g2r, hs0]
            change norm (g1r (1 / 3 : ℝ)) = norm (g2r (1 / 3 : ℝ))
            rw [hg1_at, hg2_at]
        have hg12_cont : Continuous g12n := by
                simpa [g12n, Set.piecewise] using
                    continuous_piecewise (s := Set.Iic (1 / 3 : ℝ)) hg12_eq hg1n_cont.continuousOn hg2n_cont.continuousOn
        let gNormReal : ℝ → E2 := Set.piecewise (Set.Iic (2 / 3 : ℝ)) g12n g3n
        have hg_eq : EqOn g12n g3n (frontier (Set.Iic (2 / 3 : ℝ))) := by
            intro t ht
            have ht' : t = (2 / 3 : ℝ) := by
                have : t ∈ ({(2 / 3 : ℝ)} : Set ℝ) := by simpa [frontier_Iic] using ht
                simpa using this
            subst ht'
            have h23 : ¬ ((2 / 3 : ℝ) ≤ (1 / 3 : ℝ)) := by
                norm_num
            have hg12_at : g12n (2 / 3 : ℝ) = g2n (2 / 3 : ℝ) := by
                dsimp [g12n, Set.piecewise]
                split_ifs with h
                · exact False.elim (h23 h)
                · rfl
            have hg2_at : g2r (2 / 3 : ℝ) = UMP C := by
                have hthird : 3 * (2 / 3 : ℝ) - 1 = 1 := by norm_num
                simp [g2r, hthird, hs1]
            have hg3_at : g3r (2 / 3 : ℝ) = UMP C := by
                have hthird : 3 * (2 / 3 : ℝ) - 2 = 0 := by norm_num
                simp [g3r, hthird]
            calc
                g12n (2 / 3 : ℝ) = g2n (2 / 3 : ℝ) := hg12_at
                _ = norm (UMP C) := by simp [g2n, hg2_at]
                _ = g3n (2 / 3 : ℝ) := by simp [g3n, hg3_at]
        have hgNorm_cont : Continuous gNormReal := by
                simpa [gNormReal, Set.piecewise] using
                    continuous_piecewise (s := Set.Iic (2 / 3 : ℝ)) hg_eq hg12_cont.continuousOn hg3n_cont.continuousOn
        let g : Set.Icc (0 : ℝ) 1 → E2 := fun t => gNormReal t
        have hg_cont : Continuous g := hgNorm_cont.comp continuous_subtype_val
        have hg_range : ∀ t, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1 := by
            intro t i
            set τ : ℝ := (t : ℝ)
            have hτ0 : 0 ≤ τ := by
                simpa [τ] using t.2.1
            have hτ1 : τ ≤ 1 := by
                simpa [τ] using t.2.2
            have hgτ : g t = gNormReal τ := by
                simp [g, τ]
            by_cases h1 : τ ≤ (1 / 3 : ℝ)
            · have h12 : τ ≤ (2 / 3 : ℝ) := by
                nlinarith [h1]
              rw [hgτ]
              have hbranch : gNormReal τ = g1n τ := by
                  dsimp [gNormReal, g12n, Set.piecewise]
                  split_ifs with houter hinner
                  · rfl
                  · exact False.elim (hinner h1)
                  · exact False.elim (houter h12)
              rw [hbranch]
              fin_cases i
              · have hbot0 : bot 0 = mid := by
                    simpa [E2.x_eq] using (show bot.x = mid by simp [bot, E2.x_mk])
                have hL0' : (LMP C) 0 = mid := by
                    simpa [E2.x_eq] using hLx
                have hx : g1n τ 0 = (1 / 2 : ℝ) := by
                    change (((g1r τ).x - wBound C) / (eBound C - wBound C)) = (1 / 2 : ℝ)
                    have hg1x : (g1r τ).x = mid := by
                        rw [E2.x_eq]
                        simp [g1r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbot0, hL0']
                        ring
                    rw [hg1x]
                    dsimp [mid]
                    field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
                    ring_nf
                change g1n τ 0 ∈ Set.Icc (0 : ℝ) 1
                rw [hx]
                norm_num
              · have hseg : 3 * τ ∈ Set.Icc (0 : ℝ) 1 := by
                    constructor <;> nlinarith [hτ0, hτ1, h1]
                have hL1 : norm (LMP C) 1 ∈ Set.Icc (0 : ℝ) 1 := hnorm_mem_C (hBsub hL) 1
                have hbot1 : bot 1 = sBound C := by
                    simpa [E2.y_eq] using (show bot.y = sBound C by simp [bot, E2.y_mk])
                have hy : g1n τ 1 = (1 - 3 * τ) * (norm bot 1) + (3 * τ) * (norm (LMP C) 1) := by
                    change (((g1r τ).y - sBound C) / (nBound C - sBound C)) =
                        (1 - 3 * τ) * ((bot.y - sBound C) / (nBound C - sBound C)) +
                        (3 * τ) * (((LMP C).y - sBound C) / (nBound C - sBound C))
                    rw [E2.y_eq]
                    simp [g1r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbot1]
                    field_simp [sub_ne_zero.mpr (ne_of_gt hsn)]
                    ring
                change g1n τ 1 ∈ Set.Icc (0 : ℝ) 1
                rw [hy, hnorm_bot1]
                exact convex_combo_mem_Icc (by norm_num) hL1 hseg
            · by_cases h2 : τ ≤ (2 / 3 : ℝ)
              · rw [hgτ]
                have hbranch : gNormReal τ = g2n τ := by
                    dsimp [gNormReal, g12n, Set.piecewise]
                    split_ifs with houter hinner
                    · exact False.elim (h1 hinner)
                    · rfl
                    · exact False.elim (houter h2)
                rw [hbranch]
                change (norm (g2r τ)) i ∈ Set.Icc (0 : ℝ) 1
                have h13 : (1 / 3 : ℝ) < τ := lt_of_not_ge h1
                have hu : 3 * τ - 1 ∈ Set.Icc (0 : ℝ) 1 := by
                    constructor
                    · nlinarith [h13]
                    · nlinarith [h2]
                let u : Set.Icc (0 : ℝ) 1 := ⟨3 * τ - 1, hu⟩
                have hg2eq : g2r τ = sub u := by
                    simpa [g2r, u] using Set.IccExtend_of_mem (show (0 : ℝ) ≤ 1 by norm_num) sub hu
                rw [hg2eq]
                exact hnorm_mem_C (hBsub (hsubsub (Set.mem_range_self u))) i
              · have h23 : (2 / 3 : ℝ) < τ := by
                    exact lt_of_not_ge h2
                rw [hgτ]
                have hbranch : gNormReal τ = g3n τ := by
                    dsimp [gNormReal, g12n, Set.piecewise]
                    split_ifs with houter hinner
                    · exact False.elim (h2 houter)
                    · exact False.elim (h2 houter)
                    · rfl
                rw [hbranch]
                fin_cases i
                · have htop0 : top 0 = mid := by
                                        simpa [E2.x_eq] using (show top.x = mid by simp [top, E2.x_mk])
                  have hU0' : (UMP C) 0 = mid := by
                                        simpa [E2.x_eq] using hUx
                  have hx : g3n τ 0 = (1 / 2 : ℝ) := by
                                        change (((g3r τ).x - wBound C) / (eBound C - wBound C)) = (1 / 2 : ℝ)
                                        have hg3x : (g3r τ).x = mid := by
                                            rw [E2.x_eq]
                                            simp [g3r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, htop0, hU0']
                                            ring
                                        rw [hg3x]
                                        dsimp [mid]
                                        field_simp [sub_ne_zero.mpr (ne_of_gt hwe)]
                                        ring_nf
                  change g3n τ 0 ∈ Set.Icc (0 : ℝ) 1
                  rw [hx]
                  norm_num
                · have hseg : 3 * τ - 2 ∈ Set.Icc (0 : ℝ) 1 := by
                                        constructor
                                        · nlinarith [h23]
                                        · nlinarith [hτ1]
                  have hU1 : norm (UMP C) 1 ∈ Set.Icc (0 : ℝ) 1 := hnorm_mem_C (hBsub hU) 1
                  have hy : g3n τ 1 = (1 - (3 * τ - 2)) * (norm (UMP C) 1) + (3 * τ - 2) * (norm top 1) := by
                            change (((g3r τ).y - sBound C) / (nBound C - sBound C)) =
                                (1 - (3 * τ - 2)) * (((UMP C).y - sBound C) / (nBound C - sBound C)) +
                                (3 * τ - 2) * ((top.y - sBound C) / (nBound C - sBound C))
                            rw [E2.y_eq]
                            simp [g3r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                            rw [show top.ofLp 1 = nBound C by simpa [E2.y_eq] using (show top.y = nBound C by simp [top, E2.y_mk])]
                            field_simp [sub_ne_zero.mpr (ne_of_gt hsn)]
                            ring
                  have hmem1 : (g3n τ).ofLp 1 ∈ Set.Icc (0 : ℝ) 1 := by
                            change g3n τ 1 ∈ Set.Icc (0 : ℝ) 1
                            rw [hy, hnorm_top1]
                            exact convex_combo_mem_Icc hU1 (by norm_num) hseg
                  simpa using hmem1
        have hg0branch : gNormReal (0 : ℝ) = g1n 0 := by
            dsimp [gNormReal, g12n, Set.piecewise]
            norm_num
        have hg0 : (g ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0 := by
            change (gNormReal (0 : ℝ)) 1 = 0
            rw [hg0branch]
            simp [g1n, g1r, hnorm_bot1]
        have hg1branch : gNormReal (1 : ℝ) = g3n 1 := by
            dsimp [gNormReal, g12n, Set.piecewise]
            norm_num
        have hg1 : (g ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1 := by
            change (gNormReal (1 : ℝ)) 1 = 1
            rw [hg1branch]
            change (norm (g3r (1 : ℝ))) 1 = 1
            have hg3r1 : g3r (1 : ℝ) = top := by
                norm_num [g3r]
            rw [hg3r1, hnorm_top1]
        let fSq : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun s => f s
        let gSq : Set.Icc (0 : ℝ) 1 → Fin 2 → ℝ := fun s => g s
        have hfSq_cont : Continuous fSq := by
            apply continuous_pi
            intro i
            simpa [fSq] using (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp hf_cont
        have hgSq_cont : Continuous gSq := by
            apply continuous_pi
            intro i
            simpa [gSq] using (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp hg_cont
        have hfSq_range : ∀ s, ∀ i, fSq s i ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [fSq] using hf_range
        have hgSq_range : ∀ s, ∀ i, gSq s i ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [gSq] using hg_range
        have hfSq0 : (fSq ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0 := by
            change (f ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0
            exact hf0
        have hfSq1 : (fSq ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1 := by
            change (f ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1
            exact hf1
        have hgSq0 : (gSq ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0 := by
            change (g ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0
            exact hg0
        have hgSq1 : (gSq ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1 := by
            change (g ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1
            exact hg1
        obtain ⟨s, t, hEqSq⟩ := fashoda_meet hfSq_cont hgSq_cont hfSq_range hgSq_range hfSq0 hfSq1 hgSq0 hgSq1
        have hEq : f s = g t := by
            apply PiLp.ext
            intro i
            simpa [fSq, gSq] using congrArg (fun u => u i) hEqSq
        have hsA : α s ∈ A := hαrange ▸ Set.mem_range_self s
        let τ : ℝ := t
        by_cases h1 : τ ≤ (1 / 3 : ℝ)
        · have h12 : τ ≤ (2 / 3 : ℝ) := by linarith [t.2.1, t.2.2, h1]
          have hEqBranch : gNormReal τ = g1n τ := by
              dsimp [gNormReal, g12n, Set.piecewise]
              split_ifs with houter hinner
              · rfl
              · exact False.elim (hinner h1)
              · exact False.elim (houter h12)
          have hEqOrig' : α s = g1r τ := by
              apply hnorm_inj
              simpa [f, g, τ, hEqBranch, g1n] using hEq
          have hgA : g1r τ ∈ A := hEqOrig'.symm ▸ hsA
          have hgSeg : g1r τ ∈ LSeg bot (LMP C) := by
              refine ⟨3 * τ, ?_, ?_, ?_⟩
              · nlinarith [t.2.1, t.2.2, h1]
              · nlinarith [t.2.1, t.2.2, h1]
              · ext i
                fin_cases i <;>
                    simp [g1r, bot, LSeg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
                    ring
          have hgSeg' : g1r τ ∈ LSeg (LMP C) bot := by simpa [LSeg_swap] using hgSeg
          exact Set.disjoint_left.mp hbot_missA hgSeg' hgA
        · by_cases h2 : τ ≤ (2 / 3 : ℝ)
          · have hEqBranch : gNormReal τ = g2n τ := by
                dsimp [gNormReal, g12n, Set.piecewise]
                split_ifs with houter hinner
                · exact False.elim (h1 hinner)
                · rfl
                · exact False.elim (houter h2)
            have hEqOrig' : α s = g2r τ := by
                apply hnorm_inj
                simpa [f, g, τ, hEqBranch, g2n] using hEq
            have hgA : g2r τ ∈ A := hEqOrig'.symm ▸ hsA
            have h13 : (1 / 3 : ℝ) < τ := lt_of_not_ge h1
            have hu : 3 * τ - 1 ∈ Set.Icc (0 : ℝ) 1 := by
                constructor
                · nlinarith [h13]
                · nlinarith [h2]
            let u : Set.Icc (0 : ℝ) 1 := ⟨3 * τ - 1, hu⟩
            have hgSub : g2r τ ∈ Set.range sub := by
                refine ⟨u, ?_⟩
                simpa [g2r, u] using (Set.IccExtend_of_mem (show (0 : ℝ) ≤ 1 by norm_num) sub hu).symm
            exact Set.disjoint_left.mp hsub_missA hgSub hgA
          · have hEqBranch : gNormReal τ = g3n τ := by
                dsimp [gNormReal, g12n, Set.piecewise]
                split_ifs with houter hinner
                · exact False.elim (h2 houter)
                · exact False.elim (h2 houter)
                · rfl
            have hEqOrig' : α s = g3r τ := by
                apply hnorm_inj
                simpa [f, g, τ, hEqBranch, g3n] using hEq
            have hgA : g3r τ ∈ A := hEqOrig'.symm ▸ hsA
            have hgSeg : g3r τ ∈ LSeg (UMP C) top := by
                refine ⟨3 * τ - 2, ?_, ?_, ?_⟩
                · nlinarith [t.2.1, t.2.2, h2]
                · nlinarith [t.2.1, t.2.2, h2]
                · ext i
                  fin_cases i <;>
                      simp [g3r, top, LSeg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
                      ring
            have hgSeg' : g3r τ ∈ LSeg top (UMP C) := by simpa [LSeg_swap] using hgSeg
            exact Set.disjoint_left.mp htop_missA hgSeg' hgA

/-- Mizar Th15: LMP and UMP have different y-coordinates. -/
theorem jordan21_15 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        (LMP C).y ≠ (UMP C).y := by
    exact ne_of_lt (jordan21_36_aux C hC hK)

/-- Mizar Th17: W-bound of Upper_Arc = W-bound of C. -/
theorem jordan21_17 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        wBound (UpperArc C) = wBound C := by
    have hSub : UpperArc C ⊆ C := jordan6_upperArc_subset C hC hK
    have hArc : IsArc (UpperArc C) (wMin C) (eMax C) := jordan6_50 C hC hK
    obtain ⟨f, _, hfcont, hfrange, hf0, _⟩ := hArc
    have hwIn : wMin C ∈ UpperArc C := hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
    have hUx_cpt : IsCompact (E2.x '' UpperArc C) := by
        simpa [hfrange] using (isCompact_range hfcont).image continuous_E2_x
    have hCx_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
    have hUx_ne : (E2.x '' UpperArc C).Nonempty := ⟨(wMin C).x, ⟨wMin C, hwIn, rfl⟩⟩
    simp only [wBound]
    apply le_antisymm
    · simpa [wMin, E2.x_mk] using csInf_le hUx_cpt.bddBelow ⟨wMin C, hwIn, rfl⟩
    ·
        apply le_csInf hUx_ne
        intro y hy
        rcases hy with ⟨p, hpU, rfl⟩
        exact csInf_le hCx_cpt.bddBelow ⟨p, hSub hpU, rfl⟩

/-- Mizar Th18: E-bound of Upper_Arc = E-bound of C. -/
theorem jordan21_18 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        eBound (UpperArc C) = eBound C := by
    have hSub : UpperArc C ⊆ C := jordan6_upperArc_subset C hC hK
    have hArc : IsArc (UpperArc C) (wMin C) (eMax C) := jordan6_50 C hC hK
    obtain ⟨f, _, hfcont, hfrange, _, hf1⟩ := hArc
    have heIn : eMax C ∈ UpperArc C := hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩
    have hUx_cpt : IsCompact (E2.x '' UpperArc C) := by
        simpa [hfrange] using (isCompact_range hfcont).image continuous_E2_x
    have hCx_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
    have hUx_ne : (E2.x '' UpperArc C).Nonempty := ⟨(eMax C).x, ⟨eMax C, heIn, rfl⟩⟩
    simp only [eBound]
    apply le_antisymm
    ·
        apply csSup_le hUx_ne
        intro y hy
        rcases hy with ⟨p, hpU, rfl⟩
        exact le_csSup hCx_cpt.bddAbove ⟨p, hSub hpU, rfl⟩
    · simpa [eMax, E2.x_mk] using le_csSup hUx_cpt.bddAbove ⟨eMax C, heIn, rfl⟩

/-- Mizar Th19: W-bound of Lower_Arc = W-bound of C. -/
theorem jordan21_19 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        wBound (LowerArc C) = wBound C := by
    have hSub : LowerArc C ⊆ C := fun x hx => hx.1
    have hArc : IsArc (LowerArc C) (eMax C) (wMin C) := jordan6_51 C hC hK
    obtain ⟨f, _, hfcont, hfrange, _, hf1⟩ := hArc
    have hwIn : wMin C ∈ LowerArc C := hfrange ▸ ⟨⟨1, zero_le_one, le_refl 1⟩, hf1⟩
    have hLx_cpt : IsCompact (E2.x '' LowerArc C) := by
        simpa [hfrange] using (isCompact_range hfcont).image continuous_E2_x
    have hCx_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
    have hLx_ne : (E2.x '' LowerArc C).Nonempty := ⟨(wMin C).x, ⟨wMin C, hwIn, rfl⟩⟩
    simp only [wBound]
    apply le_antisymm
    · simpa [wMin, E2.x_mk] using csInf_le hLx_cpt.bddBelow ⟨wMin C, hwIn, rfl⟩
    ·
        apply le_csInf hLx_ne
        intro y hy
        rcases hy with ⟨p, hpL, rfl⟩
        exact csInf_le hCx_cpt.bddBelow ⟨p, hSub hpL, rfl⟩

/-- Mizar Th20: E-bound of Lower_Arc = E-bound of C. -/
theorem jordan21_20 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        eBound (LowerArc C) = eBound C := by
    have hSub : LowerArc C ⊆ C := fun x hx => hx.1
    have hArc : IsArc (LowerArc C) (eMax C) (wMin C) := jordan6_51 C hC hK
    obtain ⟨f, _, hfcont, hfrange, hf0, _⟩ := hArc
    have heIn : eMax C ∈ LowerArc C := hfrange ▸ ⟨⟨0, le_refl 0, zero_le_one⟩, hf0⟩
    have hLx_cpt : IsCompact (E2.x '' LowerArc C) := by
        simpa [hfrange] using (isCompact_range hfcont).image continuous_E2_x
    have hCx_cpt : IsCompact (E2.x '' C) := hK.image continuous_E2_x
    have hLx_ne : (E2.x '' LowerArc C).Nonempty := ⟨(eMax C).x, ⟨eMax C, heIn, rfl⟩⟩
    simp only [eBound]
    apply le_antisymm
    ·
        apply csSup_le hLx_ne
        intro y hy
        rcases hy with ⟨p, hpL, rfl⟩
        exact le_csSup hCx_cpt.bddAbove ⟨p, hSub hpL, rfl⟩
    · simpa [eMax, E2.x_mk] using le_csSup hLx_cpt.bddAbove ⟨eMax C, heIn, rfl⟩

/-- Mizar Th36: LMP(C).y < UMP(C).y — the key inequality for the JCT proof. -/
theorem jordan21_36 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        (LMP C).y < (UMP C).y := by
    exact jordan21_36_aux C hC hK

/-- Mizar Th49: LMP and UMP cannot both be on Lower_Arc. -/
theorem jordan21_49 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        ¬(LMP C ∈ LowerArc C ∧ UMP C ∈ LowerArc C) := by
        rintro ⟨hL, hU⟩
        have hDecomp := jordan6_upper_lower_decomp C hC hK
        exact same_arc_fashoda_contra C hC hK (UpperArc C) (LowerArc C)
            (jordan6_50 C hC hK)
            (isArc_reverse (LowerArc C) (eMax C) (wMin C) (jordan6_51 C hC hK))
            (jordan6_upperArc_subset C hC hK)
            (fun x hx => hx.1)
            hDecomp.2 hL hU

/-- Mizar Th50: LMP and UMP cannot both be on Upper_Arc. -/
theorem jordan21_50 (C : Set E2) (hC : IsSimpleClosedCurve C) (hK : IsCompact C) :
        ¬(LMP C ∈ UpperArc C ∧ UMP C ∈ UpperArc C) := by
        rintro ⟨hL, hU⟩
        have hDecomp := jordan6_upper_lower_decomp C hC hK
        exact same_arc_fashoda_contra C hC hK (LowerArc C) (UpperArc C)
            (isArc_reverse (LowerArc C) (eMax C) (wMin C) (jordan6_51 C hC hK))
            (jordan6_50 C hC hK)
            (fun x hx => hx.1)
            (jordan6_upperArc_subset C hC hK)
            (by simpa [Set.inter_comm] using hDecomp.2) hL hU

end
