import Jord.Brouwer.brouwer
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc

/-!
# Fashoda Meet Theorem

The Fashoda Meet Theorem states that two continuous paths in the unit square,
one crossing from left to right and the other from bottom to top, must intersect.

We prove this from the Brouwer Fixed Point Theorem.

## Main result

* `fashoda_meet` : If `f` crosses the unit square from left to right (in the first
  coordinate) and `g` crosses from bottom to top (in the second coordinate),
  then their images intersect.
-/

open Set

noncomputable section

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_left 1 x)

theorem clamp01_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp only [clamp01]
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := (clamp01_mem_Icc x).2

theorem zero_le_clamp01 (x : ℝ) : 0 ≤ clamp01 x := (clamp01_mem_Icc x).1

theorem clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  simp only [clamp01]
  rw [max_eq_left (le_trans (min_le_right 1 x) hx)]

theorem clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  simp only [clamp01]
  rw [min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  exact continuous_const.max (continuous_const.min continuous_id)

/-- The Fashoda Meet Theorem for functions mapping into `[0,1]²`.

Given:
- `f : [0,1] → [0,1]²` continuous, with `f(0)` on the left edge and `f(1)` on the right edge
- `g : [0,1] → [0,1]²` continuous, with `g(0)` on the bottom edge and `g(1)` on the top edge

Then the images of `f` and `g` intersect. -/
theorem fashoda_meet
    {f g : Icc (0 : ℝ) 1 → Fin 2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_range : ∀ s, ∀ i, f s i ∈ Icc (0 : ℝ) 1)
    (hg_range : ∀ t, ∀ i, g t i ∈ Icc (0 : ℝ) 1)
    (hf0 : (f ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0)
    (hf1 : (f ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1)
    (hg0 : (g ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0)
    (hg1 : (g ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1) :
    ∃ s t : Icc (0 : ℝ) 1, f s = g t := by
  -- We construct a self-map of @unit_cube 2 = Set.Icc (0 : Fin 2 → ℝ) 1
  -- and apply the Brouwer fixed point theorem.
  let toIcc : @unit_cube 2 → Fin 2 → Icc (0 : ℝ) 1 := fun ⟨v, hv⟩ i =>
    ⟨v i, ⟨hv.1 i, hv.2 i⟩⟩
  let F_raw : @unit_cube 2 → Fin 2 → ℝ := fun p =>
    let s := toIcc p 0
    let t := toIcc p 1
    fun i =>
      if i = 0 then clamp01 (p.1 0 + (g t) 0 - (f s) 0)
      else clamp01 (p.1 1 + (f s) 1 - (g t) 1)
  have hF_range : ∀ p, F_raw p ∈ @unit_cube 2 := by
    intro ⟨v, hv⟩
    constructor
    · intro i; simp [F_raw]; split <;> exact zero_le_clamp01 _
    · intro i; simp [F_raw]; split <;> exact clamp01_le_one _
  let F_fun : @unit_cube 2 → @unit_cube 2 := fun p => ⟨F_raw p, hF_range p⟩
  -- Show F_fun is continuous
  have hF_cont : Continuous F_fun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    simp only [F_raw]
    split
    · apply continuous_clamp01.comp
      apply Continuous.sub
      · apply Continuous.add
        · exact (continuous_apply 0).comp continuous_subtype_val
        · exact ((continuous_apply 0).comp hg_cont).comp
            (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _)
      · exact ((continuous_apply 0).comp hf_cont).comp
          (Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _)
    · apply continuous_clamp01.comp
      apply Continuous.sub
      · apply Continuous.add
        · exact (continuous_apply 1).comp continuous_subtype_val
        · exact ((continuous_apply 1).comp hf_cont).comp
            (Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _)
      · exact ((continuous_apply 1).comp hg_cont).comp
          (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _)
  -- Apply Brouwer FPT
  let F_cmap : C(@unit_cube 2, @unit_cube 2) := ⟨F_fun, hF_cont⟩
  obtain ⟨⟨v₀, hv₀⟩, hfixed⟩ := fixed_point_unit_cube F_cmap
  -- At the fixed point: v₀ i = (F_raw ⟨v₀, hv₀⟩) i for each i
  have hfix : ∀ i, v₀ i = (F_raw ⟨v₀, hv₀⟩) i := by
    intro i
    have h := congr_arg (fun x => x.1 i) hfixed
    simp at h
    exact h.symm
  -- Extract s₀ and t₀
  let s₀ : Icc (0 : ℝ) 1 := ⟨v₀ 0, ⟨hv₀.1 0, hv₀.2 0⟩⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨v₀ 1, ⟨hv₀.1 1, hv₀.2 1⟩⟩
  -- The fixed-point equations
  have hfix0 : v₀ 0 = clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) := by
    have := hfix 0
    simp only [F_raw, toIcc, ite_true] at this
    exact this
  have hfix1 : v₀ 1 = clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) := by
    have := hfix 1
    simp only [F_raw, toIcc, show (1 : Fin 2) ≠ 0 by decide, ite_false] at this
    exact this
  -- Helper: range bounds
  have hv0_ge : 0 ≤ v₀ 0 := hv₀.1 0
  have hv0_le : v₀ 0 ≤ 1 := hv₀.2 0
  have hv1_ge : 0 ≤ v₀ 1 := hv₀.1 1
  have hv1_le : v₀ 1 ≤ 1 := hv₀.2 1
  -- Rewrite hfix0/hfix1 to use the form (v + a - b) so we work with it directly
  -- hfix0 : v₀ 0 = clamp01 (v₀ 0 + g t₀ 0 - f s₀ 0)
  -- hfix1 : v₀ 1 = clamp01 (v₀ 1 + f s₀ 1 - g t₀ 1)
  -- Show f s₀ 0 = g t₀ 0
  have heq0 : (f s₀) 0 = (g t₀) 0 := by
    by_contra h
    rcases ne_iff_lt_or_gt.mp h with hlt | hgt
    · -- f s₀ 0 < g t₀ 0, so v₀ 0 + g t₀ 0 - f s₀ 0 > v₀ 0
      by_cases h1 : v₀ 0 + (g t₀) 0 - (f s₀) 0 ≤ 1
      · -- In range, clamp01 = identity
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = v₀ 0 + (g t₀) 0 - (f s₀) 0 :=
          clamp01_of_mem_Icc ⟨by linarith, h1⟩
        linarith
      · -- > 1, clamp01 = 1, so v₀ 0 = 1
        simp only [not_le] at h1
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = 1 :=
          clamp01_eq_one (le_of_lt h1)
        rw [hcl] at hfix0
        -- v₀ 0 = 1, so s₀ = ⟨1, _⟩, so f(1) 0 = 1
        have hs1 : s₀ = ⟨1, right_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix0
        have hfs : (f s₀) 0 = 1 := by rw [hs1]; exact hf1
        -- g t₀ 0 > f s₀ 0 = 1, contradicts range
        linarith [(hg_range t₀ 0).2]
    · -- f s₀ 0 > g t₀ 0, so v₀ 0 + g t₀ 0 - f s₀ 0 < v₀ 0
      by_cases h0 : 0 ≤ v₀ 0 + (g t₀) 0 - (f s₀) 0
      · -- In range, clamp01 = identity
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = v₀ 0 + (g t₀) 0 - (f s₀) 0 :=
          clamp01_of_mem_Icc ⟨h0, by linarith⟩
        linarith
      · -- < 0, clamp01 = 0, so v₀ 0 = 0
        simp only [not_le] at h0
        have hcl : clamp01 (v₀ 0 + (g t₀) 0 - (f s₀) 0) = 0 :=
          clamp01_eq_zero (le_of_lt h0)
        rw [hcl] at hfix0
        have hs0 : s₀ = ⟨0, left_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix0
        have hfs : (f s₀) 0 = 0 := by rw [hs0]; exact hf0
        -- f s₀ 0 = 0 > g t₀ 0 ≥ 0, contradiction
        linarith [(hg_range t₀ 0).1]
  -- Show f s₀ 1 = g t₀ 1 (symmetric argument)
  have heq1 : (f s₀) 1 = (g t₀) 1 := by
    by_contra h
    rcases ne_iff_lt_or_gt.mp h with hlt | hgt
    · -- f s₀ 1 < g t₀ 1, so v₀ 1 + f s₀ 1 - g t₀ 1 < v₀ 1
      by_cases h0 : 0 ≤ v₀ 1 + (f s₀) 1 - (g t₀) 1
      · have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = v₀ 1 + (f s₀) 1 - (g t₀) 1 :=
          clamp01_of_mem_Icc ⟨h0, by linarith⟩
        linarith
      · simp only [not_le] at h0
        have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = 0 :=
          clamp01_eq_zero (le_of_lt h0)
        rw [hcl] at hfix1
        have ht0 : t₀ = ⟨0, left_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix1
        have hgs : (g t₀) 1 = 0 := by rw [ht0]; exact hg0
        linarith [(hf_range s₀ 1).1]
    · -- f s₀ 1 > g t₀ 1, so v₀ 1 + f s₀ 1 - g t₀ 1 > v₀ 1
      by_cases h1 : v₀ 1 + (f s₀) 1 - (g t₀) 1 ≤ 1
      · have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = v₀ 1 + (f s₀) 1 - (g t₀) 1 :=
          clamp01_of_mem_Icc ⟨by linarith, h1⟩
        linarith
      · simp only [not_le] at h1
        have hcl : clamp01 (v₀ 1 + (f s₀) 1 - (g t₀) 1) = 1 :=
          clamp01_eq_one (le_of_lt h1)
        rw [hcl] at hfix1
        have ht1 : t₀ = ⟨1, right_mem_Icc.mpr (by norm_num)⟩ := Subtype.ext hfix1
        have hgs : (g t₀) 1 = 1 := by rw [ht1]; exact hg1
        linarith [(hf_range s₀ 1).2]
  -- Now f s₀ = g t₀ coordinate-wise
  exact ⟨s₀, t₀, funext (fun i => by fin_cases i <;> assumption)⟩

end
