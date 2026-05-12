import Jord.Defs.GoBoard
import Jord.Defs.TopologicalPlane
import Mathlib.Analysis.Normed.Module.Connected

open Set Metric

lemma not_isPreconnected_Ioo_diff_singleton (a b t : ℝ) (hat : a < t) (htb : t < b) :
    ¬IsPreconnected (Ioo a b \ {t}) := by
  intro hpc
  have hcover : Ioo a b \ {t} ⊆ Iio t ∪ Ioi t := by
    intro x ⟨_, hxt⟩
    simp only [mem_singleton_iff] at hxt
    exact lt_or_gt_of_ne hxt
  have hU_ne : (Ioo a b \ {t} ∩ Iio t).Nonempty := by
    refine ⟨(a + t) / 2, ?_, ?_⟩
    · constructor
      · constructor <;> linarith
      · simp only [mem_singleton_iff]; linarith
    · show (a + t) / 2 < t; linarith
  have hV_ne : (Ioo a b \ {t} ∩ Ioi t).Nonempty := by
    refine ⟨(t + b) / 2, ?_, ?_⟩
    · constructor
      · constructor <;> linarith
      · simp only [mem_singleton_iff]; linarith
    · show t < (t + b) / 2; linarith
  have hUV := hpc (Iio t) (Ioi t) isOpen_Iio isOpen_Ioi hcover hU_ne hV_ne
  obtain ⟨x, _, hx1, hx2⟩ := hUV
  exact lt_irrefl x (lt_trans hx1 hx2)
