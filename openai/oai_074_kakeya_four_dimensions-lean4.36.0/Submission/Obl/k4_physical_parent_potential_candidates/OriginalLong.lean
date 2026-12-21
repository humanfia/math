-- Adapted from this LOT tree, o286, branch x1021, commit 128bb7e2,
-- Submission/Obl/k4_native_field_original_candidates/OriginalLong.lean.
-- Original session x1021. Accepted helper results remain imported.
import Mathlib

open Set MeasureTheory

namespace Submission.Obl.k4_physical_parent_potential_candidates

noncomputable section

def originalNormalizedTimes {Λ : Type*} (h t0 : ℝ) (S : Set (Λ × ℝ)) (l : Λ) : Set ℝ :=
  {s | s ∈ Icc (0 : ℝ) 1 ∧ (l,t0+h*s) ∈ S}

theorem measurable_normalized_duration {Λ : Type*} [MeasurableSpace Λ]
    (h t0 : ℝ) (S : Set (Λ × ℝ)) (hS : MeasurableSet S) :
    Measurable (fun l => volume (originalNormalizedTimes h t0 S l)) := by
  apply measurable_measure_prodMk_left (s := {e : Λ × ℝ |
    e.2 ∈ Icc (0 : ℝ) 1 ∧ (e.1,t0+h*e.2) ∈ S})
  exact (measurable_snd measurableSet_Icc).inter
    (hS.preimage (measurable_fst.prodMk (by fun_prop)))

/-- The normalized source duration is exactly the original ordinary
Lebesgue duration divided by the old block length. -/
theorem original_normalized_duration {Λ : Type*} (h t0 : ℝ) (hh : 0 < h)
    (S : Set (Λ × ℝ)) (hclock : S ⊆ univ ×ˢ Icc t0 (t0+h)) (l : Λ) :
    ENNReal.ofReal h * volume (originalNormalizedTimes h t0 S l) =
      volume {t | (l,t) ∈ S} := by
  have hpre : originalNormalizedTimes h t0 S l =
      (fun s : ℝ => h*s) ⁻¹' ((fun t : ℝ => t0+t) ⁻¹' {t | (l,t) ∈ S}) := by
    ext s
    constructor
    · exact fun hs => hs.2
    · intro hs
      have ht := (hclock hs).2
      refine ⟨?_, hs⟩
      constructor <;> nlinarith [ht.1, ht.2]
  rw [hpre, Real.volume_preimage_mul_left hh.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hh), ENNReal.ofReal_inv_of_pos hh, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Removing lines shorter than a normalized duration costs only that
fraction of the full original packet reference. -/
theorem original_short_line_budget {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) [SFinite ν] (A : Set Λ) (hA : MeasurableSet A)
    (h t0 η : ℝ) (hh : 0 < h) (hη : 0 ≤ η)
    (S : Set (Λ × ℝ)) (hS : MeasurableSet S) (hSA : S ⊆ A ×ˢ Icc t0 (t0+h)) :
    let Long : Set Λ := {l | ENNReal.ofReal η ≤ volume (originalNormalizedTimes h t0 S l)}
    MeasurableSet Long ∧ (ν.prod volume) S ≤
      (ν.prod volume) (S ∩ Prod.fst ⁻¹' Long) + ENNReal.ofReal (h*η)*ν A := by
  dsimp only
  let Long : Set Λ := {l | ENNReal.ofReal η ≤ volume (originalNormalizedTimes h t0 S l)}
  have hLong : MeasurableSet Long :=
    measurableSet_le measurable_const (measurable_normalized_duration h t0 S hS)
  refine ⟨hLong, ?_⟩
  let Short := S ∩ Prod.fst ⁻¹' Longᶜ
  have hShort : MeasurableSet Short := hS.inter (hLong.compl.preimage measurable_fst)
  have hclock : S ⊆ univ ×ˢ Icc t0 (t0+h) := fun e he => ⟨mem_univ _, (hSA he).2⟩
  have hsections (l : Λ) : volume (Prod.mk l ⁻¹' Short) ≤
      A.indicator (fun _ => ENNReal.ofReal (h*η)) l := by
    by_cases hlA : l ∈ A
    · rw [indicator_of_mem hlA]
      by_cases hl : l ∈ Long
      · have he : Prod.mk l ⁻¹' Short = ∅ := by
          ext t
          simp only [Short, mem_preimage, mem_inter_iff, mem_compl_iff, mem_empty_iff_false,
            iff_false]
          exact fun ht => ht.2 hl
        rw [he, measure_empty]
        exact bot_le
      · have hdur : volume (originalNormalizedTimes h t0 S l) ≤ ENNReal.ofReal η :=
          (lt_of_not_ge hl).le
        calc
          _ ≤ volume {t | (l,t) ∈ S} := by apply measure_mono; intro t ht; exact ht.1
          _ = ENNReal.ofReal h * volume (originalNormalizedTimes h t0 S l) :=
            (original_normalized_duration h t0 hh S hclock l).symm
          _ ≤ ENNReal.ofReal h * ENNReal.ofReal η := mul_le_mul' le_rfl hdur
          _ = _ := (ENNReal.ofReal_mul hh.le).symm
    · rw [indicator_of_notMem hlA]
      have he : Prod.mk l ⁻¹' Short = ∅ := by
        ext t
        constructor
        · intro ht
          exact (hlA (hSA ht.1).1).elim
        · exact fun ht => ht.elim
      rw [he, measure_empty]
  have hshortmass : (ν.prod volume) Short ≤ ENNReal.ofReal (h*η)*ν A := by
    rw [Measure.prod_apply hShort]
    exact (lintegral_mono hsections).trans_eq (lintegral_indicator_const hA _)
  have hcover : S ⊆ (S ∩ Prod.fst ⁻¹' Long) ∪ Short := by
    intro e he
    by_cases hl : e.1 ∈ Long
    · exact Or.inl ⟨he, hl⟩
    · exact Or.inr ⟨he, hl⟩
  exact ((measure_mono hcover).trans (measure_union_le _ _)).trans
    (add_le_add le_rfl hshortmass)


end

end Submission.Obl.k4_physical_parent_potential_candidates
