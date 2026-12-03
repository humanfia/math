module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/RankNormalization.lean.

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

private theorem continuous_cdf_of_measure_singleton_eq_zero (law : Measure ℝ)
    [IsProbabilityMeasure law] (hatom : ∀ value, law {value} = 0) : Continuous (cdf law) := by
  apply continuous_iff_continuousAt.mpr
  intro value
  have hzero := hatom value
  rw [← measure_cdf law, StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hzero
  apply (monotone_cdf (μ := law)).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [StieltjesFunction.rightLim_eq]
  exact le_antisymm ((monotone_cdf (μ := law)).leftLim_le le_rfl) (sub_nonpos.mp hzero)

theorem map_cdf_eq_restrict_Icc_of_measure_singleton_eq_zero (law : Measure ℝ)
    [IsProbabilityMeasure law] (hatom : ∀ value, law {value} = 0) :
    law.map (cdf law) = volume.restrict (Icc (0 : ℝ) 1) := by
  have hcontinuous := continuous_cdf_of_measure_singleton_eq_zero law hatom
  have hmeas := hcontinuous.measurable
  have : IsProbabilityMeasure (law.map (cdf law)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_Iic
  intro bound
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hnegative : bound < 0
  · have hpreimage : (cdf law) ⁻¹' Iic bound = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun point hpoint ↦ (not_le_of_gt hnegative) ((cdf_nonneg law point).trans hpoint)
    have hinter : Iic bound ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun point hpoint ↦ (not_le_of_gt hnegative) (hpoint.2.1.trans hpoint.1)
    rw [hpreimage, hinter, measure_empty, measure_empty]
  by_cases hlarge : 1 ≤ bound
  · have hpreimage : (cdf law) ⁻¹' Iic bound = univ :=
      eq_univ_of_forall fun point ↦ (cdf_le_one law point).trans hlarge
    rw [hpreimage, measure_univ, inter_eq_right.mpr, Real.volume_Icc]
    · simp
    · exact fun _ hpoint ↦ hpoint.2.trans hlarge
  have hupper : bound < 1 := lt_of_not_ge hlarge
  have hlower : 0 ≤ bound := le_of_not_gt hnegative
  have hinter : Iic bound ∩ Icc (0 : ℝ) 1 = Icc 0 bound := by
    ext point
    exact ⟨fun hpoint ↦ ⟨hpoint.2.1, hpoint.1⟩,
      fun hpoint ↦ ⟨hpoint.2, hpoint.1, hpoint.2.trans hupper.le⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]
  let sublevel := (cdf law) ⁻¹' Iic bound
  by_cases hnonempty : sublevel.Nonempty
  · obtain ⟨upper, hupperRank⟩ := ((tendsto_cdf_atTop (μ := law)).eventually
      (Ioi_mem_nhds hupper)).exists
    have hpointUpper : ∀ point ∈ sublevel, point ≤ upper := fun _ hpoint ↦
      le_of_not_gt fun hlt ↦ (not_le_of_gt hupperRank)
        (((monotone_cdf (μ := law)) hlt.le).trans hpoint)
    have hbounded : BddAbove sublevel := ⟨upper, hpointUpper⟩
    let endpoint := sSup sublevel
    have hmem : endpoint ∈ sublevel :=
      (isClosed_Iic.preimage hcontinuous).csSup_mem hnonempty hbounded
    have hend : cdf law endpoint = bound := by
      apply le_antisymm hmem
      by_contra! hlt
      have hendUpper : endpoint ≤ upper := csSup_le hnonempty hpointUpper
      obtain ⟨point, hpoint, hvalue⟩ := intermediate_value_Icc hendUpper
        hcontinuous.continuousOn ⟨hlt.le, hupperRank.le⟩
      have hle := le_csSup hbounded (show point ∈ sublevel from hvalue.le)
      exact hlt.ne (by rwa [le_antisymm hle hpoint.1] at hvalue)
    have hpreimage : sublevel = Iic endpoint := by
      exact Subset.antisymm (fun _ hpoint ↦ le_csSup hbounded hpoint)
        (fun _ hpoint ↦ ((monotone_cdf (μ := law)) hpoint).trans hmem)
    change law sublevel = ENNReal.ofReal bound
    rw [hpreimage, ← ofReal_cdf law, hend]
  · have hzero : bound = 0 := by
      apply le_antisymm _ hlower
      by_contra! hpos
      obtain ⟨point, hpoint⟩ := ((tendsto_cdf_atBot (μ := law)).eventually
        (Iio_mem_nhds hpos)).exists
      exact hnonempty ⟨point, le_of_lt hpoint⟩
    change law sublevel = ENNReal.ofReal bound
    simp [not_nonempty_iff_eq_empty.mp hnonempty, hzero]

theorem exists_monotone_map_eq_smul_restrict_Icc {sites : Set ℝ} {rank : ℝ → ℝ}
    (hrank : Measurable rank) (hpos : volume sites ≠ 0) (hfinite : volume sites ≠ ∞)
    (hatom : ∀ value, (volume.restrict sites) (rank ⁻¹' {value}) = 0) :
    ∃ transform : ℝ → ℝ, Continuous transform ∧ Monotone transform ∧
      Measure.map (transform ∘ rank) (volume.restrict sites) =
        volume sites • volume.restrict (Icc (0 : ℝ) 1) := by
  let normalized : Measure ℝ := (volume sites)⁻¹ • volume.restrict sites
  have : IsProbabilityMeasure normalized :=
    ⟨by simp [normalized, ENNReal.inv_mul_cancel hpos hfinite]⟩
  let law := normalized.map rank
  have : IsProbabilityMeasure law := ⟨by
    change normalized.map rank univ = 1
    rw [Measure.map_apply hrank MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlaw (value : ℝ) : law {value} = 0 := by
    change normalized.map rank {value} = 0
    rw [Measure.map_apply hrank (measurableSet_singleton value)]
    simp [normalized, hatom value]
  have hcontinuous := continuous_cdf_of_measure_singleton_eq_zero law hlaw
  refine ⟨cdf law, hcontinuous, monotone_cdf law, ?_⟩
  have hdecomp : volume.restrict sites = volume sites • normalized := by
    simp [normalized, smul_smul, ENNReal.mul_inv_cancel hpos hfinite]
  calc
    Measure.map (cdf law ∘ rank) (volume.restrict sites) =
        volume sites • normalized.map (cdf law ∘ rank) := by
          conv_lhs => rw [hdecomp]
          exact Measure.map_smul _ (hcontinuous.measurable.comp hrank).aemeasurable
    _ = volume sites • law.map (cdf law) := by rw [Measure.map_map hcontinuous.measurable hrank]
    _ = _ := by rw [map_cdf_eq_restrict_Icc_of_measure_singleton_eq_zero law hlaw]

end Submission.Obl.E197__half_arc_at_two_varying_ranks
