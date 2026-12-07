-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation.Cumulative

open Filter Set MeasureTheory Function
open scoped ENNReal Topology

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

theorem continuous_cumulative (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (cumulative μ) := by
  let F (x : ℝ) := (Iio x).indicator (1 : ℝ → ℝ)
  have hF : cumulative μ = fun x ↦ ∫ a, F x a ∂μ :=
    funext fun x ↦ (integral_indicator_one (μ := μ) (s := Iio x) measurableSet_Iio).symm
  rw [hF, continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
  · exact .of_forall fun _ ↦ (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
  · exact .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [F, indicator_apply]; split <;> norm_num
  · exact integrable_const _
  · filter_upwards [Measure.ae_ne μ x] with a ha
    rcases ha.lt_or_gt with h | h
    · exact continuousAt_const.congr_of_eventuallyEq ((lt_mem_nhds h).mono
        fun y hy ↦ indicator_of_mem (show a ∈ Iio y from hy) _)
    · exact continuousAt_const.congr_of_eventuallyEq ((gt_mem_nhds h).mono
        fun y hy ↦ indicator_of_notMem (show a ∉ Iio y from hy.not_gt) _)

theorem cumulative_range (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 1) :
    Icc 0 (μ.real univ) ⊆ range (cumulative μ) := by
  have h0 : μ (Iio 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr (hsupp.mono fun _ hr ↦ hr.1.not_gt)
  have h2 : μ (Iio (2 : ℝ)) = μ univ :=
    (ae_iff_measure_eq (p := fun x : ℝ ↦ x ∈ Iio 2) measurableSet_Iio.nullMeasurableSet).mp
      (hsupp.mono fun _ hr ↦ lt_of_le_of_lt hr.2 one_lt_two)
  intro x hx
  apply mem_range_of_exists_le_of_exists_ge (continuous_cumulative μ)
  · exact ⟨0, by simpa [cumulative, h0] using hx.1⟩
  · exact ⟨2, by simpa [cumulative, h2, measureReal_def] using hx.2⟩

theorem map_cumulative_eq_uniform (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 1) :
    μ.map (cumulative μ) = volume.restrict (Icc 0 (μ.real univ)) := by
  let b := μ.real univ
  have hm (x : ℝ) : cumulative μ x ≤ b :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  apply ext_of_generate_finite (range Iio) (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ))
    isPiSystem_Iio
  · rintro _ ⟨r, rfl⟩
    rw [Measure.restrict_apply measurableSet_Iio]
    change _ = volume (Iio r ∩ Icc 0 b)
    by_cases hr : 0 ≤ r
    · by_cases hb : r ≤ b
      · obtain ⟨a, ha⟩ := cumulative_range μ hsupp ⟨hr, hb⟩
        have heq : Iio r ∩ Icc 0 b = Ico 0 r := by ext; simp; grind
        rw [heq, Real.volume_Ico, sub_zero, ← ha, map_cumulative_cut Measure.AbsolutelyContinuous.rfl,
          cumulative, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · have hl := lt_of_not_ge hb
        have hpre : cumulative μ ⁻¹' Iio r = univ := eq_univ_of_forall fun x ↦ (hm x).trans_lt hl
        have heq : Iio r ∩ Icc 0 b = Icc 0 b := inter_eq_right.mpr (fun _ hx ↦ hx.2.trans_lt hl)
        rw [Measure.map_apply (measurable_cumulative _) measurableSet_Iio, hpre, heq, Real.volume_Icc,
          sub_zero, show ENNReal.ofReal b = μ univ from ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have heq : Iio r ∩ Icc 0 b = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h ↦ hr (h.2.1.trans h.1.le)
      have hpre : cumulative μ ⁻¹' Iio r = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h ↦ hr (ENNReal.toReal_nonneg.trans h.le)
      rw [Measure.map_apply (measurable_cumulative _) measurableSet_Iio, heq, hpre, measure_empty,
        measure_empty]
  · rw [Measure.map_apply (measurable_cumulative _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Both colour marginals are Lebesgue measure on their occupied rank intervals. -/
def NormalRanks (μ : Measure Entry) : Prop :=
  ∀ c, ∃ b ∈ Icc (0 : ℝ) 1, rankMarginal μ c = volume.restrict (Icc 0 b)

theorem normalRanks_rescale {μ : Measure Entry} (hμ : NormalRanks μ) (t : ℝ)
    [IsProbabilityMeasure (μ.withDensity (densityChange t))] : NormalRanks (rescale t μ) := by
  intro c
  obtain ⟨b, hb, heq⟩ := hμ c
  let ν := μ.withDensity (densityChange t)
  let ρ := rankMarginal ν c
  have hρ : ρ ≪ volume.restrict (Icc 0 b) := heq ▸ rankMarginal_ac (withDensity_absolutelyContinuous _ _) c
  have : IsFiniteMeasure ρ := (ν.restrict _).isFiniteMeasure_map _
  have : NullSingletonClass ρ := ⟨fun r ↦ hρ (measure_singleton r)⟩
  have hle : ρ univ ≤ 1 := by
    change Measure.map (fun u : Entry ↦ u.2.2) (ν.restrict _) univ ≤ 1
    rw [Measure.map_apply (f := fun u : Entry ↦ u.2.2) (measurable_snd.comp measurable_snd) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    exact prob_le_one
  refine ⟨ρ.real univ, ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  · change rankMarginal (Measure.map (rankChange t ν) ν) c = _
    rw [rankMarginal_map_rankChange]
    apply map_cumulative_eq_uniform
    exact hρ.ae_le ((ae_restrict_mem measurableSet_Icc).mono fun _ hr ↦ ⟨hr.1, hr.2.trans hb.2⟩)

end Submission.Lib.NormalizedDilation
