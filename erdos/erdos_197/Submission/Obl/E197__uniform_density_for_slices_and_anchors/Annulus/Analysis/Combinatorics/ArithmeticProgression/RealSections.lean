-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RealSections.lean
import Submission.Obl.E197__full_phases_linked_at_origin.RealRule
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.IntervalRank
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.ConditionalRanks

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open _root_.Filter _root_.MeasureTheory _root_.MeasureTheory.Measure _root_.ProbabilityTheory Set
open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197 hiding progressionReflection
open Submission.Obl.E197__half_arc_at_two_varying_ranks (progressionReflection ae_eq_const_of_ae_reflection_rank measurePreserving_prod_progressionReflection ae_expMeasure_prod_iff)
open scoped Topology ENNReal

namespace Erdos197.EnumerationPhaseModel

export Submission.Obl.E197__full_phases_linked_at_origin.RankTests (HasRealSectionRankRule hasRealSectionRankRule_of_rankedLaw)

private theorem ae_exists_eq_const_of_pure_band {model : EnumerationPhaseModel}
    [SFinite model.haar] {colour : Bool} (hrule : HasRealSectionRankRule model colour)
    {lower upper : ℝ} (hlower : 0 < lower) (hinterval : lower < upper)
    (hpure : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseWeight colour point = 1) :
    ∀ᵐ phase ∂model.haar, ∃ value : ℝ, ∀ᵐ point ∂volume.restrict (Ioo lower upper),
      model.phaseRank colour (point, phase) = value := by
  have hpureSlice : ∀ᵐ phase ∂model.haar, ∀ᵐ point ∂volume.restrict (Ioo lower upper),
      model.phaseWeight colour (point, phase) = 1 :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpure)
  filter_upwards [hrule, hpureSlice] with phase hphase hp
  have hpos : ∀ᵐ point ∂(volume : Measure ℝ), point ∈ Ioo lower upper →
      0 < model.phaseWeight colour (point, phase) := by
    apply (ae_restrict_iff' measurableSet_Ioo).mp
    filter_upwards [hp] with point hpoint
    rw [hpoint]
    exact zero_lt_one
  refine ae_eq_const_of_ae_reflection_rank hinterval
    ((measurable_phaseRank model colour).comp measurable_prodMk_right) ?_
  have hfst : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
      ((volume : Measure ℝ).prod volume) volume := quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ)
      ((volume : Measure ℝ).prod volume) volume := quasiMeasurePreserving_snd
  have hreflect := (measurePreserving_prod_progressionReflection
    (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hphase, hfst.ae hpos, hsnd.ae hpos, hreflect.ae (hsnd.ae hpos)]
    with pair hpair hfirst hmiddle hlast hmemFirst hmemMiddle hmemLast
  have hreal : progressionReflection pair.1 pair.2 = 2 * pair.2 - pair.1 := by
    simp only [progressionReflection, two_mul]
  have hproduct : progressionReflection ((pair.1, phase) : ℝ × PhaseProduct) (pair.2, phase) =
      (2 * pair.2 - pair.1, phase) :=
    Prod.ext hreal (by simp only [progressionReflection, Prod.snd_sub, Prod.snd_add,
      add_sub_cancel_left])
  change progressionReflection pair.1 pair.2 ∈ Ioo lower upper →
    0 < model.phaseWeight colour (progressionReflection pair.1 pair.2, phase) at hlast
  rw [hreal] at hlast
  dsimp only at hpair
  rw [hproduct] at hpair
  exact hpair (hlower.trans hmemFirst.1) (hlower.trans hmemMiddle.1) (hlower.trans hmemLast.1)
    (hfirst hmemFirst) (hmiddle hmemMiddle) (hlast hmemLast)

theorem exists_measurable_phaseRank_of_pure_band {model : EnumerationPhaseModel}
    {enumerations : ℕ → Bool → ℕ → ℕ} (colour : Bool)
    (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index colour))
    (hscale : ∀ index, 0 < model.scale index) (hcounts : model.CountsArrayProgressions enumerations)
    (hclosed : IsClosed (model.group : Set PhaseProduct)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hbase : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (expMeasure 1).prod model.haar)
    (hrank : ∃ mass ∈ Icc (0 : ℝ) 1,
      rankedColourMarginal (model.law : Measure (RankedPhase PhaseProduct)) colour =
        volume.restrict (Icc 0 mass))
    {lower upper : ℝ} (hlower : 0 < lower) (hinterval : lower < upper)
    (hpure : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseWeight colour point = 1) :
    ∃ rank : PhaseProduct → ℝ, Measurable rank ∧
      (∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
        model.phaseRank colour point = rank point.2) ∧
      ∀ value : ℝ, Measure.map rank model.haar {value} = 0 := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let band := (volume : Measure ℝ).restrict (Ioo lower upper)
  have hlength : 0 < upper - lower := sub_pos.mpr hinterval
  have hband : band univ = ENNReal.ofReal (upper - lower) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  let : NeZero band := ⟨measure_univ_ne_zero.mp (by
    rw [hband]
    exact (ENNReal.ofReal_pos.mpr hlength).ne')⟩
  obtain ⟨hpointMass, hindependent⟩ :=
    ae_condKernel_eq_dirac_and_not_mem_uIoo_of_countsArrayProgressions colour havoid hscale
      hcounts hclosed hmass hsupport hhaar hbase hrank
  obtain ⟨mass, -, hmarginal⟩ := hrank
  have hatom (value : ℝ) :
      rankedColourMarginal (model.law : Measure (RankedPhase PhaseProduct)) colour {value} = 0 := by
    change (Submission.Lib.RankedDilation.rankMarginal model.law colour) {value} = 0
    rw [← map_snd_phaseColourLaw]
    exact map_snd_phaseColourLaw_apply_singleton_of_eq_restrict_Icc hmarginal value
  have hrule := hasRealSectionRankRule_of_rankedLaw colour hclosed hmass hsupport hhaar hbase
    hatom hpointMass hindependent
  let rank (phase : PhaseProduct) := (∫ point, model.phaseRank colour (point, phase) ∂band) /
    (upper - lower)
  have hm := measurable_phaseRank model colour
  have hrankMeas : Measurable rank :=
    hm.stronglyMeasurable.integral_prod_left'.measurable.div_const _
  have hslice : ∀ᵐ phase ∂model.haar, ∀ᵐ point ∂band,
      model.phaseRank colour (point, phase) = rank phase := by
    filter_upwards [ae_exists_eq_const_of_pure_band hrule hlower hinterval hpure] with phase hphase
    obtain ⟨value, hvalue⟩ := hphase
    have haverage : rank phase = value := by
      dsimp only [rank]
      rw [integral_congr_ae hvalue, integral_const, Measure.real, hband,
        ENNReal.toReal_ofReal hlength.le, smul_eq_mul, mul_div_cancel_left₀ _ hlength.ne']
    rw [haverage]
    exact hvalue
  have hmeas := measurableSet_eq_fun hm (hrankMeas.comp measurable_snd)
  have hrepresentative : ∀ᵐ point ∂band.prod model.haar,
      model.phaseRank colour point = rank point.2 :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hslice)
  refine ⟨rank, hrankMeas, hrepresentative, fun value ↦ ?_⟩
  have hne := (ae_expMeasure_prod_iff model.haar one_pos).mp
    (ae_phaseRank_ne colour hbase value (hatom value) hpointMass)
  have hneBand : ∀ᵐ point ∂band.prod model.haar,
      0 < model.phaseWeight colour point → model.phaseRank colour point ≠ value :=
    ae_mono (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hlower.le)) le_rfl)
        (le_refl model.haar)) hne
  have hneRepresentative : ∀ᵐ point ∂band.prod model.haar, rank point.2 ≠ value := by
    filter_upwards [hpure, hrepresentative, hneBand] with point hweight hrep hpoint
    rw [← hrep]
    exact hpoint (hweight.symm ▸ zero_lt_one)
  obtain ⟨_, hphase⟩ := (Measure.ae_ae_of_ae_prod hneRepresentative).exists
  rw [Measure.map_apply hrankMeas (measurableSet_singleton value)]
  exact measure_eq_zero_iff_ae_notMem.mpr hphase

end Erdos197.EnumerationPhaseModel

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
