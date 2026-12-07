-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/ConditionalRanks.lean
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.EnumerationPhaseLimit

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Erdos197.EnumerationPhaseModel

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory Set
open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197
open scoped ENNReal Topology

noncomputable def phaseColourLaw (model : EnumerationPhaseModel) (colour : Bool) :
    Measure ((ℝ × PhaseProduct) × ℝ) :=
  Measure.map (fun entry : RankedPhase PhaseProduct ↦ (entry.1, entry.2.2))
    ((model.law : Measure (RankedPhase PhaseProduct)).restrict {entry | entry.2.1 = colour})

scoped instance (model : EnumerationPhaseModel) (colour : Bool) :
    IsFiniteMeasure (model.phaseColourLaw colour) :=
  ((model.law : Measure (RankedPhase PhaseProduct)).restrict
    {entry | entry.2.1 = colour}).isFiniteMeasure_map _

noncomputable def phaseWeight (model : EnumerationPhaseModel) (colour : Bool)
    (point : ℝ × PhaseProduct) : ℝ :=
  ((Measure.map Prod.fst (model.phaseColourLaw colour)).rnDeriv
    ((expMeasure 1).prod model.haar) point).toReal

noncomputable def phaseRank (model : EnumerationPhaseModel) (colour : Bool)
    (point : ℝ × PhaseProduct) : ℝ :=
  ∫ rank, rank ∂(model.phaseColourLaw colour).condKernel point

export Submission.Obl.E197__half_arc_at_two_varying_ranks (measurable_phaseWeight measurable_phaseRank
  map_snd_phaseColourLaw ae_phaseWeight_false_add_phaseWeight_true_eq_one
  ae_phaseWeight_le_one phaseColourLaw_fst_ae_iff
  map_snd_phaseColourLaw_apply_singleton_of_eq_restrict_Icc
  ae_density_eq_phaseWeight_mul_condKernel_of_map_fst
  ae_condKernel_eq_dirac_and_not_mem_uIoo_of_countsArrayProgressions ae_phaseRank_ne)

theorem ae_phaseWeight_not_eq_one_of_rankedLaw_colour_realBand_eq_zero
    {model : EnumerationPhaseModel} [IsFiniteMeasure model.haar]
    (hbase : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (expMeasure 1).prod model.haar) {colour : Bool} {lower upper : ℝ} (hlower : 0 ≤ lower)
    (hzero : (model.law : Measure (RankedPhase PhaseProduct))
      {entry | entry.2.1 = colour ∧ entry.1.1 ∈ Ioo lower upper} = 0) :
    ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseWeight (!colour) point = 1 := by
  have hband : MeasurableSet {point : ℝ × PhaseProduct | point.1 ∈ Ioo lower upper} :=
    measurable_fst measurableSet_Ioo
  have hnull : (model.phaseColourLaw colour).fst
      {point | point.1 ∈ Ioo lower upper} = 0 := by
    change Measure.map Prod.fst (model.phaseColourLaw colour) _ = 0
    rw [phaseColourLaw, Measure.map_map measurable_fst (by fun_prop),
      Measure.map_apply (by fun_prop) hband]
    change ((model.law : Measure (RankedPhase PhaseProduct)).restrict
      {entry | entry.2.1 = colour}) (Prod.fst ⁻¹' _) = 0
    rw [Measure.restrict_apply (measurable_fst hband), inter_comm]
    exact hzero
  have houtside : ∀ᵐ point ∂(model.phaseColourLaw colour).fst, point.1 ∉ Ioo lower upper := by
    apply ae_iff.mpr
    simpa only [not_not] using hnull
  have hpure : ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      point.1 ∈ Ioo lower upper → model.phaseWeight (!colour) point = 1 := by
    filter_upwards [(phaseColourLaw_fst_ae_iff hbase).mp houtside,
      ae_phaseWeight_false_add_phaseWeight_true_eq_one hbase] with point hout hsum hmem
    have hweight : model.phaseWeight colour point = 0 :=
      le_antisymm (le_of_not_gt fun hpos ↦ hout hpos hmem) ENNReal.toReal_nonneg
    change model.phaseWeight false point + model.phaseWeight true point = 1 at hsum
    cases colour <;> simpa only [Bool.not_false, Bool.not_true, hweight, zero_add, add_zero]
      using hsum
  have hsubset : Ioo lower upper ⊆ Ioi 0 := fun _ hmem ↦ hlower.trans_lt hmem.1
  rw [← Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ)) hsubset,
    Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mpr <|
    ((Submission.Obl.E197__half_arc_at_two_varying_ranks.ae_expMeasure_prod_iff model.haar one_pos).mp hpure).mono fun _ hpoint hmem ↦ hpoint hmem.1

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Erdos197.EnumerationPhaseModel
