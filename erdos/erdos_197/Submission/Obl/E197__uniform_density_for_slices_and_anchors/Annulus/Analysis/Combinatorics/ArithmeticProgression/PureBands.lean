-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/PureBands.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.MovingAnchors
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.MeasureTheory.Group.AffineRank
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Probability.Distributions.Exponential

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.MeasureTheory Set
open MeasureTheory
open scoped ENNReal

namespace Erdos197.EnumerationPhaseModel

private theorem ae_rank_le_of_hasMovingAnchorInequality
    (model : EnumerationPhaseModel) [IsProbabilityMeasure model.haar]
    {colour : Bool} {phase : PhaseProduct} (hanchor : model.HasMovingAnchorInequality colour phase)
    (hphase : Measure.map (fun point ↦ (2 : ℕ) • point - phase) model.haar ≪ model.haar)
    {lower upper : ℝ} (hlower : 0 < lower) (hwidth : 2 * lower < upper)
    (hpure : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseWeight colour point = 1)
    (rank : PhaseProduct → ℝ) (hrank : Measurable rank)
    (heq : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseRank colour point = rank point.2) :
    ∀ᵐ point ∂model.haar, rank ((2 : ℕ) • point - phase) ≤ rank point := by
  let source := (volume : Measure ℝ).restrict (Ioo lower (upper / 2))
  have hsource : source ≤ volume.restrict (Ioo lower upper) := by
    apply Measure.restrict_mono_set
    exact Ioo_subset_Ioo le_rfl (by linarith)
  have hpositive : source ≤ volume.restrict (Ioi 0) := by
    apply Measure.restrict_mono_set
    exact fun _ hpoint ↦ hlower.trans hpoint.1
  have hreal : QuasiMeasurePreserving (fun time : ℝ ↦ 2 * time) source
      (volume.restrict (Ioo lower upper)) := by
    have hdilate : QuasiMeasurePreserving (fun time : ℝ ↦ 2 * time) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (2 : ℝ) ≠ 0)
    refine hdilate.restrict ?_
    intro time htime
    exact ⟨by linarith [htime.1], by linarith [htime.2]⟩
  have hangular : QuasiMeasurePreserving (fun point ↦ (2 : ℕ) • point - phase)
      model.haar model.haar := ⟨((continuous_nsmul 2).sub continuous_const).measurable.aemeasurable, hphase⟩
  have htarget : QuasiMeasurePreserving
      (fun point : ℝ × PhaseProduct ↦ (2 * point.1, 2 • point.2 - phase))
      (source.prod model.haar) ((volume.restrict (Ioo lower upper)).prod model.haar) :=
    QuasiMeasurePreserving.prodMap hreal hangular
  have hrule := (Submission.Obl.E197__half_arc_at_two_varying_ranks.ae_expMeasure_prod_iff model.haar one_pos).mp hanchor
  have hlocal : ∀ᵐ point ∂source.prod model.haar,
      rank ((2 : ℕ) • point.2 - phase) ≤ rank point.2 := by
    filter_upwards [(Measure.absolutelyContinuous_of_le (Measure.prod_mono hpositive le_rfl)).ae_le
      hrule, (Measure.absolutelyContinuous_of_le (Measure.prod_mono hsource le_rfl)).ae_le hpure,
      (Measure.absolutelyContinuous_of_le (Measure.prod_mono hsource le_rfl)).ae_le heq,
      htarget.ae hpure, htarget.ae heq] with point htest hweight hrankSource hweight' hrankTarget
    change 1 < model.phaseWeight colour point +
      model.phaseWeight colour (2 * point.1, 2 • point.2 - phase) → _ at htest
    have hsum : 1 < model.phaseWeight colour point +
        model.phaseWeight colour (2 * point.1, 2 • point.2 - phase) := by
      rw [hweight, hweight']
      norm_num
    simpa only [hrankSource, hrankTarget] using htest hsum
  have hsourceNonzero : source ≠ 0 := by
    intro hzero
    have hmass : source univ ≠ 0 := by
      rw [show source univ = volume (Ioo lower (upper / 2)) by simp [source], Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact hmass (by simp [hzero])
  have := ae_neBot.mpr hsourceNonzero
  have hmeasAngular : Measurable (fun point : ℝ × PhaseProduct ↦ 2 • point.2 - phase) :=
    ((continuous_nsmul 2).sub continuous_const).measurable.comp measurable_snd
  have hmeas : MeasurableSet {point : ℝ × PhaseProduct |
      rank ((2 : ℕ) • point.2 - phase) ≤ rank point.2} :=
    measurableSet_le (hrank.comp hmeasAngular) (hrank.comp measurable_snd)
  obtain ⟨_, hcomparison⟩ := ((Measure.ae_prod_iff_ae_ae hmeas).mp hlocal).exists
  exact hcomparison

theorem false_of_pure_band_of_hasMovingAnchorInequality
    (model : EnumerationPhaseModel) [IsProbabilityMeasure model.haar]
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group, Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (htorsion : ∀ (character : ℕ →₀ ℤ),
      (∃ order : ℕ, 0 < order ∧ ∀ point ∈ model.group,
        order • phaseCharacter character point = 0) →
      phaseCharacter character model.shift = 0 →
      ∀ point ∈ model.group, phaseCharacter character point = 0)
    {phase : PhaseProduct}
    (hbalance : ENNReal.ofReal (1 / 2) •
      (Measure.map (fun point ↦ (2 : ℕ) • point - phase) model.haar +
        Measure.map (fun point ↦ (2 : ℕ) • point - phase - model.shift) model.haar) = model.haar)
    {colour : Bool} (hfirst : model.HasMovingAnchorInequality colour phase)
    (hsecond : model.HasMovingAnchorInequality colour (phase + model.shift))
    {lower upper : ℝ} (hlower : 0 < lower) (hwidth : 2 * lower < upper)
    (hpure : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseWeight colour point = 1)
    (rank : PhaseProduct → ℝ) (hrank : Measurable rank)
    (heq : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseRank colour point = rank point.2)
    (hatomless : ∀ value : ℝ, Measure.map rank model.haar {value} = 0) : False := by
  have hsum : Measure.map (fun point ↦ (2 : ℕ) • point - phase) model.haar +
      Measure.map (fun point ↦ (2 : ℕ) • point - phase - model.shift) model.haar ≪ model.haar := by
    have hhalf : ENNReal.ofReal (1 / 2) ≠ 0 := by positivity
    exact (Measure.absolutelyContinuous_smul hhalf).trans
      (Measure.absolutelyContinuous_of_le hbalance.le)
  have hfirstRank := model.ae_rank_le_of_hasMovingAnchorInequality hfirst
    ((Measure.AbsolutelyContinuous.rfl.add_right _).trans hsum) hlower hwidth hpure rank hrank heq
  have hsecondMap : Measure.map (fun point ↦ (2 : ℕ) • point - (phase + model.shift)) model.haar ≪
      model.haar := by
    simp only [← sub_sub]
    exact (Measure.AbsolutelyContinuous.rfl.add_right' _).trans hsum
  have hsecondRank := model.ae_rank_le_of_hasMovingAnchorInequality hsecond hsecondMap
    hlower hwidth hpure rank hrank heq
  obtain ⟨value, hvalue⟩ := ae_eq_const_of_ae_le_two_affine_maps model.group model.haar hsupport
    hhaar htorsion hbalance rank hrank hfirstRank (by simpa only [sub_sub] using hsecondRank)
  have hconstant : rank ⁻¹' {value} =ᵐ[model.haar] univ := by
    filter_upwards [hvalue] with point hpoint
    simp [hpoint]
  have hmass : Measure.map rank model.haar {value} = 1 := by
    rw [Measure.map_apply hrank (measurableSet_singleton _), measure_congr hconstant, measure_univ]
  exact zero_ne_one ((hatomless value).symm.trans hmass)

end Erdos197.EnumerationPhaseModel

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
