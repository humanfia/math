-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/PhaseDoubling.lean
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Doubling
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.EnumerationPhaseModel
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Probability.Distributions.Exponential

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory Set
open ProbabilityTheory
open scoped ENNReal Topology

namespace Erdos197

export Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (halfPhase halfPhase_ne_zero two_nsmul_halfPhase nsmul_halfPhase evenPhaseTest
  evenPhaseTest_apply_of_coord_zero evenPhaseTest_apply_of_coord_half)

theorem eq_zero_or_eq_halfPhase_of_two_nsmul_eq_zero {phase : AddCircle (1 : ℝ)}
    (hphase : (2 : ℕ) • phase = 0) : phase = 0 ∨ phase = halfPhase := by
  obtain ⟨multiple, hmultiple, hphase⟩ := (AddCircle.nsmul_eq_zero_iff (by decide)).mp hphase
  have hcases : multiple = 0 ∨ multiple = 1 := by omega
  rcases hcases with rfl | rfl
  · left
    rw [← hphase]
    simp
  · right
    rw [← hphase]
    simp [halfPhase]

namespace EnumerationPhaseModel

export Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (doublePoint continuous_doublePoint expBaseTest expBaseTest_coe
  frequency_ordinaryCoordinate_one anchorParityTest anchorAffine continuous_anchorAffine
  map_weighted_base_eq_withDensity_anchorParity quasiMeasurePreserving_anchorAffine)

theorem coord_eq_zero_or_halfPhase_of_hasPhaseRates {group : AddSubgroup PhaseProduct}
    {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct} {coordinate : ℕ}
    (hrates : HasPhaseRates scale frequency (phaseRelations group))
    (hfrequency : ∀ index, frequency index coordinate = halfPhase)
    {phase : PhaseProduct} (hphase : phase ∈ group) :
    phase coordinate = 0 ∨ phase coordinate = halfPhase := by
  let character := Finsupp.single coordinate (2 : ℤ)
  have hchar (point : PhaseProduct) :
      phaseCharacter character point = (2 : ℕ) • point coordinate := by
    rw [phaseCharacter_single]
    exact natCast_zsmul _ _
  apply eq_zero_or_eq_halfPhase_of_two_nsmul_eq_zero
  by_contra hnonzero
  have hrel : character ∉ phaseRelations group :=
    not_mem_phaseRelations_iff.mpr ⟨phase, hphase, by rwa [hchar]⟩
  have hdiverge := (hrates character).2 hrel
  simp only [hchar, hfrequency, two_nsmul_halfPhase, norm_zero, mul_zero] at hdiverge
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hdiverge

private theorem withDensity_evenPhaseTest {model : EnumerationPhaseModel}
    (hsupport : ∀ᵐ phase ∂model.haar, phase ∈ model.group)
    (hparity : ∀ phase ∈ model.group,
      phase (model.ordinaryCoordinate 1) = 0 ∨ phase (model.ordinaryCoordinate 1) = halfPhase) :
    model.haar.withDensity (fun phase ↦ (evenPhaseTest (model.ordinaryCoordinate 1) phase : ℝ≥0∞)) =
      model.haar.restrict {phase | phase (model.ordinaryCoordinate 1) = 0} := by
  have heven : MeasurableSet {phase : PhaseProduct | phase (model.ordinaryCoordinate 1) = 0} :=
    measurable_pi_apply _ (measurableSet_singleton 0)
  rw [← withDensity_indicator_one heven]
  apply withDensity_congr_ae
  filter_upwards [hsupport] with phase hphase
  rcases hparity phase hphase with hzero | hhalf
  · have hmem : phase ∈ {point : PhaseProduct | point (model.ordinaryCoordinate 1) = 0} := hzero
    rw [evenPhaseTest_apply_of_coord_zero hzero, indicator_of_mem hmem, Pi.one_apply,
      ENNReal.coe_one]
  · have hnot : phase ∉ {point : PhaseProduct | point (model.ordinaryCoordinate 1) = 0} :=
      fun hzero ↦ halfPhase_ne_zero (hhalf.symm.trans hzero)
    rw [evenPhaseTest_apply_of_coord_half hhalf, indicator_of_notMem hnot, ENNReal.coe_zero]

private theorem map_doublePoint_weighted_base_of_tendsto_rankedFiniteMeasure
    {model : EnumerationPhaseModel} [IsProbabilityMeasure model.haar]
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hranked : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun entry ↦ entry • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure))
    (hfrequency : ∀ index, model.frequency index (model.ordinaryCoordinate 1) = halfPhase)
    (hbase : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (expMeasure 1).prod model.haar)
    (hinvariant : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hsupport : ∀ᵐ phase ∂model.haar, phase ∈ model.group)
    (hparity : ∀ phase ∈ model.group,
      phase (model.ordinaryCoordinate 1) = 0 ∨ phase (model.ordinaryCoordinate 1) = halfPhase) :
    Measure.map doublePoint
      (((expMeasure 1).withDensity (fun point ↦ ENNReal.ofReal (Real.exp (-max point 0)))).prod
        model.haar) =
      (expMeasure 1).prod
        (model.haar.restrict {phase | phase (model.ordinaryCoordinate 1) = 0}) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmap := map_weighted_base_eq_withDensity_anchorParity (model := model)
    hpartition hscale hfrequency (measure_univ : model.haar univ = 1) hinvariant hranked
    hbase model.group.zero_mem
  have hzero : anchorAffine (0 : PhaseProduct) = doublePoint := by
    funext point
    simp [anchorAffine, doublePoint]
  have hparity0 (point : ℝ × PhaseProduct) :
      anchorParityTest (model.ordinaryCoordinate 1) 0 point =
        evenPhaseTest (model.ordinaryCoordinate 1) point.2 := by
    change evenPhaseTest _ (point.2 + 0) = _
    rw [add_zero]
  rw [hzero] at hmap
  simp only [hparity0, expBaseTest_coe] at hmap
  rw [prod_withDensity_left (by fun_prop), ← withDensity_evenPhaseTest hsupport hparity,
    prod_withDensity_right (evenPhaseTest _).measurable_coe_ennreal_comp]
  exact hmap

private theorem half_smul_map_two_nsmul_haar_of_map_doublePoint_weighted_base
    {haar : Measure PhaseProduct} [IsProbabilityMeasure haar] {coordinate : ℕ}
    (hmap : Measure.map doublePoint
      (((expMeasure 1).withDensity (fun point ↦ ENNReal.ofReal (Real.exp (-max point 0)))).prod
        haar) = (expMeasure 1).prod (haar.restrict {phase | phase coordinate = 0})) :
    ENNReal.ofReal (1 / 2) • Measure.map (fun phase : PhaseProduct ↦ (2 : ℕ) • phase) haar =
      haar.restrict {phase | phase coordinate = 0} := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  change Measure.map (Prod.map (fun point : ℝ ↦ 2 * point)
    (fun phase : PhaseProduct ↦ (2 : ℕ) • phase)) _ = _ at hmap
  rw [← Measure.map_prod_map _ _ (by fun_prop) ((continuous_nsmul 2).measurable),
    map_two_mul_expMeasure_withDensity, Measure.prod_smul_left] at hmap
  ext1 region _
  have hrect := congrArg (fun measure : Measure (ℝ × PhaseProduct) ↦
    measure (univ ×ˢ region)) hmap
  simpa only [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, one_mul] using hrect

theorem half_smul_map_two_nsmul_haar_of_tendsto_rankedFiniteMeasure
    {model : EnumerationPhaseModel} [IsProbabilityMeasure model.haar]
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hranked : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun entry ↦ entry • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure))
    (hfrequency : ∀ index, model.frequency index (model.ordinaryCoordinate 1) = halfPhase)
    (hbase : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (expMeasure 1).prod model.haar)
    (hinvariant : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hsupport : ∀ᵐ phase ∂model.haar, phase ∈ model.group)
    (hrates : HasPhaseRates model.scale model.frequency (phaseRelations model.group)) :
    ENNReal.ofReal (1 / 2) • Measure.map (fun phase : PhaseProduct ↦ (2 : ℕ) • phase) model.haar =
      model.haar.restrict {phase | phase (model.ordinaryCoordinate 1) = 0} :=
  half_smul_map_two_nsmul_haar_of_map_doublePoint_weighted_base
    (map_doublePoint_weighted_base_of_tendsto_rankedFiniteMeasure hpartition hscale hranked
      hfrequency hbase hinvariant hsupport (fun _ ↦ coord_eq_zero_or_halfPhase_of_hasPhaseRates hrates
        hfrequency))

theorem shift_ordinaryCoordinate_one_eq_halfPhase {model : EnumerationPhaseModel}
    (htendsto : Tendsto model.frequency atTop (𝓝 model.shift))
    (hfrequency : ∀ index, model.frequency index (model.ordinaryCoordinate 1) = halfPhase) :
    model.shift (model.ordinaryCoordinate 1) = halfPhase :=
  tendsto_nhds_unique ((continuous_apply _).continuousAt.tendsto.comp htendsto)
    (tendsto_const_nhds.congr fun index ↦ (hfrequency index).symm)

theorem half_smul_add_map_two_nsmul_sub_haar {model : EnumerationPhaseModel}
    (hsupport : ∀ᵐ phase ∂model.haar, phase ∈ model.group)
    (hinvariant : ∀ phase ∈ model.group,
      Measure.map (fun value ↦ phase + value) model.haar = model.haar)
    (hparity : ∀ phase ∈ model.group,
      phase (model.ordinaryCoordinate 1) = 0 ∨ phase (model.ordinaryCoordinate 1) = halfPhase)
    (hshiftGroup : model.shift ∈ model.group)
    (hshift : model.shift (model.ordinaryCoordinate 1) = halfPhase)
    (hhalf : ENNReal.ofReal (1 / 2) • Measure.map (fun phase : PhaseProduct ↦ (2 : ℕ) • phase)
      model.haar = model.haar.restrict {phase | phase (model.ordinaryCoordinate 1) = 0})
    {anchor : PhaseProduct} (hanchor : anchor ∈ model.group) :
    ENNReal.ofReal (1 / 2) •
      (Measure.map (fun point ↦ (2 : ℕ) • point - anchor) model.haar +
        Measure.map (fun point ↦ (2 : ℕ) • point - anchor - model.shift) model.haar) =
      model.haar := by
  let double := fun phase : PhaseProduct ↦ (2 : ℕ) • phase
  let even := {phase : PhaseProduct | phase (model.ordinaryCoordinate 1) = 0}
  let odd := {phase : PhaseProduct | (phase + model.shift) (model.ordinaryCoordinate 1) = 0}
  let translate := fun (offset phase : PhaseProduct) ↦ phase - offset
  have hdouble : Measurable double := (continuous_nsmul 2).measurable
  have htranslate (offset : PhaseProduct) : Measurable (translate offset) := measurable_sub_const _
  have heven : MeasurableSet even := measurable_pi_apply _ (measurableSet_singleton 0)
  have hodd : MeasurableSet odd :=
    (measurable_pi_apply _).comp (measurable_add_const model.shift) (measurableSet_singleton 0)
  have hinv (offset : PhaseProduct) (hoffset : offset ∈ model.group) :
      Measure.map (translate offset) model.haar = model.haar := by
    simpa only [translate, sub_eq_add_neg, add_comm] using
      hinvariant (-offset) (model.group.neg_mem hoffset)
  have hpreimage : translate model.shift ⁻¹' odd = even := by
    ext phase
    change (phase - model.shift + model.shift) (model.ordinaryCoordinate 1) = 0 ↔
      phase (model.ordinaryCoordinate 1) = 0
    rw [sub_add_cancel]
  have htranslateOdd : Measure.map (translate model.shift) (model.haar.restrict even) =
      model.haar.restrict odd := by
    rw [← hpreimage, ← Measure.restrict_map (htranslate _) hodd, hinv _ hshiftGroup]
  have hcompl : odd =ᵐ[model.haar] evenᶜ := by
    filter_upwards [hsupport] with phase hphase
    change (phase + model.shift) (model.ordinaryCoordinate 1) = 0 ↔
      phase (model.ordinaryCoordinate 1) ≠ 0
    rw [Pi.add_apply, hshift]
    rcases hparity phase hphase with hzero | hhalfPhase
    · simp [hzero, halfPhase_ne_zero]
    · simp [hhalfPhase, ← two_nsmul, two_nsmul_halfPhase, halfPhase_ne_zero]
  have hcommute : translate anchor ∘ (translate model.shift ∘ double) =
      fun phase ↦ (2 : ℕ) • phase - anchor - model.shift := by
    funext phase
    change double phase - model.shift - anchor = double phase - anchor - model.shift
    abel
  calc
    _ = Measure.map (translate anchor)
        (ENNReal.ofReal (1 / 2) • (Measure.map double model.haar +
          Measure.map (translate model.shift) (Measure.map double model.haar))) := by
      rw [Measure.map_smul _ (htranslate _).aemeasurable, Measure.map_add _ _ (htranslate _),
        Measure.map_map (htranslate _) hdouble, Measure.map_map (htranslate _) hdouble,
        Measure.map_map (htranslate _) ((htranslate _).comp hdouble), hcommute]
      rfl
    _ = Measure.map (translate anchor) (model.haar.restrict even + model.haar.restrict odd) := by
      rw [smul_add, ← Measure.map_smul _ (htranslate model.shift).aemeasurable, hhalf,
        htranslateOdd]
    _ = model.haar := by
      rw [Measure.restrict_congr_set hcompl, Measure.restrict_add_restrict_compl heven,
        hinv _ hanchor]

end EnumerationPhaseModel
end Erdos197
end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
