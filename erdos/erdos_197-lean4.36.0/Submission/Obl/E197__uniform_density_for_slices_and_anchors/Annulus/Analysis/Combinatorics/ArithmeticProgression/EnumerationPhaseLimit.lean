-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/EnumerationPhaseLimit.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.RankLabel
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankLabelLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankedArrayLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCorrelationLimit
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionReflectionMeasure

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Erdos197.EnumerationPhaseModel

def HasRankedArrayLimit (model : EnumerationPhaseModel)
    (enumerations : ℕ → Bool → ℕ → ℕ) : Prop :=
  Erdos197.HasRankedArrayLimit enumerations model.scale
    (fun index value ↦ value • model.frequency index) model.law

def CountsArrayProgressions (model : EnumerationPhaseModel)
    (enumerations : ℕ → Bool → ℕ → ℕ) : Prop :=
  let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
  ∀ first middle last : RankLabel,
    Tendsto (fun index ↦
      let weights := fun label : RankLabel ↦
        label.weight (enumerations index) (model.scale index)
      progressionCount (model.scale index) (weights first) (weights middle) (weights last)) atTop
      (𝓝 (∫ pair, first.density model pair.1 * middle.density model pair.2 *
        (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (progressionReflection pair.1 pair.2))
          (progressionReflection pair.1 pair.2).1 ∂base.prod base))

theorem hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure {model : EnumerationPhaseModel}
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index) :
    model.HasRankedArrayLimit enumerations ↔
      Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
        (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure) :=
  Erdos197.hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure hpartition hscale

private theorem integral_progression_eq_of_ae_eq {model : EnumerationPhaseModel}
    [IsProbabilityMeasure model.haar] (hclosed : IsClosed (model.group : Set PhaseProduct))
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hinvariant : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    {other : RankLabel → ℝ × PhaseProduct → ℝ}
    (hsame : ∀ label, other label =ᵐ[(volume : Measure ℝ).prod model.haar]
      fun point ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ label.density model point) point.1)
    (first middle last : RankLabel) :
    let ambient := (volume : Measure ℝ).prod model.haar
    let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
    (∫ pair, other first pair.1 * other middle pair.2 *
      other last (progressionReflection pair.1 pair.2) ∂ambient.prod ambient) =
    (∫ pair, first.density model pair.1 * middle.density model pair.2 *
      (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (progressionReflection pair.1 pair.2))
        (progressionReflection pair.1 pair.2).1 ∂base.prod base) := by
  let ambient := (volume : Measure ℝ).prod model.haar
  let band := Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)
  let reflect (pair : (ℝ × PhaseProduct) × (ℝ × PhaseProduct)) :=
    progressionReflection pair.1 pair.2
  let integrand (pair : (ℝ × PhaseProduct) × (ℝ × PhaseProduct)) :=
    first.density model pair.1 * middle.density model pair.2 *
      (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (reflect pair)) (reflect pair).1
  have hreflect : QuasiMeasurePreserving reflect (ambient.prod ambient) ambient :=
    quasiMeasurePreserving_progressionReflection model.group hclosed model.haar hsupport hinvariant
  have hfst : QuasiMeasurePreserving Prod.fst (ambient.prod ambient) ambient :=
    quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (ambient.prod ambient) ambient :=
    quasiMeasurePreserving_snd
  change (∫ pair, other first pair.1 * other middle pair.2 * other last (reflect pair)
      ∂ambient.prod ambient) = _
  calc
    _ = ∫ pair, (band ×ˢ band).indicator integrand pair ∂ambient.prod ambient := by
      apply integral_congr_ae
      filter_upwards [hfst.ae (hsame first), hsnd.ae (hsame middle), hreflect.ae (hsame last)]
        with pair hfirst hmid hlast
      change other first pair.1 = _ at hfirst
      change other middle pair.2 = _ at hmid
      change other last (reflect pair) = _ at hlast
      rw [hfirst, hmid, hlast]
      by_cases hfirstPos : 0 < pair.1.1 <;> by_cases hmidPos : 0 < pair.2.1 <;>
        simp [indicator_apply, band, integrand, hfirstPos, hmidPos]
    _ = _ := by
      rw [integral_indicator ((measurableSet_Ioi.prod MeasurableSet.univ).prod
        (measurableSet_Ioi.prod MeasurableSet.univ)), ← Measure.prod_restrict (μ := ambient)]
      simp only [ambient, ← Measure.restrict_prod_eq_prod_univ, integrand, reflect]

theorem exists_rankedArrayLimit_counts_preserving_coordinates_and_phaseRelations
    (enumerations : ℕ → Bool → ℕ → ℕ)
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (prescribed : ℕ → PhaseProduct)
    (hprescribed : HasPhaseRateDichotomy scale prescribed) :
    ∃ (model : EnumerationPhaseModel) (subsequence coordinate : ℕ → ℕ),
      (∀ phase, (∀ character ∈ phaseRelations (model.group : Set PhaseProduct),
        phaseCharacter character phase = 0) → phase ∈ model.group) ∧
      StrictMono subsequence ∧ model.scale = scale ∘ subsequence ∧
      (∀ index, projectPhase coordinate (model.frequency index) =
        prescribed (subsequence index)) ∧
      IsClosed (model.group : Set PhaseProduct) ∧ model.shift ∈ model.group ∧
      model.haar univ = 1 ∧ (∀ᵐ point ∂model.haar, point ∈ model.group) ∧
      (∀ point ∈ model.group, Measure.map (fun value ↦ point + value) model.haar = model.haar) ∧
      Tendsto model.frequency atTop (𝓝 model.shift) ∧
      (∀ index modulus : ℕ, model.frequency index (model.ordinaryCoordinate modulus) =
        ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ (character : ℕ →₀ ℤ) (order : ℕ), 0 < order → ∃ root : ℕ →₀ ℤ,
        ∀ point ∈ model.group,
          order • phaseCharacter root point = phaseCharacter character point) ∧
      (∀ (character : ℕ →₀ ℤ),
        let rate := fun index ↦
          model.scale index * ‖phaseCharacter character (model.frequency index)‖
        ((∀ point ∈ model.group, phaseCharacter character point = 0) →
          Tendsto rate atTop (𝓝 0)) ∧
        ((∃ point ∈ model.group, phaseCharacter character point ≠ 0) →
          Tendsto rate atTop atTop)) ∧
      model.HasRankedArrayLimit (enumerations ∘ subsequence) ∧
      model.CountsArrayProgressions (enumerations ∘ subsequence) ∧
      Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
        (ProbabilityTheory.expMeasure 1).prod model.haar ∧
      (∀ current, ∃ mass ∈ Icc (0 : ℝ) 1,
        rankedColourMarginal (model.law : Measure (RankedPhase PhaseProduct)) current =
          volume.restrict (Icc 0 mass)) := by
  let label (index : ℕ) (tag : RankLabel) := tag.weight (enumerations index) (scale index)
  have hweight (index : ℕ) (tag : RankLabel) (entry : ℤ) : label index tag entry ∈ Icc 0 1 :=
    Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.entryWeight_mem_Icc tag (enumerations index) (scale index) entry
  have hband (tag : RankLabel) : ∃ upper : ℝ, 0 < upper ∧ ∀ index entry,
      label index tag entry ≠ 0 → (entry : ℝ) / scale index ∈ Ioc 0 upper :=
    ⟨max 1 tag.realUpper, zero_lt_one.trans_le (le_max_left _ _),
      fun index _ ↦ div_mem_Ioc_of_entryWeight_ne_zero tag (enumerations index) (hscale index)⟩
  obtain ⟨fourierSub, frequency, group, shift, haar, other, coordinate, hmem, hfourierSub, hclosed,
    hshiftGroup, hmass, hsupport, hinvariant, htendsto, hcoordinate, hordinary, hrates,
    hroot, hother, hambient, hweak, hcount⟩ :=
    exists_subsequence_three_term_correlation_limit_and_phaseRelations scale hscale hdiverge
      prescribed hprescribed label hweight hband
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  let rowScale := scale ∘ fourierSub
  have hrowPos (index : ℕ) : 0 < rowScale index := hscale (fourierSub index)
  have hrowDiverge : Tendsto rowScale atTop atTop := hdiverge.comp hfourierSub.tendsto_atTop
  obtain ⟨rankSub, law, hrankSub, hranked, hbase, hcolour⟩ :=
    exists_subsequence_ranked_array_limit (enumerations ∘ fourierSub)
      (fun index ↦ hpartition (fourierSub index)) rowScale hrowPos hrowDiverge
      (fun index entry ↦ entry • frequency index) haar
      (by simpa only [phaseSample, rowScale, Function.comp_apply] using hambient)
  have hordinary' (modulus : ℕ) : ∃ ordinary : ℕ, ∀ index,
      frequency index ordinary = ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [Nat.cast_succ] using hordinary (modulus + 1) (Nat.succ_pos _)
  choose ordinary hordinaryEq using hordinary'
  let model : EnumerationPhaseModel := ⟨rowScale ∘ rankSub, frequency ∘ rankSub, group,
    shift, haar, law, ordinary⟩
  let subsequence := fourierSub ∘ rankSub
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  have hpart (index : ℕ) : IsEnumerationPartition ((enumerations ∘ subsequence) index) :=
    hpartition (subsequence index)
  have hpos (index : ℕ) : 0 < model.scale index := hrowPos (rankSub index)
  have hlimit : Tendsto (fun index ↦ rankedFiniteMeasure (hpart index) (hpos index)
      (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure) := by
    change Tendsto (fun index ↦ rankedFiniteMeasure (hpartition (fourierSub (rankSub index)))
      (hrowPos (rankSub index)) (fun value ↦ value • frequency (rankSub index)))
      atTop (𝓝 law.toFiniteMeasure)
    simpa only [natCast_zsmul] using hranked
  have hsame (tag : RankLabel) : other tag =ᵐ[(volume : Measure ℝ).prod model.haar]
      fun point ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ tag.density model point) point.1 := by
    obtain ⟨mass, -, hmarginal⟩ := hcolour tag.colour
    apply ae_eq_indicator_density_of_tendsto_rankedFiniteMeasure hpart hpos hlimit hbase tag
      (Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.measure_frontier_set_eq_zero_of_marginals hbase tag hmarginal) (hother tag).1 (hother tag).2
    intro test ht hc
    exact (hweak tag test ht hc).comp hrankSub.tendsto_atTop
  have hcounts : model.CountsArrayProgressions (enumerations ∘ subsequence) := by
    intro first middle last
    rw [← integral_progression_eq_of_ae_eq hclosed hsupport hinvariant hsame first middle last]
    exact (hcount first middle last).comp hrankSub.tendsto_atTop
  refine ⟨model, subsequence, coordinate, hmem, hfourierSub.comp hrankSub, rfl,
    fun index ↦ hcoordinate (rankSub index), hclosed, hshiftGroup, hmass, hsupport, hinvariant, ?_,
    fun index modulus ↦ hordinaryEq modulus (rankSub index), hroot, ?_,
    (hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure hpart hpos).2 hlimit,
    hcounts, hbase, hcolour⟩
  · simpa only [one_zsmul] using (htendsto 1).comp hrankSub.tendsto_atTop
  · intro character
    exact ⟨fun hzero ↦ ((hrates character).1 hzero).comp hrankSub.tendsto_atTop,
      fun hnonzero ↦ ((hrates character).2 hnonzero).comp hrankSub.tendsto_atTop⟩

end Erdos197.EnumerationPhaseModel

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
