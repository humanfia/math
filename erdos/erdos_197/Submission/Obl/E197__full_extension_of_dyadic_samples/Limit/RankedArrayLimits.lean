import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankedArrayLimits.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Erdos197

theorem exists_subsequence_ranked_array_limit {Phase : Type*} [TopologicalSpace Phase]
    [CompactSpace Phase] [MetrizableSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (enumerations : ℕ → Bool → ℕ → ℕ)
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (phase : ℕ → ℤ → Phase) (haar : Measure Phase) [IsProbabilityMeasure haar]
    (hambient : ∀ (test : ℝ × Phase → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test ((entry : ℝ) / scale index, phase index entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar))) :
    ∃ (subsequence : ℕ → ℕ) (law : ProbabilityMeasure (RankedPhase Phase)),
      StrictMono subsequence ∧
      Tendsto (fun index ↦
        rankedFiniteMeasure (hpartition (subsequence index)) (hscale (subsequence index))
          (fun value ↦ phase (subsequence index) value)) atTop
        (𝓝 law.toFiniteMeasure) ∧
      Measure.map Prod.fst (law : Measure (RankedPhase Phase)) =
        (ProbabilityTheory.expMeasure 1).prod haar ∧
      (∀ colour, ∃ mass ∈ Icc (0 : ℝ) 1,
        rankedColourMarginal (law : Measure (RankedPhase Phase)) colour =
          volume.restrict (Icc 0 mass)) := by
  obtain ⟨subsequence, law, hsub, hweak⟩ := exists_subsequence_tendsto_rankedFiniteMeasure
    enumerations hpartition scale hscale hdiverge (fun index value ↦ phase index value)
  have hpart (index : ℕ) : IsEnumerationPartition (enumerations (subsequence index)) :=
    hpartition (subsequence index)
  have hpos (index : ℕ) : 0 < scale (subsequence index) := hscale (subsequence index)
  exact ⟨subsequence, law, hsub, hweak,
    map_fst_eq_prod_expMeasure_of_tendsto_rankedFiniteMeasure hpart hpos hweak haar
      (fun test hcontinuous hsupport ↦
        (hambient test hcontinuous hsupport).comp hsub.tendsto_atTop),
    rankedColourMarginal_eq_restrict_of_tendsto_rankedFiniteMeasure hpart hpos
      (hdiverge.comp hsub.tendsto_atTop) hweak⟩

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
