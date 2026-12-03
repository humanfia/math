import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.HaarReflection
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionReflectionMeasure.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory _root_.MeasureTheory.Measure
open Filter MeasureTheory MeasureTheory.Measure Set

namespace Erdos197

theorem quasiMeasurePreserving_progressionReflection {Phase : Type*} [AddCommGroup Phase]
    [TopologicalSpace Phase] [IsTopologicalAddGroup Phase] [CompactSpace Phase]
    [TopologicalSpace.PseudoMetrizableSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (group : AddSubgroup Phase) (hclosed : IsClosed (group : Set Phase))
    (haar : Measure Phase) [IsProbabilityMeasure haar] (hsupport : ∀ᵐ phase ∂haar, phase ∈ group)
    (hadd : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar) :
    let base := (volume : Measure ℝ).prod haar
    QuasiMeasurePreserving (fun pair ↦ progressionReflection pair.1 pair.2)
      (base.prod base) base := by
  let base := (volume : Measure ℝ).prod haar
  have hsnd : ∀ᵐ point ∂base, point.2 ∈ group :=
    (quasiMeasurePreserving_snd (μ := volume)).ae hsupport
  apply QuasiMeasurePreserving.prod_of_left
  · unfold progressionReflection
    fun_prop
  · filter_upwards [hsnd] with mid hmid
    have hreal := Measure.measurePreserving_sub_left (volume : Measure ℝ) (mid.1 + mid.1)
    have hphase := Measure.measurePreserving_sub_left_of_ae_mem group hclosed haar hsupport hadd
      (mid.2 + mid.2) (group.add_mem hmid hmid)
    exact (hreal.prod hphase).quasiMeasurePreserving

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
