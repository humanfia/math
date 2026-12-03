module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Measure/Haar/VectorSpace.lean.

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

open MeasureTheory MeasureTheory.Measure

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

theorem quasiMeasurePreserving_smul_add {Space : Type*} [NormedAddCommGroup Space]
    [NormedSpace ℝ Space] [MeasurableSpace Space] [BorelSpace Space] [FiniteDimensional ℝ Space]
    (μ : Measure Space) [μ.IsAddHaarMeasure] {scale : ℝ} (hscale : scale ≠ 0) (shift : Space) :
    QuasiMeasurePreserving (fun point ↦ scale • point + shift) μ μ :=
  (measurePreserving_add_right μ shift).quasiMeasurePreserving.comp
    (μ.quasiMeasurePreserving_smul hscale)

end Submission.Obl.E197__half_arc_at_two_varying_ranks
