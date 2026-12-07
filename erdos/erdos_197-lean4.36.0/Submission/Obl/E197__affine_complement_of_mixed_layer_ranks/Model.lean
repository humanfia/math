import Submission.Lib.ResidueArcs
import Submission.Lib.RankInheritance.Maximality
import Submission.Lib.NormalizedDilation.BaseMarginal

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory ProbabilityTheory Filter
open Submission.Lib.NormalizedDilation
open scoped ENNReal

noncomputable abbrev axis := expMeasure 1

theorem double_axis : QuasiMeasurePreserving (fun x : ℝ ↦ 2*x) axis axis := by
  let f := realWeight (1/2)
  have hf : Measurable f := measurable_realWeight _
  have hpos (x : ℝ) : f x ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (by norm_num))).ne'
  have hac : axis ≪ axis.withDensity f :=
    withDensity_absolutelyContinuous' hf.aemeasurable (Eventually.of_forall hpos)
  have h := rescale_expMeasure (t := 1/2) (by norm_num)
  have heq : (fun x : ℝ ↦ x / (1/2)) = (fun x ↦ 2*x) := funext fun x ↦ by ring
  rw [heq] at h
  have hm : Measurable (fun x : ℝ ↦ 2*x) := measurable_id.const_mul 2
  exact ⟨hm.aemeasurable, (hac.map hm).trans (le_of_eq h).absolutelyContinuous⟩

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
