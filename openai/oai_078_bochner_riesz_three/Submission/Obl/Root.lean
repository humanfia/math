import ChallengeDeps
import Submission.Helpers
import Submission.Obl.br3_large_order
import Submission.Obl.br3_reduction_to_unit_shell
import Submission.Obl.br3_unit_shell_of_measurable_oscillatory
import Submission.Obl.br3_measurable_oscillatory_of_ren_wang
import Submission.Obl.br3_ren_wang

open MeasureTheory

namespace Submission

/-- Assemble the large-order bound and the measurable-phase oscillatory route. -/
theorem bochner_riesz_three (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      eLpNorm (bochnerRiesz δ f) 3 volume ≤ ENNReal.ofReal C * eLpNorm (⇑f) 3 volume := by
  by_cases h : 1 < δ
  · exact br3_large_order δ h
  · exact br3_reduction_to_unit_shell
      (br3_unit_shell_of_measurable_oscillatory
        (br3_measurable_oscillatory_of_ren_wang br3_ren_wang)) δ hδ

end Submission
