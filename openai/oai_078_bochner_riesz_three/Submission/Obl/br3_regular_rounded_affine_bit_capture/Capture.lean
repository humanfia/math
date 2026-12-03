import Mathlib
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Conditional
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Spatial

set_option linter.unusedVariables false

/-!
# Closing the capture statement

The spatial entropy budget (`window_entropy_budget`, from the hit-cell argument) is
exactly the estimate consumed by the assembly `assemble_capture`.
-/

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

/-- The spatial estimate holds for every `u` with `2 / η ≤ 2^u`. -/
theorem windowEntropyBudget_holds {η : ℝ} (hη : 0 < η) {u : ℕ}
    (hu : 2 / η ≤ (2 : ℝ) ^ u) : WindowEntropyBudget η u := by
  intro σ δ μ r m l p hr hm hσ hδ B hB hB01 hreg hμlo hμhi T s J hJ htree t hmass
  exact window_entropy_budget hη hu hr hσ.le hδ B hB hreg hμlo hμhi T s J htree t hmass

/-- A mesh exponent `u` with `2 / η ≤ 2^u` exists. -/
theorem exists_mesh_exponent (η : ℝ) : ∃ u : ℕ, 2 / η ≤ (2 : ℝ) ^ u := by
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (2 / η) (by norm_num : (1 : ℝ) < 2)
  exact ⟨u, hu.le⟩

end Submission.Obl.br3_regular_rounded_affine_bit_capture
