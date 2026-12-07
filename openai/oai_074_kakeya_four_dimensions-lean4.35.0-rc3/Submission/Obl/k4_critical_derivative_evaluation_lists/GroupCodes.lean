import Mathlib

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable def coarseGroup (D δv : ℝ) (b : Fin 6 → ℝ) : ℤ × (Fin 2 → ℤ) :=
  (⌊b 3 / δv⌋, ![⌊b 0 / D⌋, ⌊b 1 / D⌋])

end Submission.Obl.k4_critical_derivative_evaluation_lists
