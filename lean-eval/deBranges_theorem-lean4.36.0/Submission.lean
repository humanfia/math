import Submission.FineChainEnergy

open Metric

namespace Submission

theorem deBranges (f : ℂ → ℂ) (diff : DifferentiableOn ℂ f (ball 0 1)) (inj : (ball 0 1).InjOn f)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 1) (n : ℕ) : ‖iteratedDeriv n f 0 / n.factorial‖ ≤ n := by
  exact normalized_coeff_bound diff inj h0 h1 n

end Submission

/-! The full Mathlib import adds alternative instance paths for `NormedSpace ℂ ℂ` and
`NormedCommRing ℂ` (via `InnerProductSpace` and `CommCStarAlgebra`). Prefer the field
instances, as in the challenge's import environment, so that the statement elaborated in
`Solution` is syntactically identical to the one in `Challenge`. -/
attribute [instance 1001] NormedField.toNormedSpace NormedField.toNormedCommRing
