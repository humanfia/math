import ChallengeDeps
import Submission.HadwigerClassification

open LeanEval.ConvexGeometry
open scoped Classical

namespace Submission

theorem hadwiger (n : ℕ) : Module.finrank ℝ (valuations n) = n + 1 := by
  exact hadwiger_classification n

end Submission
