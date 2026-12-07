import ChallengeDeps
import Submission.ClassificationUpper
import Submission.ExceptionalCandidates

open LeanEval.Geometry.SchlafliClassification
open scoped Topology

namespace Submission

theorem schlafli_classification :
    platonicCount 3 = 5 ∧
      platonicCount 4 = 6 ∧
        ∀ d, 5 ≤ d → platonicCount d = 3 := by
  exact
    ClassificationUpper.classification_of_exceptional_lower_bounds
      ExceptionalCandidates.five_le_platonicCount_three
      ExceptionalCandidates.six_le_platonicCount_four

end Submission
