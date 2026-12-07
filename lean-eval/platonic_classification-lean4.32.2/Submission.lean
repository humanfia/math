import Submission.ClassificationUpper
import Submission.ExceptionalLowerBounds

open LeanEval.Geometry.PlatonicClassification

namespace Submission

theorem platonic_classification :
    platonicCount 2 = ⊤ ∧
      platonicCount 3 = 5 ∧
        platonicCount 4 = 6 ∧
          ∀ d, 5 ≤ d → platonicCount d = 3 := by
  exact
    ClassificationUpper.classification_of_exceptional_lower_bounds
      ExceptionalLowerBounds.five_le_platonicCount_three
      ExceptionalLowerBounds.six_le_platonicCount_four

end Submission
