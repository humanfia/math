import Submission.E8TargetCharacterRecurrenceBase

namespace Submission.E8TargetCharacter

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem lhsCoefficient_eq_expected (d : Fin 10) :
    lhsCoefficient d = expectedLhsCoefficient d := by
  fin_cases d <;> decide

end Submission.E8TargetCharacter
