import Submission.QJRecurrenceBridge41
import Submission.QJRecurrenceFormulaD41
import Submission.QJRecurrenceCertificate41

namespace Submission.Helpers

/-- The materialized positive recurrence, converted to the formal-series prefix
identity consumed by the structural product proof. -/
theorem positiveJRegularFormalInt_recurrence :
    PrefixEqInt 1765
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt)
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt) := by
  exact positiveJRegularFormalInt_recurrence_of_tsMul
    jRecurrenceA_spec jRecurrenceB_spec jRecurrenceD_spec jRecurrence_tsMul

end Submission.Helpers
