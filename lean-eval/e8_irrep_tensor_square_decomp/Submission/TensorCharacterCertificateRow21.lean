import Submission.TensorCharacterCertificateBase

namespace Submission.TensorCharacterCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem recurrence_21 : RecurrenceStatement 21 :=
  of_decide_eq_true (by with_unfolding_all rfl)

theorem boundary_21 : BoundaryStatement 21 :=
  of_decide_eq_true (by with_unfolding_all rfl)

end Submission.TensorCharacterCertificate
