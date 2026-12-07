import Submission.TensorCharacterCertificateBase

namespace Submission.TensorCharacterCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem recurrence_32 : RecurrenceStatement 32 :=
  of_decide_eq_true (by with_unfolding_all rfl)

theorem boundary_32 : BoundaryStatement 32 :=
  of_decide_eq_true (by with_unfolding_all rfl)

end Submission.TensorCharacterCertificate
