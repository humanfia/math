import Submission.E8ShiftBase

namespace Submission.E8ShiftCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000 in
theorem shifted_zero : ShiftedStatement 0 :=
  of_decide_eq_true rfl

end Submission.E8ShiftCertificate
