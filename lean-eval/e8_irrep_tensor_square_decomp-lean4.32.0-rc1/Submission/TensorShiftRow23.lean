import Submission.TensorShiftBase

namespace Submission.TensorShiftCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000 in
theorem shifted_23 : ShiftedStatement 23 :=
  of_decide_eq_true rfl

end Submission.TensorShiftCertificate
