import Submission.TensorShiftBase

namespace Submission.TensorShiftCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000 in
theorem shifted_21 : ShiftedStatement 21 :=
  of_decide_eq_true rfl

end Submission.TensorShiftCertificate
