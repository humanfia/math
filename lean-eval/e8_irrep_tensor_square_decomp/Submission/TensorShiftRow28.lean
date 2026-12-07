import Submission.TensorShiftBase

namespace Submission.TensorShiftCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000 in
theorem shifted_28 : ShiftedStatement 28 :=
  of_decide_eq_true rfl

end Submission.TensorShiftCertificate
