import Submission.TensorCoefficientBase

namespace Submission.TensorCoefficientCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem row_29 : RowStatement 29 :=
  of_decide_eq_true (by with_unfolding_all rfl)

theorem triangular_29 : TriangularStatement 29 :=
  of_decide_eq_true (by with_unfolding_all rfl)

end Submission.TensorCoefficientCertificate
