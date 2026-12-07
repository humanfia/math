import Submission.CM163DerivativeData

set_option warningAsError false

namespace CM163Certificate

theorem p41PartialXVec_eq_reduced : p41PartialXVec = pXReduced := by
  decide +kernel

theorem p41PartialYVec_eq_reduced : p41PartialYVec = pYReduced := by
  decide +kernel

theorem p41PartialXXVec_eq_reduced : p41PartialXXVec = pXXReduced := by
  decide +kernel

theorem p41PartialXYVec_eq_reduced : p41PartialXYVec = pXYReduced := by
  decide +kernel

theorem p41PartialYYVec_eq_reduced : p41PartialYYVec = pYYReduced := by
  decide +kernel

end CM163Certificate
