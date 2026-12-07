import Submission.Lib.HS304SignatureAlgebra.ShiftData

/-! Re-export the accepted canonical opposite-shift API used by these modules. -/
namespace Submission.Obl.hs304_local_verdier_theory_exists
export Submission.Lib.HS304SignatureAlgebra
  (commShiftData_ext oppositeCommShift compositionCommShift opComp_shiftData
    doubleOppositeCommShift opOp_shiftData composition_shiftData_assoc
    rightOpShiftData rightOpComp_shiftData rightOpCompOp_shiftData
    commShiftCompatible rightOpNatTrans_shiftData)
end Submission.Obl.hs304_local_verdier_theory_exists
