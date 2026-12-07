import Submission.Escalator.SevenAdicFallbackBase

namespace Submission.Escalator

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sevenAdic_fallback_residues_7 (residue : Fin 588)
    (hbad : sevenAdicSquarefreeBadResidue residue.val)
    (hnot : ¬ sevenAdicResidueHasSmallGoodShift residue.val 7) :
    residue.val ∈ [182, 322, 343, 490] := by
  have hlt := residue.isLt
  interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdicSquarefreeBadResidue,
    sevenAdicResidueHasSmallGoodShift, sevenAdicGoodForCriterion,
    hresidue] at hbad
  all_goals norm_num [sevenAdicResidueHasSmallGoodShift,
    sevenAdicGoodForCriterion, hresidue] at hnot
  all_goals norm_num [hresidue]

end Submission.Escalator
