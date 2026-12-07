import Submission.Escalator.SevenAdicFallbackResidues6

namespace Submission.Escalator

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sevenAdic_fallback_residues_329 (residue : Fin 588)
    (hbad : sevenAdicSquarefreeBadResidue residue.val)
    (hnot : ¬ sevenAdicResidueHasSmallGoodShift residue.val 329) :
    residue.val ∈ [175, 280, 315, 336, 427, 462, 483] := by
  have hlt := residue.isLt
  interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdicSquarefreeBadResidue,
    sevenAdicResidueHasSmallGoodShift, sevenAdicGoodForCriterion,
    hresidue] at hbad
  all_goals norm_num [sevenAdicResidueHasSmallGoodShift,
    sevenAdicGoodForCriterion, hresidue] at hnot
  all_goals norm_num [hresidue]

end Submission.Escalator
