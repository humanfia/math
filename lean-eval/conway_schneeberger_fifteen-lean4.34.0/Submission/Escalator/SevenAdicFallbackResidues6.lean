import Submission.Escalator.SevenAdicFallbackResidues5

namespace Submission.Escalator

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sevenAdic_fallback_residues_287 (residue : Fin 588)
    (hbad : sevenAdicSquarefreeBadResidue residue.val)
    (hnot : ¬ sevenAdicResidueHasSmallGoodShift residue.val 287) :
    residue.val ∈ [21, 231, 238, 378, 385, 406, 462] := by
  have hlt := residue.isLt
  interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdicSquarefreeBadResidue,
    sevenAdicResidueHasSmallGoodShift, sevenAdicGoodForCriterion,
    hresidue] at hbad
  all_goals norm_num [sevenAdicResidueHasSmallGoodShift,
    sevenAdicGoodForCriterion, hresidue] at hnot
  all_goals norm_num [hresidue]

end Submission.Escalator
