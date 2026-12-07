import Submission.Escalator.SevenAdicFallbackResidues1

namespace Submission.Escalator

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sevenAdic_fallback_residues_119 (residue : Fin 588)
    (hbad : sevenAdicSquarefreeBadResidue residue.val)
    (hnot : ¬ sevenAdicResidueHasSmallGoodShift residue.val 119) :
    residue.val ∈ [42, 70, 154, 217, 378, 483, 525] := by
  have hlt := residue.isLt
  interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdicSquarefreeBadResidue,
    sevenAdicResidueHasSmallGoodShift, sevenAdicGoodForCriterion,
    hresidue] at hbad
  all_goals norm_num [sevenAdicResidueHasSmallGoodShift,
    sevenAdicGoodForCriterion, hresidue] at hnot
  all_goals norm_num [hresidue]

end Submission.Escalator
