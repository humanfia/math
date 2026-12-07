-- Reuse the gate-accepted shared point calculation, with the original local API.
import Submission.Lib.HS304PointWitt.PointWitt
import Submission.Obl.hs304_concrete_character_measures.PointSheaf
import Submission.Obl.hs304_concrete_character_measures.SemisimpleDerived
import Submission.Obl.hs304_concrete_character_measures.SplitNeutral

namespace Submission.Obl.hs304_concrete_character_measures

export Submission.Lib.HS304PointWitt
  (testObjects_isStableUnderRetracts point_subsingleton HomZero duality_hom_eq
    testToDerived testToDerived_isGE shiftSingleIso dualShiftIso
    realSheaf_injective realConstant_detects shift_isGE shift_isLE
    homZero_single_dual form_isNeutral wittGroup_eq_zero geometry_point_wittGroup_eq_zero)

namespace HomZero

export Submission.Lib.HS304PointWitt.HomZero (of_iso of_map map dual)

end HomZero
end Submission.Obl.hs304_concrete_character_measures
