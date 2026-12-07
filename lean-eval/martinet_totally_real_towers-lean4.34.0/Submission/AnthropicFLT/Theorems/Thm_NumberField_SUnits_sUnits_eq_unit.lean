import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_PlaceAbove
import Submission.AnthropicFLT.Definitions.Def_NumberField_PlaceDecompositionAction
import Submission.AnthropicFLT.Definitions.Def_NumberField_SUnitsModule
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_SUnits_sUnits_eq_unit

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
theorem NumberField.SUnits.sUnits_eq_unit (E K : Type) [Field E] [Field K] [NumberField K] [Algebra E K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))) :
    NumberField.SUnits.sUnits E K S = Set.unit (NumberField.SUnits.placesAbove E K S) K := by p2m_exact_reverting @_root_.P2MW.S_NumberField_SUnits_sUnits_eq_unit.solution
