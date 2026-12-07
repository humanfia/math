import Submission.AnthropicFLT.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import Submission.AnthropicFLT.Definitions.Def_M4aHerbrand_GenuineDescent
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] instHenselianLocalRingOfCompactSpaceOfIsNoetherianRing NumberField.instHenselianLocalRingAdicCompletionIntegers instIsAdicCompleteMaximalIdealOfCompactSpace NumberField.instIsAdicCompleteMaximalIdealAdicCompletionIntegers instFiniteResidueFieldAdicCompletionRingOfIntegersWithZeroMultiplicativeInt_submission NumberField.instCompactSpaceAdicCompletionIntegers Rat.adicCompletion.locallyCompactSpace NumberField.instFiniteResidueFieldAdicCompletionIntegers instWeaklyLocallyCompactSpaceAdicCompletionRingOfIntegers_submission instLocallyCompactSpaceAdicCompletionRingOfIntegers_submission instCountableOfNumberField_submission

set_option autoImplicit false
open NumberField IsDedekindDomain

theorem HeckeCharacter.fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit (A B : Type*)
    [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    (v : (AdeleRing (𝓞 B) B)ˣ) :
    HeckeCharacter.fadContentHom A (HeckeCharacter.projFin A
        ((M4aHerbrand.GenuineDescent.genuineBaseChange A B).idelicNorm v)) =
      HeckeCharacter.fracRelNormUnit A B
        (HeckeCharacter.fadContentHom B (HeckeCharacter.projFin B v)) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_fadContentHom_projFin_idelicNorm_eq_fracRelNormUnit.solution
