import Submission.AnthropicFLT.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import Submission.AnthropicFLT.Definitions.Def_M4aHerbrand_GenuineDescent
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_HeckeCharacter_isAdjuster_idelicNorm_of_isAdjuster

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] instHenselianLocalRingOfCompactSpaceOfIsNoetherianRing NumberField.instHenselianLocalRingAdicCompletionIntegers instIsAdicCompleteMaximalIdealOfCompactSpace NumberField.instIsAdicCompleteMaximalIdealAdicCompletionIntegers instFiniteResidueFieldAdicCompletionRingOfIntegersWithZeroMultiplicativeInt_submission NumberField.instCompactSpaceAdicCompletionIntegers Rat.adicCompletion.locallyCompactSpace NumberField.instFiniteResidueFieldAdicCompletionIntegers instWeaklyLocallyCompactSpaceAdicCompletionRingOfIntegers_submission instLocallyCompactSpaceAdicCompletionRingOfIntegers_submission instCountableOfNumberField_submission

set_option autoImplicit false
open NumberField IsDedekindDomain

theorem HeckeCharacter.isAdjuster_idelicNorm_of_isAdjuster (A B : Type*) [Field A]
    [NumberField A] [Field B] [NumberField B] [Algebra A B] (𝔪 : Ideal (𝓞 A))
    {v : (AdeleRing (𝓞 B) B)ˣ} {α : Bˣ} :
    HeckeCharacter.IsAdjuster B (HeckeCharacter.modulusExt A B 𝔪) v α →
      HeckeCharacter.IsAdjuster A 𝔪
        ((M4aHerbrand.GenuineDescent.genuineBaseChange A B).idelicNorm v)
        (Units.map (Algebra.norm A) α) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_isAdjuster_idelicNorm_of_isAdjuster.solution
