import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_ArchimedeanIdeleModule
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_InfPlaceDecomp_extensionEmbedding_smul_of_ne_one
import Submission.Compat.Completion

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open NumberField
open scoped NumberField.InfPlaceDecomp
theorem NumberField.InfPlaceDecomp.extensionEmbedding_smul_of_ne_one (E K : Type*) [Field E] [Field K] [Algebra E K]
    (w : InfinitePlace K) (σ : NumberField.InfPlaceDecomp.decomp E K w) (hσ : σ ≠ 1) (x : w.UCompletion) :
    InfinitePlace.Completion.extensionEmbedding w (σ • x) =
      starRingEnd ℂ (InfinitePlace.Completion.extensionEmbedding w x) := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfPlaceDecomp_extensionEmbedding_smul_of_ne_one.solution
