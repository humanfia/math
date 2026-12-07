import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_InfinitePlaceTransport
import Submission.AnthropicFLT.P2M.Util
import Submission.Compat.Completion

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion

set_option autoImplicit false
open scoped NumberField.LiesOver

theorem solution (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (v : NumberField.InfinitePlace K) {w w' : NumberField.InfinitePlace L}
    [w.1.LiesOver v.1] [w'.1.LiesOver v.1] (h : σ • w = w') (y : v.UCompletion) :
    NumberField.InfinitePlaceTransport.transport σ h (algebraMap v.UCompletion w.UCompletion y)
      = algebraMap v.UCompletion w'.UCompletion y := by

  have hc : ∀ (w₁ : NumberField.InfinitePlace L) [w₁.1.LiesOver v.1], Continuous (algebraMap v.UCompletion w₁.UCompletion) := by
    intro w₁ _
    have he : (algebraMap v.UCompletion w₁.UCompletion : v.UCompletion → w₁.UCompletion) = fun c => c • (1 : w₁.UCompletion) := by
      funext c; rw [Algebra.algebraMap_eq_smul_one]
    rw [he]; exact continuous_id.smul continuous_const
  refine NumberField.InfinitePlace.UCompletion.induction_on _ y
    (isClosed_eq ((NumberField.InfinitePlaceTransport.continuous_transport σ h).comp (hc w)) (hc w')) fun x => ?_

  change NumberField.InfinitePlaceTransport.transport σ h (algebraMap v.UCompletion w.UCompletion ((x : WithAbs v.1) : v.UCompletion))
    = algebraMap v.UCompletion w'.UCompletion ((x : WithAbs v.1) : v.UCompletion)
  rw [NumberField.InfinitePlace.Completion.algebraMap_coe, NumberField.InfinitePlace.Completion.algebraMap_coe,
    NumberField.InfinitePlaceTransport.transport_coe]
  congr 2
  change WithAbs.toAbs w'.1 (σ (algebraMap K L (WithAbs.ofAbs x))) = WithAbs.toAbs w'.1 (algebraMap K L (WithAbs.ofAbs x))
  rw [AlgEquiv.commutes]
