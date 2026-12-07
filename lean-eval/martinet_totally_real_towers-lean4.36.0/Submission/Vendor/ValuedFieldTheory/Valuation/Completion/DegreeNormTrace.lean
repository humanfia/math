/- Vendored source; module import paths mechanically relocated under Submission.Vendor. -/
import Submission.Vendor.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
import Submission.Vendor.ValuedFieldTheory.Valuation.Completion.TensorProductDecomposition
import Submission.Vendor.ValuedFieldTheory.Valuation.Completion.TensorProductProductFormulas
import Submission.Compat.Completion
set_option synthInstance.maxHeartbeats 200000

set_option autoImplicit false

/-!
# Compatibility of local degree, norm, and trace

The canonical decomposition of the completion tensor-product decomposition gives the sum of the local
degrees and the product/sum formulas for norm and trace.  Since the global
norm and trace lie in `K`, their Lean statements are mapped into `K_v`.
-/

noncomputable section

open scoped BigOperators TensorProduct
open ValuationTheory.Completion

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

/-- Every local completion is finite-dimensional over `K_v`.  This is
derived from the completion tensor-product decomposition by projecting from its finite product. -/
theorem completionModuleFinite
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    Module.Finite vK.UCompletion w.1.UCompletion := by
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Module.Finite vK.UCompletion (vK.UCompletion ⊗[K] L) :=
    inferInstance
  let : Module.Finite vK.UCompletion
      (∀ w : AbsoluteValueExtension vK L, w.1.UCompletion) :=
    Module.Finite.equiv (completionTensorDecomposition_left vK hvK).toLinearEquiv
  exact moduleFiniteOfPi
    (fun w : AbsoluteValueExtension vK L ↦ w.1.UCompletion) w

/-- the local degree, norm, and trace formulas, degree formula. -/
theorem completionDegreeNormTrace_degree
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.UCompletion w.1.UCompletion :=
      fun w ↦ completionModuleFinite vK hvK w
    Module.finrank K L =
      ∑ w : AbsoluteValueExtension vK L,
        Module.finrank vK.UCompletion w.1.UCompletion := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.UCompletion w.1.UCompletion :=
    fun w ↦ completionModuleFinite vK hvK w
  exact baseChange_pi_finrank_eq_sum
    (fun w : AbsoluteValueExtension vK L ↦ w.1.UCompletion)
    (completionTensorDecomposition_left vK hvK)

/-- the local degree, norm, and trace formulas, norm formula, written in `K_v`. -/
theorem completionDegreeNormTrace_norm
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) (x : L) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.UCompletion w.1.UCompletion :=
      fun w ↦ completionModuleFinite vK hvK w
    algebraMap K vK.UCompletion (Algebra.norm K x) =
      ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.UCompletion
          (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x) := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.UCompletion w.1.UCompletion :=
    fun w ↦ completionModuleFinite vK hvK w
  simpa using baseChange_pi_norm_eq_prod
    (fun w : AbsoluteValueExtension vK L ↦ w.1.UCompletion)
    (completionTensorDecomposition_left vK hvK) x

/-- the local degree, norm, and trace formulas, trace formula, written in `K_v`. -/
theorem completionDegreeNormTrace_trace
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) (x : L) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.UCompletion w.1.UCompletion :=
      fun w ↦ completionModuleFinite vK hvK w
    algebraMap K vK.UCompletion (Algebra.trace K L x) =
      ∑ w : AbsoluteValueExtension vK L,
        Algebra.trace vK.UCompletion w.1.UCompletion
          (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x) := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.UCompletion w.1.UCompletion :=
    fun w ↦ completionModuleFinite vK hvK w
  simpa using baseChange_pi_trace_eq_sum
    (fun w : AbsoluteValueExtension vK L ↦ w.1.UCompletion)
    (completionTensorDecomposition_left vK hvK) x

/-- **the local degree, norm, and trace formulas.**  The degree, norm, and trace formulas obtained
simultaneously from the canonical decomposition of the completion tensor-product decomposition. -/
theorem completionDegreeNormTrace
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.UCompletion w.1.UCompletion :=
      fun w ↦ completionModuleFinite vK hvK w
    (Module.finrank K L =
      ∑ w : AbsoluteValueExtension vK L,
        Module.finrank vK.UCompletion w.1.UCompletion) ∧
    (∀ x : L,
      algebraMap K vK.UCompletion (Algebra.norm K x) =
        ∏ w : AbsoluteValueExtension vK L,
          Algebra.norm vK.UCompletion
            (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x)) ∧
    (∀ x : L,
      algebraMap K vK.UCompletion (Algebra.trace K L x) =
        ∑ w : AbsoluteValueExtension vK L,
          Algebra.trace vK.UCompletion w.1.UCompletion
            (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x)) := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.UCompletion w.1.UCompletion :=
    fun w ↦ completionModuleFinite vK hvK w
  exact ⟨completionDegreeNormTrace_degree (K := K) (L := L) vK hvK,
    fun x ↦ completionDegreeNormTrace_norm (K := K) (L := L) vK hvK x,
    fun x ↦ completionDegreeNormTrace_trace (K := K) (L := L) vK hvK x⟩

end Valuations
end AlgebraicNumberTheory

end
