/- Vendored source; module import paths mechanically relocated under Submission.Vendor. -/
import Submission.Vendor.ValuedFieldTheory.Valuation.AbsoluteValue.Completion
import Submission.Vendor.ValuedFieldTheory.Valuation.Completion.FiniteLocalization
import Mathlib.Algebra.Algebra.Pi
import Submission.Compat.Completion
set_option synthInstance.maxHeartbeats 200000

set_option autoImplicit false

/-!
# The canonical tensor map to all completions

For every exact extension `w | v`, multiplication in `L_w` gives the map
`K_v ⊗_K L → L_w`.  Taking all components produces the canonical map
which occurs in the tensor-product decomposition over a completion.  This construction is
independent of the factorisation argument later used to prove bijectivity.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

open scoped TensorProduct

/-- The product of the component maps `K_v ⊗_K L → L_w`. -/
noncomputable def completionTensorMap_leftCanonicalHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) :
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    vK.UCompletion ⊗[K] L →ₐ[vK.UCompletion]
      ∀ w : AbsoluteValueExtension vK L, w.1.UCompletion := by
  letI : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  exact AlgHom.pi fun w ↦
    absoluteValueExtension_localizationTensorHom vK w

@[simp]
theorem completionTensorMap_leftCanonicalHom_tmul_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (b : vK.UCompletion) (a : L)
    (w : AbsoluteValueExtension vK L) :
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    completionTensorMap_leftCanonicalHom vK (b ⊗ₜ[K] a) w =
      algebraMap vK.UCompletion w.1.UCompletion b *
        AbsoluteValue.toCompletionAlgHom (K := K) w.1 a := by
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  exact absoluteValueExtension_localizationTensorHom_tmul vK w b a

/-- The canonical `K_v`-algebra map in the chosen tensor-factor order
`L ⊗_K K_v`. -/
noncomputable def completionTensorMap_canonicalHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) :
    letI := Algebra.TensorProduct.rightAlgebra
      (R := K) (A := L) (B := vK.UCompletion)
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    L ⊗[K] vK.UCompletion →ₐ[vK.UCompletion]
      ∀ w : AbsoluteValueExtension vK L, w.1.UCompletion := by
  letI := Algebra.TensorProduct.rightAlgebra
    (R := K) (A := L) (B := vK.UCompletion)
  letI : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let e := Algebra.TensorProduct.comm K L vK.UCompletion
  let h : vK.UCompletion ⊗[K] L →ₐ[vK.UCompletion]
      ∀ w : AbsoluteValueExtension vK L, w.1.UCompletion :=
    completionTensorMap_leftCanonicalHom vK
  exact
    { toRingHom := h.toRingHom.comp e.toRingEquiv.toRingHom
      commutes' := fun b ↦ by
        change h (e (algebraMap vK.UCompletion
          (L ⊗[K] vK.UCompletion) b)) = _
        rw [Algebra.TensorProduct.right_algebraMap_apply,
          Algebra.TensorProduct.comm_tmul]
        exact h.commutes b }

@[simp]
theorem completionTensorMap_canonicalHom_tmul_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (a : L) (b : vK.UCompletion)
    (w : AbsoluteValueExtension vK L) :
    letI := Algebra.TensorProduct.rightAlgebra
      (R := K) (A := L) (B := vK.UCompletion)
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.UCompletion w.1.UCompletion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    completionTensorMap_canonicalHom vK (a ⊗ₜ[K] b) w =
      AbsoluteValue.toCompletionAlgHom (K := K) w.1 a *
        algebraMap vK.UCompletion w.1.UCompletion b := by
  let := Algebra.TensorProduct.rightAlgebra
    (R := K) (A := L) (B := vK.UCompletion)
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.UCompletion w.1.UCompletion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  simp only [completionTensorMap_canonicalHom]
  change completionTensorMap_leftCanonicalHom (L := L) vK
      (Algebra.TensorProduct.comm K L vK.UCompletion (a ⊗ₜ[K] b)) w = _
  rw [Algebra.TensorProduct.comm_tmul,
    completionTensorMap_leftCanonicalHom_tmul_apply, mul_comm]

end Valuations
end AlgebraicNumberTheory

end
