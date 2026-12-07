import Submission.E8CasimirIdentity

namespace Submission.E8CasimirAction

open LieAlgebra LieModule
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8CasimirElement
open Submission.E8CasimirIdentity Submission.TensorCasimir
open scoped TensorProduct

noncomputable section

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule L M] [LieModule ℂ L M]

def tensorActionAt (m : M) : L ⊗[ℂ] L →ₗ[ℂ] M :=
  TensorProduct.lift (doubleActionAt (K := ℂ) (L := L) m)

@[simp]
theorem tensorActionAt_tmul (m : M) (x y : L) :
    tensorActionAt m (x ⊗ₜ[ℂ] y) = ⁅x, ⁅y, m⁆⁆ := by
  rfl

theorem tensorActionAt_element (m : M) :
    tensorActionAt m
        (element B (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L)) =
      casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) m := by
  simp [tensorActionAt, element, casimir]

theorem scaledCasimir_action (m : M) :
    (60 : ℂ) • casimir (M := M) B
        (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) m =
      (∑ i : Fin 8, ∑ j : Fin 8,
          (Submission.AmbientDominant.inverseCartan i j : ℂ) •
            ⁅(E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv i) : L),
              ⁅(E8HighestWeight.e8Basis.h'
                  (E8Complex.simpleEquiv j) : L), m⁆⁆) +
        ∑ a : E8RootSystem.Index,
          ⁅(chosenRootTriple a).e, ⁅(chosenRootTriple a).f, m⁆⁆ := by
  have h := congrArg (tensorActionAt m) scaledCasimirTensor_eq
  rw [map_smul, tensorActionAt_element] at h
  rw [scaledCasimirTensor, cartanTensor, rootTensor] at h
  simp only [map_add, map_sum, map_smul, tensorActionAt_tmul] at h
  exact h.symm

end

end Submission.E8CasimirAction
