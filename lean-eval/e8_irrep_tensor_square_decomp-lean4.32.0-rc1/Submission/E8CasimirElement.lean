import Submission.E8Freudenthal
import Submission.AmbientDominant
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic

namespace Submission.E8CasimirElement

open LieAlgebra LieModule RootPairing
open Submission.E8Complex Submission.E8HighestWeight Submission.E8Killing
open Submission.E8Freudenthal Submission.E8FreudenthalScratch
open Submission.TensorCasimir
open scoped TensorProduct

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Contract the first tensor factor with a bilinear form. -/
def tensorToEnd (C : LinearMap.BilinForm K V) : V ⊗[K] V →ₗ[K] Module.End K V :=
  (dualTensorHom K V V).comp
    (TensorProduct.map C (LinearMap.id : V →ₗ[K] V))

@[simp]
theorem tensorToEnd_tmul (C : LinearMap.BilinForm K V) (x y z : V) :
    tensorToEnd C (x ⊗ₜ[K] y) z = C x z • y := by
  rfl

theorem tensorToEnd_injective (C : LinearMap.BilinForm K V)
    [Module.Free K V] [Module.Finite K V]
    (hC : C.Nondegenerate) : Function.Injective (tensorToEnd C) := by
  intro x y hxy
  refine TensorProduct.map_injective_of_flat_flat C
    (LinearMap.id : V →ₗ[K] V)
      (LinearMap.ker_eq_bot.mp hC.ker_eq_bot) Function.injective_id ?_
  exact (dualTensorHomEquiv K V V).injective hxy

theorem tensorToEnd_element {K V : Type*} [Field K] [LieRing V]
    [LieAlgebra K V] [Module.Free K V] [Module.Finite K V]
    (C : LinearMap.BilinForm K V)
    (hC : C.Nondegenerate) (hCsymm : C.IsSymm) :
    tensorToEnd C (element (K := K) (L := V) C hC) = LinearMap.id := by
  let b := Module.Free.chooseBasis K V
  let d := C.dualBasis hC b
  apply LinearMap.ext
  intro x
  simp only [tensorToEnd, element, map_sum, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.sum_apply, dualTensorHom_apply,
    LinearMap.comp_apply]
  change (∑ i, C (b i) x • d i) = x
  calc
    (∑ i, C (b i) x • d i) = ∑ i, d.repr x i • d i := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [show d.repr x i = C x (b i) by
        exact C.dualBasis_repr_apply hC b x i]
      exact hCsymm.eq _ _
    _ = x := d.sum_repr x

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

local notation "B" => killingForm ℂ L

noncomputable def cartanTensor : L ⊗[ℂ] L :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    (Submission.AmbientDominant.inverseCartan i j : ℂ) •
      ((E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L) ⊗ₜ[ℂ]
        (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv j) : L))

noncomputable def rootTensor : L ⊗[ℂ] L :=
  ∑ a : E8RootSystem.Index,
    (chosenRootTriple a).e ⊗ₜ[ℂ] (chosenRootTriple a).f

noncomputable def scaledCasimirTensor : L ⊗[ℂ] L :=
  cartanTensor + rootTensor

end

end Submission.E8CasimirElement
