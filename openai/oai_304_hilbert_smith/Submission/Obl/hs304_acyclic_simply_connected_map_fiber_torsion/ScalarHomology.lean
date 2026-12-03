import Mathlib
import Submission.Obl.hs304_rational_homology_flat_comparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

/-- A group whose rational tensor product vanishes is torsion. -/
theorem finite_add_order_of_rational_tensor_subsingleton
    {M : Type} [AddCommGroup M] [Module ℤ M]
    (h : Subsingleton (ℚ ⊗[ℤ] M)) (m : M) : IsOfFinAddOrder m := by
  have ht : TensorProduct.mk ℤ ℚ M 1 m = 0 := h.elim _ _
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1)).mp ht
  apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
  refine ⟨s, by simp, ?_⟩
  exact (int_smul_eq_zsmul (inferInstance : Module ℤ M) (s : ℤ) m).symm.trans hs

open Submission.Obl.hs304_rational_homology_flat_comparison

local instance : rationalize.IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).isLeftAdjoint

local instance : PreservesFiniteLimits rationalize := by
  apply ModuleCat.preservesFiniteLimits_extendScalars_of_flat
  change (algebraMap ℤ ℚ).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)

local instance : rationalize.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The flat coefficient comparison on the homology object of a space. -/
def rationalHomologyIso (X : Type) [TopologicalSpace X] (n : ℕ) :
    rationalize.obj
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) ≅
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) n).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) := by
  let K := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)
  exact ((ShortComplex.homologyFunctorIso rationalize).app
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
        (ComplexShape.down ℕ) n).obj K)).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
      (rationalChainIso.app (TopCat.toSSet.obj (TopCat.of X)))

/-- Vanishing rational singular homology forces integral homology classes
to have finite additive order. -/
theorem integral_homology_finite_add_order
    (X : Type) [TopologicalSpace X] (n : ℕ)
    (h : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) n).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)))
    (a : (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) : IsOfFinAddOrder a := by
  let e := (rationalHomologyIso X n).toLinearEquiv
  have h' : Subsingleton (rationalize.obj
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :=
    ⟨fun a b => e.injective (h.elim _ _)⟩
  exact finite_add_order_of_rational_tensor_subsingleton h' a

end
end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
