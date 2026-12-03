-- Adapted from: here:o028
import Mathlib
import Submission.Lib.HS304FiniteResolutions.Derived

/-!
# Flat scalar extension of singular homology

The chain and homology comparisons are Mathlib's coproduct-preserving chain
comparison and exact-functor homology comparison. Finite generation is then
preserved by the accepted scalar-extension finiteness theorem.
-/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry.ScalarHomology

open CategoryTheory Limits AlgebraicTopology

set_option backward.isDefEq.respectTransparency false

variable {R S : Type} [CommRing R] [CommRing S]

/-- Extension of scalars preserves the coefficient ring as a rank-one module. -/
def coefficientIso (f : R →+* S) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  letI := f.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

/-- A flat change of rings commutes with actual singular homology. -/
def singularHomologyIso (f : R →+* S) (hf : f.Flat)
    (X : TopCat.{0}) (M : ModuleCat.{0} R) (n : ℕ) :
    (ModuleCat.extendScalars f).obj
      (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj X) ≅
    ((singularHomologyFunctor (ModuleCat.{0} S) n).obj
      ((ModuleCat.extendScalars f).obj M)).obj X := by
  let F := ModuleCat.extendScalars f
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  letI : PreservesColimitsOfSize.{0, 0} F :=
    (ModuleCat.extendRestrictScalarsAdj f).leftAdjoint_preservesColimits
  letI : F.Additive := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  letI : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let K := ((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).obj X
  exact ((K.sc n).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj X))

/-- The ring-coefficient specialization of flat base change. -/
def singularHomologyRingIso (f : R →+* S) (hf : f.Flat)
    (X : TopCat.{0}) (n : ℕ) :
    (ModuleCat.extendScalars f).obj
      (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj X) ≅
    ((singularHomologyFunctor (ModuleCat.{0} S) n).obj (ModuleCat.of S S)).obj X :=
  singularHomologyIso f hf X (ModuleCat.of R R) n ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} S) n).mapIso (coefficientIso f)).app X

/-- Flat extension of scalars carries finite singular homology to finite
singular homology over the new coefficient ring. -/
theorem finite_homology_of_flat [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : f.Flat) (X : TopCat.{0}) (n : ℕ)
    [Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) n).obj
      (ModuleCat.of R R)).obj X)] :
    Module.Finite S (((singularHomologyFunctor (ModuleCat.{0} S) n).obj
      (ModuleCat.of S S)).obj X) := by
  have := Submission.Lib.HS304FiniteResolutions.extendScalars_finite f
    (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj X)
  exact Module.Finite.equiv (singularHomologyRingIso f hf X n).toLinearEquiv

/-- Flat scalar extension preserves vanishing of actual singular homology. -/
theorem isZero_homology_of_flat (f : R →+* S) (hf : f.Flat)
    (X : TopCat.{0}) (n : ℕ)
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj
      (ModuleCat.of R R)).obj X)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} S) n).obj
      (ModuleCat.of S S)).obj X) := by
  let F := ModuleCat.extendScalars f
  letI : F.Additive := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  exact (singularHomologyRingIso f hf X n).isZero_iff.mp (F.map_isZero h)

/-- The coefficient homomorphism from integers to reals is flat. -/
theorem intRealFlat : (Int.castRingHom ℝ).Flat := by
  change (algebraMap ℤ ℝ).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

end Submission.Lib.HS304SimplicialFibreGeometry.ScalarHomology
