import Submission.Obl.hs304_rational_homology_flat_comparison
import Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz.Localization

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz

open CategoryTheory Limits
open scoped TensorProduct
open Submission.Obl.hs304_rational_homology_flat_comparison

attribute [local instance] instIsLeftAdjointModuleCatIntRatRationalize
attribute [local instance] instPreservesFiniteLimitsModuleCatIntRatRationalize
attribute [local instance] instAdditiveModuleCatIntRatRationalize

abbrev IntegralHomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
    (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))

abbrev RationalHomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
    (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))

/-- Flat change of singular-homology coefficients from the integers to the rationals. -/
def rationalHomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (ℚ ⊗[ℤ] IntegralHomology X n) ≃ₗ[ℚ] RationalHomology X n := by
  let K := (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.toSSet.obj (TopCat.of X)))
  exact ((ShortComplex.mapHomologyIso (K.sc n) rationalize).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
      (rationalChainIso.app (TopCat.toSSet.obj (TopCat.of X)))).toLinearEquiv

/-- Rational homology vanishes exactly when each integral homology class has finite order. -/
theorem rationalHomology_subsingleton_iff (X : Type) [TopologicalSpace X] (n : ℕ) :
    Subsingleton (RationalHomology X n) ↔
      ∀ a : IntegralHomology X n, IsOfFinAddOrder a := by
  rw [← rationalization_subsingleton_iff]
  constructor
  · intro h
    let := h
    exact (rationalHomologyEquiv X n).injective.subsingleton
  · intro h
    let := h
    exact (rationalHomologyEquiv X n).symm.injective.subsingleton

end Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz
