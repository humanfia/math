-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304FiniteCoefficientForms.FiniteGenerator
import Submission.Lib.HS304SheafWitt.Orientation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

def coefficientBasisInclusion (V : FGModuleCat.{0} ℝ) (a : Fin (Module.finrank ℝ V)) :
    realLine ⟶ V :=
  FGModuleCat.ofHom ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Module.finBasis ℝ V a))

def coefficientBasisProjection (V : FGModuleCat.{0} ℝ) (a : Fin (Module.finrank ℝ V)) :
    V ⟶ realLine :=
  FGModuleCat.ofHom ((Module.finBasis ℝ V).coord a)

theorem coefficientBasis_resolution (V : FGModuleCat.{0} ℝ) :
    ∑ a, coefficientBasisProjection V a ≫ coefficientBasisInclusion V a = 𝟙 V := by
  apply FGModuleCat.hom_ext
  change ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).map
    (∑ a, coefficientBasisProjection V a ≫ coefficientBasisInclusion V a)).hom = LinearMap.id
  rw [CategoryTheory.Functor.map_sum, ModuleCat.hom_sum]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change (∑ a, (Module.finBasis ℝ V).repr x a • Module.finBasis ℝ V a) = x
  exact (Module.finBasis ℝ V).sum_repr x

variable {B : Type*} [Category* B] [Preadditive B]

/-- An additive functor from finite real modules is full as soon as it is
full on the endomorphisms of the actual real line. -/
theorem coefficientFunctor_full_of_line (F : FGModuleCat.{0} ℝ ⥤ B) [F.Additive]
    (h : Function.Surjective (F.map (X := realLine) (Y := realLine))) : F.Full := by
  constructor
  intro V W f
  exact finiteGenerator_map_surjective
    (coefficientBasisInclusion V) (coefficientBasisProjection V)
    (coefficientBasisInclusion W) (coefficientBasisProjection W)
    (coefficientBasis_resolution V) (coefficientBasis_resolution W) F h f

/-- The same finite basis resolutions detect faithfulness on all finite
real modules from faithfulness on the real line. -/
theorem coefficientFunctor_faithful_of_line (F : FGModuleCat.{0} ℝ ⥤ B)
    (h : Function.Injective (F.map (X := realLine) (Y := realLine))) : F.Faithful := by
  constructor
  intro V W f g hfg
  exact finiteGenerator_map_injective
    (coefficientBasisInclusion V) (coefficientBasisProjection V)
    (coefficientBasisInclusion W) (coefficientBasisProjection W)
    (coefficientBasis_resolution V) (coefficientBasis_resolution W) F h hfg

end
end Submission.Lib.HS304FiniteCoefficientForms
