import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.Support
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.ExactLocalization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304CategoricalForms.Duality

noncomputable section

section General

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (D : Duality C) (hD : D.IsExact) (P : ObjectProperty C) [P.IsTriangulated]
  (hP : ∀ A : C, P A → P (D.obj A))

include hD hP

private theorem denominator_dual {A B : C} (f : A ⟶ B) (hf : P.trW f) :
    P.trW ((parentDuality D).map f) := trW_dual D hD P hP f hf

/-- The native duality on the literal Verdier localization. -/
def localizedDuality : Duality P.trW.Localization where
  functor := (CategoricalLocalization.duality (parentDuality D) P.trW
    (denominator_dual D hD P hP)).functor
  bidual := (CategoricalLocalization.duality (parentDuality D) P.trW
    (denominator_dual D hD P hP)).bidual
  coherence := (CategoricalLocalization.duality (parentDuality D) P.trW
    (denominator_dual D hD P hP)).coherence
  additive := CategoricalLocalization.functor_additive (parentDuality D) P.trW
    (denominator_dual D hD P hP)
  commShift := CategoricalLocalization.commShift (parentDuality D) P.trW
    (denominator_dual D hD P hP)

/-- The actual Verdier projection, with its full exact duality comparison. -/
def localizedProjection : ExactDualityFunctor D (localizedDuality D hD P hP) where
  functor := P.trW.Q
  comparison := CategoricalLocalization.projectionComparison (parentDuality D) P.trW
    (denominator_dual D hD P hP)
  coherent := (CategoricalLocalization.projection (parentDuality D) P.trW
    (denominator_dual D hD P hP)).coherent
  additive := inferInstance
  commShift := inferInstance
  distinguished S hS := P.trW.Q.map_distinguished S hS
  comparisonShift := CategoricalLocalization.projectionComparison_commShift
    (parentDuality D) P.trW (denominator_dual D hD P hP)

/-- The native exactness predicate, including the bidual square, holds on the quotient. -/
theorem localizedDuality_exact : (localizedDuality D hD P hP).IsExact := by
  letI : (parentDuality D).Exact := parentDuality_exact D hD
  let E := CategoricalLocalization.duality (parentDuality D) P.trW
    (denominator_dual D hD P hP)
  letI : E.functor.CommShift ℤ := CategoricalLocalization.commShift
    (parentDuality D) P.trW (denominator_dual D hD P hP)
  letI : E.Exact := CategoricalLocalization.duality_exact (parentDuality D) P.trW
    (denominator_dual D hD P hP)
  constructor
  · intro S hS
    exact E.dualTriangle_distinguished S hS
  · intro S
    exact Submission.Lib.HS304CategoricalForms.Duality.Exact.bidual S

end General

section Geometry

open Submission.Lib.HS304SphereWittInputs

local instance quotientDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance quotientTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The genuine open-support quotient required by Witt localization exists,
on exactly Mathlib's literal localization carrier and projection. -/
theorem openSupport_exact_duality_quotient {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    [(openSupport X U i).IsTriangulated] :
    ∃ E : Duality (openSupport X U i).trW.Localization,
      E.IsExact ∧ ∃ F : ExactDualityFunctor (T.duality X) E,
        F.functor = (openSupport X U i).trW.Q := by
  exact ⟨localizedDuality (T.duality X) (T.exact X) (openSupport X U i)
      (openSupport_dual T X U i hi),
    localizedDuality_exact (T.duality X) (T.exact X) (openSupport X U i)
      (openSupport_dual T X U i hi),
    localizedProjection (T.duality X) (T.exact X) (openSupport X U i)
      (openSupport_dual T X U i hi), rfl⟩

end Geometry

end
end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation
