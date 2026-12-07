import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.BidualEvaluationReflection
import Mathlib.CategoryTheory.ObjectProperty.Shift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [HasShift C ℤ]
    (D : Biduality C) [D.functor.CommShift ℤ]
    (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    (hP : ∀ X : P.FullSubcategory, P (D.obj X.obj))

/-- The restricted operation inherits shifts through the literal full inclusion. -/
abbrev restrictedBidualFunctorCommShift : (restrictedBidualFunctor D P hP).CommShift ℤ :=
  ObjectProperty.commShiftLift P (P.ι.op ⋙ D.functor) _

/-- Restriction to a dual-stable shifted class preserves the original evaluation's
shift equation even before evaluation becomes invertible. -/
theorem restrictedBiduality_evaluation_commShift
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) :
    letI : (restrictedBiduality D P hP).functor.CommShift ℤ :=
      restrictedBidualFunctorCommShift D P hP
    letI := rightOpShiftData (restrictedBiduality D P hP).functor
    NatTrans.CommShift (restrictedBiduality D P hP).evaluation ℤ := by
  letI : (restrictedBiduality D P hP).functor.CommShift ℤ :=
    restrictedBidualFunctorCommShift D P hP
  let e : (restrictedBiduality D P hP).functor ⋙ P.ι ≅ P.ι.op ⋙ D.functor :=
    P.liftCompιIso (P.ι.op ⋙ D.functor) _
  letI : NatTrans.CommShift e.hom ℤ :=
    ObjectProperty.commShift_liftCompιIso_hom P (P.ι.op ⋙ D.functor) _
  apply bidualEvaluation_commShift_of_comparison (restrictedBiduality D P hP) D P.ι e hD
  intro X
  change D.evaluation.app X.obj ≫ 𝟙 _ =
    D.evaluation.app X.obj ≫ D.functor.map (𝟙 _)
  simp

end
end Submission.Obl.hs304_local_verdier_theory_exists
