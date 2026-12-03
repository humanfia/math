import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveExact

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : Biduality C) [D.functor.Additive] [D.functor.CommShift ℤ]
    [D.functor.IsTriangulated]

/-- The actual canonical evaluation's invertibility locus is triangulated. -/
theorem biduality_reflexive_isTriangulated
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) : D.reflexive.IsTriangulated := by
  letI := rightOpShiftData D.functor
  letI := hD
  letI : D.functor.rightOp.IsTriangulated := by
    change (opOp C ⋙ D.functor.op).IsTriangulated
    infer_instance
  change (isoLocus D.evaluation).IsTriangulated
  exact isoLocus_triangulated D.evaluation

/-- Source exactness and the original evaluation's shift equation supply the
triangulated reflexive locus and both native exactness fields together. -/
theorem reflexiveDuality_isExact_of_evaluation_commShift
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) :
    letI := biduality_reflexive_isTriangulated D hD
    (reflexiveDuality D).IsExact := by
  letI := biduality_reflexive_isTriangulated D hD
  exact reflexiveDuality_isExact D hD

end
end Submission.Obl.hs304_local_verdier_theory_exists
