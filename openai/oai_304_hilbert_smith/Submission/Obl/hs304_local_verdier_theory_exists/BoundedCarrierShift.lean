import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrier
import Submission.Obl.hs304_local_verdier_theory_exists.BidualEvaluationReflection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
noncomputable section

-- Canonical specialization of our iso-locus theorem, following the same-tree
-- x0621/o168 ReflexiveTriangulated.lean canonical right-opposite calculation.
theorem reflexiveTriangulated_of_commShift
    {A : Type*} [Category* A] [Preadditive A] [HasShift A ℤ]
    [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
    (D : Submission.Lib.HS304CategoricalForms.Biduality A)
    [D.functor.Additive] [D.functor.CommShift ℤ] [D.functor.IsTriangulated]
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) : D.reflexive.IsTriangulated := by
  letI := rightOpShiftData D.functor
  letI : D.functor.rightOp.IsTriangulated := by
    change (opOp A ⋙ D.functor.op).IsTriangulated
    infer_instance
  letI := hD
  exact isoLocus_triangulated D.evaluation

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
  (D : Submission.Lib.HS304CategoricalForms.Biduality (BoundedFullCarrier C))
  [D.functor.Additive] [D.functor.CommShift ℤ]

/-- The SAME full-derived evaluation is shift-compatible on the bounded-plus
carrier; the identity dual comparison detects that precise equation. -/
theorem boundedPlusBiduality_evaluation_commShift
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ) :
    letI := boundedPlusBidualityCommShift C D
    letI := rightOpShiftData (boundedPlusBiduality C D).functor
    NatTrans.CommShift (boundedPlusBiduality C D).evaluation ℤ := by
  letI := boundedPlusToFullCommShift C
  letI := boundedPlusBidualityCommShift C D
  letI : (boundedPlusToFull C).Faithful := (boundedPlusToFullFullyFaithful C).faithful
  letI : NatTrans.CommShift (boundedPlusBidualityComparison C D).hom ℤ :=
    boundedPlusBidualityComparison_commShift C D
  exact bidualEvaluation_commShift_of_comparison (boundedPlusBiduality C D) D
    (boundedPlusToFull C) (boundedPlusBidualityComparison C D) hD
    (boundedPlusBidualityFunctor C D).coherent

end
end Submission.Obl.hs304_local_verdier_theory_exists
