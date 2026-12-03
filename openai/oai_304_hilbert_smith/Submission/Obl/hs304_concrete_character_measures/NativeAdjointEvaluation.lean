import Submission.Obl.hs304_concrete_character_measures.NativeCohomologyEvaluation
import Submission.Obl.hs304_concrete_character_measures.HermitianForms
import Submission.Obl.hs304_concrete_character_measures.NilKernelStar
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance nativeAdjointDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeAdjointLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) (X : TestSpace)

local instance nativeAdjointAdditive :
    (parentDuality (T.localTheory.duality X)).functor.Additive :=
  (T.localTheory.duality X).additive

local instance nativeAdjointStar (A : (T.localTheory.duality X).Form) :
    StarRing (End A.obj) :=
  hermitianFormAdjointStarRing (parentDuality (T.localTheory.duality X))
    (parentForm (T.localTheory.duality X) A)

/-- The native endomorphism quotient that kills cohomology errors and
their actual pairing adjoints. -/
abbrev nativeAdjointEvaluationRing (A : (T.localTheory.duality X).Form) :=
  (NilKernelStar.symmetrizedKernel (nativeCohomologyEndEvaluation T X A.obj)).ringCon.Quotient

def nativeAdjointEvaluation (A : (T.localTheory.duality X).Form) :
    End A.obj →+* nativeAdjointEvaluationRing T X A :=
  NilKernelStar.quotientMap (nativeCohomologyEndEvaluation T X A.obj)

/-- The enlarged kernel remains pointwise nil on every actual native object. -/
theorem nativeAdjointEvaluation_nil_kernel (A : (T.localTheory.duality X).Form) :
    ∀ f : End A.obj, nativeAdjointEvaluation T X A f = 0 → IsNilpotent f :=
  NilKernelStar.quotientMap_nilpotent_ker (nativeCohomologyEndEvaluation T X A.obj)
    (nativeCohomologyEndEvaluation_nil_kernel T X A.obj)

/-- Every actual cohomology equality is retained by the adjoint-stable quotient. -/
theorem nativeAdjointEvaluation_eq_of_cohomology (A : (T.localTheory.duality X).Form)
    {e q : End A.obj}
    (h : nativeCohomologyEndEvaluation T X A.obj e =
      nativeCohomologyEndEvaluation T X A.obj q) :
    nativeAdjointEvaluation T X A e = nativeAdjointEvaluation T X A q :=
  NilKernelStar.quotientMap_eq_of_evaluation _ h

/-- A native self-adjoint approximation on all cohomology supplies the
evaluated adjoint identity for weak-projector correction. -/
theorem nativeAdjointEvaluation_selfAdjoint_of_approx
    (A : (T.localTheory.duality X).Form) {e q : End A.obj}
    (hq : (parentForm (T.localTheory.duality X) A).SelfAdjoint q)
    (heq : nativeCohomologyEndEvaluation T X A.obj e =
      nativeCohomologyEndEvaluation T X A.obj q) :
    nativeAdjointEvaluation T X A
        ((parentForm (T.localTheory.duality X) A).adjoint e) =
      nativeAdjointEvaluation T X A e := by
  exact NilKernelStar.quotientMap_selfAdjoint_of_approx _
    (((parentForm (T.localTheory.duality X) A).selfAdjoint_iff q).mp hq) heq

/-- The same approximation makes the literal native adjoint defect nilpotent. -/
theorem nativeAdjoint_defect_nilpotent_of_approx
    (A : (T.localTheory.duality X).Form) {e q : End A.obj}
    (hq : (parentForm (T.localTheory.duality X) A).SelfAdjoint q)
    (heq : nativeCohomologyEndEvaluation T X A.obj e =
      nativeCohomologyEndEvaluation T X A.obj q) :
    IsNilpotent (e - (End.of ((parentForm (T.localTheory.duality X) A).adjoint e) :
      End A.obj)) := by
  exact NilKernelStar.adjoint_defect_nilpotent_of_approx _
    (nativeCohomologyEndEvaluation_nil_kernel T X A.obj)
    (((parentForm (T.localTheory.duality X) A).selfAdjoint_iff q).mp hq) heq

end
end Submission.Obl.hs304_concrete_character_measures
