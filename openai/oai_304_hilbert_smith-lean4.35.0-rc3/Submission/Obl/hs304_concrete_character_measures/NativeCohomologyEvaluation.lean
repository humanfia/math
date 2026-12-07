import Submission.Obl.hs304_concrete_character_measures.CohomologyEvaluation
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance nativeEvaluationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeEvaluationLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Evaluation on every ACTUAL cohomology sheaf of a native local object. -/
def nativeCohomologyEndEvaluation {j : ℕ} (T : Geometry j) (X : TestSpace)
    (A : LocalCategory (T.localData X)) :
    End A →+* ∀ q : ℤ, End (cohomologySheaf X.top A.obj q) :=
  (cohomologyEndEvaluation A.obj).comp
    (additiveEndRingHom (localInclusion (T.localData X)) A)

/-- Geometry's existing objectwise boundedness makes the kernel of this
literal native all-cohomology evaluation pointwise nil. -/
theorem nativeCohomologyEndEvaluation_nil_kernel {j : ℕ} (T : Geometry j) (X : TestSpace)
    (A : LocalCategory (T.localData X)) :
    ∀ f : End A, nativeCohomologyEndEvaluation T X A f = 0 → IsNilpotent f := by
  intro f hf
  let I := localInclusion (T.localData X)
  obtain ⟨a, b, hA⟩ := (T.localData X).bounded A
  change cohomologyEndEvaluation A.obj ((additiveEndRingHom I A) f) = 0 at hf
  have hn := cohomologyEndEvaluation_nil_kernel A.obj a b hA _ hf
  exact functor_reflects_nilpotence I A f hn

/-- Evaluation is pinned to each actual cohomology functor, with no
replacement realization or independent action on cohomology. -/
theorem nativeCohomologyEndEvaluation_apply {j : ℕ} (T : Geometry j) (X : TestSpace)
    (A : LocalCategory (T.localData X)) (f : End A) (q : ℤ) :
    nativeCohomologyEndEvaluation T X A f q =
      End.of ((DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map
        ((localInclusion (T.localData X)).map f)) := rfl

end
end Submission.Obl.hs304_concrete_character_measures
