import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFunctor
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section

namespace BidualityFunctor
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  [HasShift C ℤ] [HasShift B ℤ]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  [D.functor.Additive] [D.functor.CommShift ℤ] [D.reflexive.IsStableUnderShift ℤ]
  [E.functor.Additive] [E.functor.CommShift ℤ] [E.reflexive.IsStableUnderShift ℤ]

/-- Map a weak-duality form using the accepted native map on reflexive forms. -/
def mapWeakForm (F : BidualityFunctor D E) (A : D.Form) : E.Form := by
  let A' := A.toReflexiveForm
  let N : (reflexiveDuality D).Form :=
    { obj := A'.obj, pairing := A'.pairing, symmetric := A'.symmetric }
  let M := F.native.mapForm N
  exact {
    obj := M.obj.obj
    pairing := E.reflexive.ι.mapIso M.pairing
    symmetric := congrArg E.reflexive.ι.map M.symmetric }
end BidualityFunctor

local instance openLinesChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openLinesTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

variable {X U : TestSpace} (L : LocalCategoryData X) (L' : LocalCategoryData U)
  (D : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory L))
  (E : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory L'))
  [D.functor.Additive] [D.functor.CommShift ℤ] [D.reflexive.IsStableUnderShift ℤ]
  [E.functor.Additive] [E.functor.CommShift ℤ] [E.reflexive.IsStableUnderShift ℤ]
  (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
  (R : OpenRestriction X U i hi) (F : BidualityFunctor D E)
  (e : F.functor ⋙ localInclusion L' ≅ localInclusion L ⋙ R.functor)

include e in
/-- A symmetric actual constant line restricts to a symmetric actual constant line. -/
theorem constantLine_of_openRestriction
    (h : ∃ A : D.Form, Nonempty ((localInclusion L).obj A.obj ≅ realConstantComplex X.top)) :
    ∃ A : E.Form, Nonempty ((localInclusion L').obj A.obj ≅ realConstantComplex U.top) := by
  obtain ⟨A, ⟨a⟩⟩ := h
  refine ⟨F.mapWeakForm A, ⟨?_⟩⟩
  exact e.app A.obj ≪≫ R.functor.mapIso a ≪≫
    Submission.Obl.hs304_verdier_sphere_line.restrictionConstantIso i hi R


/-- The literal inclusion of an arbitrary Euclidean open into the whole space. -/
def euclideanOpenToWhole (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) :
    C((TestSpace.euclideanOpen n V).top, (TestSpace.euclideanOpen n ⊤).top) :=
  ⟨Set.inclusion (SetLike.coe_subset_coe.mpr (le_top : V ≤ ⊤)), continuous_inclusion _⟩

theorem euclideanOpenToWhole_isOpenEmbedding (n : ℕ)
    (V : Opens (EuclideanSpace ℝ (Fin n))) :
    Topology.IsOpenEmbedding (euclideanOpenToWhole n V) :=
  Opens.isOpenEmbedding_of_le (le_top : V ≤ ⊤)

/-- A single symmetric constant line on the whole Euclidean space supplies
all the finite-normalization line inputs, including disconnected and empty opens. -/
theorem euclideanConstantLines_of_whole (n : ℕ)
    (B : ∀ V : Opens (EuclideanSpace ℝ (Fin n)), LocalCategoryData (TestSpace.euclideanOpen n V))
    (D : ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
      Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory (B V)))
    [∀ V : Opens (EuclideanSpace ℝ (Fin n)), (D V).functor.Additive]
    [∀ V : Opens (EuclideanSpace ℝ (Fin n)), (D V).functor.CommShift ℤ]
    [∀ V : Opens (EuclideanSpace ℝ (Fin n)), (D V).reflexive.IsStableUnderShift ℤ]
    (R : ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
      OpenRestriction (TestSpace.euclideanOpen n ⊤) (TestSpace.euclideanOpen n V)
        (euclideanOpenToWhole n V) (euclideanOpenToWhole_isOpenEmbedding n V))
    (F : ∀ V : Opens (EuclideanSpace ℝ (Fin n)), BidualityFunctor (D ⊤) (D V))
    (underlying : ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
      (F V).functor ⋙ localInclusion (B V) ≅ localInclusion (B ⊤) ⋙ (R V).functor)
    (h : ∃ A : (D ⊤).Form,
      Nonempty ((localInclusion (B ⊤)).obj A.obj ≅
        realConstantComplex (TestSpace.euclideanOpen n ⊤).top))
    (V : Opens (EuclideanSpace ℝ (Fin n))) :
    ∃ A : (D V).Form, Nonempty ((localInclusion (B V)).obj A.obj ≅
      realConstantComplex (TestSpace.euclideanOpen n V).top) :=
  constantLine_of_openRestriction (B ⊤) (B V) (D ⊤) (D V)
    (euclideanOpenToWhole n V) (euclideanOpenToWhole_isOpenEmbedding n V)
    (R V) (F V) (underlying V) h

end
end Submission.Obl.hs304_local_verdier_theory_exists
