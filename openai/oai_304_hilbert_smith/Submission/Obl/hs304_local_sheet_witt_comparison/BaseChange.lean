import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304WittBridge
import Submission.Obl.hs304_compactification_image_descent.Calculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Obl.hs304_compactification_image_descent

noncomputable section

local instance baseChangeInst1 (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance baseChangeInst2 {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- A comparison of the specified duality functors induces an actual isometry. -/
def compatibleFormIsometry
    {C E : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [Category* E] [Preadditive E] [HasShift E ℤ]
    {D : Duality C} {D' : Duality E} {F H : DualityFunctor D D'}
    (h : Compat F H) (A : D.Form) : (F.mapForm A).Isometry (H.mapForm A) := by
  let e := Classical.choice h
  exact Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedIsometry D'
    ((Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentFunctor F).isometryOfNatIso
      (Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentFunctor H) e.iso e.coherent
      (Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm D A))

/-- Inclusion followed by restriction, with the actual specified pairings. -/
def chartRestriction {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    DualityFunctor (T.duality X) (T.localTheory.duality U) :=
  (T.inclusionDuality X).toDualityFunctor.comp
    (T.localTheory.restrict X U i hi).toDualityFunctor

/-- Proper/open base change for the actual compact-source orientation functor.
The conclusion retains the duality comparison, not just an object isomorphism. -/
theorem chart_push_baseChange {j : ℕ} (T : Geometry j)
    (X Y V U : TestSpace) (f : C(X.top, Y.top)) (q : C(V.top, U.top))
    (a : C(V.top, X.top)) (i : C(U.top, Y.top))
    (hf : IsProperMap f) (hq : IsProperMap q)
    (ha : Topology.IsOpenEmbedding a) (hi : Topology.IsOpenEmbedding i)
    (h : IsPullback (TopCat.ofHom a) (TopCat.ofHom q)
      (TopCat.ofHom f) (TopCat.ofHom i)) :
    Compat ((T.push X Y f).comp (chartRestriction T Y U i hi))
      ((chartRestriction T X V a ha).comp
        (T.localTheory.proper V U q hq).toDualityFunctor) := by
  let I := (T.inclusionDuality X).toDualityFunctor
  let J := (T.inclusionDuality Y).toDualityFunctor
  let R := (T.localTheory.restrict Y U i hi).toDualityFunctor
  let P := (T.localTheory.proper X Y f hf).toDualityFunctor
  let S := (T.localTheory.restrict X V a ha).toDualityFunctor
  let Q := (T.localTheory.proper V U q hq).toDualityFunctor
  exact (Compat.assoc_symm (T.push X Y f) J R).trans
    ((Compat.whiskerRight (T.inclusionProper X Y f hf) R).trans
      ((Compat.assoc I P R).trans
        ((Compat.whiskerLeft I
          (T.localTheory.properOpenBaseChange X Y V U f q a i hf hq ha hi h)).trans
          (Compat.assoc_symm I S Q))))

/-- The preceding compatible comparison is an isometry of the actual forms. -/
def chart_push_baseChange_isometry {j : ℕ} (T : Geometry j)
    (X Y V U : TestSpace) (f : C(X.top, Y.top)) (q : C(V.top, U.top))
    (a : C(V.top, X.top)) (i : C(U.top, Y.top))
    (hf : IsProperMap f) (hq : IsProperMap q)
    (ha : Topology.IsOpenEmbedding a) (hi : Topology.IsOpenEmbedding i)
    (h : IsPullback (TopCat.ofHom a) (TopCat.ofHom q)
      (TopCat.ofHom f) (TopCat.ofHom i)) (A : (T.duality X).Form) :
    (((T.push X Y f).comp (chartRestriction T Y U i hi)).mapForm A).Isometry
      (((chartRestriction T X V a ha).comp
        (T.localTheory.proper V U q hq).toDualityFunctor).mapForm A) := by
  exact compatibleFormIsometry
    (chart_push_baseChange T X Y V U f q a i hf hq ha hi h) A

end

end Submission.Obl.hs304_local_sheet_witt_comparison
