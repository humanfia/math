import Submission.Obl.hs304_sheet_projector_conjugacy.CompatibleTransport
import Submission.Obl.hs304_sheet_projector_conjugacy.SourceCutoff

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt Submission.Lib.HS304SheetGeometry

noncomputable section

local instance compatibleComparisonDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance compatibleComparisonCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance compatibleComparisonLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) (X V : TestSpace)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    (f : C((TestSpace.sphere (2 * j + 3)).top, X.top))
    (g : C((openSpace (TestSpace.sphere (2 * j + 3)) U).top, V.top))
    (k : C(V.top, X.top)) (hf : IsProperMap f) (hg : IsProperMap g)
    (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom (sourceInclusion U))
      (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k))

/-- The natural comparison underlying the actual compatible proper/open
form isometry, on every global core object. -/
def compatibleSourcePushIso :
    (T.push (TestSpace.sphere (2 * j + 3)) X f).functor ⋙
      (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X V k hk).functor ≅
    sourceNativeRestriction T U ⋙
      (T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).functor :=
  isoWhiskerRight
      (Classical.choice (T.inclusionProper (TestSpace.sphere (2 * j + 3)) X f hf)).iso
      (T.localTheory.restrict X V k hk).functor ≪≫
    isoWhiskerLeft (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor
      (Classical.choice (T.localTheory.properOpenBaseChange
        (TestSpace.sphere (2 * j + 3)) X (openSpace (TestSpace.sphere (2 * j + 3)) U) V
        f g (sourceInclusion U) k hf hg (sourceInclusion_open U) hk sq)).iso

/-- The compatible comparison used on forms is exactly the component of
the same natural isomorphism. -/
theorem compatibleSourcePushIso_form :
    (sourceToRestrictedPushFormIsometry T X V U f g k hf hg hk sq).iso =
      (compatibleSourcePushIso T X V U f g k hf hg hk sq).app (spherePlane T).obj := by
  apply Iso.ext
  change (T.localTheory.restrict X V k hk).functor.map
      (𝟙 _ ≫
        ((Classical.choice (T.inclusionProper (TestSpace.sphere (2 * j + 3)) X f hf)).iso.hom.app
          (spherePlane T).obj ≫ 𝟙 _)) ≫
      (𝟙 _ ≫ ((Classical.choice (T.localTheory.properOpenBaseChange
        (TestSpace.sphere (2 * j + 3)) X (openSpace (TestSpace.sphere (2 * j + 3)) U) V
        f g (sourceInclusion U) k hf hg (sourceInclusion_open U) hk sq)).iso.hom.app
          ((T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor.obj (spherePlane T).obj) ≫
        𝟙 _)) = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The actual pushed source isometry uses this compatible natural
comparison to conjugate the specified literal source phase. -/
theorem pushedSourceCircleIsometry_hom [IsIso (planeCoefficientMap T)]
    (u : LocallyConstant U Circle) :
    (pushedSourceCircleIsometry T X V U f g k hf hg hk sq u).iso.hom =
      (compatibleSourcePushIso T X V U f g k hf hg hk sq).hom.app (spherePlane T).obj ≫
        (T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).functor.map
          (sourceCircleIso T U u).hom ≫
        (compatibleSourcePushIso T X V U f g k hf hg hk sq).inv.app (spherePlane T).obj := by
  change (sourceToRestrictedPushFormIsometry T X V U f g k hf hg hk sq).iso.hom ≫
      ((T.localTheory.proper (openSpace (TestSpace.sphere (2 * j + 3)) U) V g hg).functor.map
        (sourceCircleIso T U u).hom ≫
        (sourceToRestrictedPushFormIsometry T X V U f g k hf hg hk sq).iso.inv) = _
  rw [compatibleSourcePushIso_form]
  rfl

end
end Submission.Obl.hs304_sheet_projector_conjugacy
