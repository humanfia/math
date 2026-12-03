import Submission.Obl.hs304_sheet_projector_conjugacy.SheetSourceInterface
import Submission.Obl.hs304_sheet_projector_conjugacy.LocalAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheetGeometry

noncomputable section

local instance sheetSourceAssemblyDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sheetSourceAssemblyCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sheetSourceAssemblyLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    (S : SpectralData T C (TestSpace.sphere (2 * j + 3)) h)
    {n : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ n))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (heq : ∀ (b : PadicInt p) (w : C.W), C.orbitMap (OnePoint.some w) ∈ V →
      β (C.action.vadd b w) = β w + PadicInt.toZModPow n b)
    (χ : AddChar (ZMod (p ^ n)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ n))

include heq

/-- Canonical source transport, local cutoff independence and the checked
simultaneous correction give the complete isometry/projector conclusion. -/
theorem sheetConjugacy_atTest_of_source_transport
    (e : sheetTargetFunctor T C h ≅ sheetSourceFunctor T C h)
    (hu : (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom =
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          (sourceSheetPhase C h ht hinfty β hβ χ a)).hom ≫ e.inv.app (spherePlane T).obj) :
    let A := elementaryForm
      (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))
      (spectralForm T C (TestSpace.sphere (2 * j + 3)) h)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E := by
  apply sheetConjugacy_atTest_of_locally_preserves T C (TestSpace.sphere (2 * j + 3)) h
    S ht hinfty β hβ heq χ a
  exact sheetLocallyPreserves_of_source_transport T C h ht hinfty β hβ χ a e hu

/-- It suffices to prove one literal ambient natural source square; all
remaining native isometry and projector work is handled here. -/
theorem sheetConjugacy_atTest_of_ambient_source_square
    (e : sheetTargetFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≅
      sheetSourceFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))))
    (hsquare :
      (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
          (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom ≫
        e.hom.app (spherePlane T).obj = e.hom.app (spherePlane T).obj ≫
          (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
            ((sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
              (sourceSheetPhase C h ht hinfty β hβ χ a)).hom)) :
    let A := elementaryForm
      (T.localTheory.duality (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))
      (spectralForm T C (TestSpace.sphere (2 * j + 3)) h)
    ∃ f : A.Isometry A, ∀ E : Set (CommGroup.primaryComponent Circle p),
      S.projectors.projector ((fun z => χ a * z) '' E) ≫ f.iso.hom =
        f.iso.hom ≫ S.projectors.projector E := by
  apply sheetConjugacy_atTest_of_source_transport T C h S ht hinfty β hβ heq χ a
    (sheetComparisonOfAmbient T C h e)
  exact sheetSourceConjugation_of_ambient_square T C h ht hinfty β hβ χ a e hsquare

end
end Submission.Obl.hs304_sheet_projector_conjugacy
