import Submission.Obl.hs304_sheet_projector_conjugacy.SourceSquare

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheetGeometry

noncomputable section

local instance sheetSourceInterfaceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sheetSourceInterfaceCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sheetSourceInterfaceLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))

/-- The exact functor whose value on the sphere plane is the spectral form. -/
def sheetTargetFunctor :=
  (T.push (TestSpace.sphere (2 * j + 3)) (TestSpace.sphere (2 * j + 3))
    (C.testMap (TestSpace.sphere (2 * j + 3)) h)).functor ⋙
  (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor ⋙
  (T.localTheory.restrict (TestSpace.sphere (2 * j + 3))
    (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))
    (punctureInclusion (TestSpace.sphere (2 * j + 3)) (h C.infinity))
    (punctureInclusion_open (TestSpace.sphere (2 * j + 3)) (h C.infinity))).functor

/-- Proper push from the actual source preimage of the puncture. -/
def sheetProperFunctor :=
  (T.localTheory.proper
    (openSpace (TestSpace.sphere (2 * j + 3)) (sourceOpen C h))
    (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))
    (sheetSourceProjection C h) (sheetSourceProjection_proper C h)).functor

def sheetSourceFunctor := sourceNativeRestriction T (sourceOpen C h) ⋙ sheetProperFunctor T C h

/-- Lift any ambient natural source comparison through the full native inclusion. -/
def sheetComparisonOfAmbient
    (e : sheetTargetFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≅
      sheetSourceFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))) :
    sheetTargetFunctor T C h ≅ sheetSourceFunctor T C h :=
  ((whiskeringRight _ _ _).obj
    (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))))).preimageIso e

theorem sheetComparisonOfAmbient_hom_app
    (e : sheetTargetFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≅
      sheetSourceFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))))
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top) :
    (localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map
        ((sheetComparisonOfAmbient T C h e).hom.app A) = e.hom.app A := by
  let J := localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))
  exact congrArg (fun q => q.app A)
    (((whiskeringRight _ _ _).obj J).map_preimage e.hom)

variable [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    {n : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ n))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))
    (χ : AddChar (ZMod (p ^ n)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ n))

/-- A single ambient intertwining square is exactly the native source
conjugation formula required for local preservation. -/
theorem sheetSourceConjugation_of_ambient_square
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
    (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom =
      (sheetComparisonOfAmbient T C h e).hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          (sourceSheetPhase C h ht hinfty β hβ χ a)).hom ≫
        (sheetComparisonOfAmbient T C h e).inv.app (spherePlane T).obj := by
  let c := sheetComparisonOfAmbient T C h e
  have heq : (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom ≫
      c.hom.app (spherePlane T).obj = c.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          (sourceSheetPhase C h ht hinfty β hβ χ a)).hom := by
    apply (localInclusion (T.localData
      (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)))).map_injective
    simpa only [CategoryTheory.Functor.map_comp, c, sheetComparisonOfAmbient_hom_app] using hsquare
  simpa only [c, Iso.app_inv, Category.assoc] using
    (Iso.eq_comp_inv (c.app (spherePlane T).obj)).2 heq

/-- The exact local pairing-preservation endpoint follows from the single
canonical source-transport formula. -/
theorem sheetLocallyPreserves_of_source_transport
    (e : sheetTargetFunctor T C h ≅ sheetSourceFunctor T C h)
    (hu : (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom =
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          (sourceSheetPhase C h ht hinfty β hβ χ a)).hom ≫ e.inv.app (spherePlane T).obj) :
    ∀ y : (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)).top,
      ∃ W : Opens (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)).top, y ∈ W ∧
        let Y := puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)
        let R := T.localTheory.restrict Y (openSpace Y W) (localOpenInclusion Y W)
          (localOpenInclusion_open Y W)
        let A := R.mapForm (spectralForm T C (TestSpace.sphere (2 * j + 3)) h)
        R.functor.map (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h
          ht hinfty β hβ χ a).hom ≫ A.pairing.hom ≫
          (T.localTheory.duality (openSpace Y W)).map
            (R.functor.map (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h
              ht hinfty β hβ χ a).hom) = A.pairing.hom := by
  letI : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have hphase := sourceSheetLabel_phase C h ht hinfty β hβ χ a
  have hu' : (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom =
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h)
          ((sourceSheetLabel C h ht hinfty β hβ).map
            (fun b => ((χ (a * b) : CommGroup.primaryComponent Circle p) : Circle)))).hom ≫
          e.inv.app (spherePlane T).obj := by
    exact hu.trans (congrArg (fun v : LocallyConstant (sourceOpen C h) Circle =>
      e.hom.app (spherePlane T).obj ≫
        (sheetProperFunctor T C h).map (sourceCircleIso T (sourceOpen C h) v).hom ≫
          e.inv.app (spherePlane T).obj) hphase.symm)
  exact sourcePhase_locally_preserves T (TestSpace.sphere (2 * j + 3))
    (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity)) (sourceOpen C h)
    (C.testMap (TestSpace.sphere (2 * j + 3)) h) (sheetSourceProjection C h)
    (punctureInclusion (TestSpace.sphere (2 * j + 3)) (h C.infinity))
    (sphereSourceMap_proper (2 * j + 3) (TestSpace.sphere (2 * j + 3))
      (C.testMap (TestSpace.sphere (2 * j + 3)) h)) (sheetSourceProjection_proper C h)
    (punctureInclusion_open (TestSpace.sphere (2 * j + 3)) (h C.infinity))
    (sheetSourceProjection_pullback C h)
    (sourceSheetLabel C h ht hinfty β hβ)
    (fun b => ((χ (a * b) : CommGroup.primaryComponent Circle p) : Circle))
    (sheetSource_fiber_subset C h) e
    (nativeSheetIso T C (TestSpace.sphere (2 * j + 3)) h ht hinfty β hβ χ a).hom hu'

end
end Submission.Obl.hs304_sheet_projector_conjugacy
