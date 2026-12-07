import Submission.Obl.hs304_compact_character_class_covariance.GlobalCompositionPin

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartPushModelDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartPushModelTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  [IsIso (planeCoefficientMap T)] (X Y : TestSpace)
  (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top))
  (v : DualityFunctor.CompositionComparison
    (T.push (TestSpace.sphere (2 * j + 3)) X (C.testMap X t))
    (T.push X Y g) (T.push (TestSpace.sphere (2 * j + 3)) Y (C.testMap Y (g.comp t))))

/-- The global native comparison defect, evaluated at the source plane. -/
def chartCompositionDefect : (totalForm T C Y (g.comp t)).obj ≅
    (totalForm T C Y (g.comp t)).obj :=
  (nativeCompositionDefect T (TestSpace.sphere (2 * j + 3)) X Y
    (C.testMap X t) g v.iso).app (spherePlane T).obj

/-- The given native composition component, in the actual pushed ambient
presentation. Its pairing preservation is used separately in the quotient. -/
def chartTotalPushIso :
    (derivedPush (TopCat.ofHom g)).obj ((testInclusion X.top).obj (totalForm T C X t).obj) ≅
      (testInclusion Y.top).obj (totalForm T C Y (g.comp t)).obj :=
  ((T.underlyingPush X Y g).app (totalForm T C X t).obj).symm ≪≫
    (testInclusion Y.top).mapIso (v.iso.app (spherePlane T).obj)

/-- The pushed roof is modeled by the target global map followed by the
global comparison defect. Local self-adjointness of this operator is not needed. -/
def chartTargetModel : C.orbitObject Y (g.comp t) ⟶
    (testInclusion Y.top).obj (totalForm T C Y (g.comp t)).obj :=
  globalModelMap T C Y (g.comp t) ≫ (testInclusion Y.top).map
    (chartCompositionDefect T C X Y t g v).hom

theorem chartTotalPushIso_hom :
    (chartTotalPushIso T C X Y t g v).hom =
      (globalTotalPushIso T C X Y t g).hom ≫
        (testInclusion Y.top).map (chartCompositionDefect T C X Y t g v).hom := by
  let c₀ := (nativeCompositionIso T (TestSpace.sphere (2 * j + 3)) X Y
    (C.testMap X t) g).app (spherePlane T).obj
  let c := v.iso.app (spherePlane T).obj
  let x := ((T.underlyingPush X Y g).app (totalForm T C X t).obj).symm
  have h := LocalModel.map_iso_defect (testInclusion Y.top) c₀ c x
  have h₀ := congrArg Iso.hom (globalTotalPushIso_native T C X Y t g)
  change (chartTotalPushIso T C X Y t g v).hom =
    (x ≪≫ (testInclusion Y.top).mapIso c₀).hom ≫
      (testInclusion Y.top).map (chartCompositionDefect T C X Y t g v).hom at h
  exact h.trans (congrArg (fun z => z ≫
    (testInclusion Y.top).map (chartCompositionDefect T C X Y t g v).hom) h₀.symm)

/-- The literal global square for the supplied push comparison and the
twisted target model map. -/
theorem chartTargetModel_postcompose :
    (derivedPush (TopCat.ofHom g)).map (globalModelMap T C X t) ≫
        (chartTotalPushIso T C X Y t g v).hom =
      (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.app
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
            C.orbitCoefficient) ≫ chartTargetModel T C X Y t g v := by
  rw [chartTotalPushIso_hom T C X Y t g v]
  simpa only [chartTargetModel, Category.assoc] using
    congrArg (fun z => z ≫ (testInclusion Y.top).map (chartCompositionDefect T C X Y t g v).hom)
      (globalModelMap_postcompose T C X Y t g)

/-- The orbit projectors themselves respect actual derived postcomposition. -/
theorem chartOrbitProjector_postcompose (E : Set (CommGroup.primaryComponent Circle p)) :
    (derivedPush (TopCat.ofHom g)).map
        ((derivedPush (TopCat.ofHom t)).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (C.orbitProjector E))) ≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.app
        ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient) =
      (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.app
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj C.orbitCoefficient) ≫
        (derivedPush (TopCat.ofHom (g.comp t))).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (C.orbitProjector E)) :=
  (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.naturality _

end
end Submission.Obl.hs304_compact_character_class_covariance
