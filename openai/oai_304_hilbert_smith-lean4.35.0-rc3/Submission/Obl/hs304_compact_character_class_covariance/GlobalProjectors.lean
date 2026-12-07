import Submission.Obl.hs304_compact_character_class_covariance.GlobalModel
import Submission.Obl.hs304_compact_character_class_covariance.AmbientGerm

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance globalProjectorsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance globalProjectorsTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance globalProjectorsLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
  (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (C.kappa T X t)]

local instance globalProjectorsModelIso :
    IsIso ((restriction T X (t C.infinity)).map (globalModelMap T C X t)) :=
  globalModelMap_puncture_isIso T C X t

/-- The specified orbit-to-native isomorphism is precisely the restricted
global model map, followed by the native restriction presentation. -/
theorem orbitToNativeIso_global :
    orbitToNativeIso T C X t =
      asIso ((restriction T X (t C.infinity)).map (globalModelMap T C X t)) ≪≫
        (restrictedAmbientIso T X (t C.infinity) (totalForm T C X t)).symm := by
  apply Iso.ext
  simp only [orbitToNativeIso, totalAmbientIso_global, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Functor.mapIso_inv, asIso_hom, globalModelMap, Functor.map_comp,
    Chart.modelComparison, Chart.kappa, Category.assoc]

/-- The pinned native projector is the model expression for the one global
map, transported only through the prescribed native ambient comparison. -/
theorem nativeProjector_global (E : Set (CommGroup.primaryComponent Circle p)) :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        (nativeProjector T C X t E) =
      (restrictedAmbientIso T X (t C.infinity) (totalForm T C X t)).hom ≫
        LocalModel.projector (restriction T X (t C.infinity)) (globalModelMap T C X t)
          ((derivedPush (TopCat.ofHom t)).map
            ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
              (C.orbitProjector E))) ≫
        (restrictedAmbientIso T X (t C.infinity) (totalForm T C X t)).inv := by
  dsimp only [nativeProjector]
  rw [(localInclusion (T.localData (puncture X (t C.infinity)))).map_preimage]
  have h := congrArg (fun e :
      (restriction T X (t C.infinity)).obj (C.orbitObject X t) ≅
        (localInclusion (T.localData (puncture X (t C.infinity)))).obj (spectralForm T C X t).obj =>
      e.inv ≫ ambientOrbitProjector T C X t E ≫ e.hom)
    (orbitToNativeIso_global T C X t)
  simpa only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    asIso_hom, asIso_inv, LocalModel.projector, ambientOrbitProjector, Category.assoc] using h

end
end Submission.Obl.hs304_compact_character_class_covariance
