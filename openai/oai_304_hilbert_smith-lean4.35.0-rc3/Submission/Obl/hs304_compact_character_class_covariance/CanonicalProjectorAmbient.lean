import Submission.Obl.hs304_compact_character_class_covariance.GlobalProjectors
import Submission.Obl.hs304_compact_character_class_covariance.GermAmbientPin

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance canonicalAmbientProjectorDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalAmbientProjectorTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalAmbientProjectorLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
  (X : TestSpace) (t : C(C.Orbit, X.top)) [IsIso (C.kappa T X t)]

theorem globalModelMap_actualPuncture_isIso :
    IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion X (t C.infinity)))
      (punctureInclusion_open X (t C.infinity))).map (globalModelMap T C X t)) := by
  haveI := globalModelMap_puncture_isIso T C X t
  exact (NatIso.isIso_map_iff
    (ambientRestrictionIso T X (puncture X (t C.infinity))
      (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity)))
    (globalModelMap T C X t)).mp (globalModelMap_puncture_isIso T C X t)

local instance canonicalAmbientProjectorModelIso :
    IsIso ((restriction T X (t C.infinity)).map (globalModelMap T C X t)) :=
  globalModelMap_puncture_isIso T C X t
local instance canonicalAmbientProjectorActualIso :
    IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion X (t C.infinity)))
      (punctureInclusion_open X (t C.infinity))).map (globalModelMap T C X t)) :=
  globalModelMap_actualPuncture_isIso T C X t

/-- The pinned native projector has exactly the global-model expression
under the accepted actual ambient germ comparison. -/
theorem nativeProjector_actual_global (E : Set (CommGroup.primaryComponent Circle p)) :
    germAmbient T X (puncture X (t C.infinity)) (punctureInclusion X (t C.infinity))
        (punctureInclusion_open X (t C.infinity)) (nativeProjector T C X t E) =
      LocalModel.projector
        (derivedRestriction (TopCat.ofHom (punctureInclusion X (t C.infinity)))
          (punctureInclusion_open X (t C.infinity)))
        (globalModelMap T C X t)
        ((derivedPush (TopCat.ofHom t)).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (C.orbitProjector E))) := by
  letI : IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion X (t C.infinity)))
      (punctureInclusion_open X (t C.infinity))).map (globalModelMap T C X t)) :=
    globalModelMap_actualPuncture_isIso T C X t
  let A := totalForm T C X t
  let η := germFunctorIso T X (puncture X (t C.infinity))
    (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity))
  let c := restrictedAmbientIso T X (t C.infinity) A
  let e := ambientRestrictionIso T X (puncture X (t C.infinity))
    (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity))
  have hη : η.app A.obj = c ≪≫ e.app A.obj.obj := punctureGermFunctorIso_app T X (t C.infinity) A
  dsimp only [germAmbient]
  change (η.app A.obj).inv ≫
    (localInclusion (T.localData (puncture X (t C.infinity)))).map (nativeProjector T C X t E) ≫
      (η.app A.obj).hom = _
  rw [nativeProjector_global T C X t E, hη]
  simp only [c, A, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact LocalModel.conjugate_naturality (restriction T X (t C.infinity))
    (derivedRestriction (TopCat.ofHom (punctureInclusion X (t C.infinity)))
      (punctureInclusion_open X (t C.infinity))) e (globalModelMap T C X t) _

end
end Submission.Obl.hs304_compact_character_class_covariance
