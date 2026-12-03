import Submission.Obl.hs304_compact_character_class_covariance.ChartPushModels
import Submission.Obl.hs304_compact_character_class_covariance.CanonicalProjectorAmbient
import Submission.Obl.hs304_compact_character_class_covariance.GermAmbientOperations
import Submission.Lib.HS304CharacterGeometry.Localization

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

local instance twistedProjectorsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance twistedProjectorsTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance twistedProjectorsLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  (X Y : TestSpace) (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top))
  (v : DualityFunctor.CompositionComparison
    (T.push (TestSpace.sphere (2 * j + 3)) X (C.testMap X t))
    (T.push X Y g) (T.push (TestSpace.sphere (2 * j + 3)) Y (C.testMap Y (g.comp t))))

/-- The native local representative of the pushed quotient projector.
Its comparison with the canonical projector only needs cohomology. -/
def chartTwistedProjector (S : SpectralData T C Y (g.comp t))
    (E : Set (CommGroup.primaryComponent Circle p)) : End (spectralForm T C Y (g.comp t)).obj :=
  (coreRestriction T Y ((g.comp t) C.infinity)).map (chartCompositionDefect T C X Y t g v).inv ≫
    S.projectors.projector E ≫
      (coreRestriction T Y ((g.comp t) C.infinity)).map (chartCompositionDefect T C X Y t g v).hom

variable [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T Y (g.comp t))]

theorem chartTargetModel_actualPuncture_isIso :
    IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion Y ((g.comp t) C.infinity)))
      (punctureInclusion_open Y ((g.comp t) C.infinity))).map (chartTargetModel T C X Y t g v)) := by
  haveI := globalModelMap_actualPuncture_isIso T C Y (g.comp t)
  dsimp only [chartTargetModel]
  rw [Functor.map_comp]
  infer_instance

local instance twistedProjectorsModelIso :
    IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion Y ((g.comp t) C.infinity)))
      (punctureInclusion_open Y ((g.comp t) C.infinity))).map (chartTargetModel T C X Y t g v)) :=
  chartTargetModel_actualPuncture_isIso T C X Y t g v

/-- Exact ambient model pinning for the native twisted representative. -/
theorem chartTwistedProjector_actual (S : SpectralData T C Y (g.comp t))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    germAmbient T Y (puncture Y ((g.comp t) C.infinity))
        (punctureInclusion Y ((g.comp t) C.infinity)) (punctureInclusion_open Y ((g.comp t) C.infinity))
        (chartTwistedProjector T C X Y t g v S E) =
      LocalModel.projector
        (derivedRestriction (TopCat.ofHom (punctureInclusion Y ((g.comp t) C.infinity)))
          (punctureInclusion_open Y ((g.comp t) C.infinity)))
        (chartTargetModel T C X Y t g v)
        ((derivedPush (TopCat.ofHom (g.comp t))).map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map
            (C.orbitProjector E))) := by
  haveI := globalModelMap_actualPuncture_isIso T C Y (g.comp t)
  let N := puncture Y ((g.comp t) C.infinity)
  let k := punctureInclusion Y ((g.comp t) C.infinity)
  let hk := punctureInclusion_open Y ((g.comp t) C.infinity)
  let R := derivedRestriction (TopCat.ofHom k) hk
  let d := chartCompositionDefect T C X Y t g v
  let p₀ := (derivedPush (TopCat.ofHom (g.comp t))).map
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).map (C.orbitProjector E))
  have hp : germAmbient T Y N k hk (S.projectors.projector E) =
      LocalModel.projector R (globalModelMap T C Y (g.comp t)) p₀ := by
    have h := congrArg (germAmbient T Y N k hk) (S.projector_eq E)
    exact h.trans (nativeProjector_actual_global T C Y (g.comp t) E)
  have h := germAmbient_conjugate T Y N k hk d (S.projectors.projector E)
  refine h.trans ?_
  refine (congrArg (fun z => R.map d.inv.hom ≫ z ≫ R.map d.hom.hom) hp).trans ?_
  exact (LocalModel.postcompose_iso R (globalModelMap T C Y (g.comp t))
    ((testInclusion Y.top).mapIso d) p₀).symm

end
end Submission.Obl.hs304_compact_character_class_covariance
