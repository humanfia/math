import Submission.Obl.hs304_sheet_projector_conjugacy.OpenPhaseTransport
import Submission.Obl.hs304_sheet_projector_conjugacy.CanonicalPhaseAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry

noncomputable section

local instance phaseNormalizationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance phaseNormalizationRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

/-- The canonical unit-phase model and the source coefficient normalization
induce the same literal restricted coefficient operation. -/
theorem derivedRestrictedConstantPlanePhase_sourceOpenLcIso (X : TopCat.{0}) (U : Opens X)
    (u : LocallyConstant U Circle) :
    (derivedRestrictedConstantPlanePhase X U u).hom =
      (sourceOpenLcIso X U).hom ≫
        (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).map
          (sourceRealMultiplier (TopCat.of U) u) ≫ (sourceOpenLcIso X U).inv := by
  simp only [derivedRestrictedConstantPlanePhase, restrictedConstantPlanePhase, sourceOpenLcIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

theorem sheetSourceRawPhase_eq_derived {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    (u : LocallyConstant (sourceOpen C h) Circle) :
    sheetSourceRawPhase C h u =
      (derivedPush (TopCat.ofHom (sheetSourceProjection C h))).map
        (derivedRestrictedConstantPlanePhase (TestSpace.sphere (2 * j + 3)).top
          (sourceOpen C h) u).hom :=
  congrArg (derivedPush (TopCat.ofHom (sheetSourceProjection C h))).map
    (derivedRestrictedConstantPlanePhase_sourceOpenLcIso
      (TestSpace.sphere (2 * j + 3)).top (sourceOpen C h) u).symm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
