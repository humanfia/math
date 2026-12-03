import Submission.Obl.hs304_compact_cylinder_neutral.BoundaryNaturality
import Submission.Obl.hs304_compact_cylinder_neutral.BoundaryCorrection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance projectionEndpointDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

variable (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top)

/-- The actual endpoint's left mate under cylinder pullback/projection push. -/
def ambientEndpointLeftMateNat (a : unitInterval) :
    𝟭 (Ambient X.top) ⟶ ambientEndpoint X Z e a ⋙
      derivedPush (TopCat.ofHom (cylinderProjection e)) where
  app A := (ambientCylinderAdjunction X Z e).homEquiv A
    ((ambientEndpoint X Z e a).obj A) (ambientEndpointEvaluation X Z e a A)
  naturality A B f := by
    change f ≫ (ambientCylinderAdjunction X Z e).homEquiv B
        ((ambientEndpoint X Z e a).obj B) (ambientEndpointEvaluation X Z e a B) = _
    rw [← Adjunction.homEquiv_naturality_left,
      ambientEndpointEvaluation_naturality, Adjunction.homEquiv_naturality_right]
    rfl

theorem ambientEndpointLeftMateNat_app_isIso (a : unitInterval) (A : Ambient X.top) :
    IsIso ((ambientEndpointLeftMateNat X Z e a).app A) := by
  let Q := Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
    (TopCat.ofHom (cylinderSlice e a))
  let s := Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := ℝ)
    (TopCat.ofHom (cylinderSlice e a))
  let : (ambientCylinder X Z e ⋙ Q).IsEquivalence :=
    Functor.isEquivalence_of_iso (ambientSliceRestrictionIso X Z e a).symm
  have hval : ambientEndpointEvaluation X Z e a A =
      s.homEquiv ((ambientCylinder X Z e).obj A) A
        ((ambientSliceRestrictionIso X Z e a).app A).hom := by
    rw [Adjunction.homEquiv_apply]
    rfl
  change IsIso ((ambientCylinderAdjunction X Z e).homEquiv A
    ((ambientEndpoint X Z e a).obj A) (ambientEndpointEvaluation X Z e a A))
  rw [hval]
  exact BoundaryCorrection.endpoint_left_mate_isIso (ambientCylinderAdjunction X Z e)
    s A ((ambientSliceRestrictionIso X Z e a).app A)

/-- Endpoint followed by projection is naturally the identity, with the
comparison chosen to match the actual endpoint evaluation left mate. -/
def ambientEndpointProjectionIso (a : unitInterval) :
    ambientEndpoint X Z e a ⋙ derivedPush (TopCat.ofHom (cylinderProjection e)) ≅
      𝟭 (Ambient X.top) := by
  have : IsIso (ambientEndpointLeftMateNat X Z e a) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (ambientEndpointLeftMateNat_app_isIso X Z e a)
  exact (asIso (ambientEndpointLeftMateNat X Z e a)).symm

/-- The comparison has the exact mate equation required by the abstract
cylinder data, without a composition-coherence convention. -/
theorem ambientEndpointProjectionIso_unit (a : unitInterval) (A : Ambient X.top) :
    (ambientCylinderAdjunction X Z e).unit.app A ≫
        (derivedPush (TopCat.ofHom (cylinderProjection e))).map
          (ambientEndpointEvaluation X Z e a A) =
      (ambientEndpointProjectionIso X Z e a).inv.app A := by
  change _ = (ambientCylinderAdjunction X Z e).homEquiv A
    ((ambientEndpoint X Z e a).obj A) (ambientEndpointEvaluation X Z e a A)
  exact ((ambientCylinderAdjunction X Z e).homEquiv_unit
    (f := ambientEndpointEvaluation X Z e a A)).symm

end
end Submission.Obl.hs304_compact_cylinder_neutral
