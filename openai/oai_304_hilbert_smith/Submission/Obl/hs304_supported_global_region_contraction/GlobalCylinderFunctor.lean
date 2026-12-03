-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/GlobalCylinderFunctor.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.TwoStageGeneratorCylinders
import Submission.Obl.hs304_supported_global_region_contraction.RegionRestrictionCutoffs
import Submission.Obl.hs304_supported_global_region_contraction.CenteredCylinderFunctor
import Submission.Obl.hs304_supported_global_region_contraction.CylinderSupport
import Submission.Obl.hs304_compact_cylinder_neutral.CorePreservation
import Submission.Obl.hs304_compact_witt_homotopy.Cylinder

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves ZeroObject

noncomputable section

local instance globalCylinderDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance globalCylinderModuleDerived : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance globalCylinderSemiNonempty (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance globalCylinderSemiTriangulated (n : ℕ) : (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]; infer_instance
local instance globalCylinderSemiRetracts (n : ℕ) : (semialgebraicObjects n).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]; infer_instance
local instance globalCylinderRegionNonempty {n : ℕ} (W : Opens (TestSpace.sphere n).top) :
    (Region.regionGenerators W).Nonempty := ⟨0, Or.inl rfl⟩
local instance globalCylinderSphereT2 (n : ℕ) : T2Space (TestSpace.sphere n).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _

def globalCylinderFunctor {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top)) :
    Ambient (TestSpace.sphere n).top ⥤ Ambient (TestSpace.sphere n).top :=
  derivedPullback (R := ℝ) (intervalProductProjection (TestSpace.sphere n).top) ⋙
    derivedPush (TopCat.ofHom H)

local instance globalCylinderAdditive {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top)) :
    (globalCylinderFunctor H).Additive := by
  dsimp [globalCylinderFunctor, derivedPush]; infer_instance
local instance globalCylinderShift {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top)) :
    (globalCylinderFunctor H).CommShift ℤ := by
  dsimp [globalCylinderFunctor, derivedPush]; infer_instance
local instance globalCylinderTriangulated {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top)) :
    (globalCylinderFunctor H).IsTriangulated := by
  dsimp [globalCylinderFunctor, derivedPush]; infer_instance

/-- Proper base change is used only for the compact source generator. -/
def globalCylinderGeneratorIso {m n : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere n).top))
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top)) :
    (globalCylinderFunctor H).obj ((derivedPush (TopCat.ofHom f)).obj
      (realConstantComplex (TopCat.of ↥K.space))) ≅
      (derivedPush (TopCat.ofHom (sphereCylinderAlong H f))).obj
        (realConstantComplex (TopCat.of (unitInterval × ↥K.space))) := by
  let X := TopCat.of ↥K.space
  let Y := (TestSpace.sphere n).top
  let f₀ : X ⟶ Y := TopCat.ofHom f
  let f' := intervalProductMap f₀
  let u := intervalProductProjection X
  let v := intervalProductProjection Y
  let H₀ := TopCat.ofHom H
  letI : CompactSpace X := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact m K hK)
  have hf : IsProperMap f₀ := f.continuous.isProperMap
  have hf' : IsProperMap f' := f'.hom.continuous.isProperMap
  let bc := Submission.Obl.hs304_compact_cylinder_neutral.properDerivedBaseChangeIsoOfIsPullback
    (K := ℝ) f₀ f' u v (intervalProduct_isPullback f₀)
    hf.isClosedMap (fun _ => hf.isCompact_preimage isCompact_singleton)
    hf'.isClosedMap (fun _ => hf'.isCompact_preimage isCompact_singleton)
  let w := bc.app (realConstantComplex X) ≪≫ (derivedPush f').mapIso
    (Submission.Obl.hs304_point_duality_hom_bridge.derivedConstantPullbackIso u)
  have he : f' ≫ H₀ = TopCat.ofHom (sphereCylinderAlong H f) := by ext x; rfl
  exact (derivedPush H₀).mapIso w ≪≫
    (derivedPushforwardCompIso ℝ f' H₀).symm.app _ ≪≫
    eqToIso (congrArg (fun h => (derivedPush h).obj
      (realConstantComplex (TopCat.of (unitInterval × ↥K.space)))) he)

/-- The global cylinder is semialgebraic on the actual graph-generated
regional category, even when its values outside the region are arbitrary. -/
theorem globalCylinderFunctor_preserves_region {n : ℕ}
    (W : Opens (TestSpace.sphere n).top) (c p : (TestSpace.sphere n).top)
    (hW : (W : Set _) ⊆ centerChart n c) (hp : p ∈ centerChart n c)
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (hH : TwoStageOn W c p H) :
    Region.regionObjects W ≤ (semialgebraicObjects n).inverseImage
      (Region.regionPush W ⋙ globalCylinderFunctor H) := by
  let F := Region.regionPush W ⋙ globalCylinderFunctor H
  let P := (semialgebraicObjects n).inverseImage F
  letI : (Region.regionPush W).CommShift ℤ := by dsimp [Region.regionPush, derivedPush]; infer_instance
  letI : (Region.regionPush W).IsTriangulated := by dsimp [Region.regionPush, derivedPush]; infer_instance
  have : P.IsTriangulated := by dsimp [P, F]; infer_instance
  have : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects n).prop_of_retract (r.map F) hr⟩
  change (Region.regionGenerators W).triangEnvelope ≤ P
  apply (ObjectProperty.triangEnvelope_le_iff _ (Q := P)).mpr
  intro A hA
  rcases hA with rfl | ⟨m, K, hK, g, hg, ⟨e⟩⟩
  · exact (semialgebraicObjects n).prop_of_isZero (F.map_isZero (isZero_zero _))
  · let f : C(↥K.space, (TestSpace.sphere n).top) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W, _)).comp g
    let e₀ : (Region.regionPush W).obj A ≅
        (derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space)) :=
      (Region.regionPush W).mapIso e ≪≫
        (derivedPushforwardCompIso ℝ (TopCat.ofHom g) (Region.regionInclusionTop W)).symm.app _
    exact (semialgebraicObjects n).prop_of_iso
      (((globalCylinderFunctor H).mapIso e₀) ≪≫ globalCylinderGeneratorIso K hK f H).symm
      (semialgebraic_twoStageGenerator_cylinder W c p hW hp H hH K hK g hg)

/-- Compactly supported ambient semialgebraic objects are reconstructed
from their regional restriction before applying the actual cylinder. -/
theorem globalCylinderFunctor_semialgebraic_of_compact_support {n : ℕ}
    (W : Opens (TestSpace.sphere n).top) (c p : (TestSpace.sphere n).top)
    (hW : (W : Set _) ⊆ centerChart n c) (hp : p ∈ centerChart n c)
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (hH : TwoStageOn W c p H) (A : Ambient (TestSpace.sphere n).top)
    (hA : semialgebraicObjects n A) (hAs : CompactSupportIn W A) :
    semialgebraicObjects n ((globalCylinderFunctor H).obj A) := by
  obtain ⟨K, hK, hKW, hAs⟩ := hAs
  have hB := Region.restriction_of_compact_support W A hA K hK hKW hAs
  have hF := globalCylinderFunctor_preserves_region W c p hW hp H hH _ hB
  let i := Region.regionInclusionTop W
  have hi : Topology.IsEmbedding i := W.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  letI := Submission.Obl.hs304_open_core_image_duality.supportedEmbedding_unit_isIso
    (K := ℝ) i hi A K hK (fun x hx => ⟨⟨x, hKW hx⟩, rfl⟩) hAs
  let e : A ≅ (Region.regionPush W).obj ((Region.regionRestriction W).obj A) :=
    asIso ((derivedPullbackPushforwardAdjunction (R := ℝ) i).unit.app A)
  exact (semialgebraicObjects n).prop_of_iso
    ((globalCylinderFunctor H).mapIso e).symm hF

/-- The continuous native category is preserved by every actual sphere cylinder. -/
theorem globalCylinderFunctor_testObjects {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (A : Ambient (TestSpace.sphere n).top) (hA : testObjects (TestSpace.sphere n).top A) :
    testObjects (TestSpace.sphere n).top ((globalCylinderFunctor H).obj A) := by
  let X := TestSpace.sphere n
  let Z := Submission.Obl.hs304_compact_witt_homotopy.cylinderSpace X
  have hpull := Submission.Obl.hs304_compact_cylinder_neutral.cylinderCore_preserves
    X Z (Homeomorph.refl _) A hA
  exact Submission.Lib.HS304CompactSourceFunctors.derivedPush_testObjects
    (TopCat.ofHom H) _ hpull

end
end Submission.Obl.hs304_supported_global_region_contraction
