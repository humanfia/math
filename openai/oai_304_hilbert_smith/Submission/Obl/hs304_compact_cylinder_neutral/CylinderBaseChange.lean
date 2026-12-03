import Submission.Obl.hs304_compact_cylinder_neutral.CorePreservation
import Submission.Obl.hs304_compact_cylinder_neutral.CoreBaseChange

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance cylinderBaseChangeDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y

/-- The product of a map with the interval, on the two specified test-space
models of its source and target cylinders. -/
def modelCylinderMap {K X ZK ZX : TestSpace}
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top)) : C(ZK.top, ZX.top) :=
  ⟨fun z => eX ((eK.symm z).1, f (eK.symm z).2), by fun_prop⟩

/-- The two model cylinder projections form the actual product-source
cartesian square. -/
theorem modelCylinderMap_isPullback {K X ZK ZX : TestSpace}
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top)) :
    IsPullback (TopCat.ofHom (cylinderProjection eK))
      (TopCat.ofHom (modelCylinderMap eK eX f)) (TopCat.ofHom f)
      (TopCat.ofHom (cylinderProjection eX)) := by
  refine (cylinderPrism_isPullback eX (TopCat.ofHom f)).of_iso'
    (TopCat.isoOfHomeo eK.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · ext z
    rfl
  · ext z
    rfl
  · simp
  · simp

/-- Proper base change for the actual cylinder inverse images and compact
source maps, on arbitrary homeomorphic test-space cylinder models. -/
def ambientModelCylinderBaseChangeIso {K X ZK ZX : TestSpace} [CompactSpace K.top]
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top)) :
    derivedPush (TopCat.ofHom f) ⋙ ambientCylinder X ZX eX ≅
      ambientCylinder K ZK eK ⋙ derivedPush (TopCat.ofHom (modelCylinderMap eK eX f)) := by
  letI : T2Space X.top := testSpace_t2 X
  letI : T2Space K.top := testSpace_t2 K
  letI : T2Space ZX.top := testSpace_t2 ZX
  letI : T2Space ZK.top := testSpace_t2 ZK
  letI : CompactSpace ZK.top := eK.compactSpace
  have hf : IsProperMap (TopCat.ofHom f) := f.continuous.isProperMap
  have hg : IsProperMap (TopCat.ofHom (modelCylinderMap eK eX f)) :=
    (modelCylinderMap eK eX f).continuous.isProperMap
  exact properDerivedBaseChangeIsoOfIsPullback (K := ℝ) (TopCat.ofHom f)
    (TopCat.ofHom (modelCylinderMap eK eX f)) (TopCat.ofHom (cylinderProjection eK))
    (TopCat.ofHom (cylinderProjection eX)) (modelCylinderMap_isPullback eK eX f)
    hf.isClosedMap (fun _ => hf.isCompact_preimage isCompact_singleton)
    hg.isClosedMap (fun _ => hg.isCompact_preimage isCompact_singleton)

/-- The proper cylinder base-change comparison on the literal full cores,
for any given core pushes with the required actual underlying functors. -/
def coreModelCylinderBaseChangeIso {K X ZK ZX : TestSpace} [CompactSpace K.top]
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top))
    (F : TestCategory K.top ⥤ TestCategory X.top)
    (G : TestCategory ZK.top ⥤ TestCategory ZX.top)
    (αF : F ⋙ testInclusion X.top ≅
      testInclusion K.top ⋙ derivedPush (TopCat.ofHom f))
    (αG : G ⋙ testInclusion ZX.top ≅
      testInclusion ZK.top ⋙ derivedPush (TopCat.ofHom (modelCylinderMap eK eX f))) :
    F ⋙ coreCylinder X ZX eX (cylinderCore_preserves X ZX eX) ≅
      coreCylinder K ZK eK (cylinderCore_preserves K ZK eK) ⋙ G :=
  corePullbackPushforwardIso K X ZK ZX (TopCat.ofHom f)
    (TopCat.ofHom (modelCylinderMap eK eX f)) (TopCat.ofHom (cylinderProjection eK))
    (TopCat.ofHom (cylinderProjection eX)) F G
    (coreCylinder X ZX eX (cylinderCore_preserves X ZX eX))
    (coreCylinder K ZK eK (cylinderCore_preserves K ZK eK)) αF αG (Iso.refl _) (Iso.refl _)
    (ambientModelCylinderBaseChangeIso eK eX f)

end
end Submission.Obl.hs304_compact_cylinder_neutral
