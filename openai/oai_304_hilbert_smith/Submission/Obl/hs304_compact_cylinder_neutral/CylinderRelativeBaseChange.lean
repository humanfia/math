import Submission.Obl.hs304_compact_cylinder_neutral.ProperOpenSupport
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderBaseChange

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance cylinderRelativeBCDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y

/-- The interval product map restricted to the two actual open cylinder interiors. -/
def modelInteriorCylinderMap {K X ZK ZX : TestSpace}
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top)) :
    C((cylinderInterior K ZK eK).top, (cylinderInterior X ZX eX).top) :=
  ⟨fun z => ⟨modelCylinderMap eK eX f z.1, by
    change (eX.symm (eX ((eK.symm z.1).1, f (eK.symm z.1).2))).1 ∈
      Set.Ioo (0 : unitInterval) 1
    rw [eX.symm_apply_apply]
    exact z.2⟩, by fun_prop⟩

/-- Restricting the product-source map to the interiors is a cartesian square. -/
theorem modelInteriorCylinderMap_isPullback {K X ZK ZX : TestSpace}
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top)) :
    IsPullback (TopCat.ofHom (cylinderInteriorInclusion K ZK eK))
      (TopCat.ofHom (modelInteriorCylinderMap eK eX f))
      (TopCat.ofHom (modelCylinderMap eK eX f))
      (TopCat.ofHom (cylinderInteriorInclusion X ZX eX)) := by
  refine ⟨⟨by ext z; rfl⟩, ⟨?_⟩⟩
  apply PullbackCone.isLimitAux'
  intro S
  let l : S.pt ⟶ (cylinderInterior K ZK eK).top := TopCat.ofHom
    ⟨fun x => ⟨S.fst x, by
      have h := congrArg (fun z => (eX.symm z).1) (ConcreteCategory.congr_hom S.condition x)
      change (eX.symm (eX ((eK.symm (S.fst x)).1, f (eK.symm (S.fst x)).2))).1 =
        (eX.symm (S.snd x).1).1 at h
      rw [eX.symm_apply_apply] at h
      change (eK.symm (S.fst x)).1 ∈ Set.Ioo (0 : unitInterval) 1
      rw [h]
      exact (S.snd x).2⟩, by fun_prop⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · ext x
    rfl
  · ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom S.condition x
  · intro m hm _
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hm x

/-- Relative interval extension commutes with any compact-source proper
image, on the actual ambient derived categories and chosen cylinder models. -/
def ambientModelRelativeIntervalBaseChangeIso {K X ZK ZX : TestSpace} [CompactSpace K.top]
    (eK : unitInterval × K.top ≃ₜ ZK.top) (eX : unitInterval × X.top ≃ₜ ZX.top)
    (f : C(K.top, X.top)) :
    derivedPush (TopCat.ofHom f) ⋙ ambientRelativeInterval X ZX eX ≅
      ambientRelativeInterval K ZK eK ⋙ derivedPush (TopCat.ofHom (modelCylinderMap eK eX f)) := by
  letI : T2Space ZK.top := testSpace_t2 ZK
  letI : T2Space ZX.top := testSpace_t2 ZX
  letI : CompactSpace ZK.top := eK.compactSpace
  let iK := TopCat.ofHom (cylinderInteriorInclusion K ZK eK)
  let iX := TopCat.ofHom (cylinderInteriorInclusion X ZX eX)
  let hiK := cylinderInteriorInclusion_isOpenEmbedding K ZK eK
  let hiX := cylinderInteriorInclusion_isOpenEmbedding X ZX eX
  let LK := Submission.Obl.hs304_compact_source_germ_calculus.derivedRestriction iK hiK ⋙
    Submission.Obl.hs304_compact_source_germ_calculus.derivedExtension iK hiK
  let LX := Submission.Obl.hs304_compact_source_germ_calculus.derivedRestriction iX hiX ⋙
    Submission.Obl.hs304_compact_source_germ_calculus.derivedExtension iX hiX
  let HK := ambientCylinder K ZK eK
  let HX := ambientCylinder X ZX eX
  let F := derivedPush (TopCat.ofHom f)
  let G := derivedPush (TopCat.ofHom (modelCylinderMap eK eX f))
  have hg : IsProperMap (TopCat.ofHom (modelCylinderMap eK eX f)) :=
    (modelCylinderMap eK eX f).continuous.isProperMap
  let ex : LK ⋙ G ≅ G ⋙ LX := properOpenSupportIso
    (TopCat.ofHom (modelCylinderMap eK eX f))
    (TopCat.ofHom (modelInteriorCylinderMap eK eX f)) iK iX hiK hiX
    (modelInteriorCylinderMap_isPullback eK eX f) hg.isClosedMap
    (fun _ => hg.isCompact_preimage isCompact_singleton)
  let bc := ambientModelCylinderBaseChangeIso eK eX f
  change F ⋙ (HX ⋙ LX) ≅ (HK ⋙ LK) ⋙ G
  exact (Functor.associator F HX LX).symm ≪≫ Functor.isoWhiskerRight bc LX ≪≫
    Functor.associator HK G LX ≪≫ Functor.isoWhiskerLeft HK ex.symm ≪≫
    (Functor.associator HK LK G).symm

end
end Submission.Obl.hs304_compact_cylinder_neutral
