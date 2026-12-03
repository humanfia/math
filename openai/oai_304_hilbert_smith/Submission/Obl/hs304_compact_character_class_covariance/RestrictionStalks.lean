import Submission.Obl.hs304_compact_character_class_covariance.LocalStalkClasses
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.OpenRestrictionZero

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304ProperSheaves
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance restrictionStalkChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance restrictionStalkRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance restrictionStalkAdditive {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).Additive := cycleRestrictionAdditive U
local instance restrictionStalkExact {X : TopCat.{0}} (U : Opens X) :
    (coefficientRestriction ℝ U).PreservesHomology := cycleRestrictionExact U

/-- The stalk comparison for ordinary open restriction carries a local
section germ to the same section germ in the original space. -/
theorem openMap_pullback_germ (X Y : TopCat.{0}) (i : X ⟶ Y)
    (hi : IsOpenMap i) (F : TopCat.Presheaf (ModuleCat.{0} ℝ) Y)
    (U : Opens X) (x : X) (hx : x ∈ U) :
    (hi.pullbackObjIso F).inv.app (op U) ≫
        TopCat.Presheaf.germToPullbackStalk (ModuleCat.{0} ℝ) i F U x hx =
      F.germ (hi.functor.obj U) (i x) ⟨x, hx, rfl⟩ := by
  dsimp only [IsOpenMap.pullbackObjIso, NatIso.ofComponents_inv_app,
    TopCat.Presheaf.pullbackObjObjOfImageOpen, TopCat.Presheaf.germToPullbackStalk]
  rw [IsColimit.coconePointUniqueUpToIso_inv_desc]
  rfl

theorem openRestrictionStalkIso_germ (X : TopCat.{0}) (U : Opens X)
    (F : RealSheaf X) (O : Opens U) (x : U) (hx : x ∈ O) :
    TopCat.Presheaf.germ ((coefficientRestriction ℝ U).obj F).obj O x hx ≫
        (openRestrictionStalkIso X U F x).inv =
      TopCat.Presheaf.germ F.obj ((openInclusion_isOpenEmbedding U).isOpenMap.functor.obj O)
        x.val ⟨x, hx, rfl⟩ := by
  dsimp only [openRestrictionStalkIso, Iso.trans_inv, Functor.mapIso_inv,
    TopCat.Presheaf.stalkPullbackIso]
  rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  rw [Category.assoc, TopCat.Presheaf.germ_stalkPullbackInv]
  exact openMap_pullback_germ (TopCat.of U) X (openInclusion U)
    (openInclusion_isOpenEmbedding U).isOpenMap F.obj O x hx

theorem openRestrictionStalkIso_top_germ (X : TopCat.{0}) (U : Opens X)
    (F : RealSheaf X) (y : X) (hy : y ∈ U) :
    (openRestrictionSectionsIso X U F).hom ≫ TopCat.Presheaf.germ F.obj U y hy =
      TopCat.Presheaf.germ ((coefficientRestriction ℝ U).obj F).obj ⊤
        (⟨y, hy⟩ : U) trivial ≫ (openRestrictionStalkIso X U F ⟨y, hy⟩).inv := by
  rw [openRestrictionStalkIso_germ]
  dsimp only [openRestrictionSectionsIso]
  exact TopCat.Presheaf.germ_res' F.obj _ y hy

theorem openRestrictionStalkIso_inv_naturality (X : TopCat.{0}) (U : Opens X)
    {F G : RealSheaf X} (f : F ⟶ G) (x : U) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
        ((coefficientRestriction ℝ U).map f).hom ≫
        (openRestrictionStalkIso X U G x).inv =
      (openRestrictionStalkIso X U F x).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x.val).map f.hom := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro O hx
  rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ,
    Category.assoc, openRestrictionStalkIso_germ,
    ← Category.assoc, openRestrictionStalkIso_germ,
    TopCat.Presheaf.stalkFunctor_map_germ]
  rfl

/-- Ordinary open restriction has the original stalk, naturally in the
sheaf. The components reuse the accepted open-restriction stalk iso. -/
def openRestrictionStalkInvNatIso (X : TopCat.{0}) (U : Opens X) (x : U) :
    coefficientRestriction ℝ U ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x ≅
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x.val :=
  NatIso.ofComponents (fun F => (openRestrictionStalkIso X U F x).symm)
    (fun f => openRestrictionStalkIso_inv_naturality X U f x)

/-- Actual derived open restriction preserves each cohomology stalk
through a natural isomorphism. -/
def derivedOpenCohomologyStalkIso (X : TopCat.{0}) (U : Opens X) (x : U) (q : ℤ) :
    (coefficientRestriction ℝ U).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (TopCat.of U)) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x ≅
      DerivedCategory.Plus.homologyFunctor (RealSheaf X) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x.val :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (openRestrictionStalkInvNatIso X U x)

theorem derivedOpenCohomologyStalkIso_hom (X : TopCat.{0}) (U : Opens X)
    (x : U) (q : ℤ) (A : DerivedCategory.Plus (RealSheaf X)) :
    (derivedOpenCohomologyStalkIso X U x q).hom.app A =
      (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).map
        ((exactDerivedHomologyNatIso (coefficientRestriction ℝ U) q).hom.app A) ≫
      (openRestrictionStalkIso X U
        ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj A) x).inv := by
  simp only [derivedOpenCohomologyStalkIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, openRestrictionStalkInvNatIso,
    NatIso.ofComponents_hom_app, Category.id_comp]
  rfl


end
end Submission.Obl.hs304_compact_character_class_covariance
