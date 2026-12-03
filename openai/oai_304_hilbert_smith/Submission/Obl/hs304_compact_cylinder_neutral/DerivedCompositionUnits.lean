import Submission.Lib.HS304DerivedSheaves.DerivedComposition

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Composition

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- The canonical derived-composition comparison retains its defining unit equation. -/
theorem derivedCompositionIso_fac [F.PreservesInjectiveObjects]
    (K : HomotopyCategory.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnith.app K ≫
        (derivedCompositionIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      (derivedCompositionUnit F G).app K := by
  simpa only [derivedCompositionIso, Functor.rightDerivedUnique,
    Functor.rightDerivedNatIso, Iso.refl_hom, NatTrans.id_app, Category.id_comp] using
    (Functor.rightDerivedNatTrans_app (F ⋙ G).rightDerivedFunctorPlus
      (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
      (F ⋙ G).rightDerivedFunctorPlusUnith (derivedCompositionUnit F G)
      (HomotopyCategory.Plus.quasiIso C) (𝟙 _) K)

/-- The composite derived unit in component form. -/
theorem derivedCompositionUnit_app (K : HomotopyCategory.Plus C) :
    (derivedCompositionUnit F G).app K =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) := by
  simp only [derivedCompositionUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp]
  rfl

end Composition

section Square

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {U : B ⥤ A} {F : A ⥤ C} {G : B ⥤ D} {V : D ⥤ C}
  [U.Additive] [F.Additive] [G.Additive] [V.Additive]

/-- Natural isomorphisms act on the bounded-below homotopy categories. -/
def homotopyPlusNatIso {E E' : B ⥤ C} [E.Additive] [E'.Additive] (e : E ≅ E') :
    E.mapHomotopyCategoryPlus ≅ E'.mapHomotopyCategoryPlus where
  hom := e.hom.mapHomotopyCategoryPlus
  inv := e.inv.mapHomotopyCategoryPlus
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategoryPlus_comp, e.hom_inv_id,
      NatTrans.mapHomotopyCategoryPlus_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategoryPlus_comp, e.inv_hom_id,
      NatTrans.mapHomotopyCategoryPlus_id]

def homotopySquareIso (e : U ⋙ F ≅ G ⋙ V) :
    U.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ≅
      G.mapHomotopyCategoryPlus ⋙ V.mapHomotopyCategoryPlus :=
  Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ F)) ≪≫
    homotopyPlusNatIso e ≪≫
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ V))).symm

variable [U.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]

def rightDerivedSquareIso (e : U ⋙ F ≅ G ⋙ V) :
    U.rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus ≅
      G.rightDerivedFunctorPlus ⋙ V.rightDerivedFunctorPlus :=
  (derivedCompositionIso U F).symm ≪≫ derivedPlusNatIso e ≪≫ derivedCompositionIso G V

/-- A square of right derived functors commutes with the four actual
derived units. This is the right-adjoint input to mate transport. -/
theorem rightDerivedSquareIso_fac_app (e : U ⋙ F ≅ G ⋙ V)
    (K : HomotopyCategory.Plus B) :
    F.rightDerivedFunctorPlusUnith.app (U.mapHomotopyCategoryPlus.obj K) ≫
        F.rightDerivedFunctorPlus.map (U.rightDerivedFunctorPlusUnith.app K) ≫
          (rightDerivedSquareIso e).hom.app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((homotopySquareIso e).hom.app K) ≫
        V.rightDerivedFunctorPlusUnith.app (G.mapHomotopyCategoryPlus.obj K) ≫
          V.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnith.app K) := by
  let c := Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ F))
  have hu : F.rightDerivedFunctorPlusUnith.app (U.mapHomotopyCategoryPlus.obj K) ≫
      F.rightDerivedFunctorPlus.map (U.rightDerivedFunctorPlusUnith.app K) =
      DerivedCategory.Plus.Qh.map (c.hom.app K) ≫
        (U ⋙ F).rightDerivedFunctorPlusUnith.app K ≫
          (derivedCompositionIso U F).hom.app (DerivedCategory.Plus.Qh.obj K) := by
    rw [derivedCompositionIso_fac, derivedCompositionUnit_app]
    simp only [c, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, hu]
  dsimp only [rightDerivedSquareIso, derivedPlusNatIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [NatTrans.rightDerivedFunctorPlus_fach_app_assoc, derivedCompositionIso_fac,
    derivedCompositionUnit_app]
  simp only [homotopySquareIso, homotopyPlusNatIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.map_comp, Category.assoc, c]

end Square
end
end Submission.Obl.hs304_compact_cylinder_neutral
