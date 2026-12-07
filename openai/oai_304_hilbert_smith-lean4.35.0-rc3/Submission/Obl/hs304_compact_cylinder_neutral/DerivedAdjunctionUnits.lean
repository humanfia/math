import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- On a represented complex, the homotopy adjunction unit is the image
of the degreewise adjunction unit. -/
theorem homotopyPlusAdjunction_unit_quotient_obj (adj : F ⊣ G) (K : CochainComplex.Plus C) :
    (homotopyPlusAdjunction adj).unit.app ((HomotopyCategory.Plus.quotient C).obj K) =
      (HomotopyCategory.Plus.quotient C).map ((cochainPlusAdjunction adj).unit.app K) := by
  dsimp only [homotopyPlusAdjunction]
  rw [Adjunction.localization_unit_app]
  simp only [Functor.quotientCompMapHomotopyCategoryPlusIso, Iso.symm_hom,
    Iso.refl_inv, NatTrans.id_app]
  dsimp only [Functor.comp_obj]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id, Category.comp_id]

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [IsIso F.rightDerivedFunctorPlusUnith]

/-- The unit of the chosen actual derived adjunction has the expected
compatibility with the ordinary homotopy-category adjunction and the two
derived-functor units. -/
theorem exactDerivedAdjunction_unit_fac (adj : F ⊣ G) (K : HomotopyCategory.Plus C) :
    (exactDerivedAdjunction adj).unit.app (DerivedCategory.Plus.Qh.obj K) ≫
        G.rightDerivedFunctorPlus.map ((CategoryTheory.inv F.rightDerivedFunctorPlusUnith).app K) =
      DerivedCategory.Plus.Qh.map ((homotopyPlusAdjunction adj).unit.app K) ≫
        G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) := by
  let α := CategoryTheory.inv F.rightDerivedFunctorPlusUnith
  let β := G.rightDerivedFunctorPlusUnith
  let α' := (Functor.associator _ _ _).inv ≫ whiskerRight α G.rightDerivedFunctorPlus
  have : IsIso α' := by dsimp [α', α]; infer_instance
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      α' (HomotopyCategory.Plus.quasiIso C) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso α')
  exact (homotopyPlusAdjunction adj).derivedη_fac_app (HomotopyCategory.Plus.quasiIso C) α β K

end
end Submission.Obl.hs304_compact_cylinder_neutral
