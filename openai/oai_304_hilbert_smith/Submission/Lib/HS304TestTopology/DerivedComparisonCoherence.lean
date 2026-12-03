-- Adapted from: here:o028
import Submission.Lib.HS304DerivedSheaves.DerivedComposition

namespace Submission.Lib.HS304TestTopology

open CategoryTheory
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]

/-- The accepted composition comparison respects its actual homotopy-level
derived unit, on every bounded-below homotopy object. -/
theorem derivedCompositionIso_hom_fac (K : HomotopyCategory.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnith.app K ≫
        (Submission.Lib.HS304DerivedSheaves.derivedCompositionIso F G).hom.app
          (DerivedCategory.Plus.Qh.obj K) =
      (Submission.Lib.HS304DerivedSheaves.derivedCompositionUnit F G).app K := by
  dsimp only [Submission.Lib.HS304DerivedSheaves.derivedCompositionIso,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
  simpa only [Iso.refl_hom, NatTrans.id_app, Category.id_comp] using
    (Functor.rightDerivedNatTrans_app (F ⋙ G).rightDerivedFunctorPlus
      (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
      (F ⋙ G).rightDerivedFunctorPlusUnith
      (Submission.Lib.HS304DerivedSheaves.derivedCompositionUnit F G)
      (HomotopyCategory.Plus.quasiIso C) (𝟙 _) K)

/-- The same canonical composition comparison respects the cochain units. -/
theorem derivedCompositionIso_hom_fac_cochain (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (Submission.Lib.HS304DerivedSheaves.derivedCompositionIso F G).hom.app
          (DerivedCategory.Plus.Q.obj K) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have hcomp :
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app
        ((HomotopyCategory.Plus.quotient C).obj K) = 𝟙 _ := by
    rfl
  have hcompQ : DerivedCategory.Plus.Qh.map
      ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app
        ((HomotopyCategory.Plus.quotient C).obj K)) = 𝟙 _ :=
    (congrArg (DerivedCategory.Plus.Qh.map) hcomp).trans (CategoryTheory.Functor.map_id _ _)
  have hqF : DerivedCategory.Plus.Qh.map
      (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) = 𝟙 _ := by
    change DerivedCategory.Plus.Qh.map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  have hqG : DerivedCategory.Plus.Qh.map
      (G.quotientCompMapHomotopyCategoryPlusIso.inv.app (F.mapCochainComplexPlus.obj K)) = 𝟙 _ := by
    change DerivedCategory.Plus.Qh.map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  have hqFG : DerivedCategory.Plus.Qh.map
      ((F ⋙ G).quotientCompMapHomotopyCategoryPlusIso.inv.app K) = 𝟙 _ := by
    change DerivedCategory.Plus.Qh.map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  simp only [Functor.rightDerivedFunctorPlusUnit_app, Category.assoc]
  rw [(Submission.Lib.HS304DerivedSheaves.derivedCompositionIso F G).hom.naturality]
  rw [reassoc_of% (derivedCompositionIso_hom_fac F G _)]
  simp [Submission.Lib.HS304DerivedSheaves.derivedCompositionUnit,
    hcompQ, hqF, hqG, hqFG, Functor.map_comp, Category.assoc]
  rfl

/-- The canonical derived identity comparison respects the actual cochain unit. -/
theorem derivedIdentityIso_hom_fac (K : CochainComplex.Plus C) :
    (𝟭 C).rightDerivedFunctorPlusUnit.app K ≫
        (Submission.Lib.HS304DerivedSheaves.derivedIdentityIso C).hom.app
          (DerivedCategory.Plus.Q.obj K) = 𝟙 _ := by
  let α : (𝟭 C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ 𝟭 (DerivedCategory.Plus C) := 𝟙 _
  letI : (𝟭 (DerivedCategory.Plus C)).IsRightDerivedFunctor α (CochainComplex.Plus.quasiIso C) :=
    Functor.isRightDerivedFunctor_of_inverts _ _ (Iso.refl _)
  dsimp only [Submission.Lib.HS304DerivedSheaves.derivedIdentityIso,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
  simpa only [Iso.refl_hom, NatTrans.id_app, Category.id_comp, α] using
    (Functor.rightDerivedNatTrans_app (𝟭 C).rightDerivedFunctorPlus
      (𝟭 (DerivedCategory.Plus C)) (𝟭 C).rightDerivedFunctorPlusUnit α
      (CochainComplex.Plus.quasiIso C) (𝟙 _) K)

end

end Submission.Lib.HS304TestTopology
