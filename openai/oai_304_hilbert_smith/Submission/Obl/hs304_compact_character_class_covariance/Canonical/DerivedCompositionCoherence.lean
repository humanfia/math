-- Adapted from LOT o004, session x0111, 3874ddf,
-- Submission/Obl/hs304_local_exclusion/DerivedCompositionCoherence.lean. Only the owned module/namespace prefix was changed.
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Associativity of the actual derived-composition comparisons, proved
from their normalized cochain units and the derived universal property. -/

namespace Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  [Abelian C] [Abelian D] [Abelian E] [Abelian B]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory B]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B)
  [F.Additive] [G.Additive] [H.Additive]
  [F.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]

/-- The two actual comparison maps for a triple composite agree. -/
theorem derivedCompositionIso_hom_assoc :
    (derivedCompositionIso (F ⋙ G) H).hom ≫
        whiskerRight (derivedCompositionIso F G).hom H.rightDerivedFunctorPlus =
      (derivedCompositionIso F (G ⋙ H)).hom ≫
        whiskerLeft F.rightDerivedFunctorPlus (derivedCompositionIso G H).hom := by
  apply Functor.rightDerived_ext ((F ⋙ G) ⋙ H).rightDerivedFunctorPlus
    ((F ⋙ G) ⋙ H).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  let uF := F.rightDerivedFunctorPlusUnit.app K
  let uG := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let uH := H.rightDerivedFunctorPlusUnit.app
    (G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj K))
  let cFG := (derivedCompositionIso F G).hom.app (DerivedCategory.Plus.Q.obj K)
  let cFGH := (derivedCompositionIso (F ⋙ G) H).hom.app (DerivedCategory.Plus.Q.obj K)
  let cFGH' := (derivedCompositionIso F (G ⋙ H)).hom.app (DerivedCategory.Plus.Q.obj K)
  let cGH := (derivedCompositionIso G H).hom.app
    (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K))
  have hFG := derivedCompositionIso_hom_fac_cochain F G K
  have hFGH := derivedCompositionIso_hom_fac_cochain (F ⋙ G) H K
  have hFGH' := derivedCompositionIso_hom_fac_cochain F (G ⋙ H) K
  have hGH := derivedCompositionIso_hom_fac_cochain G H (F.mapCochainComplexPlus.obj K)
  have hn : (G ⋙ H).rightDerivedFunctorPlus.map uF ≫ cGH =
      (derivedCompositionIso G H).hom.app
          (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlus.map uF) :=
    (derivedCompositionIso G H).hom.naturality uF
  have hL : ((F ⋙ G) ⋙ H).rightDerivedFunctorPlusUnit.app K ≫
      (cFGH ≫ H.rightDerivedFunctorPlus.map cFG) =
    uH ≫ H.rightDerivedFunctorPlus.map uG ≫
      H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlus.map uF) := by
    change ((F ⋙ G) ⋙ H).rightDerivedFunctorPlusUnit.app K ≫
        ((derivedCompositionIso (F ⋙ G) H).hom.app (DerivedCategory.Plus.Q.obj K) ≫
          H.rightDerivedFunctorPlus.map cFG) = _
    rw [← Category.assoc, hFGH, Category.assoc,
      ← H.rightDerivedFunctorPlus.map_comp, hFG, H.rightDerivedFunctorPlus.map_comp]
    rfl
  have hR : ((F ⋙ G) ⋙ H).rightDerivedFunctorPlusUnit.app K ≫ (cFGH' ≫ cGH) =
    uH ≫ H.rightDerivedFunctorPlus.map uG ≫
      H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlus.map uF) := by
    change (F ⋙ (G ⋙ H)).rightDerivedFunctorPlusUnit.app K ≫
        ((derivedCompositionIso F (G ⋙ H)).hom.app (DerivedCategory.Plus.Q.obj K) ≫ cGH) = _
    rw [← Category.assoc, hFGH', Category.assoc]
    change (G ⋙ H).rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      ((G ⋙ H).rightDerivedFunctorPlus.map uF ≫ cGH) = _
    rw [hn, ← Category.assoc, hGH]
    simp only [uH, uG, Category.assoc]
  exact hL.trans hR.symm

/-- Associativity retains the actual isomorphisms, including their inverses. -/
theorem derivedCompositionIso_assoc :
    derivedCompositionIso (F ⋙ G) H ≪≫
        isoWhiskerRight (derivedCompositionIso F G) H.rightDerivedFunctorPlus =
      derivedCompositionIso F (G ⋙ H) ≪≫
        isoWhiskerLeft F.rightDerivedFunctorPlus (derivedCompositionIso G H) := by
  apply Iso.ext
  exact derivedCompositionIso_hom_assoc F G H

theorem derivedCompositionIso_hom_assoc_app (K : DerivedCategory.Plus C) :
    (derivedCompositionIso (F ⋙ G) H).hom.app K ≫
        H.rightDerivedFunctorPlus.map ((derivedCompositionIso F G).hom.app K) =
      (derivedCompositionIso F (G ⋙ H)).hom.app K ≫
        (derivedCompositionIso G H).hom.app (F.rightDerivedFunctorPlus.obj K) :=
  congr_app (derivedCompositionIso_hom_assoc F G H) K

theorem derivedCompositionIso_inv_assoc_app (K : DerivedCategory.Plus C) :
    H.rightDerivedFunctorPlus.map ((derivedCompositionIso F G).inv.app K) ≫
        (derivedCompositionIso (F ⋙ G) H).inv.app K =
      (derivedCompositionIso G H).inv.app (F.rightDerivedFunctorPlus.obj K) ≫
        (derivedCompositionIso F (G ⋙ H)).inv.app K := by
  have h := congrArg (fun e => e.inv.app K) (derivedCompositionIso_assoc F G H)
  exact h

end
end Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves
