-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/DerivedCompositionNaturality.lean.
-- Original source attributions are retained below.
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence

/-! The actual composition comparison is natural in the second additive functor. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects]
    (G H : D ⥤ E) [G.Additive] [H.Additive] (τ : G ⟶ H)

/-- This compares the canonical derived composition maps, rather than
choosing a new comparison independently for each coefficient functor. -/
theorem derivedCompositionIso_naturality_second :
    (Functor.whiskerLeft F τ).rightDerivedFunctorPlus ≫ (derivedCompositionIso F H).hom =
      (derivedCompositionIso F G).hom ≫ Functor.whiskerLeft F.rightDerivedFunctorPlus τ.rightDerivedFunctorPlus := by
  apply Functor.rightDerived_ext _ (F ⋙ G).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  have hmap : DerivedCategory.Plus.Q.map
      ((Functor.whiskerLeft F τ).mapCochainComplexPlus.app K) =
      DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (F.mapCochainComplexPlus.obj K)) := rfl
  have hτ := τ.rightDerivedFunctorPlus.naturality (F.rightDerivedFunctorPlusUnit.app K)
  simp only [Functor.comp_obj] at hτ
  have hleft : (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (Functor.whiskerLeft F τ).rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K) ≫
        (derivedCompositionIso F H).hom.app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (F.mapCochainComplexPlus.obj K)) ≫
        H.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          H.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
    rw [← Category.assoc, NatTrans.rightDerivedFunctorPlus_fac_app, Category.assoc,
      derivedCompositionIso_hom_fac_cochain, hmap]
  have hright : (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (derivedCompositionIso F G).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        τ.rightDerivedFunctorPlus.app (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) =
      DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (F.mapCochainComplexPlus.obj K)) ≫
        H.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          H.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
    rw [← Category.assoc, derivedCompositionIso_hom_fac_cochain, Category.assoc,
      hτ, ← Category.assoc,
      NatTrans.rightDerivedFunctorPlus_fac_app, Category.assoc]
  exact hleft.trans hright.symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
