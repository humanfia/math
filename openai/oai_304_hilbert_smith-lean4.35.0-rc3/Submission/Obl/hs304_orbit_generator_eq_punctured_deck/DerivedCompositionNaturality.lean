-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 1f1eee9c (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedCompositionNaturality.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D]

/-- The prescribed composition comparison is natural in its first functor.
Both sides use the actual derived natural transformation. -/
theorem derivedCompositionIso_naturality_left
    {F₁ F₂ : C ⥤ D} (G : D ⥤ E)
    [F₁.Additive] [F₂.Additive] [G.Additive]
    [F₁.PreservesInjectiveObjects] [F₂.PreservesInjectiveObjects]
    (α : F₁ ⟶ F₂) :
    (derivedCompositionIso F₁ G).hom ≫
        Functor.whiskerRight α.rightDerivedFunctorPlus G.rightDerivedFunctorPlus =
      (Functor.whiskerRight α G).rightDerivedFunctorPlus ≫
        (derivedCompositionIso F₂ G).hom := by
  apply Functor.rightDerived_ext (F₁ ⋙ G).rightDerivedFunctorPlus
    (F₁ ⋙ G).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [reassoc_of% (derivedCompositionIso_hom_fac_cochain F₁ G K)]
  rw [← G.rightDerivedFunctorPlus.map_comp,
    NatTrans.rightDerivedFunctorPlus_fac_app α K]
  rw [G.rightDerivedFunctorPlus.map_comp]
  erw [← reassoc_of% (G.rightDerivedFunctorPlusUnit.naturality
    (α.mapCochainComplexPlus.app K))]
  erw [reassoc_of% (NatTrans.rightDerivedFunctorPlus_fac_app
    (Functor.whiskerRight α G) K)]
  rw [derivedCompositionIso_hom_fac_cochain F₂ G K]
  rfl

/-- The prescribed composition comparison is natural in its second functor.
No exactness assumption on that functor is needed. -/
theorem derivedCompositionIso_naturality_right
    (F : C ⥤ D) {G₁ G₂ : D ⥤ E}
    [F.Additive] [G₁.Additive] [G₂.Additive] [F.PreservesInjectiveObjects]
    (β : G₁ ⟶ G₂) :
    (derivedCompositionIso F G₁).hom ≫
        Functor.whiskerLeft F.rightDerivedFunctorPlus β.rightDerivedFunctorPlus =
      (Functor.whiskerLeft F β).rightDerivedFunctorPlus ≫
        (derivedCompositionIso F G₂).hom := by
  apply Functor.rightDerived_ext (F ⋙ G₁).rightDerivedFunctorPlus
    (F ⋙ G₁).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [reassoc_of% (derivedCompositionIso_hom_fac_cochain F G₁ K)]
  erw [β.rightDerivedFunctorPlus.naturality (F.rightDerivedFunctorPlusUnit.app K)]
  erw [reassoc_of% (NatTrans.rightDerivedFunctorPlus_fac_app β
    (F.mapCochainComplexPlus.obj K))]
  erw [reassoc_of% (NatTrans.rightDerivedFunctorPlus_fac_app
    (Functor.whiskerLeft F β) K)]
  rw [derivedCompositionIso_hom_fac_cochain F G₂ K]
  rfl

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
