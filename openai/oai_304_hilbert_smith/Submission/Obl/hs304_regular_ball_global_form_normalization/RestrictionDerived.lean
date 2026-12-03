import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Comparing a specified bounded-below restriction with exact unbounded restriction. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

local instance (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
local instance (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology

/-- The functor induced by an exact additive functor is additive. -/
theorem mapDerivedCategory_additive (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    F.mapDerivedCategory.Additive := by
  rw [Localization.functor_additive_iff DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
  exact Functor.additive_of_iso F.mapDerivedCategoryFactorsh.symm

/-- A restriction pinned on actual complexes agrees, after the full inclusion,
with exact degreewise restriction on the unbounded derived category. -/
def restrictionUnboundedIso (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (e : F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ G) :
    G ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q (C := C)) (CochainComplex.Plus.quasiIso C)
      (DerivedCategory D)).preimageIso
    (isoWhiskerRight e.symm DerivedCategory.Plus.ι ≪≫
      isoWhiskerLeft F.mapCochainComplexPlus (DerivedCategory.Plus.QCompιIso D) ≪≫
      isoWhiskerRight F.mapCochainComplexPlusCompι DerivedCategory.Q ≪≫
      isoWhiskerLeft (CochainComplex.Plus.ι C) F.mapDerivedCategoryFactors.symm ≪≫
      isoWhiskerRight (DerivedCategory.Plus.QCompιIso C).symm F.mapDerivedCategory)

/-- The comparison transfers vanishing from exact unbounded restriction to
the supplied bounded-below restriction. -/
theorem restriction_map_eq_zero_of_unbounded (F : C ⥤ D) [F.Additive]
    [F.PreservesHomology] (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (e : F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ G)
    {A B : DerivedCategory.Plus C} (f : A ⟶ B)
    (hf : F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f) = 0) :
    G.map f = 0 := by
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_zero]
  let a := restrictionUnboundedIso F G e
  apply (cancel_mono (a.hom.app B)).mp
  rw [zero_comp, ← Functor.comp_map, a.hom.naturality]
  change a.hom.app A ≫ F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f) = 0
  rw [hf, comp_zero]

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
