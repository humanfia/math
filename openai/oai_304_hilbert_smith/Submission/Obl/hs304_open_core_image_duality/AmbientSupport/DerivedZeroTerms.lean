-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/DerivedZeroTerms.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/DerivedZeroTerms.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Vanishing from the terms of an injective model

If an additive functor vanishes on every term of a bounded below
injective model, its actual total right-derived image vanishes.
-/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- Termwise vanishing on one injective model gives actual derived vanishing. -/
theorem rightDerivedFunctorPlus_isZero_of_injective_model
    (F : C ⥤ D) [F.Additive] (A : DerivedCategory.Plus C)
    (I : CochainComplex.Plus (InjectiveObject C))
    (e : DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I) ≅ A)
    (hI : ∀ n : ℤ, IsZero (F.obj (((InjectiveObject.ι C).mapCochainComplexPlus.obj I).obj.X n))) :
    IsZero (F.rightDerivedFunctorPlus.obj A) := by
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have : IsIso (F.rightDerivedFunctorPlusUnit.app J) := by dsimp [J]; infer_instance
  have hzero : IsZero (F.mapCochainComplexPlus.obj J) := by
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext
    ext n
    exact (hI n).eq_of_src _ _
  exact IsZero.of_iso (DerivedCategory.Plus.Q.map_isZero hzero)
    (F.rightDerivedFunctorPlus.mapIso e.symm ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app J)).symm)

/-- If an additive functor vanishes on every object, its actual total
right-derived functor vanishes on every bounded below derived object. -/
theorem rightDerivedFunctorPlus_isZero_of_obj_isZero
    (F : C ⥤ D) [F.Additive] (hF : ∀ M : C, IsZero (F.obj M))
    (A : DerivedCategory.Plus C) : IsZero (F.rightDerivedFunctorPlus.obj A) := by
  obtain ⟨b, hb⟩ := A.property
  have : A.IsGE b := (A.isGE_ι_obj_iff b).mp hb
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A b
  exact rightDerivedFunctorPlus_isZero_of_injective_model F A I e (fun _ => hF _)

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
