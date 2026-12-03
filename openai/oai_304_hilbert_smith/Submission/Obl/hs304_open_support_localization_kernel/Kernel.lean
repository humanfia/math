import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract

set_option autoImplicit false

namespace Submission.Obl.hs304_open_support_localization_kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v u' v'

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S]
  [HasShift S ℤ] [∀ n : ℤ, (shiftFunctor S n).Additive]
  [Pretriangulated S] [IsTriangulated S]
  (P : ObjectProperty S) [P.IsTriangulated] [P.IsStableUnderRetracts]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (F : S ⥤ D) [F.Additive] [F.IsLocalization P.trW]

/-- An additive localization at the cone class of a thick property kills
exactly the objects with that property. -/
theorem isZero_obj_iff (A : S) : IsZero (F.obj A) ↔ P A := by
  constructor
  · intro hA
    have h : F.map (𝟙 A) = F.map (0 : A ⟶ A) := by
      rw [F.map_id, F.map_zero, hA.eq_of_src (𝟙 _) 0]
    obtain ⟨B, s, hs, heq⟩ :=
      (MorphismProperty.map_eq_iff_precomp F P.trW (𝟙 A) 0).mp h
    have hs0 : s = 0 := by simpa using heq
    obtain ⟨Z, g, k, hT, hZ⟩ := hs
    obtain ⟨r, hr⟩ := (Triangle.mk s g k).yoneda_exact₂ hT (𝟙 A) (by simp [hs0])
    exact P.prop_of_retract ⟨g, r, hr.symm⟩ hZ
  · intro hA
    have hs : P.trW (0 : 0 ⟶ A) :=
      ObjectProperty.trW.mk P (contractible_distinguished₁ A) hA
    have : IsIso (F.map (0 : 0 ⟶ A)) := Localization.inverts F P.trW _ hs
    exact (F.map_isZero (isZero_zero S)).of_iso (asIso (F.map (0 : 0 ⟶ A))).symm

end Submission.Obl.hs304_open_support_localization_kernel
