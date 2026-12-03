import Submission.Lib.HS304WittKernel
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304WittKernel

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  {B : Type u₂} [Category.{v₂} B] [HasZeroObject B] [HasShift B ℤ]
  [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (F : C ⥤ B) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
  (P : ObjectProperty C) [P.IsTriangulated] [F.IsLocalization P.trW]

-- Adapted from LOT tree g-oai-304-v45, o194, session x1018, file
-- Submission/Obl/hs304_geometric_pole_rows/Verdier/KernelSupport.lean.
/-- A killed object is an actual retract of an object in the localization subcategory. -/
theorem kernel_le_retractClosure : F.kernel ≤ P.retractClosure := by
  intro X hX
  have hz : F.map (𝟙 X) = F.map (0 : X ⟶ X) := by
    simpa only [F.map_id, F.map_zero] using hX.eq_of_src (𝟙 (F.obj X)) 0
  obtain ⟨Y, s, hs, he⟩ := (P.trW.map_eq_iff_precomp F (𝟙 X) (0 : X ⟶ X)).mp hz
  have hs0 : s = 0 := by simpa only [Category.comp_id, comp_zero] using he
  obtain ⟨Z, g, w, hT, hZ⟩ := (P.trW_iff s).mp hs
  obtain ⟨r, hr⟩ := (Triangle.mk s g w).yoneda_exact₂ hT (𝟙 X) (by simp [hs0])
  exact ⟨Z, hZ, ⟨{ i := g, r := r, retract := hr.symm }⟩⟩

/-- For a retract-closed localization subcategory, the killed objects are exactly its objects. -/
theorem localization_kernel_eq [P.IsStableUnderRetracts] : F.kernel = P := by
  apply le_antisymm
  · simpa only [P.retractClosure_eq_self] using kernel_le_retractClosure F P
  · exact le_kernel_of_isLocalization F P

end Submission.Obl.hs304_witt_localization_rows
