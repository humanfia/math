import Mathlib.CategoryTheory.Triangulated.Generators

set_option autoImplicit false

namespace Submission.Obl.hs304_open_support_witt_image

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

section

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Retracts of a triangulated subcategory again form a triangulated subcategory. -/
theorem retractClosure_triangulated (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] : P.retractClosure.IsTriangulated where
  exists_zero := by
    obtain ⟨Z, hZ, hP⟩ := P.exists_prop_of_containsZero
    exact ⟨Z, hZ, P.le_retractClosure Z hP⟩
  isStableUnderShiftBy n := ⟨by
    rintro A ⟨B, hB, ⟨r⟩⟩
    exact ⟨B⟦n⟧, P.le_shift n B hB, ⟨r.map (shiftFunctor C n)⟩⟩⟩
  ext₂' T hT h₁ h₃ := by
    have h : ObjectProperty.extensionProduct P.retractClosure P.retractClosure T.obj₂ :=
      ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩
    obtain ⟨B, ⟨Y, Z, f, g, h, hd, hY, hZ⟩, ⟨r⟩⟩ :=
      ObjectProperty.extensionProduct_retractClosure_retractClosure_le P P T.obj₂ h
    exact ⟨T.obj₂,
      ⟨B, P.ext_of_isTriangulatedClosed₂ (Triangle.mk f g h) hd hY hZ, ⟨r⟩⟩,
      ⟨Iso.refl _⟩⟩

end
end Submission.Obl.hs304_open_support_witt_image
