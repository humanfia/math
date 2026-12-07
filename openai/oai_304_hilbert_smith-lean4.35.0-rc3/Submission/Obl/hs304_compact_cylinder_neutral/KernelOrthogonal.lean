import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Adjunction.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- Objects invisible under the projection. -/
def projectionKernel (P : C ⥤ B) : ObjectProperty C := fun K => IsZero (P.obj K)

/-- Objects with no maps from a projection-invisible object. -/
def kernelRightOrthogonal (P : C ⥤ B) : ObjectProperty C :=
  (projectionKernel P).rightOrthogonal

theorem projectionKernelStableUnderShift (P : C ⥤ B) [P.CommShift ℤ] :
    (projectionKernel P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK =>
    ((shiftFunctor B n).map_isZero hK).of_iso ((P.commShiftIso n).app K)⟩

/-- Mathlib's orthogonal construction supplies the entire triangulated closure. -/
theorem kernelRightOrthogonalIsTriangulated (P : C ⥤ B) [P.CommShift ℤ] :
    (kernelRightOrthogonal P).IsTriangulated := by
  let : (projectionKernel P).IsStableUnderShift ℤ := projectionKernelStableUnderShift P
  dsimp [kernelRightOrthogonal]
  infer_instance

theorem kernelRightOrthogonalClosedIso (P : C ⥤ B) :
    (kernelRightOrthogonal P).IsClosedUnderIsomorphisms := by
  dsimp [kernelRightOrthogonal]
  infer_instance

/-- Orthogonality is preserved by retracts, directly on morphisms. -/
theorem kernelRightOrthogonalStableUnderRetracts (P : C ⥤ B) :
    (kernelRightOrthogonal P).IsStableUnderRetracts where
  of_retract r hY := by
    intro K f hK
    calc
      f = (f ≫ r.i) ≫ r.r := by rw [Category.assoc, r.retract, Category.comp_id]
      _ = 0 := by rw [hY (f ≫ r.i) hK, zero_comp]

/-- Every value of a genuine right adjoint is right orthogonal to the kernel. -/
theorem rightAdjoint_kernelRightOrthogonal {P : C ⥤ B} {R : B ⥤ C}
    (a : P ⊣ R) (A : B) : kernelRightOrthogonal P (R.obj A) := by
  intro K f hK
  apply (a.homEquiv K A).symm.injective
  exact hK.eq_of_src _ _

/-- Projection detects isomorphisms between kernel-right-orthogonal objects.
The cone is both invisible and orthogonal to itself, so its identity vanishes. -/
theorem isIso_of_map_isIso_on_kernelRightOrthogonal (P : C ⥤ B)
    [P.CommShift ℤ] [P.IsTriangulated] {U V : C} (f : U ⟶ V)
    (hU : kernelRightOrthogonal P U) (hV : kernelRightOrthogonal P V)
    [IsIso (P.map f)] : IsIso f := by
  let : (kernelRightOrthogonal P).IsTriangulated := kernelRightOrthogonalIsTriangulated P
  let : (kernelRightOrthogonal P).IsClosedUnderIsomorphisms := kernelRightOrthogonalClosedIso P
  obtain ⟨Z, b, δ, hT⟩ := distinguished_cocone_triangle f
  have hK : projectionKernel P Z :=
    Triangle.isZero₃_of_isIso₁ _ (P.map_distinguished _ hT) (by
      change IsIso (P.map f); infer_instance)
  have hQ : kernelRightOrthogonal P Z :=
    (kernelRightOrthogonal P).ext_of_isTriangulatedClosed₃ _ hT hU hV
  have hZ : IsZero Z := (IsZero.iff_id_eq_zero Z).mpr (hQ (𝟙 Z) hK)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp hZ

section Preimage

variable {D : Type u₃} [Category.{v₃} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The relative object's orthogonality is a thick property, independent of
any shift coherence of a chosen trace comparison natural transformation. -/
theorem relativeKernelOrthogonalIsTriangulated (P : C ⥤ B) [P.CommShift ℤ]
    (J : D ⥤ C) [J.CommShift ℤ] [J.IsTriangulated] :
    ((kernelRightOrthogonal P).inverseImage J).IsTriangulated := by
  let : (kernelRightOrthogonal P).IsTriangulated := kernelRightOrthogonalIsTriangulated P
  let : (kernelRightOrthogonal P).IsClosedUnderIsomorphisms := kernelRightOrthogonalClosedIso P
  infer_instance

theorem relativeKernelOrthogonalStableUnderRetracts (P : C ⥤ B) (J : D ⥤ C) :
    ((kernelRightOrthogonal P).inverseImage J).IsStableUnderRetracts := by
  let : (kernelRightOrthogonal P).IsStableUnderRetracts := kernelRightOrthogonalStableUnderRetracts P
  exact ⟨fun r h => (kernelRightOrthogonal P).prop_of_retract (r.map J) h⟩

/-- A shift of the relative object's value defines the same thick
orthogonality property. The shifted functor needs no separate exactness data. -/
theorem relativeShiftKernelOrthogonalIsTriangulated (P : C ⥤ B) [P.CommShift ℤ]
    (J : D ⥤ C) [J.CommShift ℤ] [J.IsTriangulated] (n : ℤ) :
    ((kernelRightOrthogonal P).inverseImage (J ⋙ shiftFunctor C n)).IsTriangulated := by
  let : (kernelRightOrthogonal P).IsTriangulated := kernelRightOrthogonalIsTriangulated P
  let : (kernelRightOrthogonal P).IsClosedUnderIsomorphisms := kernelRightOrthogonalClosedIso P
  have h : (kernelRightOrthogonal P).inverseImage (J ⋙ shiftFunctor C n) =
      (kernelRightOrthogonal P).inverseImage J := by
    funext A
    exact propext ((kernelRightOrthogonal P).prop_shift_iff_of_isStableUnderShift (J.obj A) n)
  rw [h]
  exact relativeKernelOrthogonalIsTriangulated P J

end Preimage

end Submission.Obl.hs304_compact_cylinder_neutral
