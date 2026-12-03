import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.ObjectProperty.Retract

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

noncomputable section

variable {C D : Type*} [Category* C] [Category* D]

/-- The objects on which a specified natural transformation is invertible. -/
def transformationIsoLocus {F G : C ⥤ D} (α : F ⟶ G) : ObjectProperty C :=
  fun X => IsIso (α.app X)

local instance transformationIsoLocus_retracts {F G : C ⥤ D} (α : F ⟶ G) :
    (transformationIsoLocus α).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    letI : IsIso (α.app Y) := hY
    refine ⟨⟨G.map r.i ≫ inv (α.app Y) ≫ F.map r.r, ?_, ?_⟩⟩
    · rw [← Category.assoc, ← α.naturality, Category.assoc,
        IsIso.hom_inv_id_assoc, ← F.map_comp, r.retract, F.map_id]
    · rw [Category.assoc, Category.assoc, α.naturality,
        IsIso.inv_hom_id_assoc, ← G.map_comp, r.retract, G.map_id]

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

local instance transformationIsoLocus_triangulated {F G : C ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G) [NatTrans.CommShift α ℤ] :
    (transformationIsoLocus α).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, isIso_of_source_target_iso_zero _
    (F.map_isZero (isZero_zero _)).isoZero (G.map_isZero (isZero_zero _)).isoZero⟩
  isStableUnderShiftBy n := ⟨fun X hX => by
    letI : IsIso (α.app X) := hX
    change IsIso (α.app (X⟦n⟧))
    apply (isIso_comp_right_iff _ ((G.commShiftIso n).hom.app X)).mp
    rw [← NatTrans.shift_app_comm]
    infer_instance⟩
  ext₂' T hT h₁ h₃ := by
    let φ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
      Triangle.homMk _ _ (α.app T.obj₁) (α.app T.obj₂) (α.app T.obj₃)
        (α.naturality _) (α.naturality _) (by
          dsimp
          simp only [Category.assoc, NatTrans.shift_app_comm α (1 : ℤ) T.obj₁,
            NatTrans.naturality_assoc])
    have h₂ : IsIso (α.app T.obj₂) :=
      isIso₂_of_isIso₁₃ φ (F.map_distinguished _ hT) (G.map_distinguished _ hT) h₁ h₃
    exact ⟨T.obj₂, h₂, ⟨Iso.refl _⟩⟩

/-- The actual unit-iso locus is triangulated. Internally the right adjoint
uses its induced shift structure, so no extra shift coherence for a chosen
presentation of that right adjoint is required. -/
theorem adjunction_unit_isoLocus_triangulated {F : C ⥤ D} {G : D ⥤ C}
    [F.CommShift ℤ] [F.IsTriangulated] (adj : F ⊣ G) :
    (transformationIsoLocus adj.unit).IsTriangulated := by
  letI : G.CommShift ℤ := adj.rightAdjointCommShift ℤ
  letI : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  letI : G.IsTriangulated := adj.isTriangulated_rightAdjoint
  infer_instance

/-- To prove a specified adjunction unit invertible on a thick envelope,
it suffices to prove it invertible on the generating objects. -/
theorem adjunction_unit_isIso_on_envelope {F : C ⥤ D} {G : D ⥤ C}
    [F.CommShift ℤ] [F.IsTriangulated] (adj : F ⊣ G) (P : ObjectProperty C)
    (h : P ≤ transformationIsoLocus adj.unit) :
    P.triangEnvelope ≤ transformationIsoLocus adj.unit := by
  letI := adjunction_unit_isoLocus_triangulated adj
  exact (ObjectProperty.triangEnvelope_le_iff _).mpr h

end
end Submission.Obl.hs304_compact_cylinder_neutral
