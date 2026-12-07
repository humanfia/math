import Mathlib

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor Pretriangulated ZeroObject

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- Objects where the comparison between two functors is invertible. -/
def isoLocus (τ : F ⟶ G) : ObjectProperty C := fun X ↦ IsIso (τ.app X)

scoped instance (τ : F ⟶ G) : (isoLocus τ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    have : IsIso (τ.app X) := h
    have heq : τ.app Y = F.map e.inv ≫ τ.app X ≫ G.map e.hom := by
      rw [← τ.naturality, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp]
    rw [show isoLocus τ Y = IsIso (τ.app Y) from rfl, heq]
    infer_instance

scoped instance (τ : F ⟶ G) (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    (isoLocus τ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have : IsIso (whiskerLeft p.diag τ) := by
      have (j : J) : IsIso ((whiskerLeft p.diag τ).app j) := p.prop_diag_obj j
      exact NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit p.diag τ _ p.isColimit

section Triangulated

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

scoped instance : (isoLocus τ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C,
    (F.map_isZero (isZero_zero C)).isIso (G.map_isZero (isZero_zero C)) _⟩

scoped instance : (isoLocus τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X h ↦ by
    have : IsIso (τ.app X) := h
    change IsIso (τ.app (X⟦n⟧))
    rw [τ.app_shift n X]
    infer_instance⟩

scoped instance : (isoLocus τ).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
    let φ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T := {
      hom₁ := τ.app T.obj₁
      hom₂ := τ.app T.obj₂
      hom₃ := τ.app T.obj₃
      comm₁ := τ.naturality T.mor₁
      comm₂ := τ.naturality T.mor₂
      comm₃ := by
        dsimp
        rw [Category.assoc, τ.shift_app_comm (1 : ℤ) T.obj₁,
          ← Category.assoc, τ.naturality]
        simp only [Category.assoc] }
    exact isIso₂_of_isIso₁₃ φ (F.map_distinguished T hT) (G.map_distinguished T hT) h₁ h₃

scoped instance : (isoLocus τ).IsTriangulated where

end Triangulated

end Submission.Obl.dsol_m_functorial_excisive_complex_model
