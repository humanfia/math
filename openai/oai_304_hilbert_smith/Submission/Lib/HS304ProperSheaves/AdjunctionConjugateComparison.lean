-- Adapted from: here:o004
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-! The actual uniqueness comparison and its conjugate on right adjoints. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G G' : D ⥤ C}

/-- Transporting the right adjoint and comparing the left adjoints gives
the original right comparison under conjugation. -/
theorem leftAdjointUniq_ofNatIsoRight_inv_conjugate
    (adj : F ⊣ G) (adj' : F' ⊣ G') (e : G ≅ G') :
    conjugateEquiv adj adj'
      (Adjunction.leftAdjointUniq (adj.ofNatIsoRight e) adj').inv = e.hom := by
  apply (conjugateEquiv adj adj').symm.injective
  simp only [Equiv.symm_apply_apply]
  apply NatTrans.ext
  funext X
  apply (adj'.homEquiv X _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Adjunction.leftAdjointUniq_inv_app,
    Adjunction.unit_leftAdjointUniq_hom_app]
  exact unit_conjugateEquiv_symm adj adj' e.hom X

/-- The forward uniqueness comparison conjugates to the inverse right
comparison, with both existing adjunction structures kept fixed. -/
theorem leftAdjointUniq_ofNatIsoRight_hom_conjugate
    (adj : F ⊣ G) (adj' : F' ⊣ G') (e : G ≅ G') :
    conjugateEquiv adj' adj
      (Adjunction.leftAdjointUniq (adj.ofNatIsoRight e) adj').hom = e.inv := by
  apply (cancel_epi e.hom).mp
  rw [← leftAdjointUniq_ofNatIsoRight_inv_conjugate adj adj' e,
    conjugateEquiv_comp]
  simp only [Iso.hom_inv_id, conjugateEquiv_id]
  rw [leftAdjointUniq_ofNatIsoRight_inv_conjugate adj adj' e]
  exact e.hom_inv_id.symm

variable {F₁ F₂ F₃ F₄ : C ⥤ D} {G₁ G₂ G₃ G₄ : D ⥤ C}

/-- Conjugation reverses a chain of three left-adjoint comparisons. -/
theorem conjugateEquiv_comp_three
    (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a₃ : F₃ ⊣ G₃) (a₄ : F₄ ⊣ G₄)
    (α : F₂ ⟶ F₁) (β : F₃ ⟶ F₂) (γ : F₄ ⟶ F₃) :
    conjugateEquiv a₁ a₄ (γ ≫ β ≫ α) =
      conjugateEquiv a₁ a₂ α ≫ conjugateEquiv a₂ a₃ β ≫
        conjugateEquiv a₃ a₄ γ := by
  rw [← Category.assoc, ← conjugateEquiv_comp a₁ a₂ a₄,
    ← conjugateEquiv_comp a₂ a₃ a₄]

end

end Submission.Lib.HS304ProperSheaves
