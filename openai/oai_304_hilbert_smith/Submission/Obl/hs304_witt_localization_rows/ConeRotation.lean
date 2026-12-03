import Submission.Obl.hs304_contractible_open_witt_surjectivity.ReverseCone

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_witt_localization_rows.ConeRotation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- The accepted reverse-cone theorem, packaged as a positive cone diagram
on the form's own object. No linear structure is needed for this direction. -/
theorem exists_positiveCone_of_lagrangian (D : Duality C) (hD : D.IsExact)
    (A : (neighborDuality D hD).Form) (L : A.Lagrangian) :
    ∃ (X : C) (f : X ⟶ D.obj X)
      (u : D.obj X ⟶ A.obj) (δ : A.obj ⟶ X⟦(1 : ℤ)⟧),
      f = (D.eta X).hom ≫ D.map f ∧
      Triangle.mk f u δ ∈ distTriang C ∧
      A.pairing.hom ≫ (neighborDuality D hD).map u =
        δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧' := by
  obtain ⟨f, hf, hT, hSq⟩ :=
    Submission.Obl.hs304_contractible_open_witt_surjectivity.symmetric_morphism_of_neighbor_lagrangian
      D hD A L
  exact ⟨D.obj L.obj, f, (D.eta L.obj).inv ≫ L.inclusion,
    A.pairing.hom ≫ (neighborDuality D hD).map L.inclusion, hf, hT, hSq⟩

end Submission.Obl.hs304_witt_localization_rows.ConeRotation
