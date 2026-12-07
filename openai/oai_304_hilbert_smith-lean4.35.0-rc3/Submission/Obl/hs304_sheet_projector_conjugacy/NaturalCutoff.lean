import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.EpiMono

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory

/-- A natural comparison commutes with an operation admitting a global lift
on an object mapping epimorphically onto the object under consideration. -/
theorem naturalEnd_commutes_of_epi_lift {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (η : F ⟶ F) {A B : C} (t : B ⟶ A) [Epi (F.map t)]
    (w : B ⟶ B) (u : F.obj A ⟶ F.obj A)
    (h : F.map w ≫ F.map t = F.map t ≫ u) :
    η.app A ≫ u = u ≫ η.app A := by
  apply (cancel_epi (F.map t)).mp
  calc
    F.map t ≫ (η.app A ≫ u) = (η.app B ≫ F.map t) ≫ u := by
      rw [← Category.assoc, η.naturality t]
    _ = η.app B ≫ (F.map w ≫ F.map t) := by
      rw [Category.assoc, h]
    _ = (F.map w ≫ η.app B) ≫ F.map t := by
      rw [← Category.assoc, ← η.naturality w]
    _ = F.map w ≫ (F.map t ≫ η.app A) := by
      rw [Category.assoc, η.naturality t]
    _ = F.map t ≫ (u ≫ η.app A) := by
      rw [← Category.assoc, h, Category.assoc]

end Submission.Obl.hs304_sheet_projector_conjugacy
