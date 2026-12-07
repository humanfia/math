-- Adapted from this LOT tree, obligation o170, session x0623, commit 6b2fe45,
-- Submission/Obl/hs304_compact_witt_homotopy/ThickImage.lean.
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.Retract

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_form_lift

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Category.{v₂} B]

/-- Naturality makes a component on a retract into a retract of the
component on the larger object, so invertibility descends. -/
theorem isIso_app_of_retract {F G : C ⥤ B} (α : F ⟶ G) {X Y : C}
    (r : Retract X Y) [IsIso (α.app Y)] : IsIso (α.app X) := by
  exact (MorphismProperty.isomorphisms B).of_retract (α.retractArrowApp r) (by infer_instance)

/-- The image of a retract-closed class under a fully faithful right adjoint
is retract-closed. The adjunction supplies an actual source lift of each
retract, so no separate idempotent-completeness assumption is needed. -/
theorem rightAdjoint_image_retracts (P : ObjectProperty C) [P.IsStableUnderRetracts]
    (L : B ⥤ C) (F : C ⥤ B) (adj : L ⊣ F) [F.Full] [F.Faithful] :
    (P.map F).IsStableUnderRetracts where
  of_retract := by
    rintro X Y r ⟨A, hA, ⟨e⟩⟩
    let r' : Retract X (F.obj A) := r.trans (Retract.ofIso e.symm)
    have : IsIso (adj.unit.app X) := isIso_app_of_retract adj.unit r'
    have hL : P (L.obj X) :=
      P.prop_of_retract ((r'.map L).trans (Retract.ofIso (asIso (adj.counit.app A)))) hA
    exact ⟨L.obj X, hL, ⟨(asIso (adj.unit.app X)).symm⟩⟩

end Submission.Obl.hs304_compact_form_lift
