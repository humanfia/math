import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.SpectralMeasure
import Submission.Lib.HS304CharacterLattice

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_concrete_character_measures
namespace ConcreteBridge

open CategoryTheory CategoryTheory.Limits Submission.Lib

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  (D : HS304SheafWitt.Duality C)

/-- Forget the shift data while retaining the same functor and biduality. -/
abbrev forget : HS304CategoricalForms.Duality C :=
  HS304WittBridge.Witt.SharedBridge.parentDuality D

local instance bridgeDualityAdditive : (forget D).functor.Additive := D.additive

abbrev concreteForm (A : (forget D).Form) : D.Form :=
  HS304WittBridge.Witt.SharedBridge.sharedForm D A

abbrev abstractForm (A : D.Form) : (forget D).Form :=
  HS304WittBridge.Witt.SharedBridge.parentForm D A

theorem class_isometry {A B : D.Form} (f : A.Isometry B) :
    HS304SheafWitt.wittClass D A = HS304SheafWitt.wittClass D B :=
  HS304WittBridge.Witt.SharedBridge.shared_class_isometry D f

theorem class_orthogonal (A B E : D.Form) (h : A.IsOrthogonalSum B E) :
    HS304SheafWitt.wittClass D E =
      HS304SheafWitt.wittClass D A + HS304SheafWitt.wittClass D B :=
  HS304WittBridge.Witt.SharedBridge.shared_class_orthogonal D h

theorem class_opposite (A B : D.Form) (h : A.IsOpposite B) :
    HS304SheafWitt.wittClass D B = -HS304SheafWitt.wittClass D A := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using HS304WittBridge.Witt.SharedBridge.shared_class_opposite D h

/-- Elementary categorical form classes map to the exact simultaneous Witt
presentation used by Geometry. No triangular relation is discarded. -/
noncomputable def formToConcreteWitt :
    HS304CategoricalForms.FormGroup (forget D) →+ HS304SheafWitt.WittGroup D :=
  HS304CategoricalForms.liftFormGroup (forget D)
    (fun A => HS304SheafWitt.wittClass D (concreteForm D A))
    (fun f => class_isometry D ⟨f.iso, f.preserves⟩)
    (fun A B => HS304WittBridge.Witt.SharedBridge.shared_class_orthogonal D
      (HS304WittBridge.Witt.SharedBridge.sharedForm_isOrthogonal D A B))
    (fun A => class_opposite D (concreteForm D A) (concreteForm D A.neg)
      (HS304WittBridge.Witt.SharedBridge.sharedForm_isOpposite D A))

theorem formToConcreteWitt_class (A : (forget D).Form) :
    formToConcreteWitt D (HS304CategoricalForms.formClass (forget D) A) =
      HS304SheafWitt.wittClass D (concreteForm D A) := by
  exact FreeAbelianGroup.lift_apply_of _ A

/-- A spectral family has integral values in the fixed concrete Witt group. -/
noncomputable def concreteSpectralMeasure {Γ : Type w} {A : D.Form}
    (P : HS304CategoricalForms.SpectralProjectors (abstractForm D A) Γ) (E : Set Γ) :
    HS304SheafWitt.WittGroup D :=
  formToConcreteWitt D (P.measure E)

theorem concreteSpectralMeasure_additive {Γ : Type w} {A : D.Form}
    (P : HS304CategoricalForms.SpectralProjectors (abstractForm D A) Γ) :
    HS304CharacterLattice.IsFinitelyAdditive (concreteSpectralMeasure D P) := by
  constructor
  · simp only [concreteSpectralMeasure, P.measure_empty, map_zero]
  · intro E E' hEE'
    simp only [concreteSpectralMeasure, P.measure_union E E' hEE', map_add]

theorem concreteSpectralMeasure_univ {Γ : Type w} {A : D.Form}
    (P : HS304CategoricalForms.SpectralProjectors (abstractForm D A) Γ) :
    concreteSpectralMeasure D P Set.univ = 2 • HS304SheafWitt.wittClass D A := by
  simp only [concreteSpectralMeasure, P.measure_univ, map_nsmul, formToConcreteWitt_class]
  rfl

end ConcreteBridge
end Submission.Obl.hs304_concrete_character_measures
