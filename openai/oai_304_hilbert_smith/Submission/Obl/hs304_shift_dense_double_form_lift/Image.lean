import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_shift_dense_double_form_lift

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304CategoricalForms

noncomputable section

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- Interchange the middle two factors of four biproduct factors. -/
def fourSwapIso (W X Y Z : C) : (W ⊞ X) ⊞ (Y ⊞ Z) ≅ (W ⊞ Y) ⊞ (X ⊞ Z) where
  hom := biprod.lift
    (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
    (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd))
  inv := biprod.lift
    (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
    (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd))
  hom_inv_id := by ext <;> simp [Category.assoc]
  inv_hom_id := by ext <;> simp [Category.assoc]

variable (D : Duality C) [D.functor.Additive]

/-- The additive duality carries a biproduct to the biproduct of the duals. -/
def dualBiprodIso (X Y : C) : D.obj (X ⊞ Y) ≅ D.obj X ⊞ D.obj Y := by
  letI : PreservesBinaryBiproducts D.functor :=
    preservesBinaryBiproducts_of_preservesBiproducts D.functor
  exact D.functor.mapIso (biprod.opIso X Y) ≪≫ D.functor.mapBiprod (op X) (op Y)

/-- The stabilized doubled object is a sum of an object and its dual. -/
def stabilizationObjectIso (b : D.Form) (S : C) :
    (b.obj ⊞ b.obj) ⊞ (S ⊞ D.obj S) ≅ (b.obj ⊞ S) ⊞ D.obj (b.obj ⊞ S) :=
  fourSwapIso b.obj b.obj S (D.obj S) ≪≫
    biprod.mapIso (Iso.refl _) ((biprod.mapIso b.pairing (Iso.refl _)) ≪≫
      (dualBiprodIso D b.obj S).symm)

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [HasBinaryBiproducts A]

/-- The essential image of an additive functor is closed under binary biproducts. -/
theorem essImage_biprod (F : A ⥤ C) [F.Additive] {X Y : C}
    (hX : F.essImage X) (hY : F.essImage Y) : F.essImage (X ⊞ Y) := by
  let : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBiproducts F
  rcases hX with ⟨x, ⟨e⟩⟩
  rcases hY with ⟨y, ⟨f⟩⟩
  exact ⟨x ⊞ y, ⟨F.mapBiprod x y ≪≫ biprod.mapIso e f⟩⟩

end
end Submission.Obl.hs304_shift_dense_double_form_lift
