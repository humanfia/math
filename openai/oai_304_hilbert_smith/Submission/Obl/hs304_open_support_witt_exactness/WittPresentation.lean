import Submission.Lib.HS304WittKernel

set_option autoImplicit false

namespace Submission.Obl.hs304_open_support_witt_exactness

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  (D : Duality C)

/-- Every defining relation vanishes in the specified simultaneous Witt quotient. -/
theorem relation_eq_zero {r : FreeAbelianGroup D.Form} (hr : WittRelation D r) :
    QuotientAddGroup.mk' (wittRelations D) r = 0 :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.shared_relation_zero D hr

theorem class_isometry {A B : D.Form} (e : A.Isometry B) :
    wittClass D A = wittClass D B :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.shared_class_isometry D e

theorem class_orthogonal {A B E : D.Form} (hE : A.IsOrthogonalSum B E) :
    wittClass D E = wittClass D A + wittClass D B :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.shared_class_orthogonal D hE

theorem class_opposite {A B : D.Form} (hB : A.IsOpposite B) :
    wittClass D B = -wittClass D A := by
  have h := Submission.Lib.HS304WittBridge.Witt.SharedBridge.shared_class_opposite D hB
  exact eq_neg_of_add_eq_zero_right h

theorem class_neutral (A : D.Form) (hA : A.IsNeutral) : wittClass D A = 0 :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.shared_class_neutral D hA

/-- Maps out of this quotient are determined by their values on actual forms. -/
theorem witt_hom_ext {G : Type w} [AddCommGroup G]
    (f g : WittGroup D →+ G)
    (h : ∀ A : D.Form, f (wittClass D A) = g (wittClass D A)) : f = g :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.shared_hom_ext D f g h

/-- Additive induction on the actual form generators of the Witt group. -/
theorem witt_induction {P : WittGroup D → Prop} (_h0 : P 0)
    (hform : ∀ A : D.Form, P (wittClass D A))
    (_hneg : ∀ x, P x → P (-x))
    (_hadd : ∀ x y, P x → P y → P (x + y)) (x : WittGroup D) : P x := by
  obtain ⟨A, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective D x
  exact hform A

/-- A function on forms respecting all the actual relations descends. -/
def lift_witt {G : Type w} [AddCommGroup G] (f : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → f A = f B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → f E = f A + f B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → f A + f B = 0)
    (hneutral : ∀ A : D.Form, A.IsNeutral → f A = 0) : WittGroup D →+ G :=
  QuotientAddGroup.lift (wittRelations D) (FreeAbelianGroup.lift f) (by
    apply (AddSubgroup.closure_le _).mpr
    intro r hr
    change FreeAbelianGroup.lift f r = 0
    cases hr with
    | isometry A B e => simpa using sub_eq_zero.mpr (hiso A B e)
    | orthogonal A B E h =>
        simpa only [map_sub, FreeAbelianGroup.lift_apply_of] using
          (sub_sub (f E) (f A) (f B)).trans (sub_eq_zero.mpr (hsum A B E h))
    | opposite A B h => simpa using hopp A B h
    | neutral A h => simpa using hneutral A h)

theorem lift_witt_class {G : Type w} [AddCommGroup G] (f : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → f A = f B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → f E = f A + f B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → f A + f B = 0)
    (hneutral : ∀ A : D.Form, A.IsNeutral → f A = 0) (A : D.Form) :
    lift_witt D f hiso hsum hopp hneutral (wittClass D A) = f A :=
  FreeAbelianGroup.lift_apply_of f A

end Submission.Obl.hs304_open_support_witt_exactness
