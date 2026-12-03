import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_witt_homotopy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  (D : Duality C)

/-- The quotient kills each of its literal relation generators. -/
theorem wittRelation_zero (r : FreeAbelianGroup D.Form) (hr : WittRelation D r) :
    QuotientAddGroup.mk' (wittRelations D) r = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hr)

/-- Extensionality for the fixed simultaneous form/lagrangian presentation. -/
theorem wittHom_ext {G : Type*} [AddCommGroup G] (f g : WittGroup D →+ G)
    (h : ∀ A : D.Form, f (wittClass D A) = g (wittClass D A)) : f = g := by
  have h' : f.comp (QuotientAddGroup.mk' (wittRelations D)) =
      g.comp (QuotientAddGroup.mk' (wittRelations D)) := by
    exact FreeAbelianGroup.lift_ext _ _ h
  apply DFunLike.ext
  intro q
  induction q using Quotient.inductionOn with
  | h r => exact DFunLike.congr_fun h' r

/-- A class function descends precisely by respecting the actual four types
of Witt relation. Homotopy does not occur among these assumptions. -/
noncomputable def liftWittPresentation {G : Type*} [AddCommGroup G] (v : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → v A = v B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → v E = v A + v B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → v A + v B = 0)
    (hneutral : ∀ (A : D.Form), A.IsNeutral → v A = 0) : WittGroup D →+ G :=
  QuotientAddGroup.lift (wittRelations D) (FreeAbelianGroup.lift v) (by
    apply (AddSubgroup.closure_le _).mpr
    intro r hr
    change FreeAbelianGroup.lift v r = 0
    cases hr with
    | isometry A B e =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, hiso A B e, sub_self]
    | orthogonal A B E h =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, hsum A B E h]
      abel
    | opposite A B h =>
      simpa only [map_add, FreeAbelianGroup.lift_apply_of] using hopp A B h
    | neutral A h =>
      simpa only [FreeAbelianGroup.lift_apply_of] using hneutral A h)

@[simp] theorem liftWittPresentation_class {G : Type*} [AddCommGroup G] (v : D.Form → G)
    (hiso : ∀ (A B : D.Form), A.Isometry B → v A = v B)
    (hsum : ∀ (A B E : D.Form), A.IsOrthogonalSum B E → v E = v A + v B)
    (hopp : ∀ (A B : D.Form), A.IsOpposite B → v A + v B = 0)
    (hneutral : ∀ (A : D.Form), A.IsNeutral → v A = 0) (A : D.Form) :
    liftWittPresentation D v hiso hsum hopp hneutral (wittClass D A) = v A := by
  exact FreeAbelianGroup.lift_apply_of v A

end Submission.Obl.hs304_compact_witt_homotopy
