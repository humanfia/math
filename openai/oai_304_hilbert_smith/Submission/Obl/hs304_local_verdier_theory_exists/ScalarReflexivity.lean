-- Adapted from this LOT tree, o168, session x0621, commit
-- c96fc1cef6add200aedf52fdb632793d08ec2031,
-- Submission/Lib/HS304ExactDualityRestriction/ScalarReflexivity.lean.
-- Adapted from: here:o168
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Triangulated.Opposite.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable (R : Type*) [Field R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    (D : Biduality C) [D.functor.Additive]

/-- Coherence detects a zero evaluation: its object must vanish when its bidual
is already isomorphic to the original object. -/
theorem isZero_of_evaluation_zero (X : C) (q : D.obj (D.obj X) ≅ X)
    (h : D.evaluation.app X = 0) : IsZero X := by
  have hD : IsZero (D.obj X) := by
    apply (IsZero.iff_id_eq_zero _).2
    have hcoh := D.coherence X
    rw [h, op_zero, D.functor.map_zero, comp_zero] at hcoh
    exact hcoh.symm
  exact (D.functor.map_isZero hD.op).of_iso q.symm

/-- Scalar endomorphisms make objectwise double-duality sufficient for actual
reflexivity of the specified coherent evaluation. -/
theorem reflexive_of_bidual_iso_scalarEnd (X : C) (q : D.obj (D.obj X) ≅ X)
    (hEnd : ∀ f : X ⟶ X, ∃ r : R, f = r • 𝟙 X) : D.reflexive X := by
  by_cases hX : IsZero X
  · exact hX.isIso (hX.of_iso q) _
  obtain ⟨r, hr⟩ := hEnd (D.evaluation.app X ≫ q.hom)
  have hr0 : r ≠ 0 := by
    intro hz
    have hη : D.evaluation.app X = 0 := by
      apply (cancel_mono q.hom).mp
      simpa [hz] using hr
    exact hX (isZero_of_evaluation_zero D X q hη)
  let i : X ≅ X :=
    { hom := r • 𝟙 X
      inv := r⁻¹ • 𝟙 X
      hom_inv_id := by simp [Linear.comp_smul, hr0]
      inv_hom_id := by simp [Linear.comp_smul, hr0] }
  have h : IsIso (D.evaluation.app X ≫ q.hom) := by rw [hr]; exact Iso.isIso_hom i
  exact (isIso_comp_right_iff _ _).mp h

section Shift
variable [HasShift C ℤ] [D.functor.CommShift ℤ]

/-- Shifted objectwise self-duality already identifies the double-dual object,
using the native opposite shifts. It does not choose a new evaluation. -/
def doubleDualIsoOfShiftedSelfdual (X : C) (n : ℤ) (e : D.obj X ≅ X⟦n⟧) :
    D.obj (D.obj X) ≅ X :=
  (D.functor.mapIso e.op).symm ≪≫
    D.functor.mapIso ((shiftFunctorOpIso C (-n) n (by omega)).app (op X)).symm ≪≫
    (D.functor.commShiftIso (-n)).app (op X) ≪≫
    (shiftFunctor C (-n)).mapIso e ≪≫
    (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app X

/-- On an object with scalar endomorphisms, any shifted self-dual objectwise model
forces invertibility of the original coherent evaluation. -/
theorem reflexive_of_shifted_selfdual_scalarEnd (X : C) (n : ℤ) (e : D.obj X ≅ X⟦n⟧)
    (hEnd : ∀ f : X ⟶ X, ∃ r : R, f = r • 𝟙 X) : D.reflexive X :=
  reflexive_of_bidual_iso_scalarEnd R D X (doubleDualIsoOfShiftedSelfdual D X n e) hEnd

end Shift
end
end Submission.Obl.hs304_local_verdier_theory_exists
