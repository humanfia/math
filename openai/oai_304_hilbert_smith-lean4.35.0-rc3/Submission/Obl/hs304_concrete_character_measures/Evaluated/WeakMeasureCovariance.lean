-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakMeasureCovariance.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorClasses
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorTransfer
import Submission.Lib.HS304CategoricalForms.DualityFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Covariance of corrected integral classes without preservation of cohomological ghosts. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts B] [Linear ℚ B]
  {D : Duality C} {E : Duality B} [D.functor.Additive] [E.functor.Additive]
  (F : DualityFunctor D E) [F.functor.Additive]

/-- Evaluation of the original projectors suffices for integral covariance of
their corrected classes; the functor need not preserve any cohomology degree. -/
theorem mapFormGroup_weakProjectorClass {R S : Type*} [Ring R] [Ring S]
    (A : D.Form) (φ : End A.obj →+* R)
    (hnφ : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (ψ : End (F.mapForm A).obj →+* S)
    (hnψ : ∀ x : End (F.mapForm A).obj, ψ x = 0 → IsNilpotent x)
    (e : End A.obj) (f : End (F.mapForm A).obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : φ (A.adjoint e) = φ e) (hsf : ψ ((F.mapForm A).adjoint f) = ψ f)
    (hF : ψ (F.functor.map e) = ψ f) :
    F.mapFormGroup (weakProjectorClass A φ hnφ e he hse) =
      weakProjectorClass (F.mapForm A) ψ hnψ f hf hsf := by
  let η : End A.obj →+* End (F.mapForm A).obj := {
    F.functor.mapEnd A.obj with
    map_zero' := F.functor.map_zero A.obj A.obj
    map_add' := fun _ _ => F.functor.map_add }
  have hnil : IsNilpotent
      (η (correctedProjector A e) - correctedProjector (F.mapForm A) f) := by
    let := adjointStarRing A
    let := adjointStarRing (F.mapForm A)
    exact Algebra.orthogonalizedProjector_transfer_difference_isNilpotent
      φ hnφ ψ hnψ η e f he hf hse hsf hF
  have hqe := correctedProjector_spec_of_nilpotent_ker A φ hnφ e he hse
  have hqf := correctedProjector_spec_of_nilpotent_ker (F.mapForm A) ψ hnψ f hf hsf
  change F.mapFormGroup (projectorClass D A (correctedProjector A e) hqe.1 hqe.2.1) =
    projectorClass E (F.mapForm A) (correctedProjector (F.mapForm A) f) hqf.1 hqf.2.1
  rw [F.mapFormGroup_projectorClass]
  exact projectorClass_eq_of_nilpotent_difference (F.mapForm A) _ _
    (F.map_idempotent _ hqe.1) hqf.1 (F.map_selfAdjoint _ _ hqe.2.1) hqf.2.1 hnil

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
