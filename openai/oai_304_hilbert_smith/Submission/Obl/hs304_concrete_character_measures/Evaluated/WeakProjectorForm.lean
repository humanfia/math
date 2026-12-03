-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakProjectorForm.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjector
import Submission.Lib.HS304CategoricalForms.Duality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Correcting projectors while preserving a conservative family of additive evaluations. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {D : Duality C} [D.functor.Additive]

-- Adapted from this LOT tree, o216, session x0776,
-- Submission/Obl/hs304_compact_character_class_covariance/NativeNilpotent.lean:
-- the local StarRing construction in projectorIsometry_of_nilpotent_difference.
/-- The pairing adjoint gives the endomorphism ring its involution. -/
abbrev adjointStarRing (A : D.Form) : StarRing (End A.obj) where
  star := A.adjoint
  star_involutive := A.adjoint_adjoint
  star_mul g h := A.adjoint_comp h g
  star_add g h := by
    change A.pairing.hom ≫ D.functor.map (g.op + h.op) ≫ A.pairing.inv =
      (A.pairing.hom ≫ D.functor.map g.op ≫ A.pairing.inv) +
        (A.pairing.hom ≫ D.functor.map h.op ≫ A.pairing.inv)
    simp only [D.functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- The canonical correction uses the actual inverse of the adjoint-defect metric. -/
def correctedProjector (A : D.Form) (e : End A.obj) : End A.obj :=
  letI := adjointStarRing A
  Algebra.orthogonalizedProjector e

/-- Cohomological self-adjointness suffices whenever the evaluations detect isomorphisms. -/
theorem correctedProjector_of_conservative_evaluations
    {ι : Type*} (H : ι → C ⥤ B) [∀ i, (H i).Additive]
    (A : D.Form) (e : End A.obj) (he : e ≫ e = e)
    (hH : ∀ f : End A.obj, (∀ i, IsIso ((H i).map f)) → IsIso f)
    (hstar : ∀ i, (H i).map (A.adjoint e) = (H i).map e) :
    correctedProjector A e ≫ correctedProjector A e = correctedProjector A e ∧
      A.SelfAdjoint (correctedProjector A e) ∧
      correctedProjector A e ≫ e = correctedProjector A e ∧
      e ≫ correctedProjector A e = e ∧
      ∀ i, (H i).map (correctedProjector A e) = (H i).map e := by
  let := adjointStarRing A
  let φ (i : ι) : End A.obj →+* End ((H i).obj A.obj) := {
    (H i).mapEnd A.obj with
    map_zero' := (H i).map_zero A.obj A.obj
    map_add' := fun _ _ => (H i).map_add }
  have hs (i : ι) : φ i (Algebra.projectorMetric e) = 1 := by
    simp only [Algebra.projectorMetric, map_sub, map_pow, map_one]
    change 1 - (φ i e - φ i (A.adjoint e))^2 = 1
    rw [show φ i (A.adjoint e) = φ i e from hstar i, sub_self, zero_pow (by decide),
      sub_zero]
  have hsi : ∀ i, IsIso ((H i).map (Algebra.projectorMetric (R := End A.obj) e)) := by
    intro i
    have h : (H i).map (Algebra.projectorMetric (R := End A.obj) e) = 𝟙 _ := hs i
    rw [h]
    infer_instance
  have hu : IsUnit (Algebra.projectorMetric e) :=
    (isUnit_iff_isIso _).mpr (hH _ hsi)
  obtain ⟨hq, heq, hqe⟩ := Algebra.orthogonalizedProjector_spec e he hu
  refine ⟨hq.isIdempotentElem, (A.selfAdjoint_iff _).mpr hq.isSelfAdjoint,
    heq, hqe, ?_⟩
  intro i
  exact Algebra.map_orthogonalizedProjector (φ i) e he hu (hstar i)

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
