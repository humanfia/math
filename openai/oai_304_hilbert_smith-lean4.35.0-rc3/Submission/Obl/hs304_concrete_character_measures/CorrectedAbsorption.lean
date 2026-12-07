import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorClasses
import Submission.Obl.hs304_concrete_character_measures.Evaluated.BinarySpectralProjectors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

/-- The actual correction has the same image as the original idempotent.
These exact identities survive any functor or conjugation. -/
theorem correctedProjector_absorption {C : Type*} [Category* C] [Preadditive C]
    {D : Duality C} [D.functor.Additive] (A : D.Form)
    {S : Type*} [Ring S] (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e : End A.obj) (he : e ≫ e = e) (hs : φ (A.adjoint e) = φ e) :
    e ≫ correctedProjector A e = e ∧ correctedProjector A e ≫ e = correctedProjector A e := by
  letI := adjointStarRing A
  have hu := Algebra.projectorMetric_isUnit_of_nilpotent_ker φ hn e hs
  have h := Algebra.orthogonalizedProjector_spec e he hu
  exact ⟨h.2.2, h.2.1⟩

/-- Packaging a correction as a binary family preserves both absorption
identities without unfolding the correction at a concrete geometric object. -/
theorem binaryCorrectedProjectors_absorption {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {D : Duality C} [D.functor.Additive] (A : D.Form)
    {S : Type*} [Ring S] (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e : End A.obj) (he : e ≫ e = e) (hs : φ (A.adjoint e) = φ e) :
    let h := correctedProjector_spec_of_nilpotent_ker A φ hn e he hs
    let P := binarySpectralProjectors A (correctedProjector A e) h.1 h.2.1
    e ≫ P.projector {false} = e ∧
      P.projector {false} ≫ e = P.projector {false} := by
  dsimp only
  rw [binarySpectralProjectors_false]
  exact correctedProjector_absorption A φ hn e he hs

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
