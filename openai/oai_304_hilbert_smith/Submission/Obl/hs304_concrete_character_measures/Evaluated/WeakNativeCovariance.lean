-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakNativeCovariance.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakMeasureCovariance
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakNativeMeasure

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Covariance in the original integral native Witt group from evaluated projector identities. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304CategoricalForms.Duality
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts B]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (D : Submission.Lib.HS304SheafWitt.Duality C) (E : Submission.Lib.HS304SheafWitt.Duality B)

/-- The accepted two-stage quotient gives a homomorphism from the group of forms. -/
def nativeClassMap : FormGroup (parentDuality D) →+ Submission.Lib.HS304SheafWitt.WittGroup D :=
  (toShared D).comp (formToWitt (parentDuality D))

theorem nativeClassMap_formClass (A : (parentDuality D).Form) :
    nativeClassMap D (formClass (parentDuality D) A) =
      Submission.Lib.HS304SheafWitt.wittClass D (sharedForm D A) := rfl

variable {D E}
  (F : Submission.Lib.HS304SheafWitt.DualityFunctor D E) [F.functor.Additive]
  (k : Submission.Lib.HS304SheafWitt.WittGroup D →+ Submission.Lib.HS304SheafWitt.WittGroup E)
  (hk : ∀ A : D.Form, k (Submission.Lib.HS304SheafWitt.wittClass D A) =
    Submission.Lib.HS304SheafWitt.wittClass E (F.mapForm A))

include hk

/-- Any native map pinned on forms agrees with the elementary class map. -/
theorem nativeClassMap_naturality :
    k.comp (nativeClassMap D) = (nativeClassMap E).comp (parentFunctor F).mapFormGroup := by
  apply formGroup_hom_ext
  intro A
  simp only [AddMonoidHom.comp_apply, nativeClassMap_formClass,
    DualityFunctor.mapFormGroup_formClass, hk]
  rfl

variable [Linear ℚ B]

/-- Exact evaluated covariance of the original Boolean projectors gives covariance
of their corrected measures in the same native integral groups. -/
theorem evaluatedSharedWittMeasure_covariance {R S Γ Δ : Type*} [Ring R] [Ring S]
    (A : D.Form) (φ : End A.obj →+* R)
    (hnφ : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (ψ : End (F.mapForm A).obj →+* S)
    (hnψ : ∀ x : End (F.mapForm A).obj, ψ x = 0 → IsNilpotent x)
    (P : EvaluatedSpectralProjectors (parentForm D A) φ Γ)
    (Q : EvaluatedSpectralProjectors (parentForm E (F.mapForm A)) ψ Δ)
    (I : Set Γ) (J : Set Δ) (h : ψ (F.functor.map (P.projector I)) = ψ (Q.projector J)) :
    k (evaluatedSharedWittMeasure D A φ hnφ P I) =
      evaluatedSharedWittMeasure E (F.mapForm A) ψ hnψ Q J := by
  change k (nativeClassMap D (P.measure hnφ I)) = nativeClassMap E (Q.measure hnψ J)
  have hk' := DFunLike.congr_fun (nativeClassMap_naturality F k hk) (P.measure hnφ I)
  change k (nativeClassMap D (P.measure hnφ I)) =
    nativeClassMap E ((parentFunctor F).mapFormGroup (P.measure hnφ I)) at hk'
  rw [hk']
  apply congrArg (nativeClassMap E)
  exact mapFormGroup_weakProjectorClass (parentFunctor F) (parentForm D A) φ hnφ ψ hnψ
    (P.projector I) (Q.projector J) (P.idempotent I) (Q.idempotent J)
    (P.evaluatedAdjoint I) (Q.evaluatedAdjoint J) h

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
