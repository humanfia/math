import Mathlib
import ChallengeDeps
import Submission.Lib.CellAttachment
import Submission.Obl.dsol_m_functorial_excisive_complex_model.ModelExcision
set_option linter.unusedVariables false

/-! A strict free-profinite resolution computes the derived adjoint, and its
canonical attachment cones remain quasi-isomorphisms after solidification. -/

open Submission.Obl.dsol_m_functorial_excisive_complex_model

theorem Submission.dsol_m_functorial_excisive_complex_model : ∀ (D : CategoryTheory.Functor LightCondensed.Solid.DLightCondAb LightCondensed.Solid.DSolid) (_adjD : CategoryTheory.Adjunction D LightCondensed.Solid.derivedInclusion), Submission.Lib.CellAttachment.FreeExact → ∃ K : CategoryTheory.Functor TopCat (CochainComplex LightCondAb ℤ), Nonempty (CategoryTheory.Iso (CategoryTheory.Functor.comp K DerivedCategory.Q) (CategoryTheory.Functor.comp LightCondensed.Solid.freeLightCondAbOfTopFunctor (CategoryTheory.Functor.comp (DerivedCategory.singleFunctor LightCondAb 0) (CategoryTheory.Functor.comp D LightCondensed.Solid.derivedInclusion)))) ∧ Submission.Lib.CellAttachment.Excisive K ∧ CategoryTheory.Limits.IsZero (DerivedCategory.Q.obj (K.obj Submission.Lib.CellAttachment.empty)) := by
  intro D adjD hFree
  exact ⟨modelFunctor, ⟨modelIso D adjD⟩, model_excisive D adjD hFree,
    model_empty_isZero D adjD⟩
