import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_cube_projection_isIso
import Submission.Obl.dsol_m_finite_cw_natural_comparison
import Submission.Obl.dsol_m_cw_extension_from_finite
set_option linter.unusedVariables false

/-!
# `Submission.dsol_m_cw_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_m_cw_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_m_cw_comparison/`
belong to this obligation.
-/

theorem Submission.dsol_m_cw_comparison : ∀ (D : CategoryTheory.Functor LightCondensed.Solid.DLightCondAb LightCondensed.Solid.DSolid) (_adjD : CategoryTheory.Adjunction D LightCondensed.Solid.derivedInclusion), Nonempty (CategoryTheory.Functor.comp LightCondensed.Solid.CWTopCat.toTopCat (CategoryTheory.Functor.comp LightCondensed.Solid.freeLightCondAbOfTopFunctor (CategoryTheory.Functor.comp (DerivedCategory.singleFunctor LightCondAb 0) (CategoryTheory.Functor.comp D LightCondensed.Solid.derivedInclusion))) ≅ LightCondensed.Solid.singularChainsLightCondAbCWDerivedFunctor) := by
  intro D adjD
  obtain ⟨a, hfinite⟩ := Submission.dsol_m_finite_cw_natural_comparison D adjD
    (Submission.dsol_m_cube_projection_isIso D adjD)
  have h := Submission.dsol_m_cw_extension_from_finite D adjD a hfinite
  exact ⟨(CategoryTheory.NatIso.ofComponents
    (fun X => @CategoryTheory.asIso _ _ _ _ (a.app X) (h X))
    (fun f => a.naturality f)).symm⟩
