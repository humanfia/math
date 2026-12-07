import Submission.Obl.dsol_m_functorial_excisive_complex_model.ComplexComparison
import Submission.Obl.dsol_m_functorial_excisive_complex_model.Resolution
import Submission.Obl.dsol_m_functorial_excisive_complex_model.Empty

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor LightCondensed LightCondensed.Solid

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open scoped Submission.Obl.dsol_m_functorial_excisive_complex_model

variable (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion)

/-- The functorial solid complex attached to a light condensed group. -/
abbrev solidModelFunctor : LightCondAb ⥤ CochainComplex LightCondensed.Solid ℤ :=
  resolutionFunctor ⋙ lcSolidification.mapHomologicalComplex (.up ℤ)

/-- The comparison between resolving before and after applying the derived adjoint. -/
def modelComparison : (resolutionFunctor ⋙ DerivedCategory.Q) ⋙ D ⟶
    solidModelFunctor ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).hom ≫
    whiskerLeft resolutionFunctor (complexComparison D adjD) ≫
    (Functor.associator _ _ _).inv

lemma modelComparison_isIso : IsIso (modelComparison D adjD) := by
  have (M : LightCondAb) : IsIso ((whiskerLeft resolutionFunctor (complexComparison D adjD)).app M) := by
    change IsIso ((complexComparison D adjD).app (resolutionFunctor.obj M))
    have := resolution_strictlyLE M
    exact complexComparison_isIso D adjD _ 0 (resolution_free M)
  dsimp [modelComparison]
  have : IsIso (whiskerLeft resolutionFunctor (complexComparison D adjD)) := by
    exact NatIso.isIso_of_isIso_app _
  infer_instance

lemma resolution_localization_isIso : IsIso (whiskerRight resolutionπ DerivedCategory.Q) := by
  have (M : LightCondAb) : IsIso ((whiskerRight resolutionπ DerivedCategory.Q).app M) := by
    have := resolutionπ_quasiIso M
    change IsIso (DerivedCategory.Q.map (resolutionπ.app M))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The strict model is naturally the value of any derived solidification adjoint. -/
def solidModelIso : solidModelFunctor ⋙ DerivedCategory.Q ≅
    DerivedCategory.singleFunctor LightCondAb 0 ⋙ D :=
  letI := modelComparison_isIso D adjD
  letI := resolution_localization_isIso
  (asIso (modelComparison D adjD)).symm ≪≫
    isoWhiskerRight (asIso (whiskerRight resolutionπ DerivedCategory.Q)) D

/-- The required strict functor on all topological spaces. -/
abbrev modelFunctor : TopCat ⥤ CochainComplex LightCondAb ℤ :=
  (freeLightCondAbOfTopFunctor ⋙ solidModelFunctor) ⋙ isSolid.ι.mapHomologicalComplex (.up ℤ)

/-- Localization identifies the included strict model with the specified derived functor. -/
def modelIso : modelFunctor ⋙ DerivedCategory.Q ≅
    freeLightCondAbOfTopFunctor ⋙
      (DerivedCategory.singleFunctor LightCondAb 0 ⋙ (D ⋙ derivedInclusion)) :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (freeLightCondAbOfTopFunctor ⋙ solidModelFunctor)
      isSolid.ι.mapDerivedCategoryFactors.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft freeLightCondAbOfTopFunctor (solidModelIso D adjD)) derivedInclusion ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft freeLightCondAbOfTopFunctor (Functor.associator _ _ _)

include D adjD in
lemma model_empty_isZero :
    IsZero (DerivedCategory.Q.obj (modelFunctor.obj Submission.Lib.CellAttachment.empty)) := by
  have : D.Additive := adjD.left_adjoint_additive
  exact ((derivedInclusion.map_isZero
    (D.map_isZero ((DerivedCategory.singleFunctor LightCondAb 0).map_isZero
      freeTop_empty_isZero)))).of_iso ((modelIso D adjD).app _)

end Submission.Obl.dsol_m_functorial_excisive_complex_model
