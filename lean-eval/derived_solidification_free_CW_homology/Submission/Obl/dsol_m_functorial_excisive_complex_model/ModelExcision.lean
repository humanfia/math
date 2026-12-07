import Submission.Obl.dsol_m_functorial_excisive_complex_model.ResolutionExcision
import Submission.Obl.dsol_m_functorial_excisive_complex_model.Model
import Submission.Obl.dsol_m_functorial_excisive_complex_model.FreeCoproduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open CategoryTheory CategoryTheory.Limits Functor
open LightCondensed LightCondensed.Solid
open Submission.Lib.CellAttachment
open scoped Submission.Obl.dsol_m_functorial_excisive_complex_model

/-- Additive coefficient change carries the canonical zero-nullhomotopy map
to the canonical attachment map, with its actual biproduct identifications. -/
lemma attachment_quasiIso_desc_comp
    {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    [HasDerivedCategory E]
    (F : TopCat ⥤ CochainComplex C ℤ) (G : C ⥤ E) [G.Additive] (s : Square)
    (h : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map
      (CochainComplex.mappingCone.descShortComplex (shortComplex F s)))) :
    QuasiIso (CochainComplex.mappingCone.descShortComplex
      (shortComplex (F ⋙ G.mapHomologicalComplex (.up ℤ)) s)) := by
  let S := shortComplex F s
  let H := G.mapHomologicalComplex (.up ℤ)
  have : QuasiIso ((CochainComplex.mappingCone.mapHomologicalComplexIso S.f G).hom ≫
      CochainComplex.mappingCone.descShortComplex (S.map H)) := by
    rw [CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex]
    exact h
  have : QuasiIso (CochainComplex.mappingCone.descShortComplex (S.map H)) :=
    quasiIso_of_comp_left (CochainComplex.mappingCone.mapHomologicalComplexIso S.f G).hom _
  letI : PreservesBinaryBiproducts H :=
    preservesBinaryBiproducts_of_preservesBinaryProducts H
  let e := attachmentShortComplexCompIso F H s
  have : QuasiIso e.hom.τ₁ := by infer_instance
  have : QuasiIso e.hom.τ₂ := by infer_instance
  have : QuasiIso e.hom.τ₃ := by infer_instance
  exact Submission.Obl.dsol_m_singular_cell_attachment_excision.quasiIso_desc_of_map e.hom

/-- Solidification preserves the canonical attachment cone maps for the strict resolution. -/
lemma solidModel_excisive
    (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion)
    (hFree : FreeExact) (s : Square) :
    QuasiIso (CochainComplex.mappingCone.descShortComplex
      (shortComplex (freeLightCondAbOfTopFunctor ⋙ solidModelFunctor) s)) := by
  apply attachment_quasiIso_desc_comp resolvedFreeFunctor lcSolidification s
  let S := shortComplex resolvedFreeFunctor s
  have h₁ : S.X₁.IsStrictlyLE 0 := resolution_strictlyLE _
  have hB : (resolvedFreeFunctor.obj s.base).IsStrictlyLE 0 := resolution_strictlyLE _
  have hD : (resolvedFreeFunctor.obj (disk s.dim)).IsStrictlyLE 0 := resolution_strictlyLE _
  have h₂ : S.X₂.IsStrictlyLE 0 := complex_biprod_strictlyLE _ _ 0
  have h₃ : S.X₃.IsStrictlyLE 0 := resolution_strictlyLE _
  have : (CochainComplex.mappingCone S.f).IsStrictlyLE 0 := mappingCone_strictlyLE S.f 0
  have h₁free : ∀ n, Submission.Obl.dsol_gen_free_resolution.FreeCoproduct (S.X₁.X n) :=
    resolution_free _
  have h₂free : ∀ n, Submission.Obl.dsol_gen_free_resolution.FreeCoproduct (S.X₂.X n) :=
    freeCoproduct_complex_biprod (resolution_free _) (resolution_free _)
  have : QuasiIso (CochainComplex.mappingCone.descShortComplex S) := resolvedFree_excisive hFree s
  exact solidification_quasiIso D adjD _ 0 0
    (freeCoproduct_mappingCone S.f h₁free h₂free) (resolution_free _)

/-- The included model is excisive for the actual canonical cone maps. -/
lemma model_excisive
    (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion)
    (hFree : FreeExact) : Excisive modelFunctor := by
  intro s
  apply attachment_quasiIso_desc_comp
    (freeLightCondAbOfTopFunctor ⋙ solidModelFunctor) isSolid.ι s
  have := solidModel_excisive D adjD hFree s
  infer_instance

end Submission.Obl.dsol_m_functorial_excisive_complex_model
