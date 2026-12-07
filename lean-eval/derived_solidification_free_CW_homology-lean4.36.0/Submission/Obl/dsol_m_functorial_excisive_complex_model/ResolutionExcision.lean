import Submission.Obl.dsol_m_functorial_excisive_complex_model.Resolution
import Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.ConeComparison
import Submission.Obl.dsol_m_singular_cell_attachment_excision.ExcisionAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open CategoryTheory CategoryTheory.Limits Functor
open Submission.Lib.CellAttachment

/-- Additive change of coefficients respects the signed attachment short complex. -/
def attachmentShortComplexCompIso
    {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasBinaryBiproducts C] [HasBinaryBiproducts E]
    (F : TopCat ⥤ C) (G : C ⥤ E) [G.Additive] [PreservesBinaryBiproducts G]
    (s : Square) : (shortComplex F s).map G ≅ shortComplex (F ⋙ G) s :=
  ShortComplex.isoMk (Iso.refl _) (G.mapBiprod _ _) (Iso.refl _)
    (by
      simp only [Iso.refl_hom, Category.id_comp]
      change biprod.lift (G.map (F.map s.attaching))
        (-G.map (F.map (boundaryInclusion s.dim))) =
        G.map (biprod.lift (F.map s.attaching) (-F.map (boundaryInclusion s.dim))) ≫
          (G.mapBiprod _ _).hom
      rw [biprod.map_lift_mapBiprod, G.map_neg])
    (by
      simp only [Iso.refl_hom, Category.comp_id]
      change (G.mapBiprod _ _).hom ≫
        biprod.desc (G.map (F.map s.inclusion)) (G.map (F.map s.characteristic)) =
        G.map (biprod.desc (F.map s.inclusion) (F.map s.characteristic))
      exact biprod.mapBiprod_hom_desc G _ _ (F.map s.inclusion) (F.map s.characteristic))

/-- A componentwise quasi-isomorphism also reflects canonical cone excision. -/
lemma quasiIso_desc_of_map_to
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {S T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T)
    [QuasiIso φ.τ₁] [QuasiIso φ.τ₂] [QuasiIso φ.τ₃]
    [QuasiIso (CochainComplex.mappingCone.descShortComplex T)] :
    QuasiIso (CochainComplex.mappingCone.descShortComplex S) := by
  have := Submission.Obl.dsol_m_singular_cell_attachment_excision.quasiIso_mappingCone_map
    S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm
  have : QuasiIso (CochainComplex.mappingCone.descShortComplex S ≫ φ.τ₃) := by
    rw [← CochainComplex.mappingCone.descShortComplex_naturality φ]
    infer_instance
  exact quasiIso_of_comp_right _ φ.τ₃

/-- The augmentation is strictly natural on all spaces and maps. -/
abbrev resolvedFreeFunctor : TopCat ⥤ CochainComplex LightCondAb ℤ :=
  LightCondensed.Solid.freeLightCondAbOfTopFunctor ⋙ resolutionFunctor

def resolvedFreeAugmentation : resolvedFreeFunctor ⟶
    LightCondensed.Solid.freeLightCondAbOfTopFunctor ⋙
      CochainComplex.singleFunctor LightCondAb 0 :=
  whiskerLeft LightCondensed.Solid.freeLightCondAbOfTopFunctor resolutionπ

/-- Condensed attachment exactness implies exactness for degree-zero complexes. -/
lemma single_free_attachment_shortExact (hFree : FreeExact) (s : Square) :
    (shortComplex (LightCondensed.Solid.freeLightCondAbOfTopFunctor ⋙
      CochainComplex.singleFunctor LightCondAb 0) s).ShortExact := by
  let G := CochainComplex.singleFunctor LightCondAb 0
  letI : PreservesBinaryBiproducts G :=
    preservesBinaryBiproducts_of_preservesBinaryProducts G
  exact ShortComplex.shortExact_of_iso
    (attachmentShortComplexCompIso _ G s) ((hFree s).map_of_exact G)

/-- The actual cone map for the strict resolution is a quasi-isomorphism. -/
lemma resolvedFree_excisive (hFree : FreeExact) : Excisive resolvedFreeFunctor := by
  intro s
  let φ := Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.attachmentComparison
    resolvedFreeAugmentation s
  have : QuasiIso φ.τ₁ := resolutionπ_quasiIso _
  have : QuasiIso (resolvedFreeAugmentation.app s.base) := resolutionπ_quasiIso _
  have : QuasiIso (resolvedFreeAugmentation.app (disk s.dim)) := resolutionπ_quasiIso _
  have : QuasiIso φ.τ₂ :=
    Submission.Obl.dsol_m_singular_cell_attachment_excision.quasiIso_biprod_map _ _
  have : QuasiIso φ.τ₃ := resolutionπ_quasiIso _
  have := CochainComplex.mappingCone.quasiIso_descShortComplex
    (single_free_attachment_shortExact hFree s)
  exact quasiIso_desc_of_map_to φ

end Submission.Obl.dsol_m_functorial_excisive_complex_model
