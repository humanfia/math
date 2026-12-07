import Submission.Obl.dsol_m_functorial_excisive_complex_model.Comparison
import Submission.Obl.dsol_m_functorial_excisive_complex_model.ShiftAdjunction
import Submission.Obl.dsol_m_functorial_excisive_complex_model.IsoLocus
import Submission.Obl.dsol_m_functorial_excisive_complex_model.DifferenceRetract
import Submission.Lib.DerivedCoproducts
import Submission.Obl.dsol_d1_solid_derived_coproducts

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor Opposite LightCondensed
open LightCondensed.Solid LightCondensed.Solid.ProjectiveGeneratorProof MonoidalCategory
open Submission.Obl.dsol_d1_free_profinite_corepresentable

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open scoped Submission.Obl.dsol_m_functorial_excisive_complex_model

variable (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion)

/-- The comparison of the derived adjoint with degreewise solidification, on homotopy categories. -/
def homotopyComparison : DerivedCategory.Qh ⋙ D ⟶
    lcSolidification.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh :=
  adjointComparison (homotopyAdjunction lcSolidificationAdjunction (.up ℤ))
    DerivedCategory.Qh DerivedCategory.Qh adjD isSolid.ι.mapDerivedCategoryFactorsh

/-- Every functor naturally isomorphic to one inverting a map also inverts it. -/
lemma isIso_map_of_natIso {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (e : F ≅ G) {X Y : A} (f : X ⟶ Y) [IsIso (G.map f)] :
    IsIso (F.map f) := by
  have h : F.map f = e.hom.app X ≫ G.map f ≫ e.inv.app Y := by
    rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [h]
  infer_instance

/- The given derived adjoint inverts the same finite-difference maps as solidification. -/
include adjD in
lemma derivedAdjoint_inverts_difference (M : LightCondAb) :
    IsIso (D.map ((DerivedCategory.singleFunctor LightCondAb 0).map
      (LightCondensed.oneMinusShift ▷ M))) := by
  apply isIso_of_coyoneda_map_bijective
  intro E
  let e := adjD.homEquiv
    ((DerivedCategory.singleFunctor LightCondAb 0).obj (LightCondensed.P ⊗ M)) E
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  have h := difference_derived_hom_bijective M E
  convert h.comp e.bijective using 1
  funext f
  exact adjD.homEquiv_naturality_left _ _

/-- The projective sequence object computes the canonical comparison. -/
lemma homotopyComparison_P :
    IsIso ((homotopyComparison D adjD).app
      ((HomotopyCategory.quotient LightCondAb (.up ℤ)).obj
        ((CochainComplex.singleFunctor LightCondAb 0).obj LightCondensed.P))) := by
  let K := (CochainComplex.singleFunctor LightCondAb 0).obj LightCondensed.P
  have : K.IsKProjective := CochainComplex.isKProjective_of_projective K 0
  have : ((CochainComplex.singleFunctor LightCondensed.Solid 0).obj
      (lcSolidification.obj LightCondensed.P)).IsKProjective :=
    CochainComplex.isKProjective_of_projective _ 0
  have : CochainComplex.IsKProjective
      ((lcSolidification.mapHomologicalComplex (.up ℤ)).obj K) :=
    CochainComplex.isKProjective_of_iso
      (K₁ := (CochainComplex.singleFunctor LightCondensed.Solid 0).obj
        (lcSolidification.obj LightCondensed.P))
      ((lcSolidification.mapCochainComplexSingleFunctor 0).app LightCondensed.P).symm
  exact isIso_adjointComparison_of_localized_homs
    (homotopyAdjunction lcSolidificationAdjunction (.up ℤ))
    DerivedCategory.Qh DerivedCategory.Qh adjD isSolid.ι.mapDerivedCategoryFactorsh
    ((HomotopyCategory.quotient LightCondAb (.up ℤ)).obj K)
    (fun Y ↦ CochainComplex.IsKProjective.Qh_map_bijective K _)
    (fun Y ↦ CochainComplex.IsKProjective.Qh_map_bijective
      ((lcSolidification.mapHomologicalComplex (.up ℤ)).obj K) Y)

/-- Degreewise solidification and the single functor commute already before localization. -/
def solidificationHomotopySingleIso :
    HomotopyCategory.singleFunctor LightCondAb 0 ⋙
      lcSolidification.mapHomotopyCategory (.up ℤ) ≅
        lcSolidification ⋙ HomotopyCategory.singleFunctor LightCondensed.Solid 0 :=
  (Functor.associator _ _ _ ) ≪≫
    isoWhiskerLeft (CochainComplex.singleFunctor LightCondAb 0)
      (lcSolidification.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (lcSolidification.mapCochainComplexSingleFunctor 0)
      (HomotopyCategory.quotient LightCondensed.Solid (.up ℤ)) ≪≫
    Functor.associator _ _ _

/-- Localized single complexes identify the source of the heart comparison. -/
def comparisonSingleSourceIso :
    HomotopyCategory.singleFunctor LightCondAb 0 ⋙ (DerivedCategory.Qh ⋙ D) ≅
      DerivedCategory.singleFunctor LightCondAb 0 ⋙ D :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh LightCondAb 0).symm D

/-- Localized single complexes identify the target of the heart comparison. -/
def comparisonSingleTargetIso :
    HomotopyCategory.singleFunctor LightCondAb 0 ⋙
        (lcSolidification.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh) ≅
      lcSolidification ⋙ DerivedCategory.singleFunctor LightCondensed.Solid 0 :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight solidificationHomotopySingleIso DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft lcSolidification
      (DerivedCategory.singleFunctorIsoCompQh LightCondensed.Solid 0).symm

lemma homotopyComparison_free (S : LightProfinite.{0}) :
    IsIso ((homotopyComparison D adjD).app
      ((HomotopyCategory.singleFunctor LightCondAb 0).obj
        ((LightCondensed.free ℤ).obj S.toCondensed))) := by
  apply comparison_free_of_difference
    (whiskerLeft (HomotopyCategory.singleFunctor LightCondAb 0) (homotopyComparison D adjD))
  · exact homotopyComparison_P D adjD
  · intro T
    have := derivedAdjoint_inverts_difference D adjD
      ((LightCondensed.free ℤ).obj T.toCondensed)
    have : IsIso ((DerivedCategory.singleFunctor LightCondAb 0 ⋙ D).map
        (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))) := by
      change IsIso (D.map ((DerivedCategory.singleFunctor LightCondAb 0).map
        (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))))
      infer_instance
    exact isIso_map_of_natIso (comparisonSingleSourceIso D)
      (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))
  · intro T
    have := solidification_map_oneMinusShift_tensor_isIso
      ((LightCondensed.free ℤ).obj T.toCondensed)
    have : IsIso ((lcSolidification ⋙ DerivedCategory.singleFunctor LightCondensed.Solid 0).map
        (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))) := by
      change IsIso ((DerivedCategory.singleFunctor LightCondensed.Solid 0).map
        (lcSolidification.map
          (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))))
      infer_instance
    exact isIso_map_of_natIso comparisonSingleTargetIso
      (LightCondensed.oneMinusShift ▷ ((LightCondensed.free ℤ).obj T.toCondensed))

end Submission.Obl.dsol_m_functorial_excisive_complex_model
