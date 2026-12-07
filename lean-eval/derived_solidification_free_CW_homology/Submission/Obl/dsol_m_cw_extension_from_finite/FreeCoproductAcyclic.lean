import Submission.Obl.dsol_m_cw_extension_from_finite.FreeAcyclic
import Submission.Obl.dsol_d1_solid_derived_coproducts
import Submission.Obl.dsol_d1_ambient_derived_generation
import Submission.Obl.dsol_gen_free_resolution.FreeCover

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits LightCondensed.Solid
open Submission.Obl.dsol_gen_free_resolution

/-- The heart embedding into the solid derived category preserves small coproducts. -/
theorem solidSingle_preservesCoproducts (J : Type) :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.singleFunctor LightCondensed.Solid 0) := by
  have := Submission.Obl.dsol_d1_solid_derived_coproducts.solid_exact_coproducts J
  have := Submission.Lib.DerivedCoproducts.Q_preservesCoproducts
    (C := LightCondensed.Solid) (J := J)
  change PreservesColimitsOfShape (Discrete J)
    (CochainComplex.singleFunctor LightCondensed.Solid 0 ⋙ DerivedCategory.Q)
  infer_instance

/-- Derived solidification of a small free coproduct is concentrated in degree zero. -/
theorem solidifiedFreeCoproduct_exists_single (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) {M : LightCondAb} (hM : FreeCoproduct M) :
    ∃ N : LightCondensed.Solid, Nonempty
      (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M) ≅
        (DerivedCategory.singleFunctor LightCondensed.Solid 0).obj N) := by
  classical
  obtain ⟨J, S, ι, ⟨hι⟩⟩ := hM
  have : HasCoproducts.{0} DSolid := Submission.dsol_d1_solid_derived_coproducts
  have := Submission.Obl.dsol_d1_ambient_derived_generation.singleFunctor_preservesCoproducts J
  have := solidSingle_preservesCoproducts J
  have : PreservesColimitsOfSize.{0,0} D := adj.leftAdjoint_preservesColimits
  choose N hN using fun j => solidifiedFree_exists_single D adj (S j)
  let E := DerivedCategory.singleFunctor LightCondAb 0 ⋙ D
  let eM : M ≅ ∐ fun j => (LightCondensed.free ℤ).obj (S j).toCondensed :=
    hι.coconePointUniqueUpToIso (coproductIsCoproduct _)
  exact ⟨∐ N, ⟨E.mapIso eM ≪≫ PreservesCoproduct.iso E _ ≪≫
    Sigma.mapIso (fun j => (hN j).some) ≪≫
      (PreservesCoproduct.iso (DerivedCategory.singleFunctor LightCondensed.Solid 0) N).symm⟩⟩

/-- All nonzero ambient homology of a solidified free coproduct vanishes. -/
theorem isZero_solidifiedFreeCoproduct_homology (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) {M : LightCondAb} (hM : FreeCoproduct M)
    (k : ℤ) (hk : k ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor LightCondAb k).obj
      (derivedInclusion.obj (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M)))) := by
  obtain ⟨N, ⟨e⟩⟩ := solidifiedFreeCoproduct_exists_single D adj hM
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor LightCondAb k).mapIso
    (derivedInclusion.mapIso e))
  apply IsZero.of_iso _
    (Submission.Obl.dsol_h_homology.exactFunctorHomologyIso
      LightCondensed.isSolid.ι ((DerivedCategory.singleFunctor LightCondensed.Solid 0).obj N) k).symm
  apply LightCondensed.isSolid.ι.map_isZero
  by_cases h : k < 0
  · exact DerivedCategory.isZero_of_isGE _ 0 k h
  · exact DerivedCategory.isZero_of_isLE _ 0 k (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hk))

end Submission.Obl.dsol_m_cw_extension_from_finite
