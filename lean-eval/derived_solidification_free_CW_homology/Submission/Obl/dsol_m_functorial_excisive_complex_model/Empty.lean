import Submission.Lib.CellAttachment

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor
open LightCondensed LightCondensed.Solid

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

lemma freeTop_empty_isZero : IsZero (freeLightCondAbOfTop Submission.Lib.CellAttachment.empty) := by
  let S : LightProfinite.{0} := LightProfinite.of PEmpty.{1}
  have hS : IsInitial S := by
    refine IsInitial.ofUniqueHom (fun T ↦ CompHausLike.ofHom _
      ⟨PEmpty.elim, continuous_of_discreteTopology⟩) ?_
    intro T f
    ext x
    exact x.elim
  have hC : IsInitial (lightProfiniteToLightCondSet.obj S) :=
    IsInitial.isInitialObj lightProfiniteToLightCondSet S hS
  have hF : IsInitial ((LightCondensed.free ℤ).obj (lightProfiniteToLightCondSet.obj S)) :=
    IsInitial.isInitialObj (LightCondensed.free ℤ) _ hC
  exact hF.isZero.of_iso
    ((LightCondensed.free ℤ).mapIso
      (lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app S)).symm

end Submission.Obl.dsol_m_functorial_excisive_complex_model
