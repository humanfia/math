import Mathlib
import Submission.Seed.LeanCondensed.Projects.LightSolid

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite LightProfinite OnePoint

namespace Submission.Obl.dsol_d1_free_profinite_corepresentable

abbrev lightTopology := coherentTopology LightProfinite.{0}
abbrev lightSheafification := presheafToSheaf lightTopology (ModuleCat.{0} ℤ)

lemma module_tensor_preservesMonos (M : ModuleCat.{0} ℤ) [Module.Flat ℤ M] :
    (tensorLeft M).PreservesMonomorphisms where
  preserves f hf := by
    rw [ModuleCat.mono_iff_injective] at hf ⊢
    exact Module.Flat.lTensor_preserves_injective_linearMap f.hom hf

lemma presheaf_tensor_preservesMonos (F : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    [∀ S, Module.Flat ℤ (F.obj S)] :
    (tensorLeft F).PreservesMonomorphisms where
  preserves f hf := by
    haveI (S : LightProfinite.{0}ᵒᵖ) : Mono (((tensorLeft F).map f).app S) := by
      haveI := module_tensor_preservesMonos (F.obj S)
      exact inferInstanceAs (Mono ((tensorLeft (F.obj S)).map (f.app S)))
    apply NatTrans.mono_of_mono_app

def sheafTensorIso (F : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) :
    tensorLeft (lightSheafification.obj F) ≅
      sheafToPresheaf lightTopology (ModuleCat.{0} ℤ) ⋙ tensorLeft F ⋙
        lightSheafification :=
  NatIso.ofComponents (fun A =>
    (tensorLeft (lightSheafification.obj F)).mapIso
      (asIso ((sheafificationAdjunction lightTopology (ModuleCat.{0} ℤ)).counit.app A)).symm ≪≫
    Functor.Monoidal.μIso lightSheafification F A.obj) (by
      intro A B f
      dsimp
      simp only [Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_right]
      have h : f ≫ inv ((sheafificationAdjunction lightTopology (ModuleCat.{0} ℤ)).counit.app B) =
        inv ((sheafificationAdjunction lightTopology (ModuleCat.{0} ℤ)).counit.app A) ≫
          lightSheafification.map f.hom := by
        simpa using (asIso (sheafificationAdjunction lightTopology
          (ModuleCat.{0} ℤ)).counit).inv.naturality f
      rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc])

lemma sheaf_tensor_preservesMonos (F : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    [∀ S, Module.Flat ℤ (F.obj S)] :
    (tensorLeft (lightSheafification.obj F)).PreservesMonomorphisms := by
  haveI := presheaf_tensor_preservesMonos F
  exact Functor.PreservesMonomorphisms.of_iso (sheafTensorIso F).symm

lemma free_tensor_preservesMonos (X : LightCondSet.{0}) :
    (tensorLeft ((LightCondensed.free ℤ).obj X)).PreservesMonomorphisms := by
  haveI (S : LightProfinite.{0}ᵒᵖ) : Module.Flat ℤ ((X.obj ⋙ ModuleCat.free ℤ).obj S) := by
    change Module.Flat ℤ (_ →₀ ℤ)
    infer_instance
  exact sheaf_tensor_preservesMonos (X.obj ⋙ ModuleCat.free ℤ)

lemma P_tensor_preservesMonos : (tensorLeft LightCondensed.P).PreservesMonomorphisms := by
  haveI := free_tensor_preservesMonos (ℕ∪{∞}).toCondensed
  exact Functor.PreservesMonomorphisms.ofRetract
    (LightCondensed.P_retract.map (tensoringLeft LightCondAb))

lemma P_tensor_preservesFiniteLimits : PreservesFiniteLimits (tensorLeft LightCondensed.P) := by
  haveI := P_tensor_preservesMonos
  haveI := Functor.preservesHomology_of_preservesMonos_and_cokernels
    (tensorLeft LightCondensed.P)
  exact Functor.preservesFiniteLimits_of_preservesHomology (tensorLeft LightCondensed.P)

end Submission.Obl.dsol_d1_free_profinite_corepresentable
