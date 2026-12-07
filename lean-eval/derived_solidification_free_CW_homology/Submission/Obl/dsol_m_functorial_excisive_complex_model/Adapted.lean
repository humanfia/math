import Submission.Obl.dsol_m_functorial_excisive_complex_model.DerivedComparison
import Submission.Obl.dsol_gen_free_resolution.FreeCover
import Submission.Lib.HomotopyBoundedAbove

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

noncomputable section

open CategoryTheory CategoryTheory.Limits Functor LightCondensed LightCondensed.Solid
open Submission.Obl.dsol_gen_free_resolution
open Submission.Obl.dsol_d1_free_profinite_corepresentable

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open scoped Submission.Obl.dsol_m_functorial_excisive_complex_model

variable (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion)

local instance : HasColimitsOfSize.{0, 0} LightCondAb :=
  IsGrothendieckAbelian.hasColimits LightCondAb
local instance (J : Type) : HasCoproductsOfShape J LightCondAb :=
  HasColimitsOfSize.has_colimits_of_shape (Discrete J)
local instance {J : Type} [SmallCategory J] (F : J ⥤ LightCondAb) : HasColimit F := by
  let : HasColimitsOfShape J LightCondAb := HasColimitsOfSize.has_colimits_of_shape J
  exact HasColimitsOfShape.has_colimit F

local instance : (lcSolidification.mapHomotopyCategory (.up ℤ)).IsLeftAdjoint :=
  ⟨_, ⟨homotopyAdjunction lcSolidificationAdjunction (.up ℤ)⟩⟩

local instance (J : Type) : PreservesColimitsOfShape (Discrete J)
    (HomotopyCategory.quotient LightCondAb (.up ℤ)) :=
  Submission.Lib.HomotopyCoproducts.homotopyQuotient_preservesCoproducts
local instance (J : Type) : PreservesColimitsOfShape (Discrete J)
    (DerivedCategory.Qh (C := LightCondAb)) :=
  Submission.Lib.DerivedCoproducts.Qh_preservesCoproducts (C := LightCondAb) (J := J)
local instance (J : Type) : PreservesColimitsOfShape (Discrete J)
    (DerivedCategory.Qh (C := LightCondensed.Solid)) := by
  have := Submission.Obl.dsol_d1_solid_derived_coproducts.solid_exact_coproducts J
  exact Submission.Lib.DerivedCoproducts.Qh_preservesCoproducts (C := LightCondensed.Solid) (J := J)

/-- The comparison is invertible on arbitrary small coproducts of free profinite objects. -/
lemma homotopyComparison_freeCoproduct (M : LightCondAb) (hM : FreeCoproduct M) :
    IsIso ((homotopyComparison D adjD).app
      ((HomotopyCategory.singleFunctor LightCondAb 0).obj M)) := by
  have : PreservesColimitsOfSize.{0, 0} D := adjD.leftAdjoint_preservesColimits
  obtain ⟨J, S, ι, ⟨hι⟩⟩ := hM
  have : PreservesColimitsOfShape (Discrete J) (HomotopyCategory.singleFunctor LightCondAb 0) := by
    change PreservesColimitsOfShape (Discrete J)
      (CochainComplex.singleFunctor LightCondAb 0 ⋙ HomotopyCategory.quotient LightCondAb (.up ℤ))
    infer_instance
  let τ := whiskerLeft (HomotopyCategory.singleFunctor LightCondAb 0) (homotopyComparison D adjD)
  let K := Discrete.functor (fun j : J ↦ (LightCondensed.free ℤ).obj (S j).toCondensed)
  have (j : Discrete J) : IsIso ((whiskerLeft K τ).app j) :=
    homotopyComparison_free D adjD (S j.as)
  have : IsIso (whiskerLeft K τ) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K τ (Cofan.mk M ι) hι

/-- Bounded-above free-profinite resolutions compute the given abstract derived adjoint. -/
lemma homotopyComparison_isIso (K : CochainComplex LightCondAb ℤ) (b : ℤ)
    [K.IsStrictlyLE b] (hK : ∀ n, FreeCoproduct (K.X n)) :
    IsIso ((homotopyComparison D adjD).app
      ((HomotopyCategory.quotient LightCondAb (.up ℤ)).obj K)) := by
  have : PreservesColimitsOfSize.{0, 0} D := adjD.leftAdjoint_preservesColimits
  letI : D.CommShift ℤ := adjD.leftAdjointCommShift ℤ
  letI : adjD.CommShift ℤ := adjD.commShift_of_rightAdjoint ℤ
  letI : D.IsTriangulated := adjD.isTriangulated_leftAdjoint
  have : NatTrans.CommShift (homotopyComparison D adjD) ℤ := by
    dsimp [homotopyComparison]
    infer_instance
  exact Submission.Lib.HomotopyBoundedAbove.prop_of_isStrictlyLE K
    (isoLocus (homotopyComparison D adjD)) b
    (fun n ↦ homotopyComparison_freeCoproduct D adjD _ (hK n))

end Submission.Obl.dsol_m_functorial_excisive_complex_model
