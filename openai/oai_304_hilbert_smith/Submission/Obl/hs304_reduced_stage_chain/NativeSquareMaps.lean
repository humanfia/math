import Submission.Obl.hs304_reduced_stage_chain.NativeAssembly
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor
import Submission.Obl.hs304_sphere_unit_degree.FormIsometries

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {A B C E : Type 1}
  [Category.{1} A] [Category.{1} B] [Category.{1} C] [Category.{1} E]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive E]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ] [HasShift E ℤ]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject C] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated A] [Pretriangulated B] [Pretriangulated C] [Pretriangulated E]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts E]
  {DA : Duality A} {DB : Duality B} {DC : Duality C} {DE : Duality E}

/-- A compatible square compares the two actual iterated image forms. -/
def nativeFormSquareIsometry
    (F : ExactDualityFunctor DA DB) (G : ExactDualityFunctor DB DE)
    (I : ExactDualityFunctor DA DC) (J : ExactDualityFunctor DC DE)
    (c : DualityFunctor.CompatibleIso
      (F.toDualityFunctor.comp G.toDualityFunctor)
      (I.toDualityFunctor.comp J.toDualityFunctor)) (M : DA.Form) :
    (G.mapForm (F.mapForm M)).Isometry (J.mapForm (I.mapForm M)) :=
  Submission.Obl.hs304_sphere_unit_degree.formIsometryTrans
    (Submission.Obl.hs304_sphere_unit_degree.formIsometrySymm
      (Submission.Obl.hs304_sphere_unit_degree.compFormIsometry _ _ M))
    (Submission.Obl.hs304_sphere_unit_degree.formIsometryTrans
      (Submission.Obl.hs304_sphere_unit_degree.compatibleIsoFormIsometry c M)
      (Submission.Obl.hs304_sphere_unit_degree.compFormIsometry _ _ M))

/-- A specified pairing-compatible square commutes on the actual native
Witt presentations. -/
theorem nativeMap_commutingSquare
    (hA : DA.IsExact) (hB : DB.IsExact) (hC : DC.IsExact) (hE : DE.IsExact)
    (F : ExactDualityFunctor DA DB) (G : ExactDualityFunctor DB DE)
    (I : ExactDualityFunctor DA DC) (J : ExactDualityFunctor DC DE)
    (c : DualityFunctor.CompatibleIso
      (F.toDualityFunctor.comp G.toDualityFunctor)
      (I.toDualityFunctor.comp J.toDualityFunctor)) (x : WittGroup DA) :
    nativeMapWittGroup G (nativeMapWittGroup F x) =
      nativeMapWittGroup J (nativeMapWittGroup I x) := by
  have hc : nativeMapWittGroup (composeExact F G) =
      nativeMapWittGroup (composeExact I J) := by
    rw [nativeMap_eq_sharedMap hA hE, nativeMap_eq_sharedMap hA hE]
    exact Submission.Lib.HS304WittBridge.Witt.SharedBridge.mapSharedWittGroup_eq_of_compatibleIso
      hA hE _ _ c
  have hFG := nativeMap_composition hA hB hE F G (composeExact F G)
    { iso := Iso.refl _, coherent := by intro X; simp [composeExact, DualityFunctor.comp] }
  have hIJ := nativeMap_composition hA hC hE I J (composeExact I J)
    { iso := Iso.refl _, coherent := by intro X; simp [composeExact, DualityFunctor.comp] }
  exact DFunLike.congr_fun (hFG.symm.trans (hc.trans hIJ)) x

end
end Submission.Obl.hs304_reduced_stage_chain
