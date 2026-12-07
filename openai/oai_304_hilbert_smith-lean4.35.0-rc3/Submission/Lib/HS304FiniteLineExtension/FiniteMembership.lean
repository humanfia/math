-- Adapted from: here:o208
-- Session x0748, commit d72a096; original proof developed in this LOT tree.
import Submission.Lib.HS304FiniteLineExtension.FiniteExtension

namespace Submission.Lib.HS304FiniteLineExtension
open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
 (F : FGModuleCat.{0} ℝ ⥤ C) [PreservesFiniteProducts F]
 (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderFiniteProducts]

theorem finiteCoefficients_mem_of_line (h : P (F.obj realLine)) (V : FGModuleCat.{0} ℝ) :
 P (F.obj V) := by
 let b := Module.finBasis ℝ V
 let T := fun _ : Fin (Module.finrank ℝ V) => realLine
 let L := forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)
 let ePi : FGModuleCat.of ℝ (Fin (Module.finrank ℝ V) → ℝ) ≅ ∏ᶜ T :=
   L.preimageIso ((ModuleCat.piIsoPi (fun i => L.obj (T i))).symm ≪≫
     (PreservesProduct.iso L T).symm)
 let e : F.obj V ≅ ∏ᶜ (fun i => F.obj (T i)) :=
   F.mapIso (b.equivFun.toFGModuleCatIso ≪≫ ePi) ≪≫ PreservesProduct.iso F T
 exact P.prop_of_iso e.symm (P.prop_pi _ (fun i => h))
end
end Submission.Lib.HS304FiniteLineExtension
