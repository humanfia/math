-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.CompactProductFunctions
import Submission.Lib.HS304TestTopology.OpenRestriction

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf

noncomputable section

def compactProductProjection (F V : TopCat.{0}) : TopCat.of (F × V) ⟶ V :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

def productSectionHomeomorph (F V : TopCat.{0}) (O : Opens V) :
    {p : F × V | p.2 ∈ O} ≃ₜ F × O where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def compactProductSectionsEquiv (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    (F V : TopCat.{0}) [CompactSpace F] (O : Opens V) :
    LocallyConstant {p : F × V | p.2 ∈ O} A ≃ₗ[R]
      LocallyConstant O (LocallyConstant F A) :=
  (locallyConstantComapLinearEquiv R A (productSectionHomeomorph F V O).symm).trans
    (compactProductCurryLinearEquiv R)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordinary direct image of locally constant coefficients along
a compact product projection is the locally constant sheaf of fibre sections.
This computes degree zero, for any base space and any coefficient module. -/
def compactProductPushforwardIso (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    (F V : TopCat.{0}) [CompactSpace F] :
    locallyConstantPushforward R A (compactProductProjection F V) ≅
      locallyConstantModuleSheaf R (LocallyConstant F A) V := by
  let eta : (locallyConstantPushforward R A (compactProductProjection F V)).obj ≅
      (locallyConstantModuleSheaf R (LocallyConstant F A) V).obj :=
    NatIso.ofComponents
      (fun O => (compactProductSectionsEquiv R A F V O.unop).toModuleIso)
      (by
        intro O P i
        ext f v x
        rfl)
  exact (fullyFaithfulSheafToPresheaf
    (Opens.grothendieckTopology V) (ModuleCat.{0} R)).preimageIso eta

end

end Submission.Lib.HS304TestTopology
