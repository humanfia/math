import Submission.Obl.hs304_ball_dual_basis_sections.FreeSections
import Submission.Obl.hs304_verdier_sphere_line.ConstantNonzero
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ConstantCohomology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_dual_basis_sections

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance pointLineDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointLineSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance pointLineAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- Scalar multiplication identifies the endomorphism module of a constant
line on a nonempty preconnected space with the coefficient field. -/
def constantSheafEndScalarEquiv (X : TopCat.{0}) [PreconnectedSpace X] (x : X) :
    ℝ ≃ₗ[ℝ] (realConstant X ⟶ realConstant X) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ (𝟙 (realConstant X)))
    ⟨by
      intro a b h
      have hzero : (a - b) • 𝟙 (realConstant X) = 0 := by
        simpa only [LinearMap.toSpanSingleton_apply, sub_smul, sub_self] using
          congrArg (fun t => t - b • 𝟙 (realConstant X)) h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right
        (Submission.Obl.hs304_verdier_sphere_line.realConstant_id_ne_zero X x)),
      by
        intro f
        obtain ⟨a, ha⟩ :=
          Submission.Obl.hs304_verdier_sphere_line.realConstant_endo_eq_smul X f
        exact ⟨a, ha.symm⟩⟩

/-- The endomorphisms of the normalized shifted constant point line form
one real line; the universe lift only accommodates derived Hom universes. -/
def shiftedPointEndIso (d : ℤ) :
    ModuleCat.of ℝ ((realConstantComplex TestSpace.point.top)⟦-d⟧ ⟶
      (realConstantComplex TestSpace.point.top)⟦-d⟧) ≅
      (ModuleCat.uliftFunctor.{1,0} ℝ).obj (ModuleCat.of ℝ ℝ) := by
  letI : Subsingleton TestSpace.point.top := by
    change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
    infer_instance
  letI : PreconnectedSpace TestSpace.point.top := inferInstance
  let e := Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso
    TestSpace.point.top d
  exact ((Linear.homCongr ℝ e e).trans
    ((singleHomEquiv TestSpace.point.top d _ _).symm.trans
    ((constantSheafEndScalarEquiv TestSpace.point.top ⟨0, Set.mem_singleton 0⟩).symm.trans
      ULift.moduleEquiv.symm))).toModuleIso

end

end Submission.Obl.hs304_ball_dual_basis_sections
