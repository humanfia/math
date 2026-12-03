import Submission.Obl.hs304_local_point_normalization.Glue
import Submission.Obl.hs304_local_point_normalization.ProjectiveHom
import Submission.Obl.hs304_local_point_normalization.PointSheaves
import Submission.Obl.hs304_verdier_core_stability.Concentration

/-! Recognition of an actual point-derived object from its graded constant probes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Submission.Lib.HS304SheafWitt
open Opposite

noncomputable section

local instance pointAlgebraDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointAlgebraSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pointAlgebraAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance pointAlgebraShiftLinear (X : TopCat.{0}) (r : ℤ) :
    (shiftFunctor (Ambient X) r).Linear ℝ :=
  fullSubcategory_shift_linear ℝ _ r
local instance pointAlgebraSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance pointAlgebraConstantProjective :
    Projective (realConstant TestSpace.point.top) :=
  singletonConstant_projective TestSpace.point.top ⟨0, rfl⟩

/-- Constant probes of a point object are its actual cohomology sections. -/
def pointProbeSectionsLinearEquiv (B : Ambient TestSpace.point.top) (r : ℤ) :
    (realConstantComplex TestSpace.point.top ⟶ B⟦r⟧) ≃ₗ[ℝ]
      (cohomologySheaf TestSpace.point.top B r).obj.obj (op ⊤) :=
  ((adjunctionHomLinearEquiv ℝ
    (F := shiftFunctor (Ambient TestSpace.point.top) (-r))
    (G := shiftFunctor (Ambient TestSpace.point.top) r)
    (shiftEquiv' (Ambient TestSpace.point.top) (-r) r (by simp)).toAdjunction
    (realConstantComplex TestSpace.point.top) B).symm).trans
    ((Linear.homCongr ℝ
      (Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso
        TestSpace.point.top r) (Iso.refl B)).trans
      ((plusProjectiveHomologyLinearEquiv ℝ (realConstant TestSpace.point.top) B r).trans
        (constantHomSectionsLinearEquiv TestSpace.point.top
          (cohomologySheaf TestSpace.point.top B r))))

/-- A one-point derived object with one real-line graded probe is the shifted constant. -/
theorem pointGradedHomRecognition (B : Ambient TestSpace.point.top) (d : ℤ)
    (hvan : ∀ r : ℤ, r ≠ d →
      Subsingleton (realConstantComplex TestSpace.point.top ⟶ B⟦r⟧))
    (hline : Nonempty ((realConstantComplex TestSpace.point.top ⟶ B⟦d⟧) ≃ₗ[ℝ] ℝ)) :
    Nonempty (B ≅ (realConstantComplex TestSpace.point.top)⟦-d⟧) := by
  classical
  have hc (r : ℤ) (hr : r ≠ d) :
      IsZero (cohomologySheaf TestSpace.point.top B r) := by
    letI := hvan r hr
    letI : Subsingleton ((cohomologySheaf TestSpace.point.top B r).obj.obj (op ⊤)) :=
      (pointProbeSectionsLinearEquiv B r).symm.toEquiv.subsingleton
    exact singletonSheaf_isZero_of_sections TestSpace.point.top ⟨0, rfl⟩ _
  let e : (cohomologySheaf TestSpace.point.top B d).obj.obj (op ⊤) ≃ₗ[ℝ] ℝ :=
    (pointProbeSectionsLinearEquiv B d).symm.trans (Classical.choice hline)
  exact ⟨Submission.Obl.hs304_verdier_core_stability.concentratedIsoSingle
    TestSpace.point.top B d hc ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) d).mapIso
      (singletonSheafConstantIso TestSpace.point.top ⟨0, rfl⟩ _ e) ≪≫
    (Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso
      TestSpace.point.top d).symm⟩

end
end Submission.Obl.hs304_local_point_normalization
