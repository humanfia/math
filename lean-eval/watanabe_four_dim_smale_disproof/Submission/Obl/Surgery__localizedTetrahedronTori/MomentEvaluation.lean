-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/MomentEvaluation.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.LabelledReadouts
import Submission.Obl.Surgery__localizedTetrahedronTori.CylinderForm
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalExcision

/-! The common orientation is independent of both stationary switches.
After excision and integration only its absolute value remains. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.MomentEvaluation

open Submission.Lib.SurgeryVertex Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronTorus Submission.Lib.TetrahedronLocalization
open PhysicalKernels ChamberCoordinates LabelledReadouts VertexFactors ProductIntegral
open MeasureTheory Set

noncomputable section

variable (P : Stationary) (M : Moving)
variable (F : Selection (VertexSystem.system P M)) (W : Weights (VertexSystem.system P M))

theorem switch_charts
    (he : ∀ a b x, x ∈ domain P M → ∀ e,
      let Z := total (VertexSystem.system P M) a b
      (pull (edgeProjection e) (interior (F.installed W a b)) (Z x)).compContinuousLinearMap (fderiv ℝ Z x) =
        sign e • pull ((vertexData P M F a b).edgeMap e) RoundLink.linkProductForm x) :
    |switchSum (fun a b ↦ (PhysicalCylinder.chart F W a b).period)| =
      24 * |P.moment (stationaryFlags P M F 0)| * |P.moment (stationaryFlags P M F 1)| *
        |M.moment (movingFlags P M F 0)| * |M.moment (movingFlags P M F 1)| := by
  let S := VertexSystem.system P M
  let h := fun a b ↦ ∫ z in chamber (regions S a b).piece 1, density (F.installed W a b) z
  obtain ⟨ε,hε,hs⟩ := common_orientation S
  have hv (a b : Bool) : h a b = -ε *
      ((staticIntegral P (stationaryFlags P M F 0) a * staticIntegral P (stationaryFlags P M F 1) b) *
       (M.moment (movingFlags P M F 0) * M.moment (movingFlags P M F 1))) := by
    dsimp only [h]
    rw [← image_domain P M a b]
    exact evaluate P M _ _ a b _ _ ε (hs a b) (he a b)
  have hlabel := switch_product P M _ _ h ε hε hv
  simp only [PhysicalCylinder.chart_period]
  rw [F.excision W,abs_mul]
  change |(24:ℝ)| * |switchSum h| = _
  rw [hlabel]
  norm_num
  ring

end
end Submission.Obl.Surgery__localizedTetrahedronTori.MomentEvaluation
