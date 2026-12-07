import Submission.P2M.Context_a5fa01b35ea346a49b525542d82fad0e
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics
import Mathlib.Tactic
                                                                
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal

private theorem flip_reflection (a : ℝ) (z : AffinePoint) :
    complexEndpointFlip (axisPoint a) (z.1, -z.2) =
      ((complexEndpointFlip (axisPoint a) z).1,
        -(complexEndpointFlip (axisPoint a) z).2) := by
  have hsq : complexSquaredRadius (axisPoint a) (z.1, -z.2) =
      complexSquaredRadius (axisPoint a) z := by
    simp [complexSquaredRadius, axisPoint]
  unfold complexEndpointFlip
  simp only [hsq]
  apply Prod.ext
  · simp
  · simp [complexifyPoint, axisPoint]
    abel_nf

 theorem _root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution (b : ℝ) (z : AffinePoint) :
    complexTdyn b (z.1, -z.2) = ((complexTdyn b z).1, -(complexTdyn b z).2) := by
  rw [complexTdyn, flip_reflection, flip_reflection]
  rfl

