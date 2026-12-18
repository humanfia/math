-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Scalar.lean.
import Submission.Lib.CliffordTrialChart

/-! ## Analyticity of the scalar equation -/
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (dr dt)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.RadialChart

set_option maxHeartbeats 2000000 in
theorem analytic_scalar {a : ℝ × ℝ → ℝ} {p : Pair} (ha : AnalyticAt ℝ a p)
    (hp : 1 + p.1 * a p ^ 2 ≠ 0) : AnalyticAt ℝ (scalar 0 a) p := by
  have ha' : ContDiffAt ℝ ω a p := ha.contDiffAt
  have ht : ContDiffAt ℝ ω (T a) p := by unfold T; fun_prop
  have hd : ContDiffAt ℝ ω (D a) p := by unfold D; fun_prop
  have ht' := ht.fderiv_right (m := ω) (by simp)
  have ht'' := ht'.fderiv_right (m := ω) (by simp)
  have hd'' := (hd.fderiv_right (m := ω) (by simp)).fderiv_right (m := ω) (by simp)
  apply ContDiffAt.analyticAt
  unfold scalar
  simp only [op,action,lap,alongX,alongV,Coeff.ax,Coeff.pair,Coeff.diff,Coeff.shift,
    bias,drift,extra,Curv.val,curv,normal,project,data,dr,dt]
  fun_prop (disch := first | exact hp | simp)

end Submission.Obl.Clifford__trialComplexBound.RadialChart
