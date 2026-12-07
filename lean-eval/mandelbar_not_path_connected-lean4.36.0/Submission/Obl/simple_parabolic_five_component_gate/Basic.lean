import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.CW
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
import Submission.Obl.simple_parabolic_five_component_gate.Dynamics

/-!
# Constants of the localization near the marked period-five centre

All estimates of this obligation take place near the base parameter `cW`
(`Submission.Seed.Mandelbar.cW = ⟨-5883/5000, 447/2500⟩`), which lies within `4·10⁻⁵`
of the centre of the marked component. Near the critical point `0` the fifth return
`g_a = f_a^5` is quadratic-like on the disk of radius `rV`, for all parameters in
the regime `Reg a`.
-/

open LeanEval.ComplexAnalysis

namespace Submission.Obl.simple_parabolic_five_component_gate

/-- Radius of the disk around the critical point on which `f_a^5` is quadratic-like. -/
noncomputable def rV : ℝ := 3 / 20

/-- Radius of the parameter disk around `cW`. -/
noncomputable def rhoB : ℝ := 1 / 100

/-- Radius containing the non-repelling fifth-return fixed points near the critical point. -/
noncomputable def r0 : ℝ := 1 / 27

/-- Bound for `‖f_a^5 0‖` when `f_a^5` has a fixed point in `closedBall 0 r0`. -/
noncomputable def gB : ℝ := 2 / 25

/-- Localization radius of parameters having a fifth-return fixed point in `closedBall 0 r0`. -/
noncomputable def rhoL : ℝ := 19 / 2000

theorem rV_pos : 0 < rV := by norm_num [rV]
theorem rhoB_pos : 0 < rhoB := by norm_num [rhoB]
theorem r0_pos : 0 < r0 := by norm_num [r0]
theorem r0_lt_rV : r0 < rV := by norm_num [r0, rV]
theorem gB_pos : 0 < gB := by norm_num [gB]
theorem rhoL_lt_rhoB : rhoL < rhoB := by norm_num [rhoL, rhoB]
theorem rhoL_pos : 0 < rhoL := by norm_num [rhoL]

end Submission.Obl.simple_parabolic_five_component_gate
