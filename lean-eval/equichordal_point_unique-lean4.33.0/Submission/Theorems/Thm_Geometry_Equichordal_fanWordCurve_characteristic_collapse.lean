import Submission.P2M.Sol_59272ef10442423a933628f30901ec13
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.UniformSpace.UniformConvergence

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCurve_characteristic_collapse (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (hfamily : ∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).1 -
        fanHalfCenter (fanWordIndex 0 w)‖ ≤ C * fanWordCharacteristic b w * ‖z‖ ^ 2 ∧
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).2‖ ≤
        C * fanWordCharacteristic b w * ‖z‖)
    (w : ℕ → List Bool)
    (hc : Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0)) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let Ψ := fanWordCurve (b : ℂ) μ φ
    TendstoUniformlyOn
      (fun n z => Ψ (w n) z - (fanHalfCenter (fanWordIndex 0 (w n)), 0))
      (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
    TendstoUniformlyOn
      (fun n z => semiProjectivePoint (b : ℂ) (Ψ (w n) z).1 (Ψ (w n) z).2 -
        (fanHalfCenter (fanWordIndex 0 (w n)), 0))
      (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  first
    | (revert b hb hb1 φ r C hr hC hfamily w hc; exact @_root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution)
    | (revert b hb hb1 φ r C hr hC hfamily w hc; exact no_implicit_lambda% _root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution)
    | (revert b hb hb1 φ r C hr hC hfamily w hc; exact _root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution)
    | (apply _root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution <;> assumption)
    | exact _root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution
    | (intros; apply _root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution <;> assumption)
