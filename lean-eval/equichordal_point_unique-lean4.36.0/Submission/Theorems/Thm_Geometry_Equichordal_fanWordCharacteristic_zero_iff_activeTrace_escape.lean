import Submission.P2M.Sol_c22f9cf1bfee4895a56a1cbf285205ab
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.Instances.Real.Lemmas

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCharacteristic_zero_iff_activeTrace_escape (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
    let q := μ * ((3 + 2 * b) / (3 - 2 * b))
    (∀ w : List Bool, ν ^ (fanWordActiveTrace w).length ≤ fanWordCharacteristic b w ∧
      fanWordCharacteristic b w ≤ q ^ (fanWordActiveTrace w).length) ∧
    ∀ w : ℕ → List Bool,
      (Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0) ↔
        Tendsto (fun n => (fanWordActiveTrace (w n)).length) atTop atTop) ∧
      (Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0) →
        Tendsto (fun n => ((fanWordActiveTrace (w n)).length + 1 : ℝ) *
          fanWordCharacteristic b (w n)) atTop (𝓝 0)) := by
  first
    | (revert b hb hb1; exact @_root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution)
    | (revert b hb hb1; exact no_implicit_lambda% _root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution)
    | (revert b hb hb1; exact _root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution)
    | (apply _root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution <;> assumption)
    | exact _root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution
    | (intros; apply _root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution <;> assumption)
