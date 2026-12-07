import Submission.P2M.Sol_185355ad1df047bfbccd1d1f804645f7
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds

open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.map_nhds_eq_of_continuous_locally_injective_real
    {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (hinj : ∃ U ∈ nhds a, Set.InjOn f U) :
    Filter.map f (nhds a) = nhds (f a) := by
  first
    | (revert f a hf hinj; exact @_root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution)
    | (revert f a hf hinj; exact no_implicit_lambda% _root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution)
    | (revert f a hf hinj; exact _root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution)
    | (apply _root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution <;> assumption)
    | exact _root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution
    | (intros; apply _root_.P2M_Sol_185355ad1df047bfbccd1d1f804645f7.solution <;> assumption)
