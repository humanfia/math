import Submission.P2M.Sol_93d0b124553f469fac6aa368c2cba3db
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
open Filter Topology Set Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_curve_punctured_neighborhoods {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (a : M) :
    (𝓝[≠] a).NeBot ∧
      ∀ U ∈ 𝓝[≠] a, ∃ V ∈ 𝓝[≠] a, V ⊆ U ∧ IsConnected V := by
  first
    | (revert M a; exact @_root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution)
    | (revert M a; exact no_implicit_lambda% _root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution)
    | (revert M a; exact _root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution)
    | (apply _root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution <;> assumption)
    | exact _root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution
    | (intros; apply _root_.P2M_Sol_93d0b124553f469fac6aa368c2cba3db.solution <;> assumption)
