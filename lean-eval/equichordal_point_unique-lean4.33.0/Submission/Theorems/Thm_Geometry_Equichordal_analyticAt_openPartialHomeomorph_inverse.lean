import Submission.P2M.Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Filter Set
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_openPartialHomeomorph_inverse (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ)
    (hx : x ∈ e.source) (he : AnalyticAt ℂ e x) :
    AnalyticAt ℂ e.symm (e x) ∧ deriv e x ≠ 0 := by
  first
    | (revert e x hx he; exact @_root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution)
    | (revert e x hx he; exact no_implicit_lambda% _root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution)
    | (revert e x hx he; exact _root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution)
    | (apply _root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution <;> assumption)
    | exact _root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution
    | (intros; apply _root_.P2M_Sol_09e5ffc7ebca49f9a64dd05d5dcf3d0c.solution <;> assumption)
