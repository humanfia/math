import Submission.P2M.Sol_451a086c6757409bb3274a0e8a7a6f8b
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Add

open Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_quadratic_contact_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hzero : f 0 = g 0) (v : E)
    (hdf : HasDerivAt f v 0) (hdg : HasDerivAt g v 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) R, ‖f z - g z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) R, ‖f z - g z‖ ≤ (M / R ^ 2) * ‖z‖ ^ 2 := by
  first
    | (revert E f g R M hR hf hg hzero v hdf hdg hbound; exact @_root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution)
    | (revert E f g R M hR hf hg hzero v hdf hdg hbound; exact no_implicit_lambda% _root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution)
    | (revert E f g R M hR hf hg hzero v hdf hdg hbound; exact _root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution)
    | (apply _root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution <;> assumption)
    | exact _root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution
    | (intros; apply _root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution <;> assumption)
