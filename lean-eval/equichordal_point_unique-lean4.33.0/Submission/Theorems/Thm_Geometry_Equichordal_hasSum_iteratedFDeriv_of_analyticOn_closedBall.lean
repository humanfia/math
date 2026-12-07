import Submission.P2M.Sol_cb2bc71db2f04ae6877c71404f4be45e
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.hasSum_iteratedFDeriv_of_analyticOn_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x y : E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall x R))
    (hy : 2 * ‖y‖ ≤ R) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ n f x (fun _ ↦ y)) (f (x + y)) := by
  first
    | (revert E F f x y R hR hf hy; exact @_root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution)
    | (revert E F f x y R hR hf hy; exact no_implicit_lambda% _root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution)
    | (revert E F f x y R hR hf hy; exact _root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution)
    | (apply _root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution <;> assumption)
    | exact _root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution
    | (intros; apply _root_.P2M_Sol_cb2bc71db2f04ae6877c71404f4be45e.solution <;> assumption)
