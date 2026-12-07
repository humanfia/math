import Submission.P2M.Sol_fb3314857977449b912487ff9b69ccfe
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_of_tendstoUniformlyOn_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℕ → E → F} {g : E → F} {x : E} {R : ℝ}
    (hR : 0 < R)
    (hf : ∀ n : ℕ, AnalyticOnNhd ℂ (f n) (Metric.closedBall x R))
    (hfg : TendstoUniformlyOn f g atTop (Metric.closedBall x R)) :
    AnalyticAt ℂ g x := by
  first
    | (revert E F f g x R hR hf hfg; exact @_root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution)
    | (revert E F f g x R hR hf hfg; exact no_implicit_lambda% _root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution)
    | (revert E F f g x R hR hf hfg; exact _root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution)
    | (apply _root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution <;> assumption)
    | exact _root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution
    | (intros; apply _root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution <;> assumption)
