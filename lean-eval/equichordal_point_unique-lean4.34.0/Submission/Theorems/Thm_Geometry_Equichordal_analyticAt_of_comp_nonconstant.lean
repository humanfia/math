import Submission.P2M.Sol_dec88b3d43184e1696f93b18721151d9
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_of_comp_nonconstant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (g : ℂ → E) (a : ℂ)
    (hf : AnalyticAt ℂ f a) (hnon : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (hcomp : AnalyticAt ℂ (g ∘ f) a) : AnalyticAt ℂ g (f a) := by
  first
    | (revert E f g a hf hnon hcomp; exact @_root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution)
    | (revert E f g a hf hnon hcomp; exact no_implicit_lambda% _root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution)
    | (revert E f g a hf hnon hcomp; exact _root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution)
    | (apply _root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution <;> assumption)
    | exact _root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution
    | (intros; apply _root_.P2M_Sol_dec88b3d43184e1696f93b18721151d9.solution <;> assumption)
