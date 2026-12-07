import Submission.P2M.Sol_8cb23e7c98734107a4c32824cb11feca
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_image_germ_lift_of_locally_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (U : Set ℂ) (hU : U ∈ 𝓝 b) (hginj : InjOn g U)
    (hcenter : f a = g b) (himage : Filter.map f (𝓝 a) ≤ Filter.map g (𝓝 b)) :
    ∃ h : ℂ → ℂ, h a = b ∧ AnalyticAt ℂ h a ∧
      (g ∘ h =ᶠ[𝓝 a] f) ∧
      ∀ k : ℂ → ℂ, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] h := by
  first
    | (revert E f g a b hf hg U hU hginj hcenter himage; exact @_root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution)
    | (revert E f g a b hf hg U hU hginj hcenter himage; exact no_implicit_lambda% _root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution)
    | (revert E f g a b hf hg U hU hginj hcenter himage; exact _root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution)
    | (apply _root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution <;> assumption)
    | exact _root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution
    | (intros; apply _root_.P2M_Sol_8cb23e7c98734107a4c32824cb11feca.solution <;> assumption)
