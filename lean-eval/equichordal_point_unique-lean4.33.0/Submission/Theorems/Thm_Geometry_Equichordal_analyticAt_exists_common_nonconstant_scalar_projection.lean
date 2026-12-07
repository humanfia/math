import Submission.P2M.Sol_81e6710f6e1c45c194a04d22bb7ce350
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_exists_common_nonconstant_scalar_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (a b : ℂ) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b) :
    ∃ L : E →L[ℂ] ℂ,
      (¬ ∀ᶠ z in 𝓝 a, L (f z) = L (f a)) ∧
      (¬ ∀ᶠ z in 𝓝 b, L (g z) = L (g b)) := by
  first
    | (revert E f g a b hf hg hnf hng; exact @_root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution)
    | (revert E f g a b hf hg hnf hng; exact no_implicit_lambda% _root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution)
    | (revert E f g a b hf hg hnf hng; exact _root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution)
    | (apply _root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution <;> assumption)
    | exact _root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution
    | (intros; apply _root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution <;> assumption)
