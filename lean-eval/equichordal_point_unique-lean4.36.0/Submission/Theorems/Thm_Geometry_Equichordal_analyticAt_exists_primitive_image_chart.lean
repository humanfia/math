import Submission.P2M.Sol_b4617732b04d457a9907fd1903b9cb02
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Separation.Hausdorff

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_exists_primitive_image_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ r > 0, ∃ ψ : ℂ → E,
      AnalyticOnNhd ℂ ψ (closedBall 0 r) ∧
      Topology.IsClosedEmbedding (fun z : closedBall (0 : ℂ) r => ψ z) ∧
      ψ 0 = f a ∧ Filter.map ψ (𝓝 0) = Filter.map f (𝓝 a) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → deriv ψ z ≠ 0) := by
  first
    | (revert E f a hf hnonconst; exact @_root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution)
    | (revert E f a hf hnonconst; exact no_implicit_lambda% _root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution)
    | (revert E f a hf hnonconst; exact _root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution)
    | (apply _root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution <;> assumption)
    | exact _root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution
    | (intros; apply _root_.P2M_Sol_b4617732b04d457a9907fd1903b9cb02.solution <;> assumption)
