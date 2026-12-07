import Submission.P2M.Sol_8c15b668ca4744fdb0c7ed6b9360c0e7
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphic_equichordal_endpoint_multiplier (μ b : ℝ) (hμ : μ ∈ Ioo 0 1) (hb : 0 < b)
    (x w d : ℂ → ℂ) (n : ℕ) (hn : 0 < n)
    (hw : MeromorphicAt w 0)
    (horder : meromorphicOrderAt w 0 = (n : WithTop ℤ))
    (hdir : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ^ 2 * (1 + w z ^ 2) = 1)
    (hshift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x ((μ : ℂ) * z) = -x z + d z)
    (hcross : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (x ((μ : ℂ) * z) - (b : ℂ)) * w ((μ : ℂ) * z) =
      (x ((μ : ℂ) * z) + (b : ℂ)) * w z) :
    μ ^ n = (1 - 2 * b) / (1 + 2 * b) ∧
      Tendsto x (𝓝[≠] (0 : ℂ)) (𝓝 (-1 / 2)) ∧
      Tendsto d (𝓝[≠] (0 : ℂ)) (𝓝 (-1)) := by
  first
    | (revert μ b hμ hb x w d n hn hw horder hdir hshift hcross; exact @_root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution)
    | (revert μ b hμ hb x w d n hn hw horder hdir hshift hcross; exact no_implicit_lambda% _root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution)
    | (revert μ b hμ hb x w d n hn hw horder hdir hshift hcross; exact _root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution)
    | (apply _root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution <;> assumption)
    | exact _root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution
    | (intros; apply _root_.P2M_Sol_8c15b668ca4744fdb0c7ed6b9360c0e7.solution <;> assumption)
