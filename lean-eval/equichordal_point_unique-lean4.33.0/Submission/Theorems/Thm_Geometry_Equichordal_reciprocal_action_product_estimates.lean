import Submission.P2M.Sol_681a539d5db245cc801092a61e50953d
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Analysis.Complex.Basic
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reciprocal_action_product_estimates {X : Type*} [AddAction ℤ X]
    (s u : X → ℂ) (μ δ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs : ∀ x, s ((1 : ℤ) +ᵥ x) = (μ : ℂ) * s x)
    (hu : ∀ x, u ((1 : ℤ) +ᵥ x) = (μ : ℂ)⁻¹ * u x)
    (hsep : ∀ x, δ ≤ max ‖s x‖ ‖u x‖) :
    ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ μ * δ ^ 2 ≤ ‖s x * u x‖ ∧
      ‖(s x * u x)⁻¹‖ ≤ (μ * δ ^ 2)⁻¹ ∧
      ∀ n : ℤ, s (n +ᵥ x) * u (n +ᵥ x) = s x * u x := by
  first
    | (revert X s u μ δ hμ0 hμ1 hδ hs hu hsep; exact @_root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution)
    | (revert X s u μ δ hμ0 hμ1 hδ hs hu hsep; exact no_implicit_lambda% _root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution)
    | (revert X s u μ δ hμ0 hμ1 hδ hs hu hsep; exact _root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution)
    | (apply _root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution <;> assumption)
    | exact _root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution
    | (intros; apply _root_.P2M_Sol_681a539d5db245cc801092a61e50953d.solution <;> assumption)
