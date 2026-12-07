import Submission.P2M.Sol_bcb2ea07abcb481a896cec2e9a9363bd
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Filter Topology Set Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_reconstruction_of_nonzero_slope_germ (μ b : ℝ) (hμ : μ ≠ 0) (hb : b ≠ 0)
    (x w d : ℂ → ℂ) (W : RatFunc ℂ) (hW : W ≠ 0)
    (hWg : w =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z W))
    (hdir : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ^ 2 * (1 + w z ^ 2) = 1)
    (hshift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x ((μ : ℂ) * z) = -x z + d z)
    (hcross : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (x ((μ : ℂ) * z) - (b : ℂ)) * w ((μ : ℂ) * z) =
      (x ((μ : ℂ) * z) + (b : ℂ)) * w z) :
    ∃ X D : RatFunc ℂ, RatIdentitiesP8 μ b X W D ∧
      x =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z X) ∧
      d =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z D) := by
  first
    | (revert μ b hμ hb x w d W hW hWg hdir hshift hcross; exact @_root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution)
    | (revert μ b hμ hb x w d W hW hWg hdir hshift hcross; exact no_implicit_lambda% _root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution)
    | (revert μ b hμ hb x w d W hW hWg hdir hshift hcross; exact _root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution)
    | (apply _root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution <;> assumption)
    | exact _root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution
    | (intros; apply _root_.P2M_Sol_bcb2ea07abcb481a896cec2e9a9363bd.solution <;> assumption)
