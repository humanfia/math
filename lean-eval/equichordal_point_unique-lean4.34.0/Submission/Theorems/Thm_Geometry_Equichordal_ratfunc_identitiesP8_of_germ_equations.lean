import Submission.P2M.Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Basic

open Filter Topology
open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_identitiesP8_of_germ_equations (μ b : ℝ) (hμ : (μ : ℂ) ≠ 0) (X W D : RatFunc ℂ) (a : ℂ)
    (hdir : ∃ᶠ z in 𝓝[≠] a,
      (RatFunc.eval (RingHom.id ℂ) z D) ^ 2 *
        (1 + (RatFunc.eval (RingHom.id ℂ) z W) ^ 2) = 1)
    (hx : ∃ᶠ z in 𝓝[≠] a,
      RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X =
        -RatFunc.eval (RingHom.id ℂ) z X + RatFunc.eval (RingHom.id ℂ) z D)
    (hcross : ∃ᶠ z in 𝓝[≠] a,
      (RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X - (b : ℂ)) *
        RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) W =
      (RatFunc.eval (RingHom.id ℂ) ((μ : ℂ) * z) X + (b : ℂ)) *
        RatFunc.eval (RingHom.id ℂ) z W) : RatIdentitiesP8 μ b X W D := by
  first
    | (revert μ b hμ X W D a hdir hx hcross; exact @_root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution)
    | (revert μ b hμ X W D a hdir hx hcross; exact no_implicit_lambda% _root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution)
    | (revert μ b hμ X W D a hdir hx hcross; exact _root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution)
    | (apply _root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution <;> assumption)
    | exact _root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution
    | (intros; apply _root_.P2M_Sol_b8b9bcf987bd4b028ede0cafc0dcf1a2.solution <;> assumption)
