import Submission.P2M.Sol_7fd0d431f13a44e881a78b21c971245d
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_equichordal_no_nonzero_zero {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
 :
    ∀ a : ℂ, 0 < ratFiniteOrder a W → a = 0 := by
  first
    | (revert μ b X W D hμ hb hP8 hW; exact @_root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution)
    | (revert μ b X W D hμ hb hP8 hW; exact no_implicit_lambda% _root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution)
    | (revert μ b X W D hμ hb hP8 hW; exact _root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution)
    | (apply _root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution <;> assumption)
    | exact _root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution
    | (intros; apply _root_.P2M_Sol_7fd0d431f13a44e881a78b21c971245d.solution <;> assumption)
