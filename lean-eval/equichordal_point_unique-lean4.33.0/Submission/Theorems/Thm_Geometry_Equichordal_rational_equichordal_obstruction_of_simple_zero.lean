import Submission.P2M.Sol_7b6d51e4fb2642a09b7993736916b6d1
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rational_equichordal_obstruction_of_simple_zero {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    (hzero0 : ratFiniteOrder 0 W = 1) : False := by
  first
    | (revert μ b X W D hb hμeq hP8 hW hzero0; exact @_root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution)
    | (revert μ b X W D hb hμeq hP8 hW hzero0; exact no_implicit_lambda% _root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution)
    | (revert μ b X W D hb hμeq hP8 hW hzero0; exact _root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution)
    | (apply _root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution <;> assumption)
    | exact _root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution
    | (intros; apply _root_.P2M_Sol_7b6d51e4fb2642a09b7993736916b6d1.solution <;> assumption)
