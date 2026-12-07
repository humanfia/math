import Submission.P2M.Sol_588a2fa4c7db4126bfbfee457a6ff471
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_equichordal_simple_zero {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0) :
    ratFiniteOrder 0 W = 1 := by
  first
    | (revert μ b X W D hb hμeq hP8 hW; exact @_root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution)
    | (revert μ b X W D hb hμeq hP8 hW; exact no_implicit_lambda% _root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution)
    | (revert μ b X W D hb hμeq hP8 hW; exact _root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution)
    | (apply _root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution <;> assumption)
    | exact _root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution
    | (intros; apply _root_.P2M_Sol_588a2fa4c7db4126bfbfee457a6ff471.solution <;> assumption)
