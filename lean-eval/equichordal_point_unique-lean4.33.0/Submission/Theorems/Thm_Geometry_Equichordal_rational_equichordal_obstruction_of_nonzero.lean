import Submission.P2M.Sol_de593628c8104bb7abe5e813204cdb00
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rational_equichordal_obstruction_of_nonzero {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0) : False := by
  first
    | (revert μ b X W D hb hμeq hP8 hW; exact @_root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution)
    | (revert μ b X W D hb hμeq hP8 hW; exact no_implicit_lambda% _root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution)
    | (revert μ b X W D hb hμeq hP8 hW; exact _root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution)
    | (apply _root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution <;> assumption)
    | exact _root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution
    | (intros; apply _root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution <;> assumption)
