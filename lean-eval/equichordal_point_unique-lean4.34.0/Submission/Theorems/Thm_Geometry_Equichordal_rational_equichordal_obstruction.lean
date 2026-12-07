import Submission.P2M.Sol_00eb77496e794b82bff192bdd3878120
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rational_equichordal_obstruction {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0)
    (hzero0 : ratFiniteOrder 0 W = 1)
    (hzeroInf : ratOrderAtInfinity W = 1) : False := by
  first
    | (revert μ b X W D hb hμeq hP8 hW hzero0 hzeroInf; exact @_root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution)
    | (revert μ b X W D hb hμeq hP8 hW hzero0 hzeroInf; exact no_implicit_lambda% _root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution)
    | (revert μ b X W D hb hμeq hP8 hW hzero0 hzeroInf; exact _root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution)
    | (apply _root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution <;> assumption)
    | exact _root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution
    | (intros; apply _root_.P2M_Sol_00eb77496e794b82bff192bdd3878120.solution <;> assumption)
