import Submission.P2M.Context_a59f88695eda475a961ebdd7c112cc98
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_equichordal_simple_zero
import Submission.Theorems.Thm_Geometry_Equichordal_rational_equichordal_obstruction_of_simple_zero
                                                                        
                                                                                        

open Geometry.Equichordal

theorem _root_.P2M_Sol_de593628c8104bb7abe5e813204cdb00.solution {μ b : ℝ} {X W D : RatFunc ℂ}
    (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0) : False := by
  exact rational_equichordal_obstruction_of_simple_zero hb hμeq hP8 hW
    (ratfunc_equichordal_simple_zero hb hμeq hP8 hW)

