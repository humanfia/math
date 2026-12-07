import Submission.P2M.Sol_504018be1cdb4318b82304bd918be27f
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_equichordal_order_zero_pos {μ b : ℝ} {X W D : RatFunc ℂ}
    (hμ : μ ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 (1 / 2))
    (hP8 : RatIdentitiesP8 μ b X W D) (hW : W ≠ 0) :
    0 < ratFiniteOrder 0 W := by
  first
    | (revert μ b X W D hμ hb hP8 hW; exact @_root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution)
    | (revert μ b X W D hμ hb hP8 hW; exact no_implicit_lambda% _root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution)
    | (revert μ b X W D hμ hb hP8 hW; exact _root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution)
    | (apply _root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution <;> assumption)
    | exact _root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution
    | (intros; apply _root_.P2M_Sol_504018be1cdb4318b82304bd918be27f.solution <;> assumption)
