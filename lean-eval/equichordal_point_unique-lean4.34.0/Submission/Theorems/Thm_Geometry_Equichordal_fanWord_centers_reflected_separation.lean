import Submission.P2M.Sol_703638de7b1d4e919fc089598f33dda1
import Submission.Definitions.Def_Geometry_Equichordal_FanWords

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_centers_reflected_separation :
    (∀ w : List Bool, Even (fanWordIndex 0 w)) ∧
    ∀ u v : List Bool,
      1 ≤ ‖fanHalfCenter (fanWordIndex 0 u) + fanHalfCenter (fanWordIndex 0 v)‖ := by
  first
    | (exact @_root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution)
    | (exact _root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution)
    | (apply _root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution <;> assumption)
    | exact _root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution
    | (intros; apply _root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution <;> assumption)
