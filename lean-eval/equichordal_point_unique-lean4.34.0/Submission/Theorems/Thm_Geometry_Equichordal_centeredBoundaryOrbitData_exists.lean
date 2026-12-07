import Submission.P2M.Sol_2152c13e22984707843cb235a12a9b47
import Submission.Definitions.Def_Geometry_Equichordal_CenteredBoundaryOrbits

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centeredBoundaryOrbitData_exists (cfg : GeneralizedConfig) : Nonempty (CenteredBoundaryOrbitData cfg) := by
  first
    | (revert cfg; exact @_root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution)
    | (revert cfg; exact no_implicit_lambda% _root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution)
    | (revert cfg; exact _root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution)
    | (apply _root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution <;> assumption)
    | exact _root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution
    | (intros; apply _root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution <;> assumption)
