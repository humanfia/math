import Submission.P2M.Sol_ea158285190741309e8461aaee8d4551
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_boundary_koenigs_pair (cfg : GeneralizedConfig) :
    Nonempty (BoundaryKoenigsPair (frontier cfg.K) cfg.b) := by
  first
    | (revert cfg; exact @_root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution)
    | (revert cfg; exact no_implicit_lambda% _root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution)
    | (revert cfg; exact _root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution)
    | (apply _root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution <;> assumption)
    | exact _root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution
    | (intros; apply _root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution <;> assumption)
