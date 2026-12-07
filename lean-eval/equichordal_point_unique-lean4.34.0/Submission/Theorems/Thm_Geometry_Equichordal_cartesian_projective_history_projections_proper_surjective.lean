import Submission.P2M.Sol_aa59970f76af491bbf0a33cd8fa6cfcf
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_history_projections_proper_surjective (b : ℂ) (n : ℕ) (i : Fin (n + 1)) :
    IsProperMap (fun h : CartesianProjectiveHistory b n => h.val i) ∧
    Function.Surjective (fun h : CartesianProjectiveHistory b n => h.val i) := by
  first
    | (revert b n i; exact @_root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution)
    | (revert b n i; exact no_implicit_lambda% _root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution)
    | (revert b n i; exact _root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution)
    | (apply _root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution <;> assumption)
    | exact _root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution
    | (intros; apply _root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution <;> assumption)
