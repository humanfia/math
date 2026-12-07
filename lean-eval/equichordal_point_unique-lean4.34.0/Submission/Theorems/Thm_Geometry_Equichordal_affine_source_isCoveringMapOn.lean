import Submission.P2M.Sol_29abcc9bdc6b46d08afd808f13438395
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.Basic

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affine_source_isCoveringMapOn (b : ℂ) :
    IsCoveringMapOn (fun w : affineCartesianSet b => w.val.1)
      {p | affineDiscriminant b p ≠ 0} := by
  first
    | (revert b; exact @_root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution)
    | (revert b; exact _root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution)
    | (apply _root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution <;> assumption)
    | exact _root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution
    | (intros; apply _root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution <;> assumption)
