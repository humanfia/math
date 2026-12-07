import Submission.P2M.Sol_29c3d5ba977d4a948fd2a2d739920f4b
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projectiveCoordinateRatio_eq (n : ℕ) (i j : Fin (n + 1))
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    projectiveCoordinateRatio n i j (projectivizeVector n v hv) = v i / v j := by
  first
    | (revert n i j v hv; exact @_root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution)
    | (revert n i j v hv; exact no_implicit_lambda% _root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution)
    | (revert n i j v hv; exact _root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution)
    | (apply _root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution <;> assumption)
    | exact _root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution
    | (intros; apply _root_.P2M_Sol_29c3d5ba977d4a948fd2a2d739920f4b.solution <;> assumption)
