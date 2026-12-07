import Submission.P2M.Sol_bfd44aaab6c44382a5fe9378b132e01f
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affineToCP2_denseRange : DenseRange affineToCP2 := by
  first
    | (exact @_root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution)
    | (exact _root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution)
    | (apply _root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution <;> assumption)
    | exact _root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution
    | (intros; apply _root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution <;> assumption)
