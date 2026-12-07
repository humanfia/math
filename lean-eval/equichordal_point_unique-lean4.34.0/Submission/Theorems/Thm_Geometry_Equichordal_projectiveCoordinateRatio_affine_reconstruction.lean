import Submission.P2M.Sol_94ec361e26d540b7bcfe4457ff05ec28
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projectiveCoordinateRatio_affine_reconstruction : (∀ z : ℂ × ℂ,
      projectiveCoordinateRatio 2 0 2 (affineToCP2 z) = z.1 ∧
      projectiveCoordinateRatio 2 1 2 (affineToCP2 z) = z.2 ∧
      affineToCP2 z ∈ projectiveAffineSource 2 2) ∧
    (∀ p ∈ range affineToCP2,
      affineToCP2 (projectiveCoordinateRatio 2 0 2 p,
        projectiveCoordinateRatio 2 1 2 p) = p) := by
  first
    | (exact @_root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution)
    | (exact _root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution)
    | (apply _root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution <;> assumption)
    | exact _root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution
    | (intros; apply _root_.P2M_Sol_94ec361e26d540b7bcfe4457ff05ec28.solution <;> assumption)
