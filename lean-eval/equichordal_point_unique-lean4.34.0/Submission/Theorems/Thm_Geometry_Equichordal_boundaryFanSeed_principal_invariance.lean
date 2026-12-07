import Submission.P2M.Sol_5152b55779b84b7ebe32a6c3e9d24dd6
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanSeed_principal_invariance (C : Set Plane) (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (B : BoundaryKoenigsPair C b) :
    ∃ r : ℝ, 0 < r ∧ r < B.ε ∧
      ∀ z ∈ ball (0 : ℂ) r,
        fanPredecessor (b : ℂ) false (boundaryFanSeed B ((B.μ : ℂ) * z)) =
          boundaryFanSeed B z := by
  first
    | (revert C b hb hb1 B; exact @_root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution)
    | (revert C b hb hb1 B; exact no_implicit_lambda% _root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution)
    | (revert C b hb hb1 B; exact _root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution)
    | (apply _root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution <;> assumption)
    | exact _root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution
    | (intros; apply _root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution <;> assumption)
