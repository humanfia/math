import Submission.P2M.Sol_0b9d32954b8147fe9d40ea5d3b288729
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Analysis.Meromorphic.Basic

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projectiveCoordinateRatio_local_regularities (n : ℕ) (i j : Fin (n + 1))
    (q : ℂ → CP n) (a : ℂ)
    (V : ℂ → Fin (n + 1) → ℂ) (hV : AnalyticAt ℂ V a)
    (hlift : ∀ᶠ z in 𝓝 a, ∃ hz : V z ≠ 0,
      q z = projectivizeVector n (V z) hz) :
    MeromorphicAt (fun z => projectiveCoordinateRatio n i j (q z)) a
      ∧ (V a j ≠ 0 → AnalyticAt ℂ (fun z => projectiveCoordinateRatio n i j (q z)) a) := by
  first
    | (revert n i j q a V hV hlift; exact @_root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution)
    | (revert n i j q a V hV hlift; exact no_implicit_lambda% _root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution)
    | (revert n i j q a V hV hlift; exact _root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution)
    | (apply _root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution <;> assumption)
    | exact _root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution
    | (intros; apply _root_.P2M_Sol_0b9d32954b8147fe9d40ea5d3b288729.solution <;> assumption)
