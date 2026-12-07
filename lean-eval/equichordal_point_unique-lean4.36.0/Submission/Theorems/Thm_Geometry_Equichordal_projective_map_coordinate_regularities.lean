import Submission.P2M.Sol_8eea0e2238ac4f789db8a03db635a899
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveAffineCharts
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open Filter Topology Set Geometry.Equichordal
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projective_map_coordinate_regularities {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (n : ℕ) (p : M → CP n) (hp : HasLocalHolomorphicProjectiveLifts n p) :
    Continuous p ∧
      (∀ (i j : Fin (n + 1)) (a : M), MeromorphicAt
        (fun z => projectiveCoordinateRatio n i j
          (p ((extChartAt 𝓘(ℂ, ℂ) a).symm z))) (extChartAt 𝓘(ℂ, ℂ) a a)) ∧
      (∀ (i j : Fin (n + 1)) (a : M), p a ∈ projectiveAffineSource n j →
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => projectiveCoordinateRatio n i j (p z)) a) := by
  first
    | (revert M n p hp; exact @_root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution)
    | (revert M n p hp; exact no_implicit_lambda% _root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution)
    | (revert M n p hp; exact _root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution)
    | (apply _root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution <;> assumption)
    | exact _root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution
    | (intros; apply _root_.P2M_Sol_8eea0e2238ac4f789db8a03db635a899.solution <;> assumption)
