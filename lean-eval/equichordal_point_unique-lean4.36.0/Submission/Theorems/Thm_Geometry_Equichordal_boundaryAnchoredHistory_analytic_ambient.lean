import Submission.P2M.Sol_b45c077d4f7140f0ab3538bd6a16296b
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_analytic_ambient (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace E M) (_ : IsManifold 𝓘(ℂ, E) ω M),
        ∃ i : BoundaryAnchoredHistory D n → M,
          IsClosedEmbedding i ∧
          ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
            (p : X → BoundaryAnchoredHistory D n),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p) ↔
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                (fun x => (anchoredHistoryParameter (p x)).val) ∧
              ∀ j : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
                (fun x => anchoredHistoryPhase (p x) j) := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution)
    | (apply _root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution <;> assumption)
    | exact _root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution
    | (intros; apply _root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution <;> assumption)
