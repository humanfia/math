import Submission.P2M.Sol_69d9a9a0601e443784d92bb277be8d5e
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Topology Set Filter Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_complex_analytic_ambient (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ∃ (A : Type) (_ : TopologicalSpace A) (_ : T2Space A)
        (_ : ChartedSpace E A) (_ : IsManifold 𝓘(ℂ, E) ω A),
        ∃ i : BoundaryAnchoredHistory D n → A,
          IsClosedEmbedding i ∧
          ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
            (p : X → BoundaryAnchoredHistory D n),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p) ↔
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                (fun x => (anchoredHistoryParameter (p x)).val) ∧
              ∀ j : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
                (fun x => anchoredHistoryPhase (p x) j) := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution)
    | (apply _root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution <;> assumption)
    | exact _root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution
    | (intros; apply _root_.P2M_Sol_69d9a9a0601e443784d92bb277be8d5e.solution <;> assumption)
