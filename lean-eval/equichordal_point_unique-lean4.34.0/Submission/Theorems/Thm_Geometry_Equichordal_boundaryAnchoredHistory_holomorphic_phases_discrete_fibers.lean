import Submission.P2M.Sol_71b094c29f104c558a165ed7e085a7e0
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_holomorphic_phases_discrete_fibers {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (q : M → ball (0 : ℂ) D.r) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (H : M → BoundaryAnchoredHistory D n) (hH : Continuous H)
    (hparam : ∀ x, anchoredHistoryParameter (H x) = q x)
    (hlifts : ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
      (fun x => anchoredHistoryPhase (H x) i)) :
    Dense {x : M | (H x).IsOrdinary} ∧
    ∀ i : Fin (n + 1),
      (∀ x : M, ¬ ∀ᶠ y in 𝓝 x,
        anchoredHistoryPhase (H y) i = anchoredHistoryPhase (H x) i) ∧
      (∀ p : CP2, IsDiscrete {x : M | anchoredHistoryPhase (H x) i = p}) ∧
      ∀ (K : Set M), IsCompact K → ∀ p : CP2,
        (K ∩ {x : M | anchoredHistoryPhase (H x) i = p}).Finite := by
  first
    | (revert M cfg D n q hclosed hopen H hH hparam hlifts; exact @_root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution)
    | (revert M cfg D n q hclosed hopen H hH hparam hlifts; exact no_implicit_lambda% _root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution)
    | (revert M cfg D n q hclosed hopen H hH hparam hlifts; exact _root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution)
    | (apply _root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution <;> assumption)
    | exact _root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution
    | (intros; apply _root_.P2M_Sol_71b094c29f104c558a165ed7e085a7e0.solution <;> assumption)
