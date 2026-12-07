import Submission.P2M.Sol_2a85c5def15e4f04ab178c53f975ed19
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Analysis.SpecificLimits.Basic

open Geometry.Equichordal Metric Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_uniform_attraction (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    let a := (⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
      ⟨0, by simpa using D.r_pos⟩⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)
    T.shift a = a ∧
      (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
        ∀ U ∈ 𝓝 a, ∀ᶠ n : ℕ in atTop, MapsTo (T.shift^[n]) K U) ∧
      (∀ x, Tendsto (fun n : ℕ => T.shift^[n] x) atTop (𝓝 a)) ∧
      ∀ n : ℕ, 0 < n → ∀ x, T.shift^[n] x = x ↔ x = a := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution)
    | (apply _root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution <;> assumption)
    | exact _root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution
    | (intros; apply _root_.P2M_Sol_2a85c5def15e4f04ab178c53f975ed19.solution <;> assumption)
