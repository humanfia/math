import Submission.P2M.Sol_158637cead91486f97f96967e0455ecc
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Group.Bounded

open Geometry.Equichordal Set Topology Filter Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_bounded_preconnected_stage (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (A : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hA : IsPreconnected A) (hbound : Bornology.IsBounded (T.parameter '' A)) :
    ∃ n : ℕ, A ⊆ range (fun H : BoundaryAnchoredHistory D n =>
      (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
      IsCompact (closure A) := by
  first
    | (revert cfg D T A hA hbound; exact @_root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution)
    | (revert cfg D T A hA hbound; exact no_implicit_lambda% _root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution)
    | (revert cfg D T A hA hbound; exact _root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution)
    | (apply _root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution <;> assumption)
    | exact _root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution
    | (intros; apply _root_.P2M_Sol_158637cead91486f97f96967e0455ecc.solution <;> assumption)
