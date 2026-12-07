import Submission.P2M.Sol_b656ee73b14e4c1eba6b11b547159f7f
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

open Geometry.Equichordal Set Metric Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_stage_regular_loci (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (n : ℕ) :
    let j : BoundaryAnchoredHistory D n →
        DirectLimit (BoundaryAnchoredHistory D) T.transition := fun H => ⟦⟨n, H⟩⟧
    j ⁻¹' T.regularAffineLocus = {H | H.IsOrdinary} ∧
      j ⁻¹' closure T.regularAffineLocus = closure {H | H.IsOrdinary} ∧
      j ⁻¹' frontier T.regularAffineLocus = frontier {H | H.IsOrdinary} := by
  first
    | (revert cfg D T n; exact @_root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution)
    | (revert cfg D T n; exact no_implicit_lambda% _root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution)
    | (revert cfg D T n; exact _root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution)
    | (apply _root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution <;> assumption)
    | exact _root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution
    | (intros; apply _root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution <;> assumption)
