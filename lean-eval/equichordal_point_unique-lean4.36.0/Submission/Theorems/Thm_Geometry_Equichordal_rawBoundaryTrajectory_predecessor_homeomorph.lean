import Submission.P2M.Sol_3de54a0a3af947578382d42621e008ef
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_predecessor_homeomorph (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ e : DirectLimit (BoundaryAnchoredHistory D) T.transition ≃ₜ
        {px : CP2 × DirectLimit (BoundaryAnchoredHistory D) T.transition //
          CartesianProjectiveRelation (cfg.b : ℂ) px.1 (T.phase px.2)},
      (∀ x, (e x).val = (T.phase x, T.shift x)) ∧
      (∀ px, T.phase (e.symm px) = px.val.1 ∧ T.shift (e.symm px) = px.val.2) ∧
      ∀ px, T.parameter (e.symm px) = (D.B.μ : ℂ)⁻¹ * T.parameter px.val.2 := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution)
    | (apply _root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution <;> assumption)
    | exact _root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution
    | (intros; apply _root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution <;> assumption)
