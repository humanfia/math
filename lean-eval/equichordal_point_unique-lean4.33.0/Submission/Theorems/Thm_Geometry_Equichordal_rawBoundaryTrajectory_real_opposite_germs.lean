import Submission.P2M.Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories

open Geometry.Equichordal Topology Filter Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_real_opposite_germs (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ L : ℝ → T.regularAffineLocus,
      IsClosedEmbedding L ∧
      (∀ t : ℝ, T.parameter (L t).val = (t : ℂ)) ∧
      range L = {x : T.regularAffineLocus | x.val ∈ T.realLocus} ∧
      ∀ t : ℝ, t ≠ 0 → ∃! s : ℝ,
        s ≠ 0 ∧ T.regularAffinePhase (L t) = -T.regularAffinePhase (L s) ∧
        Filter.map T.regularAffinePhase (𝓝 (L t)) =
          Filter.map (fun x : T.regularAffineLocus => -T.regularAffinePhase x) (𝓝 (L s)) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution)
    | (apply _root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution <;> assumption)
    | exact _root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution
    | (intros; apply _root_.P2M_Sol_aaa51fdf058a40d5a6a5c2bd4c8da6a3.solution <;> assumption)
