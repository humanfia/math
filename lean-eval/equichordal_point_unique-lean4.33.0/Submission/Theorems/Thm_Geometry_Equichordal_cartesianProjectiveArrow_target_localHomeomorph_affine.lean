import Submission.P2M.Sol_c35938c58e3845df9a06f758e329d9c7
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesianProjectiveArrow_target_localHomeomorph_affine (b : ℂ) :
    IsLocalHomeomorphOn
      (fun a : CartesianProjectiveArrow b => a.val.2)
      {a | ∃ p q : ℂ × ℂ, a.val = (affineToCP2 p, affineToCP2 q) ∧
        affineDiscriminant (-b) q ≠ 0} := by
  first
    | (revert b; exact @_root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution)
    | (revert b; exact _root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution)
    | (apply _root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution <;> assumption)
    | exact _root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution
    | (intros; apply _root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution <;> assumption)
