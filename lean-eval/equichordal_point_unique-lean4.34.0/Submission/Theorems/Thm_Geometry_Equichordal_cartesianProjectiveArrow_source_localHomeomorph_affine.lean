import Submission.P2M.Sol_d4feb8f9280347f1b3865d00f398c8af
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesianProjectiveArrow_source_localHomeomorph_affine (b : ℂ) :
    IsLocalHomeomorphOn
      (fun a : CartesianProjectiveArrow b => a.val.1)
      {a | ∃ p : ℂ × ℂ, a.val.1 = affineToCP2 p ∧
        affineDiscriminant b p ≠ 0} := by
  first
    | (revert b; exact @_root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution)
    | (revert b; exact _root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution)
    | (apply _root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution <;> assumption)
    | exact _root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution
    | (intros; apply _root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution <;> assumption)
