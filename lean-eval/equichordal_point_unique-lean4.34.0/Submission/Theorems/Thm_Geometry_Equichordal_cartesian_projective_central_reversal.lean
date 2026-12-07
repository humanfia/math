import Submission.P2M.Sol_bd8e67269ae5487eba5ea01d0daf6c87
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Tactic

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_central_reversal :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      ∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p) := by
  first
    | (exact @_root_.P2M_Sol_bd8e67269ae5487eba5ea01d0daf6c87.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_bd8e67269ae5487eba5ea01d0daf6c87.solution)
    | (exact _root_.P2M_Sol_bd8e67269ae5487eba5ea01d0daf6c87.solution)
    | (apply _root_.P2M_Sol_bd8e67269ae5487eba5ea01d0daf6c87.solution <;> assumption)
    | exact _root_.P2M_Sol_bd8e67269ae5487eba5ea01d0daf6c87.solution
    | (intros; apply _root_.P2M_Sol_bd8e67269ae5487eba5ea01d0daf6c87.solution <;> assumption)
