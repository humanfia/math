import Submission.P2M.Sol_6a2bbae7eb27404b97d4b8bf550a4c5b
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_iff_homogeneous (b : ℂ) (p q : Fin 3 → ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    CartesianProjectiveRelation b (projectivizeVector 2 p hp) (projectivizeVector 2 q hq) ↔
      CartesianHomogeneousEquationsOn b p q := by
  first
    | (revert b p q hp hq; exact @_root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution)
    | (revert b p q hp hq; exact no_implicit_lambda% _root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution)
    | (revert b p q hp hq; exact _root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution)
    | (apply _root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution <;> assumption)
    | exact _root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution
    | (intros; apply _root_.P2M_Sol_6a2bbae7eb27404b97d4b8bf550a4c5b.solution <;> assumption)
