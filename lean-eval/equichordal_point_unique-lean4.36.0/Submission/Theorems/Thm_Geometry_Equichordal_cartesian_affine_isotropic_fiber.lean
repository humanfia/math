import Submission.P2M.Sol_028fc3c05bb14c71a176ae7cefa8b98e
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_isotropic_fiber (b : ℂ) (p q : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 = 0) :
    CartesianAffineRelation b p q ↔
      p = (b, 0) ∧ (q.1 + b) ^ 2 + q.2 ^ 2 = 1 := by
  first
    | (revert b p q hp; exact @_root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution)
    | (revert b p q hp; exact no_implicit_lambda% _root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution)
    | (revert b p q hp; exact _root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution)
    | (apply _root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution <;> assumption)
    | exact _root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution
    | (intros; apply _root_.P2M_Sol_028fc3c05bb14c71a176ae7cefa8b98e.solution <;> assumption)
