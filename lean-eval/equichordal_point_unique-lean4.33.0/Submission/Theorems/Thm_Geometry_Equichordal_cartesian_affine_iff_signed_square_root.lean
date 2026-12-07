import Submission.P2M.Sol_45f84a21d42c44398d2922bacd1589d9
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_iff_signed_square_root (b : ℂ) (p q : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0) :
    CartesianAffineRelation b p q ↔
      ∃! r : ℂ, r ^ 2 = (p.1 - b) ^ 2 + p.2 ^ 2 ∧
        q = signedAffineTarget b r ((p.1 - b) / r, p.2 / r) := by
  first
    | (revert b p q hp; exact @_root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution)
    | (revert b p q hp; exact no_implicit_lambda% _root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution)
    | (revert b p q hp; exact _root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution)
    | (apply _root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution <;> assumption)
    | exact _root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution
    | (intros; apply _root_.P2M_Sol_45f84a21d42c44398d2922bacd1589d9.solution <;> assumption)
