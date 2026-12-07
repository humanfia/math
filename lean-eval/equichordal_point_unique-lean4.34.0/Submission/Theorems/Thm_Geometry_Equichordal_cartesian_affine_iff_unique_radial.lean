import Submission.P2M.Sol_d410849c232245d388faae6189002136
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_iff_unique_radial (b : ℂ) (p q : ℂ × ℂ) :
    CartesianAffineRelation b p q ↔
      (p.1 + q.1)^2 + (p.2 + q.2)^2 = 1 ∧
      ∃! r : ℂ,
        p = signedAffineSource b r (p.1 + q.1, p.2 + q.2) ∧
        q = signedAffineTarget b r (p.1 + q.1, p.2 + q.2) := by
  first
    | (revert b p q; exact @_root_.P2M_Sol_d410849c232245d388faae6189002136.solution)
    | (revert b p q; exact no_implicit_lambda% _root_.P2M_Sol_d410849c232245d388faae6189002136.solution)
    | (revert b p q; exact _root_.P2M_Sol_d410849c232245d388faae6189002136.solution)
    | (apply _root_.P2M_Sol_d410849c232245d388faae6189002136.solution <;> assumption)
    | exact _root_.P2M_Sol_d410849c232245d388faae6189002136.solution
    | (intros; apply _root_.P2M_Sol_d410849c232245d388faae6189002136.solution <;> assumption)
