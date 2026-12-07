import Submission.P2M.Sol_9215f9fdefcd446fa7d2a338c23c14dd
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_iff_rational_slope_identities (b : ℂ) (p q : ℂ × ℂ)
    (hp : p.1 ≠ b) (hq : q.1 ≠ b) :
    CartesianAffineRelation b p q ↔
      (p.1 + q.1) ^ 2 * (1 + (p.2 / (p.1 - b)) ^ 2) = 1 ∧
      (q.1 - b) * (q.2 / (q.1 - b)) =
        (q.1 + b) * (p.2 / (p.1 - b)) := by
  first
    | (revert b p q hp hq; exact @_root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution)
    | (revert b p q hp hq; exact no_implicit_lambda% _root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution)
    | (revert b p q hp hq; exact _root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution)
    | (apply _root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution <;> assumption)
    | exact _root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution
    | (intros; apply _root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution <;> assumption)
