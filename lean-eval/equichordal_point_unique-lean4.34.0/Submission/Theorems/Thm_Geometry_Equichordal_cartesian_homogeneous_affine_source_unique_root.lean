import Submission.P2M.Sol_2d8e58bb7a244c7eaf66646e9840a1b0
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveRootCoordinates

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_affine_source_unique_root (b : ℂ) (p : ℂ × ℂ) (hp : p ≠ (b, 0))
    (q : Fin 3 → ℂ) (hq : q ≠ 0) :
    (∀ r : ℂ, affineProjectiveRootVector b p r ≠ 0 ∧
      (CartesianHomogeneousEquationsOn b ![p.1, p.2, 1]
        (affineProjectiveRootVector b p r) ↔ r ^ 2 = affineDiscriminant b p)) ∧
    (CartesianHomogeneousEquationsOn b ![p.1, p.2, 1] q ↔
      ∃! z : ℂ × ℂ, z.1 ^ 2 = affineDiscriminant b p ∧ z.2 ≠ 0 ∧
        q = z.2 • affineProjectiveRootVector b p z.1) := by
  first
    | (revert b p hp q hq; exact @_root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution)
    | (revert b p hp q hq; exact no_implicit_lambda% _root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution)
    | (revert b p hp q hq; exact _root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution)
    | (apply _root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution <;> assumption)
    | exact _root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution
    | (intros; apply _root_.P2M_Sol_2d8e58bb7a244c7eaf66646e9840a1b0.solution <;> assumption)
