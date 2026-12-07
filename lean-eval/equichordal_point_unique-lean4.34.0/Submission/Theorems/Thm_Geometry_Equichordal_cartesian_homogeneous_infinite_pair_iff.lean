import Submission.P2M.Sol_35eb284246ae464889a47aed585b7050
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_infinite_pair_iff (b : ℂ) (p q : Fin 3 → ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hp2 : p 2 = 0) (hq2 : q 2 = 0) :
    CartesianHomogeneousEquationsOn b p q ↔
      ∃ c : ℂ, c ≠ 0 ∧ q = c • p := by
  first
    | (revert b p q hp hq hp2 hq2; exact @_root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution)
    | (revert b p q hp hq hp2 hq2; exact no_implicit_lambda% _root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution)
    | (revert b p q hp hq hp2 hq2; exact _root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution)
    | (apply _root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution <;> assumption)
    | exact _root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution
    | (intros; apply _root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution <;> assumption)
