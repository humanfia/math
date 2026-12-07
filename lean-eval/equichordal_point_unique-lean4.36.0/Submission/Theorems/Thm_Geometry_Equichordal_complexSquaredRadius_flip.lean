import Submission.P2M.Sol_68b6c24c7251413baa372f1da3680218
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexSquaredRadius_flip {O : Plane} {z : AffinePoint}
    (hq : complexSquaredRadius O z ∈ Complex.slitPlane) :
    complexSquaredRadius O (complexEndpointFlip O z) =
      (Complex.sqrt (complexSquaredRadius O z) - 1) ^ 2 := by
  first
    | (revert O z hq; exact @_root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution)
    | (revert O z hq; exact no_implicit_lambda% _root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution)
    | (revert O z hq; exact _root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution)
    | (apply _root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution <;> assumption)
    | exact _root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution
    | (intros; apply _root_.P2M_Sol_68b6c24c7251413baa372f1da3680218.solution <;> assumption)
