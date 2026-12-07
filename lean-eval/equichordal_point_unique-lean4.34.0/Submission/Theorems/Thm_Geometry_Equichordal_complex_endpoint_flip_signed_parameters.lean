import Submission.P2M.Sol_56a194a8beeb43d9867ba2de3cd55cea
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_endpoint_flip_signed_parameters (O : Plane) (hO : O 1 = 0) (z : AffinePoint)
    (hz : complexSquaredRadius O z ≠ 0) :
    ∃! w : ℂ × ℂˣ,
      w.1 = Complex.sqrt (complexSquaredRadius O z) ∧
      affineRelationParam (O 0 : ℂ) w = (z, -complexEndpointFlip O z) := by
  first
    | (revert O hO z hz; exact @_root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution)
    | (revert O hO z hz; exact no_implicit_lambda% _root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution)
    | (revert O hO z hz; exact _root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution)
    | (apply _root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution <;> assumption)
    | exact _root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution
    | (intros; apply _root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution <;> assumption)
