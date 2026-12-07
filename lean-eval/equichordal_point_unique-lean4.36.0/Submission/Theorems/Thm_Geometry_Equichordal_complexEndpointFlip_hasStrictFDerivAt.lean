import Submission.P2M.Sol_48e005d7b48341579c898684caec9e87
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlipDerivative

open LeanEval.Geometry.Equichordal Geometry.Equichordal


set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_hasStrictFDerivAt {O : Plane} {z : AffinePoint}
    (hq : complexSquaredRadius O z ∈ Complex.slitPlane) :
    HasStrictFDerivAt (complexEndpointFlip O) (complexEndpointFlipDerivative O z) z := by
  first
    | (revert O z hq; exact @_root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution)
    | (revert O z hq; exact no_implicit_lambda% _root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution)
    | (revert O z hq; exact _root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution)
    | (apply _root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution <;> assumption)
    | exact _root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution
    | (intros; apply _root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution <;> assumption)
