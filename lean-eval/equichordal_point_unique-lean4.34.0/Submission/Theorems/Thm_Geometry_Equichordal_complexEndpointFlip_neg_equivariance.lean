import Submission.P2M.Sol_cda136271e644b038a43fd552e2dc7d3
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_neg_equivariance (O : Plane) (z : AffinePoint) :
    complexSquaredRadius (-O) (-z) = complexSquaredRadius O z ∧
      complexEndpointFlip (-O) (-z) = -complexEndpointFlip O z ∧
      (-z ∈ complexEndpointFlipDomain (-O) ↔ z ∈ complexEndpointFlipDomain O) := by
  first
    | (revert O z; exact @_root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution)
    | (revert O z; exact no_implicit_lambda% _root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution)
    | (revert O z; exact _root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution)
    | (apply _root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution <;> assumption)
    | exact _root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution
    | (intros; apply _root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution <;> assumption)
