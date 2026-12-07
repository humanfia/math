import Submission.P2M.Sol_c97a91fab8c84ce797cb39f536366335
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Definitions.Def_Geometry_Equichordal_AffineAnalyticCoordinates

open LeanEval.Geometry.Equichordal Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexCenteredEndpointMap_analytic_signed_lift (O : Plane) (hO : O 1 = 0) :
    AnalyticOnNhd ℂ
      (fun z : AffinePoint => affineParameterInverse (O 0 : ℂ)
        (z, complexCenteredEndpointMap O z)) (complexEndpointFlipDomain O) ∧
    ∀ z ∈ complexEndpointFlipDomain O,
      let w := affineParameterInverse (O 0 : ℂ) (z, complexCenteredEndpointMap O z)
      w ∈ affineParameterDomain ∧
      w.1 = Complex.sqrt (complexSquaredRadius O z) ∧
      w.1 ≠ 0 ∧ w.1 ≠ 1 ∧
      affineParameterMap (O 0 : ℂ) w = (z, complexCenteredEndpointMap O z) := by
  first
    | (revert O hO; exact @_root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution)
    | (revert O hO; exact no_implicit_lambda% _root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution)
    | (revert O hO; exact _root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution)
    | (apply _root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution <;> assumption)
    | exact _root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution
    | (intros; apply _root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution <;> assumption)
