import Submission.P2M.Sol_30f855a2aa304abeafab6bc237a067db
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap

open LeanEval.Geometry.Equichordal Geometry.Equichordal Set Metric

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexCenteredEndpointMap_reverse_parametrization {O : Plane} {Φ : ℂ → AffinePoint} {μ : ℂ} {r : ℝ}
    (hanalytic : AnalyticOnNhd ℂ Φ (ball 0 r))
    (hinjective : InjOn Φ (ball 0 r))
    (hsource : MapsTo Φ (ball 0 r) (complexEndpointFlipDomain O))
    (hstable : ∀ z ∈ ball (0 : ℂ) r,
      complexCenteredEndpointMap O (Φ z) = Φ (μ * z)) :
    let Ψ : ℂ → AffinePoint := fun z => -Φ (-z)
    AnalyticOnNhd ℂ Ψ (ball 0 r) ∧ InjOn Ψ (ball 0 r) ∧
      MapsTo Ψ (ball 0 r) (complexEndpointFlipDomain (-O)) ∧
      (∀ z ∈ ball (0 : ℂ) r, Ψ (μ * z) = complexEndpointFlip O (Φ (-z))) ∧
      MapsTo (fun z => Ψ (μ * z)) (ball 0 r) (complexEndpointFlipDomain O) ∧
      (∀ z ∈ ball (0 : ℂ) r, complexCenteredEndpointMap O (Ψ (μ * z)) = Ψ z) := by
  first
    | (revert O Φ μ r hanalytic hinjective hsource hstable; exact @_root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution)
    | (revert O Φ μ r hanalytic hinjective hsource hstable; exact no_implicit_lambda% _root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution)
    | (revert O Φ μ r hanalytic hinjective hsource hstable; exact _root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution)
    | (apply _root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution <;> assumption)
    | exact _root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution
    | (intros; apply _root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution <;> assumption)
