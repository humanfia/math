import Submission.P2M.Sol_f6309c6a6b7245c8b66f03e863b201dc
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
import Submission.Definitions.Def_Geometry_Equichordal_FanWords

open LeanEval.Geometry.Equichordal Geometry.Equichordal Filter Topology Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryKoenigsPair_fan_seed (C : Set Plane) (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (B : BoundaryKoenigsPair C b) :
    let ψ := fun z : ℂ ↦ ((B.Φs z).1, (B.Φs z).2 / ((B.Φs z).1 - (b : ℂ)))
    AnalyticAt ℂ ψ 0 ∧ ψ 0 = (fanHalfCenter 0, 0) ∧ deriv ψ 0 = (0, 1) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), semiProjectivePoint (b : ℂ) (ψ z).1 (ψ z).2 = B.Φs z := by
  first
    | (revert C b hb hb1 B; exact @_root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution)
    | (revert C b hb hb1 B; exact no_implicit_lambda% _root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution)
    | (revert C b hb hb1 B; exact _root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution)
    | (apply _root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution <;> assumption)
    | exact _root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution
    | (intros; apply _root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution <;> assumption)
