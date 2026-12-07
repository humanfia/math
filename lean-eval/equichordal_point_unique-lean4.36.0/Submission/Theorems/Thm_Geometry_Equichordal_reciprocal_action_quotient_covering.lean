import Submission.P2M.Sol_5c76e303632945fdb8192c860c4a350a
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.Basic
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reciprocal_action_quotient_covering {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [AddAction ℤ X] [ContinuousConstVAdd ℤ X]
    (s u : X → ℂ) (hcs : Continuous s)
    (μ δ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hs : ∀ x, s ((1 : ℤ) +ᵥ x) = (μ : ℂ) * s x)
    (hu : ∀ x, u ((1 : ℤ) +ᵥ x) = (μ : ℂ)⁻¹ * u x)
    (hsep : ∀ x, δ ≤ max ‖s x‖ ‖u x‖) :
    IsAddQuotientCoveringMap (Quotient.mk (AddAction.orbitRel ℤ X)) ℤ ∧
      T2Space (AddAction.orbitRel.Quotient ℤ X) := by
  first
    | (revert X s u hcs μ δ hμ0 hμ1 hδ hs hu hsep; exact @_root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution)
    | (revert X s u hcs μ δ hμ0 hμ1 hδ hs hu hsep; exact no_implicit_lambda% _root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution)
    | (revert X s u hcs μ δ hμ0 hμ1 hδ hs hu hsep; exact _root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution)
    | (apply _root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution <;> assumption)
    | exact _root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution
    | (intros; apply _root_.P2M_Sol_5c76e303632945fdb8192c860c4a350a.solution <;> assumption)
