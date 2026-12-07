import Submission.P2M.Sol_e3e61ed9da8b44b3ae8cce46d6257460
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_boundary_global_dynamics_of_strong_germ (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (D : FixedLineHornData) (R : HornRetraction D) (x : ℂ)
    (hgerm : StrongBoundaryGermAt D R (frontier cfg.K) E.left x)
    (hagrees : ∀ z ∈ frontier cfg.K, complexifyPoint z ∈ R.horn →
      D.T (complexifyPoint z) = complexifyPoint (tdynFormula cfg.b z)) :
    ∃ T : frontier cfg.K ≃ₜ frontier cfg.K,
      (∀ z, (T z).1 = tdynFormula cfg.b z.1) ∧
      (∀ z, T z = z ↔ z.1 = E.left ∨ z.1 = E.right) ∧
      (∀ z, z.1 ≠ E.right →
        Tendsto (fun n : ℕ ↦ ((T^[n]) z).1) atTop (𝓝 E.left)) ∧
      (∀ z, z.1 ≠ E.left →
        Tendsto (fun n : ℕ ↦ ((T.symm^[n]) z).1) atTop (𝓝 E.right)) := by
  first
    | (revert cfg E D R x hgerm hagrees; exact @_root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution)
    | (revert cfg E D R x hgerm hagrees; exact no_implicit_lambda% _root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution)
    | (revert cfg E D R x hgerm hagrees; exact _root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution)
    | (apply _root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution <;> assumption)
    | exact _root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution
    | (intros; apply _root_.P2M_Sol_e3e61ed9da8b44b3ae8cce46d6257460.solution <;> assumption)
