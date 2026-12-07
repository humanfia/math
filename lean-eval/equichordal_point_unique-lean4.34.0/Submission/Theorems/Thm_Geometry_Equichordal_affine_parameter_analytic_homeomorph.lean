import Submission.P2M.Sol_7a2fb98efcf94b4db9f464d185ff75ca
import Submission.Definitions.Def_Geometry_Equichordal_AffineAnalyticCoordinates
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Defs

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affine_parameter_analytic_homeomorph (b : ℂ) :
    IsOpen affineParameterDomain ∧
    AnalyticOnNhd ℂ (affineParameterMap b) affineParameterDomain ∧
    AnalyticOnNhd ℂ (affineParameterInverse b) Set.univ ∧
    ∃ e : affineParameterDomain ≃ₜ affineCartesianSet b,
      (∀ z, (e z).val = affineParameterMap b z.val) ∧
      (∀ w, (e.symm w).val = affineParameterInverse b w.val) := by
  first
    | (revert b; exact @_root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution)
    | (revert b; exact _root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution)
    | (apply _root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution <;> assumption)
    | exact _root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution
    | (intros; apply _root_.P2M_Sol_7a2fb98efcf94b4db9f464d185ff75ca.solution <;> assumption)
