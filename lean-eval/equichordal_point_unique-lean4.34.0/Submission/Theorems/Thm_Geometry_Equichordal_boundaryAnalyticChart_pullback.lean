import Submission.P2M.Sol_cead38a9f0c3409e9478d10ee86ddd6a
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnalyticChart_pullback {C : Set Plane} (D : BoundaryAnalyticChart C)
    (T : C ≃ₜ C) (f g : Plane → Plane)
    (hf : ∀ q : C, (T q : Plane) = f q)
    (hg : ∀ q : C, (T.symm q : Plane) = g q)
    (hfAnalytic : AnalyticOnNhd ℝ f C)
    (hgAnalytic : AnalyticOnNhd ℝ g C) :
    ∃ B : BoundaryAnalyticChart C,
      B.source = D.source ∧ B.target = T ⁻¹' D.target ∧
      B.center = T.symm D.center ∧ B.coordinate = D.coordinate ∘ f ∧
      ∀ t, B.parametrization t = g (D.parametrization t) := by
  first
    | (revert C D T f g hf hg hfAnalytic hgAnalytic; exact @_root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution)
    | (revert C D T f g hf hg hfAnalytic hgAnalytic; exact no_implicit_lambda% _root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution)
    | (revert C D T f g hf hg hfAnalytic hgAnalytic; exact _root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution)
    | (apply _root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution <;> assumption)
    | exact _root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution
    | (intros; apply _root_.P2M_Sol_cead38a9f0c3409e9478d10ee86ddd6a.solution <;> assumption)
