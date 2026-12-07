import Submission.P2M.Sol_5ef4225b573e433b94ceef006e265f5e
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryModel
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryHistoryModel_exists_regular_cover (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ A : BoundaryHistoryModel cfg D n,
      ∀ H : BoundaryAnchoredHistory D n,
        (∀ i : Fin (n + 1), ∃ p : ℂ × ℂ,
          anchoredHistoryPhase H i = affineToCP2 p ∧
          affineDiscriminant (cfg.b : ℂ) p ≠ 0 ∧
          affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0) →
        ∃ x, A.history x = H := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution)
    | (apply _root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution <;> assumption)
    | exact _root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution
    | (intros; apply _root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution <;> assumption)
