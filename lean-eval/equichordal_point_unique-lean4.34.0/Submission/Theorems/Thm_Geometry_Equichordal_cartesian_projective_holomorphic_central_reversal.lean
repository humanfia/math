import Submission.P2M.Sol_092d2f04aac94c8b993e01217ca787b3
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_holomorphic_central_reversal :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
        (p : M → CP2), HasLocalHolomorphicProjectiveLifts 2 p →
          HasLocalHolomorphicProjectiveLifts 2 (J ∘ p) := by
  first
    | (exact @_root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution)
    | (exact _root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution)
    | (apply _root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution <;> assumption)
    | exact _root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution
    | (intros; apply _root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution <;> assumption)
