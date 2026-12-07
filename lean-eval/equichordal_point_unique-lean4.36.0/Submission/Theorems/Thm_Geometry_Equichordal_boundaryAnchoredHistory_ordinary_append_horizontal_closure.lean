import Submission.P2M.Sol_d0bf7418501d419d8dd0fc53bfc55f15
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Mathlib.Topology.LocalAtTarget

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_ordinary_append_horizontal_closure (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    (∀ z : ball (0 : ℂ) D.r,
      ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 - (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0 ∧
      ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 + (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0) ∧
    ∀ (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
        (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
      (n : ℕ),
      let t : BoundaryAnchoredHistory D n → BoundaryAnchoredHistory D (n + 1) :=
        anchoredHistoryAppend (boundaryHistoryScale D) h n
      (∀ H, (t H).IsOrdinary ↔ H.IsOrdinary) ∧
      t ⁻¹' closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary} =
        closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
      ∃ j : closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} →
          closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary},
        IsOpenEmbedding j ∧ IsCompact (closure (range j)) ∧
        ∀ H, (j H).val = t H.val := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution)
    | (revert cfg D; exact _root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution)
    | (apply _root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution <;> assumption)
    | exact _root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution
    | (intros; apply _root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution <;> assumption)
