import Submission.P2M.Context_1d5fb6aec63e43a381c0bf4bdad88273
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_finite_horizontal_model
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_horizontal_image
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_prepend
                                                                                        
                                                                                    
                                                                           

open Geometry.Equichordal Set Metric Filter Topology

theorem _root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    anchoredHistoryDrop n '' closure
      {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary} =
      closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
  obtain ⟨M, _, _, _, hM, _⟩ := boundaryAnchoredHistory_finite_horizontal_model cfg D n
  obtain ⟨N, q, _, hqsurj, _, _, _, hdrop, _⟩ :=
    finiteBoundaryHistoryModel_prepend cfg D n M
  have hN := (finiteBoundaryHistoryModel_horizontal_image cfg D (n + 1) N).2.2.2
  change (fun H : BoundaryAnchoredHistory D (n + 1) =>
    (anchoredHistoryDrop n H : BoundaryAnchoredHistory D n)) '' _ = _
  erw [← hN, ← hM, ← range_comp]
  have heq : anchoredHistoryDrop n ∘ N.history = M.history ∘ q := funext hdrop
  erw [heq, range_comp, hqsurj.range_eq, image_univ]
  rfl

