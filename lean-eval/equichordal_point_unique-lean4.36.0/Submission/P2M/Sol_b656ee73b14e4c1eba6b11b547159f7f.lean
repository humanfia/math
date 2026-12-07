import Submission.P2M.Context_0eb01789a83e4b7497fb3c5c132afb50
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_ordinary_append_horizontal_closure
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_phase_itinerary
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_iterate_stage_formula
                                                                     
                                                                                                   
                                                                              
                                                                                    

open Geometry.Equichordal Set Metric Topology Function

theorem _root_.P2M_Sol_b656ee73b14e4c1eba6b11b547159f7f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (n : ℕ) :
    let j : BoundaryAnchoredHistory D n →
        DirectLimit (BoundaryAnchoredHistory D) T.transition := fun H => ⟦⟨n, H⟩⟧
    j ⁻¹' T.regularAffineLocus = {H | H.IsOrdinary} ∧
      j ⁻¹' closure T.regularAffineLocus = closure {H | H.IsOrdinary} ∧
      j ⁻¹' frontier T.regularAffineLocus = frontier {H | H.IsOrdinary} := by
  let j : BoundaryAnchoredHistory D n →
      DirectLimit (BoundaryAnchoredHistory D) T.transition := fun H => ⟦⟨n, H⟩⟧
  have he : j ⁻¹' T.regularAffineLocus = {H | H.IsOrdinary} := by
    ext H
    constructor
    · intro h i
      obtain ⟨p, hp, hl, hr⟩ := h i.val
      refine ⟨p, ?_, hl, ?_⟩
      · exact ((rawBoundaryTrajectory_phase_itinerary cfg D T).1 n H i).symm.trans hp
      · simpa only [affineDiscriminant, sub_neg_eq_add] using hr
    · intro h k
      by_cases hk : k ≤ n
      · let i : Fin (n + 1) := ⟨k, by omega⟩
        obtain ⟨p, hp, hl, hr⟩ := h i
        refine ⟨p, ?_, hl, ?_⟩
        · exact ((rawBoundaryTrajectory_phase_itinerary cfg D T).1 n H i).trans hp
        · simpa only [affineDiscriminant, sub_neg_eq_add] using hr
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ k by omega)
        let z := (boundaryHistoryScale D)^[l] (anchoredHistoryParameter H)
        have hs := (rawBoundaryTrajectory_iterate_stage_formula cfg D T).2.2.1
          n (l + 1) H
        have hz : (boundaryHistoryScale D)^[l + 1] (anchoredHistoryParameter H) =
            boundaryHistoryScale D z := by
          exact Function.iterate_succ_apply' _ _ _
        rw [show n + 1 + l = n + (l + 1) by omega]
        change ∃ p : ℂ × ℂ,
          T.phase (T.shift^[n + (l + 1)] (⟦⟨n, H⟩⟧ :
            DirectLimit (BoundaryAnchoredHistory D) T.transition)) = affineToCP2 p ∧ _
        rw [hs, hz]
        refine ⟨D.B.Φs ((D.B.μ : ℂ) * z.val),
          T.phase_formula 0 (anchoredHistoryZero (boundaryHistoryAnchor D)
            (boundaryHistoryScale D z)), ?_, ?_⟩
        · exact (boundaryAnchoredHistory_ordinary_append_horizontal_closure cfg D).1 z |>.1
        · simpa only [affineDiscriminant, sub_neg_eq_add] using
            ((boundaryAnchoredHistory_ordinary_append_horizontal_closure cfg D).1 z).2
  refine ⟨he, ?_, ?_⟩
  · rw [(T.stage_open n).isOpenMap.preimage_closure_eq_closure_preimage
      (T.stage_open n).continuous, he]
  · rw [(T.stage_open n).isOpenMap.preimage_frontier_eq_frontier_preimage
      (T.stage_open n).continuous, he]

