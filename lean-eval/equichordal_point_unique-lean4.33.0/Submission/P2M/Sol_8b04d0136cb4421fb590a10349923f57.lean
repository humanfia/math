import Submission.P2M.Context_b3e5a643b0fc4fb2887802b5f78382ff
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_countable_full_ordinary_model
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Mathlib.Data.Set.Countable
                                                                                              
                                                                     
                                                               
                                 

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (N : ℕ) (κ : ℂ) (hκ : κ ≠ 0)
    (hunc : ¬ {z : ℂ | ‖z‖ < D.r ∧ ‖κ / z‖ < D.r ∧
      ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
        H.val 0 = affineToCP2 (-boundaryFanPhase D [] z) ∧
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D [] (κ / z))}.Countable) :
    ¬ {z : ℂ | ∃ (hz : z ∈ ball (0 : ℂ) D.r) (ht : κ / z ∈ ball (0 : ℂ) D.r),
      (⟨z, hz⟩, ⟨κ / z, ht⟩) ∈ boundaryHorizontalEndpointMatches D N}.Countable := by
  classical
  obtain ⟨A, E, hE, _, hordinary⟩ := boundaryAnchoredHistory_countable_full_ordinary_model cfg D N
  let F : Set ℂ := (fun z : ℂ => κ / z) ⁻¹' (Subtype.val '' E)
  have hinj : Injective (fun z : ℂ => κ / z) := by
    intro z w h
    apply inv_injective
    exact mul_left_cancel₀ hκ (by simpa only [div_eq_mul_inv] using h)
  have hF : F.Countable := (hE.image Subtype.val).preimage hinj
  let S : Set ℂ := {z | ‖z‖ < D.r ∧ ‖κ / z‖ < D.r ∧
    ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
      H.val 0 = affineToCP2 (-boundaryFanPhase D [] z) ∧
      H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D [] (κ / z))}
  intro hcount
  apply hunc
  apply Countable.of_sdiff (t := F) ?_ hF
  apply hcount.mono
  intro z hz
  obtain ⟨⟨hz0, hzt, H, hH0, hHt⟩, hzF⟩ := hz
  have hzb : z ∈ ball (0 : ℂ) D.r := by simpa only [mem_ball, dist_zero_right] using hz0
  have htb : κ / z ∈ ball (0 : ℂ) D.r := by simpa only [mem_ball, dist_zero_right] using hzt
  have hphase (w : ℂ) (hw : w ∈ ball (0 : ℂ) D.r) :
      boundaryFanPhase D [] w = D.B.Φs w := D.seed_phase w hw
  let K : BoundaryAnchoredHistory D N :=
    ⟨(⟨κ / z, htb⟩, H), by simpa only [boundaryHistoryAnchor, hphase _ htb] using hHt⟩
  have hKE : anchoredHistoryParameter K ∉ E := by
    intro he
    apply hzF
    exact ⟨⟨κ / z, htb⟩, he, rfl⟩
  have hKo := (hordinary K hKE).2
  refine ⟨hzb, htb, K, subset_closure hKo, rfl, ?_⟩
  simpa only [anchoredHistoryPhase, K, hphase _ hzb] using hH0

