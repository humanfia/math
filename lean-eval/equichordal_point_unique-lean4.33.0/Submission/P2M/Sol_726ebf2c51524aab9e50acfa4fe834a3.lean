import Submission.P2M.Context_7e95266d2ca24d948c1a62afa7d1749a
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnchoredHistories
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Compactness.Compact
                                                                     
                                             
                                           

open Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution (r μ : ℝ) (hr : 0 < r) (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    let s := complexDiskScale r μ ⟨hμ.1.le, hμ.2.le⟩
    IsOpenEmbedding s ∧
      range s = {z : ball (0 : ℂ) r | ‖z.val‖ < μ * r} ∧
      IsCompact (closure (range s)) := by
  let s := complexDiskScale r μ ⟨hμ.1.le, hμ.2.le⟩
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.1.ne'
  have hnμ : ‖(μ : ℂ)‖ = μ := by simp [abs_of_pos hμ.1]
  have hemb : IsOpenEmbedding s := by
    apply IsOpenEmbedding.of_comp s isOpen_ball.isOpenEmbedding_subtypeVal
    exact (Homeomorph.mulLeft₀ (μ : ℂ) hμne).isOpenEmbedding.comp
      isOpen_ball.isOpenEmbedding_subtypeVal
  have hrange : range s = {z : ball (0 : ℂ) r | ‖z.val‖ < μ * r} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      change ‖(μ : ℂ) * w.val‖ < μ * r
      rw [norm_mul, hnμ]
      exact mul_lt_mul_of_pos_left
        (by simpa only [mem_ball, dist_zero_right] using w.property) hμ.1
    · intro hz
      change ‖z.val‖ < μ * r at hz
      have hw : z.val / (μ : ℂ) ∈ ball (0 : ℂ) r := by
        simp only [mem_ball, dist_zero_right, norm_div, hnμ]
        exact (div_lt_iff₀ hμ.1).mpr (by simpa only [mul_comm] using hz)
      refine ⟨⟨z.val / (μ : ℂ), hw⟩, Subtype.ext ?_⟩
      change (μ : ℂ) * (z.val / (μ : ℂ)) = z.val
      exact mul_div_cancel₀ _ hμne
  have hsmall : μ * r < r := mul_lt_of_lt_one_left hr hμ.2
  have hcompact : IsCompact
      ((Subtype.val : ball (0 : ℂ) r → ℂ) ⁻¹' closedBall 0 (μ * r)) := by
    apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (isCompact_closedBall _ _)
    intro z hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    simpa only [mem_ball, dist_zero_right] using
      (show ‖z‖ ≤ μ * r by simpa using hz).trans_lt hsmall
  refine ⟨hemb, hrange, hcompact.of_isClosed_subset isClosed_closure ?_⟩
  apply closure_minimal
  · rw [hrange]
    intro z hz
    change ‖z.val‖ < μ * r at hz
    simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hz.le
  · exact isClosed_closedBall.preimage continuous_subtype_val

