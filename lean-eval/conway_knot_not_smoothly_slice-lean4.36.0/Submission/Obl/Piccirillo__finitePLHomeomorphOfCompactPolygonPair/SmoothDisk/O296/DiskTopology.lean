import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O296.Certificate

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_separator_core_disk_innermost_ball
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_innermost_ball.disk_open_image_properties, obligation o296, Submission/Obl/hs_separator_core_disk_innermost_ball/DiskTopology.lean:7-32, lib 73afa41051ce.
/-- The strict interior of a parametrized disk is connected and dense in its range. -/
theorem disk_open_image_properties {X : Type*} [TopologicalSpace X] (d : C(Disk, X)) :
    IsPreconnected (d '' {z : Disk | ‖(z : ℂ)‖ < 1}) ∧
      range d ⊆ closure (d '' {z : Disk | ‖(z : ℂ)‖ < 1}) := by
  let I : Set Disk := {z | ‖(z : ℂ)‖ < 1}
  have hi : Subtype.val '' I = Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.mpr hw
    · intro hz
      exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.mp hz, rfl⟩
  have hc : IsPreconnected I := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hi]
    exact isPreconnected_ball
  have hdense : closure I = univ := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hi,
      closure_ball (0 : ℂ) one_ne_zero]
    ext z
    simp only [mem_preimage, mem_univ, iff_true]
    exact z.property
  refine ⟨hc.image d d.continuous.continuousOn, ?_⟩
  rintro _ ⟨z, rfl⟩
  apply image_closure_subset_closure_image d.continuous
  exact ⟨z, hdense ▸ mem_univ z, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_innermost_ball.disk_interior_dense, obligation o296, Submission/Obl/hs_separator_core_disk_innermost_ball/DiskTopology.lean:34-38, lib 73afa41051ce.
theorem disk_interior_dense : closure {z : Disk | ‖(z : ℂ)‖ < 1} = univ := by
  apply eq_univ_of_forall
  intro z
  have h := (disk_open_image_properties (ContinuousMap.id Disk)).2 (mem_range_self z)
  simpa using h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_separator_core_disk_innermost_ball
end

end
