
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O154.NonzeroSign
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.HalfDisk

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
open Set Metric
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutHeight, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:16-17, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
/-- Signed transverse coordinate to a straightened crosscut. -/
def cutHeight (e : Disk ≃ₜ Disk) (z : Disk) : ℝ := (e.symm z : ℂ).im

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_cutHeight, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:19-20, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem continuous_cutHeight (e : Disk ≃ₜ Disk) : Continuous (cutHeight e) :=
  Complex.continuous_im.comp (continuous_subtype_val.comp e.symm.continuous)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutSide, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:22-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
/-- The two relatively open sides of a crosscut. -/
def cutSide (e : Disk ≃ₜ Disk) (b : Bool) : Set Disk :=
  {z | if b then 0 < cutHeight e z else cutHeight e z < 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutLocus, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:26-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
/-- The entire crosscut, including its two endpoints. -/
def cutLocus (e : Disk ≃ₜ Disk) : Set Disk := {z | cutHeight e z = 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutLocus_nonempty, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:29-30, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem cutLocus_nonempty (e : Disk ≃ₜ Disk) : (cutLocus e).Nonempty :=
  ⟨e ⟨0, by simp⟩, by simp [cutLocus, cutHeight]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutLocus_eq_image, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:32-40, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem cutLocus_eq_image (e : Disk ≃ₜ Disk) :
    cutLocus e = e '' range realDiameter := by
  ext z
  constructor
  · intro hz
    exact ⟨e.symm z, (mem_range_realDiameter_iff _).mpr hz, e.apply_symm_apply z⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [cutLocus, mem_ofPred_eq, cutHeight, e.symm_apply_apply] using
      (mem_range_realDiameter_iff w).mp hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.cutLocus_preconnected, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:42-44, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem cutLocus_preconnected (e : Disk ≃ₜ Disk) : IsPreconnected (cutLocus e) := by
  rw [cutLocus_eq_image]
  exact (isPreconnected_range realDiameter.continuous).image e e.continuous.continuousOn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.disjoint_cutSides, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:46-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem disjoint_cutSides (e : Disk ≃ₜ Disk) (b : Bool) :
    Disjoint (cutSide e b) (cutSide e (!b)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  cases b <;> simp only [cutSide, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, mem_ofPred_eq] at hz hz' <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.disjoint_cutSide_locus, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:53-59, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem disjoint_cutSide_locus (e : Disk ≃ₜ Disk) (b : Bool) :
    Disjoint (cutSide e b) (cutLocus e) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  change cutHeight e z = 0 at hz'
  cases b <;> simp only [cutSide, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, hz',
    lt_self_iff_false] at hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.preconnected_compl_cutSide, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:61-89, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
theorem preconnected_compl_cutSide (e : Disk ≃ₜ Disk) (b : Bool) :
    IsPreconnected (cutSide e b)ᶜ := by
  let : PreconnectedSpace Disk := Subtype.preconnectedSpace
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  cases b
  · have heq : (cutSide e false)ᶜ = e '' range upperDisk := by
      ext z
      rw [range_upperDisk]
      constructor
      · intro hz
        change ¬ (e.symm z : ℂ).im < 0 at hz
        exact ⟨e.symm z, le_of_not_gt hz, e.apply_symm_apply z⟩
      · rintro ⟨w, hw, rfl⟩
        change ¬ (e.symm (e w) : ℂ).im < 0
        simpa only [e.symm_apply_apply] using not_lt_of_ge hw
    rw [heq]
    exact (isPreconnected_range upperDisk.continuous).image e e.continuous.continuousOn
  · have heq : (cutSide e true)ᶜ = e '' range lowerDisk := by
      ext z
      rw [range_lowerDisk]
      constructor
      · intro hz
        change ¬ 0 < (e.symm z : ℂ).im at hz
        exact ⟨e.symm z, le_of_not_gt hz, e.apply_symm_apply z⟩
      · rintro ⟨w, hw, rfl⟩
        change ¬ 0 < (e.symm (e w) : ℂ).im
        simpa only [e.symm_apply_apply] using not_lt_of_ge hw
    rw [heq]
    exact (isPreconnected_range lowerDisk.continuous).image e e.continuous.continuousOn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_cutSide_of_preconnected, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:91-101, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
/-- A connected set disjoint from a crosscut lies entirely on one of its sides. -/
theorem exists_cutSide_of_preconnected (e : Disk ≃ₜ Disk) {A : Set Disk}
    (hA : IsPreconnected A) (hdis : Disjoint A (cutLocus e)) :
    ∃ b : Bool, A ⊆ cutSide e b := by
  have hne : ∀ z ∈ A, cutHeight e z ≠ 0 := by
    intro z hz heq
    exact Set.disjoint_left.mp hdis hz heq
  obtain hp | hn := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_crossing_empty_bigon.nonzero_sign_of_preconnected
    hA (continuous_cutHeight e).continuousOn hne
  · exact ⟨true, hp⟩
  · exact ⟨false, hn⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_nested_cutSide, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CutSides.lean:103-113, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CutSides.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CutSides.lean.
/-- A crosscut lying on one side of another has a side nested inside that side. -/
theorem exists_nested_cutSide (e f : Disk ≃ₜ Disk) (b : Bool)
    (hf : cutLocus f ⊆ cutSide e b) :
    ∃ c : Bool, cutSide f c ⊆ cutSide e b := by
  have hdis : Disjoint (cutSide e b)ᶜ (cutLocus f) := by
    exact Set.disjoint_left.mpr (fun _ hz hw => hz (hf hw))
  obtain ⟨c, hc⟩ := exists_cutSide_of_preconnected f (preconnected_compl_cutSide e b) hdis
  refine ⟨!c, ?_⟩
  intro z hz
  by_contra hn
  exact Set.disjoint_left.mp (disjoint_cutSides f c) (hc hn) hz

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
