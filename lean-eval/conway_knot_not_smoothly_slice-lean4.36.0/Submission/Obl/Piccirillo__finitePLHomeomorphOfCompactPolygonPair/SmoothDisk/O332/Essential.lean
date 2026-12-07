import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O044.DiskExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.Boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Essential.lean:11-11, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o308/x0564, hs_double_cover_embedded_disk_descent/Essential.lean.
abbrev Boundary := ↥(sphere (0 : ℂ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.boundaryInclusion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Essential.lean:13-14, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o308/x0564, hs_double_cover_embedded_disk_descent/Essential.lean.
noncomputable def boundaryInclusion : C(Boundary, Disk) :=
  ContinuousMap.inclusion sphere_subset_closedBall

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Metric
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.boundaryMap, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Essential.lean:19-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o308/x0564, hs_double_cover_embedded_disk_descent/Essential.lean.
/-- The boundary, as a map to the regular level surface. -/
noncomputable def boundaryMap (hq : Continuous q)
    (hz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0) :
    C(Boundary, {x : E | ρ x = 0}) where
  toFun z := ⟨q (d (boundaryInclusion z)), hz _ (mem_sphere_zero_iff_norm.mp z.property)⟩
  continuous_toFun := (hq.comp (d.continuous.comp boundaryInclusion.continuous)).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.essential_iff_not_nullhomotopic, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Essential.lean:26-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o308/x0564, hs_double_cover_embedded_disk_descent/Essential.lean.
/-- The exact non-extension clause is equivalent to non-nullhomotopy of the boundary. -/
theorem essential_iff_not_nullhomotopic (hq : Continuous q)
    (hz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0) :
    Essential q ρ d ↔ ¬ (boundaryMap hq hz).Nullhomotopic := by
  apply not_congr
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ⟨0, by simp⟩, ?_⟩
    apply ContinuousMap.Homotopic.symm
    apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_disk_extension
      (boundaryMap hq hz) c
    intro z
    apply Subtype.ext
    exact hc _ (mem_sphere_zero_iff_norm.mp z.property)
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, _⟩ :=
      Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_pi1_endomorphism_map.exists_disk_extension_of_nullhomotopic
        (⟨1, by simp⟩ : Boundary) (boundaryMap hq hz) y hy.symm
    refine ⟨c, ?_⟩
    intro z hzn
    exact congrArg Subtype.val (hc ⟨z, mem_sphere_zero_iff_norm.mpr hzn⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.essential_iff_of_boundary_homotopic, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Essential.lean:48-61, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o308/x0564, hs_double_cover_embedded_disk_descent/Essential.lean.
/-- A free homotopy of the boundary in the level surface preserves essentiality. -/
theorem essential_iff_of_boundary_homotopic {q' : Y → E} {e : C(Disk, Y)}
    (hq : Continuous q) (hq' : Continuous q')
    (hdz : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0)
    (hez : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q' (e z)) = 0)
    (H : (boundaryMap hq hdz).Homotopic (boundaryMap hq' hez)) :
    Essential q ρ d ↔ Essential q' ρ e := by
  rw [essential_iff_not_nullhomotopic hq hdz, essential_iff_not_nullhomotopic hq' hez]
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, H.symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, H.trans hy⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.essential_iff_of_homotopy, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Essential.lean:63-82, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o308/x0564, hs_double_cover_embedded_disk_descent/Essential.lean.
/-- A homotopy whose boundary stays on the level preserves the exact
nonextension clause of the frozen statement. -/
theorem essential_iff_of_homotopy (hq : Continuous q) {e : C(Disk, Y)}
    (H : d.Homotopy e)
    (hH : ∀ (t : unitInterval) (z : Disk), ‖(z : ℂ)‖ = 1 → ρ (q (H (t, z))) = 0) :
    Essential q ρ d ↔ Essential q ρ e := by
  have hd0 : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (d z)) = 0 := by
    intro z hz
    simpa using hH 0 z hz
  have he0 : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (e z)) = 0 := by
    intro z hz
    simpa using hH 1 z hz
  let B : (boundaryMap hq hd0).Homotopy (boundaryMap hq he0) := {
    toFun := fun p => ⟨q (H (p.1, boundaryInclusion p.2)),
      hH p.1 _ (mem_sphere_zero_iff_norm.mp p.2.property)⟩
    continuous_toFun := (hq.comp (H.continuous.comp
      (continuous_fst.prodMk (boundaryInclusion.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (congrArg q (H.map_zero_left (boundaryInclusion z)))
    map_one_left := fun z => Subtype.ext (congrArg q (H.map_one_left (boundaryInclusion z))) }
  exact essential_iff_of_boundary_homotopic hq hq hd0 he0 ⟨B⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

end
