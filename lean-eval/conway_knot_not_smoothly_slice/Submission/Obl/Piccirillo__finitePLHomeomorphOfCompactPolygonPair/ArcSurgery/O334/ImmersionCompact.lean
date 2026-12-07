
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ImmersedCharts.locally_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ImmersionCompact.lean:15-18, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ImmersionCompact.lean (namespace renamed).
theorem ImmersedCharts.locally_injective (hd : ImmersedCharts q ρ d) (z : Disk) :
    ∃ U : Set Disk, IsOpen U ∧ z ∈ U ∧ InjOn d U := by
  obtain ⟨U, _, _, hU, hzU, hi, _⟩ := hd z
  exact ⟨U, hU, hzU, hi⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ImmersedCharts.isClosed_collisionPairs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ImmersionCompact.lean:20-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ImmersionCompact.lean (namespace renamed).
/-- Local injectivity removes the diagonal as a possible limit of distinct double points. -/
theorem ImmersedCharts.isClosed_collisionPairs (hd : ImmersedCharts q ρ d) :
    IsClosed (collisionPairs id d) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro zw hzw
  by_cases hne : d zw.1 ≠ d zw.2
  · have hO : IsOpen {zw : Disk × Disk | d zw.1 ≠ d zw.2} :=
      (isClosed_eq (d.continuous.comp continuous_fst)
        (d.continuous.comp continuous_snd)).isOpen_compl
    exact Filter.mem_of_superset (hO.mem_nhds hne) (fun p hp h => hp h.2)
  · have heq : zw.1 = zw.2 := by
      by_contra h
      exact hzw ⟨h, not_not.mp hne⟩
    obtain ⟨U, hU, hzU, hi⟩ := hd.locally_injective zw.1
    apply Filter.mem_of_superset ((hU.prod hU).mem_nhds
      (show zw ∈ U ×ˢ U from ⟨hzU, heq ▸ hzU⟩))
    intro p hp h
    exact h.1 (hi hp.1 hp.2 h.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ImmersedCharts.isCompact_collisionPairs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/ImmersionCompact.lean:40-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/ImmersionCompact.lean (namespace renamed).
theorem ImmersedCharts.isCompact_collisionPairs (hd : ImmersedCharts q ρ d) :
    IsCompact (collisionPairs id d) := hd.isClosed_collisionPairs.isCompact

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
