import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Immersion

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.ImmersedCharts.locally_injective, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/ImmersionCompact.lean:12-15, lib 73afa41051ce.
theorem ImmersedCharts.locally_injective (hd : ImmersedCharts q ρ d) (z : Disk) :
    ∃ U : Set Disk, IsOpen U ∧ z ∈ U ∧ InjOn d U := by
  obtain ⟨U, _, _, hU, hzU, hi, _⟩ := hd z
  exact ⟨U, hU, hzU, hi⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.ImmersedCharts.isClosed_collisionPairs, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/ImmersionCompact.lean:17-35, lib 73afa41051ce.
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
--   Submission.Obl.hs_double_cover_embedded_disk_descent.ImmersedCharts.isCompact_collisionPairs, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/ImmersionCompact.lean:37-38, lib 73afa41051ce.
theorem ImmersedCharts.isCompact_collisionPairs (hd : ImmersedCharts q ρ d) :
    IsCompact (collisionPairs id d) := hd.isClosed_collisionPairs.isCompact

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

end
