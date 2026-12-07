import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.collisionPairs, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Collisions.lean:12-13, lib 73afa41051ce.
def collisionPairs (d : C(Disk, Y)) : Set (Disk × Disk) :=
  {p | p.1 ≠ p.2 ∧ d p.1 = d p.2}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.isClosed_collisionPairs, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Collisions.lean:15-29, lib 73afa41051ce.
theorem isClosed_collisionPairs {d : C(Disk, Y)}
    (hloc : ∀ z : Disk, ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn d U) :
    IsClosed (collisionPairs d) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  by_cases hneq : d p.1 ≠ d p.2
  · have hn : {v : Disk × Disk | d v.1 ≠ d v.2} ∈ 𝓝 p :=
      (isClosed_eq (d.continuous.comp continuous_fst) (d.continuous.comp continuous_snd)).isOpen_compl.mem_nhds hneq
    exact Filter.mem_of_superset hn (fun v hv hcol => hv hcol.2)
  · have hpeq : p.1 = p.2 := by
      by_contra hne
      exact hp ⟨hne, not_not.mp hneq⟩
    obtain ⟨U, hU, hpU, hiU⟩ := hloc p.1
    have hn : U ×ˢ U ∈ 𝓝 p := (hU.prod hU).mem_nhds ⟨hpU, hpeq ▸ hpU⟩
    exact Filter.mem_of_superset hn (fun v hv hcol => hcol.1 (hiU hv.1 hv.2 hcol.2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.isCompact_collisionPairs, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Collisions.lean:31-36, lib 73afa41051ce.
theorem isCompact_collisionPairs {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hd : ImmersedCharts q ρ d) : IsCompact (collisionPairs d) := by
  apply (isClosed_collisionPairs ?_).isCompact
  intro z
  obtain ⟨C⟩ := hd.nonempty_chart z
  exact ⟨C.U, C.open_U, C.mem_U, C.inj_d⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
