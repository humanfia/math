import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothFamily

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type*} [TopologicalSpace Y] {q : Y → E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.coordinateFamily, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamilyCoordinates.lean:15-16, lib 73afa41051ce.
def coordinateFamily (H : A → Y → Y) (hq : IsLocalHomeomorph q) (y : Y) (p : A × E) : E :=
  q (H p.1 (hq.localInverseAt y p.2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiffOn_coordinateFamily, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamilyCoordinates.lean:18-29, lib 73afa41051ce.
lemma contDiffOn_coordinateFamily {H : A → Y → Y} (hH : SmoothFamilyOver q H)
    (hq : IsLocalHomeomorph q) (y : Y) :
    ContDiffOn ℝ ∞ (coordinateFamily H hq y) (univ ×ˢ (hq.localInverseAt y).source) := by
  intro p hp
  have hgc : ContinuousAt (fun v : A × E => hq.localInverseAt y v.2) p :=
    ((hq.localInverseAt y).continuousAt hp.2).comp continuous_snd.continuousAt
  have hg : ContDiffAt ℝ ∞ (fun v : A × E => q (hq.localInverseAt y v.2)) p := by
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((hq.localInverseAt y).open_source.mem_nhds hp.2)] with v hv
    exact hq.apply_localInverseAt_of_mem hv
  exact (hH.contDiffAt_comp contDiffAt_fst hgc hg).contDiffWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.coordinateFamily_zero, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SmoothFamilyCoordinates.lean:38-43, lib 73afa41051ce.
lemma coordinateFamily_zero {H : A → Y → Y} (h0 : ∀ y, H 0 y = y)
    (hq : IsLocalHomeomorph q) (y : Y) {x : E} (hx : x ∈ (hq.localInverseAt y).source) :
    coordinateFamily H hq y (0, x) = x := by
  unfold coordinateFamily
  rw [h0]
  exact hq.apply_localInverseAt_of_mem hx

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
