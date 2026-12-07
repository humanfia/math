import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FinitePairSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.GenericSelection
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairEndpoint
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairNeighborhood
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairSard

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_good_normalCrossings, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Main.lean:14-24, lib 73afa41051ce.
theorem exists_good_normalCrossings {requireEssential : Bool} (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) (hd : GoodImmersion q ρ d requireEssential) :
    ∃ e : C(Disk, Y), GoodImmersion q ρ e requireEssential ∧ NormalCrossings q ρ e := by
  obtain ⟨S⟩ := exists_finiteNormalSystem hd hq hρ.continuous
  obtain ⟨Q⟩ := exists_finitePairSystem S hd hq hρ hreg
  obtain ⟨a, e, hraw, he, ha, hcover⟩ := exists_generic_good S Q hd hq hρ.continuous
  refine ⟨e, he, ?_⟩
  intro z w hne heq
  obtain ⟨i, hi⟩ := hcover z w hne heq
  exact (Q.patch i).crossingAt (Q.collision i) hq hρ hreg hd he hraw
    (ha i).1 (ha i).2 hi hne heq

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
