import Submission.Obl.k4_scalar_marked_coefficient_smoothing.Interface

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

open MeasureTheory Set
open scoped ENNReal

theorem RawEstimates.mono {N K K' d s m S U c : ℝ} {angular : Bool}
    {μ : Measure (Traj × ℝ)} (hN : 0 ≤ N) (hc : 0 ≤ c) (hK : K ≤ K')
    (h : RawEstimates N K d s m S U c angular μ) :
    RawEstimates N K' d s m S U c angular μ := by
  rcases h with ⟨hpure, hjoint, B, hB, hBvol, hBsupp⟩
  refine ⟨?_, ?_, B, hB, ?_, hBsupp⟩
  · intro r hr hrs
    obtain ⟨g, hg, hmap, hden⟩ := hpure r hr hrs
    refine ⟨g, hg, hmap, ?_⟩
    filter_upwards [hden] with z hz
    apply hz.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
  · intro r u hr hrs hu huV
    obtain ⟨G, hG, hmap, hden, hang⟩ := hjoint r u hr hrs hu huV
    refine ⟨G, hG, hmap, ?_, ?_⟩
    · filter_upwards [hden] with z hz
      apply hz.trans
      apply ENNReal.ofReal_le_ofReal
      gcongr
    · intro hrs' hangular hup huU
      filter_upwards [hang hrs' hangular hup huU] with z hz
      apply hz.trans
      apply ENNReal.ofReal_le_ofReal
      gcongr
  · apply hBvol.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
