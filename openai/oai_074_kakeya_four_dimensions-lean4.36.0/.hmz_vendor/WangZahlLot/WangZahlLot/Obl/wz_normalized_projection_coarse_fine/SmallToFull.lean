import WangZahlLot.Obl.wz_normalized_projection_coarse_fine.LargeComparison
import WangZahlLot.Obl.wz_normalized_projection_coarse_fine.SmallImprovement

namespace WangZahlLot.Obl.wz_normalized_projection_coarse_fine

/-- The full frozen comparison interface reduces to comparisons with exponent below `1/100`. -/
theorem full_comparison_of_small_comparisons
    (hsmall : ∀ θ : ℝ, 0 < θ → θ < 1 / 100 → ComparisonAt θ) :
    WangZahlLot.Obl.wz_normalized_projection_iteration.CoarseFine :=
  cf_of_b (projection_estimate_of_small_comparisons hsmall)

end WangZahlLot.Obl.wz_normalized_projection_coarse_fine
