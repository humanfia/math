-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/BoundedFrequency.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.RootPacking
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Interface

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- The centered packing bound, in radius and separation units. -/
theorem colored_population_count_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (J : ℕ) (col : ι → Fin J) (V X : ι → E2)
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      q ≤ ‖V i - V j‖ ∨ q ≤ ‖X i - X j‖)
    (hbound : ∀ i ∈ s, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R) :
    (s.card : ℝ) ≤ (J : ℝ) * (8 * (R / q) + 2) ^ 4 := by
  exact colored_phase_space_count s V X col hq (div_nonneg hR hq.le) hsep 0 0
    (fun i hi => by simpa only [sub_zero, div_mul_cancel₀ _ hq.ne'] using (hbound i hi).1)
    (fun i hi => by simpa only [sub_zero, div_mul_cancel₀ _ hq.ne'] using (hbound i hi).2)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
