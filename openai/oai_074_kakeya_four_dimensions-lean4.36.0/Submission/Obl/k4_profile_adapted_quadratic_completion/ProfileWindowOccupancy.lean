/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04;
source: Submission/Obl/k4_profile_adapted_potential_completion/ProfileWindowOccupancy.lean. These are this session's original profile-window lemmas. -/

import Submission.Obl.k4_profile_adapted_quadratic_completion.ProfileWindows

/-!
# Occupancy in an original hidden fiber

The filled-window argument also applies to a large finite subset of its
bins.  This avoids requiring every bin of a geometric window to survive
all density cuts.  The cardinal lower bound records the missing fraction
as an exponent loss.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open MeasureTheory Set
open scoped ENNReal

noncomputable section

export Submission.Lib.K4OriginalFiberOccupancy
  (fiber_occupancy_density_lower fiber_typical_occupancy_bound
   original_typical_fiber_occupancy)

/-- A large populated part of a window obeys the same repaired length
bound, with the occupancy deficit included in `loss`. -/
theorem populated_window_length_bound {N d rho gain theta delta L s r eps loss card : ℝ}
    {f : ℝ → ℝ} (hN : 1 < N) (hd : d < 1) (hgain : 0 ≤ gain) (hL : 0 ≤ L)
    (htheta : theta ≤ (1 - d) * rho / 1000) (hdelta : delta ≤ theta * gain)
    (hprofile : ∀ q, 0 ≤ q → q ≤ L → |f q - f 0 - d * q| ≤ delta * L)
    (hs : 0 ≤ s) (hsL : s ≤ L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hcount : N ^ (r - s - loss) ≤ card)
    (hcard : card ≤ N ^ (f r - f s + 2 * eps)) :
    r - s ≤ rho * gain * L / 500 + (2 * eps + loss) / (1 - d) := by
  have hgap := (Real.rpow_le_rpow_left_iff hN).mp (hcount.trans hcard)
  have hfilled : r - s ≤ f r - f s + 2 * (eps + loss / 2) := by linarith
  have hbound := filled_window_length_with_repaired_tolerance hd hgain hL htheta hdelta
    hprofile hs hsL hr hrL hfilled
  convert hbound using 1
  ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
