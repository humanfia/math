import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Combine the actual MK row floor and compact-census column budget. -/
theorem count_reference_of_census {count η K D volume share reference earlier : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D) (hshare : 0 < share) (href : 0 ≤ reference)
    (hfill : count*η ≤ K*D*volume) (hcensus : (share*reference)*volume ≤ 2*earlier) :
    count*reference ≤ (2*K*D/(share*η))*earlier := by
  have h1 := mul_le_mul_of_nonneg_right hfill (mul_nonneg hshare.le href)
  have h2 := mul_le_mul_of_nonneg_left hcensus (mul_nonneg hK hD)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hshare hη)).mpr
  calc
    (count*reference)*(share*η) = (count*η)*(share*reference) := by ring
    _ ≤ (K*D*volume)*(share*reference) := h1
    _ = (K*D)*((share*reference)*volume) := by ring
    _ ≤ (K*D)*(2*earlier) := h2
    _ = (2*K*D*earlier) := by ring

end Submission.Obl.k4_profile_adapted_degree_reduction
