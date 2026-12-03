import Submission.Lib.BR3Incidence

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib,
commit 537c091, Submission/Lib/BR3Sampling/Mass.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Submission.Lib.BR3Incidence

/-- A scalar lower mass bound converts a reserved absolute counting coefficient
into a coefficient normalized by that mass. -/
theorem power_coeff_le {ρ d η h κ A B L : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hreserve : A * B * ρ ^ (κ - η - h) ≤ 1)
    (hL : ρ ^ (η - d) / B ≤ L) :
    A * ρ ^ (-d - h) ≤ ρ ^ (-κ) * L := by
  have hid : ρ ^ (κ - η - h) * ρ ^ (η - d - κ) = ρ ^ (-d - h) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  calc
    A * ρ ^ (-d - h) = (A * B * ρ ^ (κ - η - h)) * (ρ ^ (η - d - κ) / B) := by
      rw [← hid]
      field_simp [hB.ne']
    _ ≤ 1 * (ρ ^ (η - d - κ) / B) := mul_le_mul_of_nonneg_right hreserve (by positivity)
    _ = ρ ^ (-κ) * (ρ ^ (η - d) / B) := by
      rw [one_mul, show η - d - κ = -κ + (η - d) by ring, Real.rpow_add hρ]
      ring
    _ ≤ ρ ^ (-κ) * L := mul_le_mul_of_nonneg_left hL (by positivity)

/-- Absolute ball counts become normalized Frostman counts after a scalar mass
lower bound and a small power reserve. -/
theorem nonconcentrated_of_absolute {E : Type*} [PseudoMetricSpace E]
    {Q : Finset E} {ρ d η h κ A B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hreserve : A * B * ρ ^ (κ - η - h) ≤ 1)
    (hmass : ρ ^ (η - d) / B ≤ (Q.card : ℝ))
    (habs : ∀ (z : E) (r : ℝ), ρ ≤ r →
      ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * ρ ^ (-d - h) * r ^ d) :
    Nonconcentrated ρ d (ρ ^ (-κ)) Q := by
  classical
  intro z r hr hr1
  have hrpos : 0 < r := hρ.trans_le hr
  calc
    _ ≤ (A * ρ ^ (-d - h)) * r ^ d := habs z r hr
    _ ≤ (ρ ^ (-κ) * Q.card) * r ^ d :=
      mul_le_mul_of_nonneg_right (power_coeff_le hρ hB hreserve hmass) (by positivity)
    _ = _ := by ring

end Submission.Obl.br3_eps_global_normalization.Sampling
