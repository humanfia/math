import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ScalarGain

/-! A finite profile gain and a paid logarithmic error give a power gain. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

/-- A scalar gain on a horizon at most three blocks before the source
horizon survives a global logarithmic error. Only the explicit positive
coefficient depends on the original block length. -/
theorem power_bound_of_profile_gain_and_log_error
    {N n H : ℕ} {ρ M L t g E Cost : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hL : 0 < L) (hE : 0 ≤ E)
    (hb : 0 ≤ t + g - E) (hscale : mesh N n ≤ ρ) (hnH : n ≤ H + 3)
    (hgain : (t + g) * ((N : ℝ) * Real.log 2) * H ≤ Cost)
    (hcount : Real.log M + Cost - E * Real.log (1 / ρ) ≤ Real.log L) :
    Real.exp (-3 * (t + g) * ((N : ℝ) * Real.log 2)) *
      ρ ^ (-(t + g - E)) * M ≤ L := by
  have hNlog : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
  have hlogρ := Real.log_le_log (mesh_pos N n) hscale
  rw [log_mesh] at hlogρ
  have hdepth := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ H + 3 by exact_mod_cast hnH) hNlog
  have hprec : Real.log (1 / ρ) ≤ ((N : ℝ) * Real.log 2) * (H + 3) := by
    simp only [one_div, Real.log_inv]
    nlinarith only [hlogρ, hdepth]
  have herror := mul_le_mul_of_nonneg_left hprec hE
  have hlog : Real.log M + (t + g - E) * ((N : ℝ) * Real.log 2) * H -
      3 * E * ((N : ℝ) * Real.log 2) ≤ Real.log L := by
    nlinarith only [hgain, hcount, herror]
  have hh := power_bound_of_reserved_log hρ hM hL hb hscale hnH hlog
  have heq : -(3 * E * ((N : ℝ) * Real.log 2)) -
      3 * (t + g - E) * ((N : ℝ) * Real.log 2) =
      -3 * (t + g) * ((N : ℝ) * Real.log 2) := by ring
  simpa only [heq] using hh

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
