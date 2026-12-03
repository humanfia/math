/-
Adapted from: here:o080
Written by session x0291 from the supplied finite rate statement and Mathlib.
-/

import Mathlib

namespace Submission.Lib.BR3DepthProfiles

open MeasureTheory Set

/-- A monotone profile above a line with the same terminal value cannot
have derivative at least the line's slope unless it is that line everywhere. -/
theorem monotone_profile_rigidity {g : ℝ → ℝ} {s : ℝ}
    (hg : MonotoneOn g (Icc 0 1)) (hend : g 1 = s)
    (hlower : ∀ u ∈ Icc (0 : ℝ) 1, s * u ≤ g u)
    (hderiv : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), s ≤ deriv g u) :
    ∀ u ∈ Icc (0 : ℝ) 1, g u = s * u := by
  intro u hu
  have hsub : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 le_rfl
  have hmono : MonotoneOn g (uIcc u 1) := by
    rw [uIcc_of_le hu.2]
    exact hg.mono hsub
  have hgu : g u ≤ g 1 := hg hu (by norm_num) hu.2
  have hup := hmono.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr hgu)] at hup
  have hlo := intervalIntegral.integral_mono_ae_restrict hu.2
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => s) volume u 1)
    hmono.intervalIntegrable_deriv (ae_restrict_of_ae_restrict_of_subset hsub hderiv)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
  have hupp := hup.2
  rw [hend] at hupp
  have hl := hlower u hu
  nlinarith

/-- This version retains the possible singular increase of the aspect
profile: only `e(u)+u`, rather than `e`, is assumed monotone. -/
theorem matched_aspect_rigidity {e : ℝ → ℝ} {m : ℝ}
    (hmono : MonotoneOn (fun u => e u + u) (Icc 0 1)) (hend : e 1 = m)
    (hlower : ∀ u ∈ Icc (0 : ℝ) 1, m * u ≤ e u)
    (hderiv : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      DifferentiableAt ℝ e u ∧ m ≤ deriv e u) :
    ∀ u ∈ Icc (0 : ℝ) 1, e u = m * u := by
  have hlin := monotone_profile_rigidity (s := m + 1) hmono
    (by simpa using congrArg (fun x : ℝ => x + 1) hend)
    (fun u hu => by nlinarith [hlower u hu])
    (by
      filter_upwards [hderiv] with u hu
      have hd : HasDerivAt (fun v => e v + v) (deriv e u + 1) u :=
        hu.1.hasDerivAt.add (hasDerivAt_id u)
      rw [hd.deriv]
      linarith [hu.2])
  intro u hu
  have h := hlin u hu
  nlinarith

end Submission.Lib.BR3DepthProfiles
