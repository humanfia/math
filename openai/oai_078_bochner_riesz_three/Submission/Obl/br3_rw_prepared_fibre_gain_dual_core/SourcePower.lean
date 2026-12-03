/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SourcePower.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Mathlib

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

/-- Compare a genuine local incidence lower bound with the original source
population cap. The relative-scale gain pays exactly the two source losses. -/
theorem source_power_le {ρ R h c M P U t v b α κ : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hh : 0 < h) (hc : 0 < c) (hP : 0 < P)
    (ht : 0 ≤ t) (hgap : 0 ≤ b - t - α)
    (hscale : R * h ≤ ρ) (hwindow : R ≤ ρ ^ κ)
    (hM : ρ ^ (t + v) * P ≤ M)
    (hlower : c * R ^ (-b + α) * M ≤ U)
    (hupper : U ≤ ρ ^ (-v) * h ^ t * P) :
    c ≤ ρ ^ (κ * (b - t - α) - 2 * v) := by
  have hproduct : (c * R ^ (-b + α) * ρ ^ (t + v)) * P ≤
      (ρ ^ (-v) * h ^ t) * P := by
    calc
      _ = (c * R ^ (-b + α)) * (ρ ^ (t + v) * P) := by ring
      _ ≤ (c * R ^ (-b + α)) * M :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ _ := hlower.trans hupper
  have hbasic : c * R ^ (-b + α) * ρ ^ (t + v) ≤ ρ ^ (-v) * h ^ t :=
    (mul_le_mul_iff_of_pos_right hP).mp hproduct
  have hlog := Real.log_le_log (by positivity : 0 < c * R ^ (-b + α) * ρ ^ (t + v))
    hbasic
  rw [Real.log_mul (mul_pos hc (Real.rpow_pos_of_pos hR _)).ne'
      (Real.rpow_pos_of_pos hρ _).ne',
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hR _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hρ _).ne' (Real.rpow_pos_of_pos hh _).ne'] at hlog
  simp only [Real.log_rpow hR, Real.log_rpow hρ, Real.log_rpow hh] at hlog
  have hlogscale := Real.log_le_log (mul_pos hR hh) hscale
  rw [Real.log_mul hR.ne' hh.ne'] at hlogscale
  have htlog := mul_le_mul_of_nonneg_left hlogscale ht
  have hlogwindow := Real.log_le_log hR hwindow
  rw [Real.log_rpow hρ] at hlogwindow
  have hgaplog := mul_le_mul_of_nonneg_left hlogwindow hgap
  apply (Real.log_le_log_iff hc (Real.rpow_pos_of_pos hρ _)).mp
  rw [Real.log_rpow hρ]
  nlinarith only [hlog, htlog, hgaplog]

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
