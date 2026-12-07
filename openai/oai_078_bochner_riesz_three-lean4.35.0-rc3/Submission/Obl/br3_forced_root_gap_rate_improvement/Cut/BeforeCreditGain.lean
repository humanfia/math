-- Adapted from this LOT tree, obligation o139, session x0595, commit 4035ac9a
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/BeforeCreditGain.lean
-- Uses accepted BR3SigmaCandidates instead of the original owned generic bridge.

import Submission.Lib.BR3PacketCredit.Repayment

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- The accepted scalar repayment applies directly to the actual
before-credit transport bound on one full law. Its virtual `HTG` is the
old aperture entropy plus the incoming information, divided by `ell`;
no additional faithful entropy or classwise credit premise is needed. -/
theorem credit_gain_of_before_credit
    {P B β γ h k kf d wD wG HTD clockEntropy info g ell Δ eC eT eI eW : ℝ}
    (hcoherent : P ≤ B + (1 / 2 : ℝ) *
      (wD + (HTD + 2 * clockEntropy) / ell - g + k - d * h) + eC)
    (hbefore : wG + (HTD + 2 * clockEntropy + info) / ell ≤ g + 2 * γ * h + eT)
    (hincoming : kf ≤ info / ell + eI)
    (hweight : wD - wG ≤ d * h + eW)
    (hsaturated : B + 2 * β * h - Δ ≤ P) :
    kf + (4 * β - 2 * γ) * h - 2 * Δ - (2 * eC + eT + eI + eW) ≤ k := by
  have hc : P ≤ B + (1 / 2 : ℝ) *
      (wD + HTD / ell + 2 * (clockEntropy / ell) - g + k - d * h) + eC := by
    convert hcoherent using 1 <;> ring
  have ht : wG + (HTD + info) / ell + 2 * (clockEntropy / ell) ≤
      g + 2 * γ * h + eT := by
    convert hbefore using 1 <;> ring
  have hi : HTD / ell ≤ (HTD + info) / ell - kf + eI := by
    rw [add_div]
    linarith only [hincoming]
  exact (Submission.Lib.BR3PacketCredit.repayment_from_coherent_classical_bound
    hc ht hi hweight hsaturated).2

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
