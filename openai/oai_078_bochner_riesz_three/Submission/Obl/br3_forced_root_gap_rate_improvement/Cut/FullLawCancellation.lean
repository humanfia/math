-- Adapted from this LOT tree, obligation o139, session x0595, commit 4035ac9a
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/FullLawCancellation.lean
-- Uses accepted BR3SigmaCandidates instead of the original owned generic bridge.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.BeforeCreditGain

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- Exact cancellation on the original current law. `HT` is the mean
candidate entropy, `HN` the mean logarithmic whole-class size and `HM`
the mean logarithmic coefficient bin. The incoming information is ONE
global information, rather than a sum of classwise credit bounds. -/
theorem full_law_strip_cancellation
    {ell P HJ bstar HT HN HM g K β γ r h kin kout wD wLine HTD clockEntropy info
      δ eB eC ξ η eW eI splitCost : ℝ}
    (hell : 0 < ell) (hsource : HT ≤ HN)
    (hbenchmark : HJ / ell + bstar + HN / ell + (3 / 2 : ℝ) * (HM / ell) + g / 2 ≤
      K + β * r + eB)
    (hsaturated : K + β * (r + 2 * h) - δ ≤ P)
    (hcoherent : P ≤ HJ / ell + bstar + HT / ell + (3 / 2 : ℝ) * (HM / ell) +
      (1 / 2 : ℝ) * (wD + (HTD + 2 * clockEntropy) / ell +
        kout + Real.log 2 / ell - h) + eC + splitCost / 2)
    (hbefore : wLine + (HTD + 2 * clockEntropy + info) / ell ≤
      g + 2 * ξ + 2 * γ * h + 2 * η)
    (hweight : wD - wLine ≤ h + eW)
    (hincoming : kin - eI ≤ info / ell) :
    kin + (4 * β - 2 * γ) * h -
      (2 * δ + 2 * eB + 2 * eC + 2 * ξ + 2 * η + eW + eI +
        Real.log 2 / ell + splitCost) ≤ kout := by
  let B := HJ / ell + bstar + HN / ell + (3 / 2 : ℝ) * (HM / ell) + g / 2
  have hsource' := div_le_div_of_nonneg_right hsource hell.le
  have hc : P ≤ B + (1 / 2 : ℝ) *
      (wD + (HTD + 2 * clockEntropy) / ell - g +
        (kout + Real.log 2 / ell) - (1 : ℝ) * h) + (eC + splitCost / 2) := by
    dsimp only [B]
    linarith only [hcoherent, hsource']
  have hs : B + 2 * β * h - (δ + eB) ≤ P := by
    dsimp only [B]
    nlinarith only [hbenchmark, hsaturated]
  have ht : wLine + (HTD + 2 * clockEntropy + info) / ell ≤
      g + 2 * γ * h + (2 * ξ + 2 * η) := by linarith only [hbefore]
  have hi : kin ≤ info / ell + eI := by linarith only [hincoming]
  have hw : wD - wLine ≤ (1 : ℝ) * h + eW := by simpa only [one_mul] using hweight
  have hg := credit_gain_of_before_credit hc ht hi hw hs
  linarith only [hg]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
