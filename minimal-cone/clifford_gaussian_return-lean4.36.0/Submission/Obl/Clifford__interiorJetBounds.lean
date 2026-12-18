import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Obl.Clifford__interiorJetBounds.Cover
import Submission.Obl.Clifford__interiorJetBounds.Transfer
import Submission.Obl.Clifford__interiorJetBounds.Estimate
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.interiorJetBounds`

The chart cover and the transfer estimate hold simultaneously at all
sufficiently small widths. After choosing the common chart height, one
tail works for every chart and every positive lower bound on the height.
-/

open Submission.Obl.Clifford__interiorJetBounds in
theorem Submission.Clifford.interiorJetBounds : ∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᶠ N in Filter.atTop, ∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordGauge.samples H δ N) a := by
  intro H hh ht hs
  filter_upwards [interiorChartCover H hh ht, interiorTraceTransfer H hh ht] with δ hc hu
  obtain ⟨b,hb,hcov⟩ := hc
  filter_upwards [tail_bound hb] with N hN
  exact hu b hb hcov _ (fun _ h => h.1) (fun C => trace_estimates hh hs hb C hN)
