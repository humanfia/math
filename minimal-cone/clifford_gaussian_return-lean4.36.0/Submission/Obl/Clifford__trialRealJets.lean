import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordJetTransport
import Submission.Obl.Clifford__trialRealJets.RealJets

/-! # Derivatives of the trial polynomial on the real band

The tensor projected to level 116 has an exact Bernstein representation
of total degree 185. Successive differences bound its derivatives. The
discarded terms are controlled by interpolation on the complex tube.
-/

theorem Submission.Clifford.trialRealJets :
    ∀ p ∈ Submission.Lib.CliffordJetTransport.band, ∀ j : ℕ, j ≤ 9 →
      ‖iteratedFDeriv ℝ j Submission.Lib.CliffordFixed.G p‖ ≤
        (![3.2,5.5,90,1600,70000,3000000,1200000000,500000000000,200000000000000,
          120000000000000000] : Fin 10 → ℝ) (Fin.ofNat 10 j) :=
  Submission.Obl.Clifford__trialRealJets.Full.estimates
