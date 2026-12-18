import Submission.Obl.Clifford__trialRealJets.Diff0
import Submission.Obl.Clifford__trialRealJets.Diff1
import Submission.Obl.Clifford__trialRealJets.Diff2
import Submission.Obl.Clifford__trialRealJets.Diff3
import Submission.Obl.Clifford__trialRealJets.Diff4
import Submission.Obl.Clifford__trialRealJets.Diff5
import Submission.Obl.Clifford__trialRealJets.Diff6
import Submission.Obl.Clifford__trialRealJets.Diff7
import Submission.Obl.Clifford__trialRealJets.Diff8
import Submission.Obl.Clifford__trialRealJets.Diff9
import Submission.Obl.Clifford__trialRealJets.Diff10
import Submission.Obl.Clifford__trialRealJets.Diff11
import Submission.Obl.Clifford__trialRealJets.Diff12
import Submission.Obl.Clifford__trialRealJets.Diff13
import Submission.Obl.Clifford__trialRealJets.Diff14
import Submission.Obl.Clifford__trialRealJets.Diff15
import Submission.Obl.Clifford__trialRealJets.Diff16
import Submission.Obl.Clifford__trialRealJets.Diff17
import Submission.Obl.Clifford__trialRealJets.Diff18
import Submission.Obl.Clifford__trialRealJets.Diff19
import Submission.Obl.Clifford__trialRealJets.Diff20
import Submission.Obl.Clifford__trialRealJets.Diff21
import Submission.Obl.Clifford__trialRealJets.Diff22
import Submission.Lib.CliffordBernsteinFit.Checks

open Submission.Lib.CliffordBernsteinFit (and_entries)
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialRealJets.Full

theorem piece {s n i : ℕ} (h : chunk s n) (hl : s ≤ i) (hr : i < s+n) : test i := by
  have h' := and_entries (f := fun j => test (s+j)) (n := n) h (j := i-s) (by omega)
  rwa [Nat.add_sub_of_le hl] at h'

theorem all_rows (i : ℕ) (hi : i ≤ D) : test i := by
  unfold D at hi
  by_cases h11 : i < 113
  · by_cases h5 : i < 68
    · by_cases h2 : i < 35
      · by_cases h1 : i < 20
        · exact piece block0 (by omega) (by omega)
        · exact piece block1 (by omega) (by omega)
      · by_cases h3 : i < 47
        · exact piece block2 (by omega) (by omega)
        · by_cases h4 : i < 58
          · exact piece block3 (by omega) (by omega)
          · exact piece block4 (by omega) (by omega)
    · by_cases h8 : i < 92
      · by_cases h6 : i < 77
        · exact piece block5 (by omega) (by omega)
        · by_cases h7 : i < 85
          · exact piece block6 (by omega) (by omega)
          · exact piece block7 (by omega) (by omega)
      · by_cases h9 : i < 99
        · exact piece block8 (by omega) (by omega)
        · by_cases h10 : i < 106
          · exact piece block9 (by omega) (by omega)
          · exact piece block10 (by omega) (by omega)
  · by_cases h17 : i < 149
    · by_cases h14 : i < 131
      · by_cases h12 : i < 119
        · exact piece block11 (by omega) (by omega)
        · by_cases h13 : i < 125
          · exact piece block12 (by omega) (by omega)
          · exact piece block13 (by omega) (by omega)
      · by_cases h15 : i < 137
        · exact piece block14 (by omega) (by omega)
        · by_cases h16 : i < 143
          · exact piece block15 (by omega) (by omega)
          · exact piece block16 (by omega) (by omega)
    · by_cases h20 : i < 167
      · by_cases h18 : i < 155
        · exact piece block17 (by omega) (by omega)
        · by_cases h19 : i < 161
          · exact piece block18 (by omega) (by omega)
          · exact piece block19 (by omega) (by omega)
      · by_cases h21 : i < 173
        · exact piece block20 (by omega) (by omega)
        · by_cases h22 : i < 179
          · exact piece block21 (by omega) (by omega)
          · exact piece block22 (by omega) (by omega)

end Submission.Obl.Clifford__trialRealJets.Full
