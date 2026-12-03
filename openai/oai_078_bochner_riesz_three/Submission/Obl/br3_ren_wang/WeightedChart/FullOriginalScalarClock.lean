-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullOriginalScalarClock.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullOrdinaryInformation
import Submission.Obl.br3_ren_wang.WeightedChart.TubeClockRounding

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- A full four-branch scalar gain realizes the literal ORIGINAL head
and coarse counting profiles, with the raw central inherited fine cost.
The only discrepancy is the explicit integer native-clock error. -/
theorem full_scalar_gain_realizes_original_profiles
    {N J a k M t : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hfit : a + k ≤ M) (hmesh : tubeClockScale N a k M ≤ mesh J t)
    (P : Finset Plane) (h : ℝ → ℝ) {sH sC γ E κ G C : ℝ}
    (hend : (N : ℝ) * (M - (a + k) : ℕ) ≤ (J : ℝ) * t + E)
    (hmatch : ∀ j ≤ M,
      ((N : ℝ) * Real.log 2) * M * h ((j : ℝ) / M) =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C)
    (hgain : ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ (a : ℝ) / M →
      0 ≤ u → u ≤ v → v ≤ 1 - (a : ℝ) / M - (k : ℝ) / M →
      u ≤ p → p ≤ q → q ≤ u + (k : ℝ) / M →
      v ≤ r → r ≤ z → z ≤ v + (k : ℝ) / M →
      G ≤ fullBallCost h sH sC γ κ ((a : ℝ) / M) ((k : ℝ) / M)
        oP oQ u v p q r z) :
    ((N : ℝ) * Real.log 2) * M * G - (((|κ| + 1) * N + E) * Real.log 2) ≤
      fullOriginalWindowProfile N P sH γ 0 a +
        inheritedWindowProfile J
          (fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a k M J j))).card : ℝ)) -
            Real.log (((P.image (blockGrid N a)).card : ℝ)) +
            fullOriginalWindowProfile N P sC γ (chartParentLevel N a k M J j) k) κ 0 t := by
  apply full_scalar_gain_realizes_clock_infimum hN hM hfit hmesh
    (fun j => Real.log (((P.image (blockGrid N j)).card : ℝ))) h hend hmatch
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hh := hgain oP oQ u v (p - (a : ℝ) / M) (q - (a : ℝ) / M)
    (r - (a : ℝ) / M) (z - (a : ℝ) / M) hoP hoPQ hoQ hu huv hv
    (by linarith only [hup]) (by linarith only [hpq]) (by linarith only [hq])
    (by linarith only [hvr]) (by linarith only [hrz]) (by linarith only [hz])
  have heq := fullBallCost_eq_ballPairCost h sH sC γ κ ((a : ℝ) / M) ((k : ℝ) / M)
    oP oQ u v (p - (a : ℝ) / M) (q - (a : ℝ) / M)
    (r - (a : ℝ) / M) (z - (a : ℝ) / M)
  have hp' : (a : ℝ) / M + (p - (a : ℝ) / M) = p := by ring
  have hq' : (a : ℝ) / M + (q - (a : ℝ) / M) = q := by ring
  have hr' : (a : ℝ) / M + (r - (a : ℝ) / M) = r := by ring
  have hz' : (a : ℝ) / M + (z - (a : ℝ) / M) = z := by ring
  rw [hp', hq', hr', hz'] at heq
  exact hh.trans_eq heq

end Submission.Obl.br3_ren_wang.WeightedChart
