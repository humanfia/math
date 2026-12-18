import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordFixed
import Submission.Lib.CliffordLaurent
import Submission.Obl.Clifford__trialGrowth.Repair.Properties
import Submission.Obl.Clifford__trialRealBound.Enclosure

/-!
# The cleared residual on the real rectangle

The 248-bit trial and its comparison to the fixed homogeneous polynomial are
from the proof of trialGrowth. We compute all six components of its jet in
the Laurent representation, then check the absolute coefficient sums for the
cleared polynomial and the accumulated errors. Finally apply the comparison
on the unit square at x = z².
-/

open Set Submission.Obl.Clifford__trialRealBound Submission.Obl.Clifford__trialGrowth

theorem Submission.Clifford.trialRealBound : (∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 → |z * Submission.Lib.CliffordLaurent.Candidate.polynomial s (z^2) (Submission.Lib.CliffordAngular.Angular.jet Submission.Lib.CliffordFixed.F (s,z^2))| ≤ 2/10^46) := by
  intro s z hs hs' hz
  have hx : z^2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg z, by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg z) hz⟩
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hz).trans
  exact Repair.fixed_residual ⟨hs, hs'⟩ hx (Packed.uniform ⟨hs, hs'⟩ hx)
