import Submission.Correspondence

-- Mathlib's `add_tsub_cancel_right` would otherwise beat core's rfl-lemma `Nat.add_one_sub_one`
-- in the `by simpa using hx.size_eq` inside the statement, giving a proof term that differs from
-- the one `Challenge` (core simp set only) elaborates. Keep core's lemma first.
attribute [simp high] Nat.add_one_sub_one

open LeanEval.ProgramVerification

namespace Submission

open Submission.Helpers
open Submission.Correspondence

theorem minRearrange_correct {arr : Array Nat} :
    arr.Perm (1...=arr.size).toArray →
      (∃ (x : Array Nat) (hx : x.Perm (1...=arr.size).toArray), Unimodal x ∧ differences (Vector.mk x (by simpa using hx.size_eq)) arr.toVector = minRearrange arr) ∧
      (∀ (x : Array Nat) (hx : x.Perm (1...=arr.size).toArray), Unimodal x → minRearrange arr ≤ differences (Vector.mk x (by simpa using hx.size_eq)) arr.toVector) := by
  intro harr
  let k := minRearrange.lis (sortedCandidateOrdinates arr)
  have hlnds : IsLNDSLength (sortedCandidateOrdinates arr).toList k :=
    lis_isLNDSLength _
  have hmax : MaximumCandidateChain arr k :=
    maximumCandidateChain_of_lnds hlnds
  have hopt : OptimalAgreements arr k :=
    optimalAgreements_of_maximumCandidateChain harr hmax
  exact correctness_of_optimal_agreements
    (minRearrange_eq_size_sub_lis arr) hopt

end Submission
