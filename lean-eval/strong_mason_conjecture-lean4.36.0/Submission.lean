import ChallengeDeps
import Submission.Mason

open LeanEval.Combinatorics.StrongMason

namespace Submission

theorem strong_mason_conjecture {α : Type*} (M : Matroid α) [M.Finite]
    (k : ℕ) (hk : 0 < k) (hkn : k < M.E.ncard) :
    independentSetCount M (k - 1) * independentSetCount M (k + 1) *
          (k + 1) * (M.E.ncard - k + 1) ≤
      independentSetCount M k ^ 2 * k * (M.E.ncard - k) := by
  classical
  letI : Fintype M.E := M.ground_finite.fintype
  have hkcard : k < Fintype.card M.E := by
    simpa only [Set.fintypeCard_eq_ncard] using hkn
  have h := Mason.finite_ambient_strongMason
    (M.restrictSubtype M.E) k hk hkcard
  simpa only [Helpers.independentSetCount_restrictSubtype_ground,
    Set.fintypeCard_eq_ncard] using h

end Submission
