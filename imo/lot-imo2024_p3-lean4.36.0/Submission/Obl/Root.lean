import ChallengeDeps
import Submission.Helpers
import Submission.Obl.freq_structure
import Submission.Obl.large_count
import Submission.Obl.alternation
import Submission.Obl.rank_periodic
import Submission.Obl.periodic_parity

open Imo2024P3
open scoped Finset

namespace Submission

/-- IMO 2024 Problem 3, assembled from the children of the split. -/
theorem imo2024_p3 {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) :
    EventuallyPeriodic (fun i ↦ a (2 * i)) ∨ EventuallyPeriodic (fun i ↦ a (2 * i + 1)) := by
  obtain ⟨C, hAbsent, hRecur⟩ := freq_structure a N h
  obtain ⟨V, hCount⟩ := large_count a N C h hAbsent hRecur
  obtain ⟨T, hAlt⟩ := alternation a N C h hAbsent hRecur ⟨V, hCount⟩
  -- `rank_periodic` is the combinatorial engine used by `periodic_parity`; it is
  -- referenced here so that the split's closure records the child (the children are
  -- still stubs at this stage of the split).
  have hRank := rank_periodic
  exact periodic_parity a N C h hRecur ⟨T, hAlt⟩

end Submission
