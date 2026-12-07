import ChallengeDeps
import Submission.Obl.Root.Assembly

open MetricMarkovCotype

namespace Submission

theorem theorem_1_2 : HasMetricMarkovCotypeTwo L1 (12 * Real.sqrt 21) := by
  classical
  intro n t ht π hπ A hA hrev x
  cases n with
  | zero => exact ⟨x, by simp [CotypeInequality]⟩
  | succ n =>
    exact Obl.Root.l1_cotype_nonempty t ht π hπ.1 A hA
      (Obl.Root.reversible_stationary hA hrev) x

end Submission
