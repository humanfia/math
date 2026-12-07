import ChallengeDeps
import Submission.Helpers
import Submission.Obl.Root.Basic
import Submission.Obl.Root.Arith
import Submission.Obl.Root.Game
import Submission.Obl.Root.Strategy

open Imo2025P5

namespace Submission

open Submission.Obl.Root

theorem imo2025_p5 :
    ({c : ℝ | ∃ s : Strategy, s.Winning c 0}, {c : ℝ | ∃ s : Strategy, s.Winning c 1}) =
      answer := by
  have hA : ∀ c : ℝ, (∃ s : Strategy, s.Winning c 0) ↔ Real.sqrt 2 / 2 < c := by
    intro c
    constructor
    · rintro ⟨s, hs⟩
      by_contra h
      push_neg at h
      rcases lt_or_eq_of_le h with h' | h'
      · exact alice_no_winning_of_lt c h' ⟨s, hs⟩
      · subst h'
        exact alice_no_winning_at _ rfl ⟨s, hs⟩
    · intro h
      exact alice_winning_exists c h
  have hB : ∀ c : ℝ, (∃ s : Strategy, s.Winning c 1) ↔ c < Real.sqrt 2 / 2 := by
    intro c
    constructor
    · rintro ⟨s, hs⟩
      by_contra h
      push_neg at h
      exact bazza_no_winning c h ⟨s, hs⟩
    · intro h
      exact bazza_winning_exists c h
  refine Prod.ext ?_ ?_
  · ext c
    exact hA c
  · ext c
    exact hB c

end Submission
