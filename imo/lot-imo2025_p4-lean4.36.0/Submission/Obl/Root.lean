import ChallengeDeps
import Submission.Helpers
import Submission.Obl.Root.Basic
import Submission.Obl.Root.Dynamics
open Imo2025P4
open Finset

namespace Submission

theorem imo2025_p4 : {a₁ | ∃ a : ℕ → ℕ, a 0 = a₁ ∧ ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
    a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum} = answer := by
  ext x
  constructor
  · rintro ⟨a, ha0, ha⟩
    exact Submission.Obl.Root.good_of_infSeq ⟨a, ha0, fun i => ⟨(ha i).1, (ha i).2.1, (ha i).2.2⟩⟩
  · intro hx
    have hg : Submission.Obl.Root.Good x := hx
    obtain ⟨a, ha0, ha⟩ := Submission.Obl.Root.good_has_infSeq hg
    exact ⟨a, ha0, fun i => ha i⟩

end Submission
