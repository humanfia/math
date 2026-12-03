/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Words

/-! Moving an interval from an exterior-position cut to the original word. -/

namespace Submission.Lib.RankWordMatching

variable {V : Type*} [DecidableEq V]

/-- If an exterior-ended interval of `P ++ tail` finishes among the
exterior occurrences of `P`, its original spelling lies inside `P`.
This also handles an arbitrarily long coefficient word across the cut. -/
theorem interval_before_cut (A : Finset V) (P tail a Q b : Word V)
    (hword : P ++ tail = a ++ Q ++ b)
    (hpos : 0 < (exterior A Q).length)
    (hlast : ∀ d, Q.getLast? = some d → d.1 ∉ A)
    (hfit : (exterior A a).length + (exterior A Q).length ≤ (exterior A P).length) :
    ∃ post : Word V, P = a ++ Q ++ post := by
  rcases List.append_eq_append_iff.mp hword with ⟨s, hs, ht⟩ | ⟨post, hp, _⟩
  · have hQne : Q ≠ [] := by
      intro he
      simp [he] at hpos
    have hcount : (exterior A a).length + (exterior A Q).length =
        (exterior A P).length + (exterior A s).length := by
      simpa only [exterior_append, List.length_append] using
        congrArg (fun w => (exterior A w).length) hs
    have hslen : (exterior A s).length = 0 := by omega
    have hsnil : exterior A s = [] := List.length_eq_zero_iff.mp hslen
    by_cases hsne : s = []
    · refine ⟨[], ?_⟩
      simpa [hsne] using hs.symm
    · let d := s.getLast hsne
      have hd : Q.getLast? = some d := by
        rw [← List.getLast?_append_of_ne_nil a hQne, hs,
          List.getLast?_append_of_ne_nil P hsne, List.getLast?_eq_some_getLast hsne]
      have hm : d ∈ exterior A s := by
        exact List.mem_filter.mpr ⟨List.getLast_mem hsne, by simpa using hlast d hd⟩
      rw [hsnil] at hm
      exact False.elim (List.not_mem_nil hm)
  · exact ⟨post, hp⟩

end Submission.Lib.RankWordMatching
