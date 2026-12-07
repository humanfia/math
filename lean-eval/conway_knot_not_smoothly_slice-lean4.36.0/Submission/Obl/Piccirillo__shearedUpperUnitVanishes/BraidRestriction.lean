import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.FilteredProblem
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Braid
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Restriction

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open scoped Classical
noncomputable section

local instance {b : Submission.Lib.BraidLee.KnotBraid} (s : Submission.Lib.BraidLee.Resolution b) :
    Fintype (Submission.Lib.BraidLee.Circle s) := Fintype.ofFinite _

open Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

abbrev HasFullPrimitive (b : Submission.Lib.BraidLee.KnotBraid) : Prop :=
  (FilteredProblem.braidProblem b).Solved

private theorem marked_row {I : Type*} [Fintype I] (X : FilteredProblem I) (h : X.Solved) :
    ∃ f : I → ℚ, ∀ a, (∑ z, f z * (if X.q z = X.q a then X.D z a else 0)) =
      if X.Q = X.q a then X.U () a else 0 := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f (), fun a => congrArg (fun m : Matrix Unit I ℚ => m () a) hf⟩

theorem upperBraid_of_solved (b : Submission.Lib.BraidLee.KnotBraid)
    (fullPrimitive : HasFullPrimitive b) (q : ℤ) (hq : topDegree b = q)
    (i j : Crossing (diagram b))
    (x : upperCell i j q 0 → ℚ)
    (cycle : (fun z : upperCell i j q 1 =>
      ∑ a ∈ @Finset.univ (upperCell i j q 0) (Fintype.ofFinite _),
        coefficient a.val z.val * x a) = 0)
    (u : upperCell i j q 0) (hu : u.val = allUnit b) : x u = 0 := by
  obtain ⟨f,row⟩ := marked_row (FilteredProblem.braidProblem b) fullPrimitive
  let _ : Fintype (Enhancement (diagram b)) :=
    inferInstanceAs (Fintype (Submission.Lib.BraidLee.Enhancement b))
  apply upper_of_primitive i j q (allUnit b) f _ x cycle u hu
  intro a ha
  have e := row a
  have hb : (FilteredProblem.braidProblem b).Q = (FilteredProblem.braidProblem b).q a :=
    hq.trans ha.2.2.symm
  rw [ite_eq_left hb] at e
  refine e.trans ?_
  by_cases hm : a = allUnit b
  · rw [ite_eq_left hm]
    exact ite_eq_left hm
  · rw [ite_eq_right hm]
    exact ite_eq_right hm

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
