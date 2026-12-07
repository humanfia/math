import Submission.Obl.Piccirillo__leeTriplePivotCoefficients.PivotStates
import Submission.Lib.LeeTripleEdges.Counts

namespace Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot

open Submission.Lib.LeeMovieRank Submission.Lib.LeeTriple Submission.Lib.LeeTripleGrid
open Submission.Lib.LeeSaddles (countTrue countTrue_reindex countTrue_chart)
open scoped Classical
noncomputable section

variable (b : Strip) (s : Bool)

theorem circle_card (p : Patch) (x : Labels b s) :
    Nat.card (Circle (state b s p x).1) =
      Nat.card (b.Body x.1 (Grid.shape s 5)) + (if p.mask = 5 then 1 else 0) :=
  (Submission.Lib.LeeTripleEdges.circle_count b s p.mask x.1).trans
    (congrArg (· + _) (Nat.card_congr (bodyEquiv b s p x.1)))

theorem state_xCount (p : Patch) (x : Labels b s) :
    xCount (state b s p x) = countTrue x.2 + (if p.mask = 5 ∧ p.bubble = true then 1 else 0) := by
  have ground : Submission.Lib.LeeTripleEdges.ground b s (v := p.mask) (t := x.1) (state b s p x).2 =
      fun c => x.2 (bodyEquiv b s p x.1 c) := by
    funext c
    induction c using Quot.ind with
    | _ e =>
      exact (state_frame b s p x e).trans (congrArg x.2 (bodyEquiv_anchor ..)).symm
  refine (Submission.Lib.LeeTripleEdges.xcount b s (v := p.mask) (t := x.1) (state b s p x).2).trans ?_
  rw [ground, countTrue_reindex]
  by_cases h : p.mask = 5
  · have hb := state_bubble b s p h x
    change Submission.Lib.LeeTripleEdges.bubble b s (v := p.mask) (t := x.1) (state b s p x).2 = _ at hb
    rw [ite_eq_left h, hb]
    cases p.bubble <;> simp [h]
  · simp [h]

private theorem local_ones (arm : Bool) :
    Submission.Lib.LeeTripleEdges.localOnes (patchFor true arm).mask =
      Submission.Lib.LeeTripleEdges.localOnes (patchFor false arm).mask + 1 := by
  delta Submission.Lib.LeeTripleEdges.localOnes
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases arm <;> decide

/-- The extra X on the split and the removed unit on the merge each offset the
one-step increase in the number of positive resolutions. -/
theorem matched_quantum (u : Bool × Labels b s) :
    quantumDegree (state b s (patchFor true u.1) u.2) =
    quantumDegree (state b s (patchFor false u.1) u.2) := by
  unfold quantumDegree
  rw [circle_card,circle_card,state_xCount,state_xCount,state_resolution,state_resolution,
    Submission.Lib.LeeTripleEdges.ones_bits,Submission.Lib.LeeTripleEdges.ones_bits,local_ones]
  obtain ⟨k,x⟩ := u
  cases k <;> simp [patchFor,Patch.mask,Patch.bubble] <;> omega

theorem mate_quantum (u : (b.front s).Source) : quantumDegree (mate b s u).val = quantumDegree u.val := by
  obtain ⟨x,rfl⟩ := (param b s false).surjective u
  rw [mate_param]
  exact matched_quantum b s x

end
end Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot
