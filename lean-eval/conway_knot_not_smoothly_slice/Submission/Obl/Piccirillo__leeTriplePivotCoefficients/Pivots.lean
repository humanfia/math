import Submission.Obl.Piccirillo__leeTriplePivotCoefficients.PivotAssembly
import Submission.Obl.Piccirillo__leeTriplePivotCoefficients.PivotSupport

namespace Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot

open Submission.Lib.LeeMovieRank Submission.Lib.LeeTriple Submission.Lib.LeeTripleGrid
open Submission.Lib.LeeTripleEdges
open scoped Classical
noncomputable section

variable (b : Strip) (s : Bool)

private theorem signed_entry (p q : Patch) (sign : ℚ) (neq : p.mask ≠ q.mask)
    (localEntry : ∀ t : b.ExtRes, ∀ l m : b.Body t (Grid.shape s 5) → Bool,
      coefficient (state b s p ⟨t,l⟩) (state b s q ⟨t,m⟩) =
        if FrameEq b s (v := p.mask) (u := q.mask) (t := t) (t' := t)
          (state b s p ⟨t,l⟩).2 (state b s q ⟨t,m⟩).2 then sign else 0)
    (x y : Labels b s) :
    coefficient (state b s p x) (state b s q y) = if x = y then sign else 0 := by
  obtain ⟨t,l⟩ := x
  obtain ⟨u,m⟩ := y
  by_cases he : t = u
  · subst u
    refine (localEntry t l m).trans (if_congr ?_ rfl rfl)
    exact frames_eq_iff b s p q _ _ rfl
  · have hn : (⟨t,l⟩ : Labels b s) ≠ ⟨u,m⟩ := fun h => he (congrArg Sigma.fst h)
    rw [ite_eq_right hn]
    apply coeff_zero b s (v := p.mask) (u := q.mask) (t := t) (t' := u)
    · rintro ⟨_,_,hu⟩
      exact he hu
    · rintro ⟨_,h,_⟩
      exact neq h

/-- The two signed pivots and the incoming duplicate column for any exterior. -/
def stripPivots : (b.front s).Pivots := by
  apply assemble b s
  · apply signed_entry b s .last .bubbleX 1 (by decide)
    exact fun t l m => coefficient45 b s t _ _ (state_bubble b s .bubbleX rfl ⟨t,m⟩)
  · apply signed_entry b s .bubbleOne .full (-1) (by decide)
    exact fun t l m => coefficient57 b s t _ _ (state_bubble b s .bubbleOne rfl ⟨t,l⟩)
  · apply signed_entry b s .first .bubbleX (-1) (by decide)
    exact fun t l m => coefficient15 b s t _ _ (state_bubble b s .bubbleX rfl ⟨t,m⟩)
  · intro x y
    exact not_ne_iff.mp (fun hn => Bool.false_ne_true (patch_entry_support b s (i := false) (j := true) (x := x) (y := y) hn).1)
  · intro x y
    exact not_ne_iff.mp (fun hn => (Ne.symm Bool.false_ne_true) (patch_entry_support b s (i := true) (j := false) (x := x) (y := y) hn).1)
  · intro a y hn
    obtain ⟨x,h,_⟩ := kept_entry_support b s a y hn
    exact (congrArg (b.front s).bits h.symm).trans (state_tuple b s .first x)

/-- All valid positive braid triples carry the signed Gaussian data for their
two cancellable pairs. -/
theorem front_pivots (f : Front) (hf : f.Valid) : Nonempty f.Pivots := by
  obtain ⟨b,s,rfl⟩ := Strip.covers_front f hf
  exact ⟨stripPivots b s⟩

end
end Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot
