import Submission.Obl.Piccirillo__leeTriplePivotCoefficients.PivotGrading

namespace Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot

open Submission.Lib.LeeMovieRank Submission.Lib.LeeTriple Submission.Lib.LeeTripleGrid
open scoped Classical
noncomputable section

variable (b : Strip) (s : Bool)

theorem weight_param (arm : Bool) (x : Labels b s) :
    (b.front s).weight (param b s false (arm,x)) = if arm then -1 else 1 := by
  change (if b.bits s (patchFor false arm).mask x.1 (b.localRow 0) then (-1 : ℚ) else 1) = _
  rw [b.bits_local]
  cases arm <;> rfl

private theorem duplicate_last (x : Labels b s) (a : (b.front s).Kept) :
    (b.front s).duplicate (param b s false (false,x)) a =
      if (b.front s).bits a.val = tuple Patch.first.mask ∧
        (b.front s).sameExterior a.val (state b s .last x) then 1 else 0 := by
  unfold Front.duplicate
  apply if_congr _ rfl rfl
  exact ⟨And.right, fun h => ⟨state_tuple b s .last x,h⟩⟩

/-- Assemble the two signed diagonal blocks. The non-pivot column into the X
block is the other singleton, and its exterior matching is exactly the
duplicate used by the reduced differential. -/
def assemble
    (lastX : ∀ x y : Labels b s, coefficient (state b s .last x) (state b s .bubbleX y) =
      if x = y then 1 else 0)
    (oneFull : ∀ x y : Labels b s, coefficient (state b s .bubbleOne x) (state b s .full y) =
      if x = y then -1 else 0)
    (firstX : ∀ x y : Labels b s, coefficient (state b s .first x) (state b s .bubbleX y) =
      if x = y then -1 else 0)
    (skip : ∀ x y : Labels b s, coefficient (state b s .last x) (state b s .full y) = 0)
    (exterior : ∀ x y : Labels b s, coefficient (state b s .bubbleOne x) (state b s .bubbleX y) = 0)
    (support : ∀ (a : (b.front s).Kept) (y : Labels b s),
      coefficient a.val (state b s .bubbleX y) ≠ 0 → (b.front s).bits a.val = tuple Patch.first.mask) :
    (b.front s).Pivots where
  mate := mate b s
  quantum := mate_quantum b s
  entry := by
    intro z a
    obtain ⟨⟨j,y⟩,rfl⟩ := (param b s false).surjective z
    obtain ⟨⟨k,x⟩,rfl⟩ := (param b s false).surjective a
    rw [mate_param, weight_param]
    change coefficient (d := b.diagram s) (state b s (patchFor false k) x) (state b s (patchFor true j) y) =
      if param b s false (j,y) = param b s false (k,x) then (if k then -1 else 1) else 0
    simp only [(param b s false).injective.eq_iff]
    cases k <;> cases j <;> simp only [patchFor, Bool.false_eq_true, ite_false, ite_true,
      Prod.mk.injEq, true_and, false_and, Bool.true_eq_false]
    · simpa only [eq_comm (a := x)] using lastX x y
    · exact skip x y
    · exact exterior x y
    · simpa only [eq_comm (a := x)] using oneFull x y
  incoming := by
    intro u a h
    obtain ⟨⟨k,x⟩,rfl⟩ := (param b s false).surjective u
    rw [mate_param]
    have hk : tuple (patchFor false k).mask = (false,false,true) := (state_tuple ..).symm.trans h
    cases k with
    | true => exact False.elim ((by decide : tuple (patchFor false true).mask ≠ (false,false,true)) hk)
    | false =>
      rw [duplicate_last]
      change coefficient a.val (state b s .bubbleX x) = _
      by_cases ha : (b.front s).bits a.val = tuple Patch.first.mask
      · obtain ⟨y,hy⟩ := represent b s .first a.val ha (fun h => absurd h (by decide))
        rw [← hy]
        refine (firstX y x).trans ?_
        have eq := sameExterior_iff b s .first .last y x
        have ht := state_tuple b s .first y
        by_cases he : y = x
        · rw [ite_eq_left he, ite_eq_left ⟨ht,eq.mpr he⟩]
        · rw [ite_eq_right he, ite_eq_right (fun h => he (eq.mp h.2)),neg_zero]
      · rw [ite_eq_right (fun h => ha h.1),neg_zero]
        exact not_ne_iff.mp (fun hn => ha (support a x hn))

end
end Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot
