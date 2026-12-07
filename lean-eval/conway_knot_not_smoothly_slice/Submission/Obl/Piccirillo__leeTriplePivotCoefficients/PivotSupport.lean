import Submission.Lib.LeeTripleEdges
import Submission.Obl.Piccirillo__leeRankCancelFront.LinkComplex
import Submission.Obl.Piccirillo__leeTriplePivotCoefficients.PivotStates

/-! Support of the columns meeting the two pivot targets of the positive triple. -/

namespace Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot

open Submission.Lib.LeeMovieRank Submission.Lib.LeeTripleGrid Submission.Lib.LeeTriple
open Submission.Lib.LeeTripleEdges
open scoped Classical

variable (b : Strip) (s : Bool)

/-- A local differential entry fixes the exterior bits. An exterior entry
fixes the local mask and also the label on the free circle of mask five. -/
theorem entry_support {v u : Grid.Mask} {t t' : b.ExtRes}
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t') → Bool)
    (h : coefficient ⟨b.bits s v t,x⟩ ⟨b.bits s u t',y⟩ ≠ 0) :
    (∃ r, LocalEdge.Edge r v u ∧ t = t') ∨
    (v = u ∧ (v = 5 → x (circleOf _ (b.gridNode Grid.bubblePoint)) =
      y (circleOf _ (b.gridNode Grid.bubblePoint)))) := by
  obtain ⟨j,he,hs⟩ := Piccirillo__leeRankCancelFront.edge_of_ne h
  have rows : (∃ r, b.localRow r = j) ∨ (∃ k, b.tailRow k = j) :=
    b.rows (P := fun j => (∃ r, b.localRow r = j) ∨ ∃ k, b.tailRow k = j)
      (fun r => Or.inl ⟨r,rfl⟩) (fun k => Or.inr ⟨k,rfl⟩) j
  rcases rows with ⟨r,rfl⟩ | ⟨k,rfl⟩
  · exact Or.inl ⟨r,(edge_local_iff b s r).mp he⟩
  · obtain ⟨rfl,_⟩ := (edge_tail_iff b s k).mp he
    exact Or.inr ⟨rfl,((tail_saddle b s k x y).mp hs).1.2⟩

private theorem local_patch_pair : ∀ (i j : Bool) (r : Fin 3),
    LocalEdge.Edge r (patchFor false i).mask (patchFor true j).mask → i = j := by
  unfold LocalEdge.Edge
  decide

private theorem same_patch_mask : ∀ (i j : Bool),
    (patchFor false i).mask = (patchFor true j).mask → i = true ∧ j = false := by
  decide

/-- A source can hit a pivot target only on its own arm and with the same
exterior resolution. In particular there is no exterior arrow between the
two enhancements differing on the isolated circle of mask five. -/
theorem patch_entry_support {i j : Bool} {x y : Labels b s}
    (h : coefficient (state b s (patchFor false i) x) (state b s (patchFor true j) y) ≠ 0) :
    i = j ∧ x.1 = y.1 := by
  have supp := entry_support b s (state b s (patchFor false i) x).2
    (state b s (patchFor true j) y).2 h
  rcases supp with ⟨r,he,ht⟩ | ⟨he,hb⟩
  · exact ⟨local_patch_pair i j r he,ht⟩
  · obtain ⟨rfl,rfl⟩ := same_patch_mask i j he
    have hx := state_bubble b s .bubbleOne rfl x
    have hy := state_bubble b s .bubbleX rfl y
    exact Bool.false_ne_true (hx.symm.trans ((hb rfl).trans hy)) |>.elim

private theorem incoming_mask : ∀ (v : Grid.Mask) (l : Bool),
    classify (tuple v) l = Front.Part.keep →
    (v = 5 ∨ ∃ r, LocalEdge.Edge r v 5) → v = 1 := by
  unfold LocalEdge.Edge
  decide

/-- The only retained predecessors of the X-labeled bubble come from mask
one, and have exactly the exterior bits of the target. -/
theorem kept_entry_support (a : (b.front s).Kept) (y : Labels b s)
    (h : coefficient a.val (state b s .bubbleX y) ≠ 0) :
    ∃ x : Labels b s, state b s .first x = a.val ∧ x.1 = y.1 := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨⟨⟨v,t⟩,l⟩,rfl⟩ := (b.enhancementChart s).surjective a
  rw [part_eq,chart_tuple] at ha
  let a := b.enhancementChart s ⟨(v,t),l⟩
  have supp := entry_support b s a.2 (state b s .bubbleX y).2 h
  have pair : v = 1 ∧ t = y.1 := by
    rcases supp with ⟨r,he,ht⟩ | ⟨he,_⟩
    · exact ⟨incoming_mask v _ ha (Or.inr ⟨r,he⟩),ht⟩
    · have h1 := incoming_mask v _ ha (Or.inl he)
      exact (show (1 : Grid.Mask) ≠ 5 by decide) (h1.symm.trans he) |>.elim
  obtain ⟨x,hx⟩ := represent b s .first a ((chart_tuple ..).trans (congrArg tuple pair.1))
    (fun hn => (show Patch.first.mask ≠ 5 by decide) hn |>.elim)
  refine ⟨x,hx,?_⟩
  have hh := congrArg (fun z : Enhancement (b.diagram s) => fun k : b.Tail => z.1 (b.tailRow k)) hx
  have ht : x.1 = t := by
    funext k
    exact (b.bits_tail s Patch.first.mask x.1 k).symm.trans ((congrFun hh k).trans (b.bits_tail s v t k))
  exact ht.trans pair.2

end Submission.Obl.Piccirillo__leeTriplePivotCoefficients.TriplePivot
