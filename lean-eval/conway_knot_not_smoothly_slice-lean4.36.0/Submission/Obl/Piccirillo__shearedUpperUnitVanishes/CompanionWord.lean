-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CompanionWord.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.FrozenWord
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionWord
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Submission.Obl.Piccirillo__leeKnotHomologyDimension
open CompanionCut CompanionFrontiers
open scoped Classical
noncomputable section

def cornerNode (j : Crossing braid) (k : Fin 4) : Node braid := braidWires.repr (port j k)

private theorem first_incident : ∀ j : Crossing braid, incident j (cornerNode j 0) := by
  unfold incident atCrossing
  decide +kernel

def arcChart : CornerChart braid where
  point := cornerNode
  detects z a h := by
    funext p
    let e := endpoint (braidWires.arc p) false
    have ha : port e.1 e.2 = braidWires.arc p := (arc_endpoint _ false).1
    have hz := h e.1 e.2
    change z.2 (circleOf z.1 (braidWires.repr (port e.1 e.2))) =
      a.2 (circleOf a.1 (braidWires.repr (port e.1 e.2))) at hz
    rw [ha,braidWires.circle_repr,braidWires.circle_repr] at hz
    exact hz
  saddle a j mono := mono _ (first_incident j)

/-- Actual tensor order. The right half is scanned back from the end of
the cutting order, after the left half in the terminal tensor product. -/
def order : Crossing braid ≃ Fin 62 :=
  CompanionDegrees.crossingIndex.symm.trans finSumFinEquiv

@[simp] theorem order_left (k : Fin 31) : order (leftCrossing k) = Fin.castAdd 31 k := by
  change order (CompanionDegrees.crossingIndex (.inl k)) = _
  simp only [order,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

@[simp] theorem order_right (k : Fin 31) : order (rightCrossing k) = Fin.natAdd 31 k := by
  change order (CompanionDegrees.crossingIndex (.inr k)) = _
  simp only [order,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

abbrev word (a : Enhancement braid) : List Leaf := List.ofFn (arcChart.leaf order a)
abbrev sign (s : Resolution braid) : ℚ := CornerChart.sign order s

theorem signed_entry (z a : Enhancement braid) :
    ColoredWord.value (word z) (word a) =
      (sign z.1 : ℂ) * coloredMatrix braid z a * (sign a.1 : ℂ) :=
  arcChart.value order z a

theorem oriented_sign : sign CompanionDegrees.negative = 1 :=
  TangleSigns.marked_vertical _ _

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionWord
