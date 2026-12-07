-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/OrientedDiskScan.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry

/- The two marked rows use the vertical smoothing at every crossing. The
four births below and the five boundary circles use exactly the coordinate
order of the two-disk computation shared on o145/issue/disk-computation. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.OrientedDiskScan

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry

set_option maxHeartbeats 2000000
set_option maxRecDepth 25000

private def leftIdx : Array ℕ := #[0, 0, 0, 1, 2, 1, 2, 1, 4, 3, 4, 4, 1, 3, 2, 3, 4, 2, 2, 12, 7, 37, 23, 23, 28, 14, 0, 19, 18, 23, 24, 16]
private def leftQ : Array ℤ := #[0, -1, -2, -3, -2, -3, -4, -5, -4, -3, -4, -3, -4, -3, -4, -2, -1, -2, -1, -2, -3, -4, -5, -6, -7, -8, -7, -6, -5, -6, -7, -7]

private def rightIdx : Array ℕ := #[0, 0, 0, 1, 0, 5, 6, 4, 3, 3, 5, 25, 34, 37, 37, 37, 23, 24, 24, 17, 31, 33, 34, 35, 27, 25, 24, 24, 19, 18, 18, 18]
private def rightQ : Array ℤ := #[0, 1, 2, 3, 2, 1, 1, 0, -1, 0, 1, 0, 0, -1, -2, -1, -2, -1, 0, -1, 0, -1, -2, -1, 0, 1, 2, 1, 2, 3, 2, 3]


def index (r : Bool) (n : Fin 32) : ℕ := (if r then rightIdx else leftIdx).getD n.val 0

def quantum (r : Bool) (n : Fin 32) : ℤ := (if r then rightQ else leftQ).getD n.val 0

def word (r : Bool) (n : Fin 32) : ℕ := (codes r n).getD (index r n) 0

def recorded (r : Bool) (i : Fin 31) : Move := (stage r i).transition (index r i.castSucc) true

theorem index_lt : ∀ r n, index r n < (codes r n).size := by decide +kernel

theorem row_checked : ∀ r i, (stage r i).RowOK (index r i.castSucc) true := by decide +kernel

theorem next_index : ∀ r i, (stage r i).next (index r i.castSucc) true = index r i.succ := by decide +kernel

theorem next_word : ∀ r i, (recorded r i).source = word r i.castSucc ∧
    (recorded r i).target = word r i.succ := by decide +kernel

theorem start : ∀ r, word r 0 = 0 ∧ quantum r 0 = 0 := by decide +kernel

theorem quantum_step : ∀ r i, quantum r i.succ = quantum r i.castSucc +
    quantumAt negative (cell r i) + (ClosedCount (recorded r i) : ℤ) := by decide +kernel

theorem terminal : word false 31 = 35472494136186 ∧ word true 31 = 35609997839226 ∧
    quantum false 31 = -7 ∧ quantum true 31 = 3 := by decide +kernel

/-- Each newly closed component is numbered by its least slot in the old
boundary followed by the four new corners. -/
theorem births : ∀ r i, (recorded r i).closed =
    (if r then (if i.val = 5 ∨ i.val = 11 then 0 else 16)
     else (if i.val = 14 then 4 else if i.val = 30 then 5 else 16)) := by decide +kernel

def birthArc (r : Bool) (i : Fin 31) (h : (recorded r i).closed < Size (layout r i)) : BraidArc :=
  decode (key r i ⟨(recorded r i).closed,h⟩)

private def representatives : Array ℕ := #[85,59,22,12,8,9,10,39,45]
private def columns : Array (Fin 9) := #[8,7,0,1,3,4,2,5,6]
private def positions : Array (Fin 9) := #[2,3,6,4,5,7,8,1,0]

/-- First the two new circles in the left half, then the two in the
right half, finally the five circles of the matching overlay across the seam. -/
def repArc (i : Fin 9) := decode (representatives.getD i.val 0)

def columnOrder : Equiv.Perm (Fin 9) where
  toFun i := columns.getD i.val 0
  invFun i := positions.getD i.val 0
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem column_correct : ∀ k, (braidWires.repr (repArc k)).2.val = (columnOrder k).val := by
  decide +kernel

theorem born_reps :
    birthArc false 14 (by decide +kernel) = repArc 0 ∧ birthArc false 30 (by decide +kernel) = repArc 1 ∧
    birthArc true 5 (by decide +kernel) = repArc 2 ∧ birthArc true 11 (by decide +kernel) = repArc 3 := by
  decide +kernel

private def seamColumns : Array (Fin 9) := #[3,4,2,5,6,6,6,4,5,6,3,2]

theorem seam_columns : ∀ k, (braidWires.repr (seam k)).2.val = (seamColumns.getD k.val 0).val := by
  decide +kernel

open Submission.Obl.Piccirillo__leeFusionRetraction

def orientedCircles : Fin 9 ≃ Circle negative := columnOrder.trans (verticalCircles braid).symm

theorem oriented_column (k : Fin 9) :
    (verticalCircles braid) (orientedCircles k) = columnOrder k :=
  (verticalCircles braid).apply_symm_apply (columnOrder k)

theorem oriented_representative (k : Fin 9) :
    orientedCircles k = circleOf negative (braidWires.repr (repArc k)) := by
  apply (verticalCircles braid).injective
  exact (oriented_column k).trans (Fin.ext (column_correct k).symm)

/-- Evaluation of the two orientation characters in the actual disk order. -/
theorem orientation_color (o : Bool) (k : Fin 9) :
    orientationColor braid o (orientedCircles k) = (o ^^ decide ((columnOrder k).val % 2 = 1)) := by
  exact congrArg (fun c : Fin braid.strands => o ^^ decide (c.val % 2 = 1)) (oriented_column k)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.OrientedDiskScan
