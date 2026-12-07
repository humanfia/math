-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/WitnessSites.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TypedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalTables
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Primitive

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

def boundedRow (z : BasisState) :=
  decide (z.left < leftDisk.capacity ∧ z.right < rightDisk.capacity) &&
    rowDegree leftDisk.data rightDisk.data z

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem primitive_bounded : primitive.all (fun t => boundedRow t.1) = true := by
  decide +kernel

/-- Each selected row is an actual pair of surviving generators. Its
differential is homogeneous of homological degree one. -/
theorem witness_sites (t : BasisState × ℤ) (ht : t ∈ primitive) :
    ∃ p : SemanticDisk.Site leftDisk × SemanticDisk.Site rightDisk,
      named leftDisk rightDisk p t.1.label = t.1 ∧ rowDegree leftDisk.data rightDisk.data t.1 = true := by
  have bounds := List.all_eq_true.mp primitive_bounded t ht
  have live := List.all_eq_true.mp primitive_live t ht
  simp only [boundedRow,Bool.and_eq_true,decide_eq_true_eq] at bounds
  simp only [Bool.and_eq_true] at live
  exact ⟨(⟨⟨t.1.left,bounds.1.1⟩,live.1⟩,⟨⟨t.1.right,bounds.1.2⟩,live.2⟩),rfl,bounds.2⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
