-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurViewData.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.IncomingPacked
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTable

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

theorem incoming_fields (n w : ℕ) :
    incomingFields n w = (DiskReplay.readMany n w).map fromTerm := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [incomingFields,DiskReplay.readMany,List.map_cons,ih]; rfl

theorem incoming_word (w : ℕ) : incomingWord w = (DiskReplay.readIncoming w).map fromTerm := by
  unfold incomingWord DiskReplay.readIncoming
  split
  · rfl
  · exact incoming_fields ..

theorem view_rows (t : DiskReplay.Table) (i : ℕ) : (view t).rows i = (t.incoming i).map fromTerm :=
  incoming_word _

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
