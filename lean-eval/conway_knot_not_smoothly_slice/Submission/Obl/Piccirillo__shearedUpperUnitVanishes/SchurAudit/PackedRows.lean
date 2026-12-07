-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/PackedRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Audit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit

def pickIncoming (n w k : ℕ) : Option Term :=
  if k < n then
    let v := w >>> (24*k)
    some ⟨v % 8192,(v >>> 13) % 64,(((v >>> 19) % 32 : ℕ) : ℤ) - 16⟩
  else none

private theorem pickIncoming_eq (n w k : ℕ) :
    pickIncoming n w k = (incomingFields n w)[k]? := by
  induction n generalizing w k with
  | zero => simp [pickIncoming,incomingFields]
  | succ n ih =>
    cases k with
    | zero => simp [pickIncoming,incomingFields]
    | succ k =>
      rw [incomingFields,List.getElem?_cons_succ,← ih]
      simp only [pickIncoming,Nat.succ_lt_succ_iff,Nat.mul_succ,
        Nat.add_comm (24*k) 24,Nat.shiftRight_add]

def incomingAt (w k : ℕ) : Option Term :=
  if w = 0 then none else pickIncoming (w.log2 / 24 + 1) w k

theorem incomingAt_eq (w k : ℕ) : incomingAt w k = (incomingWord w)[k]? := by
  unfold incomingAt incomingWord
  split
  · simp
  · exact pickIncoming_eq ..

def rowAccess (t : DiskReplay.Table) : Access (view t).incoming where
  read z k := if z = t.size then (view t).mark[k]? else incomingAt (DiskReplay.entry t.rows z) k
  mem z k a h := by
    apply List.mem_of_getElem? (i := k)
    by_cases eq : z = t.size
    · exact (by simpa only [eq,RowView.incoming,show (view t).size = t.size from rfl,
          ite_true] using h)
    · rw [ite_eq_right eq,incomingAt_eq] at h
      change (if z = t.size then (view t).mark else (view t).rows z)[k]? = some a
      rw [ite_eq_right eq]
      exact h

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit
