-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Packed.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Disk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTable

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

/-- The low two bytes are the quantum and homological gradings, biased by 64.
Zero records a state removed in an earlier pivot. -/
def readVertex (v : ℕ) : Vertex :=
  if v = 0 then default else
    ⟨v >>> 16, (((v >>> 8) % 256 : ℕ) : ℤ) - 64, ((v % 256 : ℕ) : ℤ) - 64⟩

/-- A 24-bit incoming term has a 13-bit source ID, a six-bit dot mask and
a five-bit coefficient biased by 16. Each retained coefficient is nonzero. -/
def readTerm (v : ℕ) : Term :=
  ⟨v % 8192, (v >>> 13) % 64, (((v >>> 19) % 32 : ℕ) : ℤ) - 16⟩

def readMany : ℕ → ℕ → List Term
  | 0, _ => []
  | n+1, v => readTerm v :: readMany n (v >>> 24)

def readIncoming (v : ℕ) : List Term :=
  if v = 0 then [] else readMany (v.log2 / 24 + 1) v

/-- The generator IDs are the positions before the last cancellation pass. -/
structure DiskTable where
  vertices : DiskReplay.Pages
  rows : DiskReplay.Pages
  oriented : ℕ
  mark : List Term

def ofReplayTerm (t : DiskReplay.Term) : Term := ⟨t.src,t.dots,t.coeff⟩

/-- View the tables checked by the crossing replay through the closure reader. -/
def DiskTable.fromReplay (t : DiskReplay.Table) : DiskTable :=
  ⟨t.vertices,t.rows,t.oriented,t.mark.map ofReplayTerm⟩

theorem readMany_replay (n v : ℕ) : readMany n v = (DiskReplay.readMany n v).map ofReplayTerm := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [readMany,DiskReplay.readMany,List.map_cons,ih]
    rfl

theorem readIncoming_replay (v : ℕ) : readIncoming v = (DiskReplay.readIncoming v).map ofReplayTerm := by
  unfold readIncoming DiskReplay.readIncoming
  split
  · rfl
  · exact readMany_replay _ _

def tableAt (t : DiskReplay.Pages) (i : ℕ) : ℕ :=
  t.get i

def DiskTable.live (t : DiskTable) (i : ℕ) : Bool := tableAt t.vertices i != 0

def DiskTable.disk (t : DiskTable) : Disk where
  vertex i := readVertex (tableAt t.vertices i)
  incoming i := readIncoming (tableAt t.rows i)
  oriented := t.oriented
  mark := t.mark

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
