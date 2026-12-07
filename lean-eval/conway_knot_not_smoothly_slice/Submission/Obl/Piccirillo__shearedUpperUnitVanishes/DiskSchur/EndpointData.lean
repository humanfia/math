-- Endpoint definitions from DiskSchur/Incidence, RowView, IncomingPacked and
-- SchurViewData on o161/x0466 at 3777de19. These adapt this LOT tree, o059/x0206
-- at c89802c and o145 at 8620f1f (the 24-bit incoming format is from o145 at 6c61f6e).
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTableData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

def Stage.columnsAt (S : Stage) (final : Bool) := if final then S.after else S.before

def Stage.keepColumn (S : Stage) (final : Bool) (i : Nat) : Bool :=
  if final then S.role i == 0 else S.role i % 2 == 0

def Stage.keepRow (S : Stage) (final : Bool) (z : Nat) : Bool :=
  if final then S.role z == 0 else decide (S.role z = 0 ∨ S.role z % 2 = 1)

/-- An incoming-row disk table as used by the unreduced crossing extension
and by the terminal closure. Zero vertex words denote deleted generators. -/
structure RowView where
  size : Nat
  width : Nat
  vertexWord : Nat → Nat
  rows : Nat → Row
  orientation : Nat
  mark : Row

def RowView.incoming (t : RowView) (z : Nat) : Row := if z = t.size then t.mark else t.rows z

/-- Restore the raw packed matching, keeping the two biased grading bytes. -/
def Stage.rawVertexWord (S : Stage) (i : Nat) : Nat := S.rawMatching i * 65536 + S.vertex i % 65536

def Stage.expectedVertex (S : Stage) (final : Bool) (i : Nat) : Nat :=
  if final = true ∧ S.role i ≠ 0 then 0 else S.rawVertexWord i

def incomingFields : Nat → Nat → Row
  | 0, _ => []
  | n+1, w =>
    ⟨w % 8192,(w >>> 13) % 64,(((w >>> 19) % 32 : Nat) : Int) - 16⟩ ::
      incomingFields n (w >>> 24)

def incomingWord (w : Nat) : Row := if w = 0 then [] else incomingFields (w.log2 / 24 + 1) w

def RowView.fromPacked (size width : Nat) (vertices rows : Bank) (orientation : Nat) (mark : Row) : RowView :=
  ⟨size,width,readBank vertices,fun i => incomingWord (readBank rows i),orientation,mark⟩

def fromTerm (x : DiskReplay.Term) : Term := ⟨x.src,x.dots,x.coeff⟩

/-- Interpret the 24-bit incoming-row tables with their original IDs as the
endpoint view for the projected Schur replay. -/
def view (t : DiskReplay.Table) : RowView := RowView.fromPacked t.size t.boundary.length t.vertices t.rows
  t.oriented (t.mark.map fromTerm)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
