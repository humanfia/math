-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Table.lean.
import Mathlib.Data.Nat.Notation

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate

/-- Index a finite coordinate table by successive low bits. -/
inductive Table (α : Type)
  | entry (x : α)
  | branch (even odd : Table α)

def Table.lookup {α} : Table α → ℕ → α
  | .entry x, _ => x
  | .branch l r, i => if i % 2 = 0 then l.lookup (i/2) else r.lookup (i/2)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate
