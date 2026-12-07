-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForest.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestDirectory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCoverage

/- Ported from this LOT tree, o134/x0351 at 5eaba27, DiskForest.lean. -/

/-! Match the readout on each numerical disk with the component forest of
o145/x0342. The packed layout and transition records follow DiskMatchingData
and DiskMatchingLedger at 97275e5 on o145/x0319. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Forest
open Joint

structure Row where
  target : Matching
  root : ℕ
  closed : ℕ

/-- The ledger stores the vertical smoothing first. -/
def row (D : Directory) (j : ℕ) (v : Bool) : Row :=
  let record := D.records.getD (2*j + (if v then 0 else 1)) 0
  ⟨D.after.getD (record % 256) 0,(record >>> 8) % 2^64,record >>> 264⟩

def selectorOK (n o : ℕ) (r : Row) (S : Side) (i : ℕ) : Bool :=
  let j := S.selector.getD i 0
  if j < n then mate r.root i == mate r.root (mate o j)
  else j = n && S.count = 1 && mate r.root i == r.closed

def checkPort (D : Directory) (c : Crossing) (l : Layout) (books : Lookups) (i : ℕ) : Bool :=
  let k := portCodec.key (books.portBook.keys.get i)
  let j := D.indices.getD i 0
  let v := k.bit == c.negative
  let R := row D j v
  let S := side l k.src (c.resolve k.bit) (portCodec.unpack (books.portBook.values.get i))
  j < D.before.size && D.before.getD j 0 == k.src && S.matching == R.target &&
    S.count == (if R.closed = 16 then 0 else 1) &&
    (List.range l.size).all (selectorOK l.outerPorts.length D.output R S)

/-- What the indexed forest says about an actual port lookup. -/
structure OnRecord (D : Directory) (c : Crossing) (l : Layout) (k : PortKey) (S : Side) : Prop where
  index : ∃ j < D.before.size,
    let r := row D j (k.bit == c.negative)
    D.before.getD j 0 = k.src ∧ S.matching = r.target ∧ S.count = (if r.closed = 16 then 0 else 1) ∧
      ∀ i < l.size, selectorOK l.outerPorts.length D.output r S i = true

theorem on_hit (D : Directory) (c : Crossing) (l : Layout) (books : Lookups)
    (verified : ∀ i < books.portBook.size, checkPort D c l books i = true) (k : PortKey)
    (hit : books.portBook.hit portCodec k = true) :
    OnRecord D c l k (side l k.src (c.resolve k.bit) (books.portBook.read portCodec (c.matchPorts l) k)) := by
  obtain ⟨i,hi,hk,hr⟩ := books.portBook.get_hit portCodec (c.matchPorts l) k hit
  have h := verified i hi
  simp only [checkPort,hk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rw [hr]
  exact ⟨_,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,fun _ hn => List.all_eq_true.mp h.2 _ (List.mem_range.mpr hn)⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Forest
