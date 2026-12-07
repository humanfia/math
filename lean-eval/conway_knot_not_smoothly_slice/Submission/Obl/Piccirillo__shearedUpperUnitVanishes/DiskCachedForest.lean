-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCachedForest.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Forest

private def cachedSelector (size n output : ℕ) (r : Row) (w x : ℕ) : Bool :=
  let t := SideCache.selector size w x
  if t < n then mate r.root x == mate r.root (mate output t)
  else t = n && (w >>> 64) % 256 = 1 && mate r.root x == r.closed

private theorem selector_eq (size n output : ℕ) (r : Row) (w : ℕ) :
    selectorOK n output r (SideCache.decode size w) = cachedSelector size n output r w := by
  funext x
  simp only [selectorOK,SideCache.selector_eq,cachedSelector]
  rfl

/-- Check an indexed forest against the side selectors already certified at
this crossing. The slot check ties the book read to its stored value. -/
def cachedPort (sides : WordTape) (D : Directory) (c : Crossing) (l : Layout)
    (books : Lookups) (i : ℕ) : Bool :=
  let k := portCodec.key (books.portBook.keys.get i)
  let j := D.indices.getD i 0
  let r := row D j (k.bit == c.negative)
  let w := sides.get i
  let count := (w >>> 64) % 256
  books.portBook.index.guess (portCodec.code k) == i &&
    (j < D.before.size && D.before.getD j 0 == k.src && w % (2^64) == r.target &&
    count == (if r.closed = 16 then 0 else 1) &&
    (List.range l.size).all (cachedSelector l.size l.outerPorts.length D.output r w))

theorem cachedPort_sound {sides : WordTape} {D : Directory} {c : Crossing} {l : Layout}
    {books : Lookups} {i : ℕ} (hi : i < books.portBook.size)
    (verified : SideCache.validAt sides c l books i = true)
    (h : cachedPort sides D c l books i = true) : checkPort D c l books i = true := by
  let k := portCodec.key (books.portBook.keys.get i)
  obtain ⟨hit,checks⟩ := Bool.and_eq_true_iff.mp h
  have key : books.portBook.index.guess (portCodec.code k) = i := beq_iff_eq.mp hit
  have stored : books.portBook.read portCodec (c.matchPorts l) k =
      portCodec.unpack (books.portBook.values.get i) := by simp [Book.read,key,hi,k]
  have eq : SideCache.decode l.size (sides.get i) =
      Joint.side l k.src (c.resolve k.bit) (portCodec.unpack (books.portBook.values.get i)) := by
    have side := of_decide_eq_true (Bool.and_eq_true_iff.mp verified).1
    change SideCache.decode l.size (sides.get i) =
      Joint.side l k.src (c.resolve k.bit) (books.portBook.read portCodec (c.matchPorts l) k) at side
    rwa [stored] at side
  dsimp only [checkPort]
  rw [← eq, selector_eq]
  exact checks

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Forest
