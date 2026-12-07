-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCachedLift.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedPhase
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CachedLift

/-- The five 16-bit indices address the old, crossing and exterior matching
pairs and the two side selectors in the stage directory. -/
def index (ids j : ℕ) := (ids >>> (16*j)) % 65536

def portAt (cache : Lookups) (i : ℕ) (k : PortKey) : Bool :=
  i < cache.portBook.size && portCodec.key (cache.portBook.keys.get i) == k

def valid (bank : WordTape) (count i n a b : ℕ) : Bool :=
  i < count && ShapeBank.keyOK (bank.get i) n a b

private theorem valid_shape {bank : WordTape} {count i n a b : ℕ}
    (verified : ShapeBank.Valid bank count) (h : valid bank count i n a b = true) :
    (ShapeBank.shape (bank.get i)).Correct n a b := by
  obtain ⟨hi,key⟩ := Bool.and_eq_true_iff.mp h
  exact ShapeBank.correct verified (of_decide_eq_true hi) key

private theorem side_at {sides : WordTape} {c : Crossing} {l : Layout} {cache : Lookups}
    (sideCheck : ∀ i < cache.portBook.size, SideCache.validAt sides c l cache i = true)
    {i : ℕ} {k : PortKey} (hit : portAt cache i k = true) :
    let s := SideCache.decode l.size (sides.get i)
    s = Joint.fromKey c l cache k ∧ SideCache.Respects s l k.src (c.resolve k.bit) := by
  obtain ⟨bound,key⟩ := Bool.and_eq_true_iff.mp hit
  have eq : portCodec.key (cache.portBook.keys.get i) = k := beq_iff_eq.mp key
  have h := sideCheck i (of_decide_eq_true bound)
  simp only [SideCache.validAt,SideCache.read,eq,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,SideCache.respects_sound h.2⟩

def row (bank : WordTape) (count : ℕ) (sides : WordTape) (c : Crossing) (l : Layout)
    (cache : Lookups) (ids : ℕ) (q : LiftKey) (terms : List (ℕ × ℕ × ℤ)) : Bool :=
  let ka : PortKey := ⟨q.src,q.low⟩
  let kb : PortKey := ⟨q.dst,q.high⟩
  let sa := sides.get (index ids 3)
  let sb := sides.get (index ids 4)
  let read := fun j => ShapeBank.shape (bank.get (index ids j))
  portAt cache (index ids 3) ka && portAt cache (index ids 4) kb &&
    l.oldSize ≤ l.size &&
    valid bank count (index ids 0) l.oldSize q.src q.dst &&
    valid bank count (index ids 1) (l.size-l.oldSize) (c.resolve q.low) (c.resolve q.high) &&
    valid bank count (index ids 2) l.outerPorts.length (SideCache.decode l.size sa).matching
      (SideCache.decode l.size sb).matching &&
    (read 2).count ≤ 8 &&
    terms.all (fun p => p.1 < 2^(SideCache.decode l.size sa).count) &&
    CachedPhase.check l (read 0) (read 1) (read 2) sa sb q.dots q.label terms

private theorem row_sound {bank : WordTape} {count : ℕ} {sides : WordTape} {c : Crossing} {l : Layout}
    {cache : Lookups} (verified : ShapeBank.Valid bank count)
    (sideCheck : ∀ i < cache.portBook.size, SideCache.validAt sides c l cache i = true)
    (ids : ℕ) (q : LiftKey) (terms : List (ℕ × ℕ × ℤ)) (ok : row bank count sides c l cache ids q terms = true) :
    Joint.liftCheck l q.src q.dst (c.resolve q.low) (c.resolve q.high) q.dots q.label
      (Joint.fromKey c l cache ⟨q.src,q.low⟩) (Joint.fromKey c l cache ⟨q.dst,q.high⟩) terms = true := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨sa,sb,width,old,leaf,outside,small,_,checked⟩ := ok
  have ⟨ea,ha⟩ := side_at sideCheck sa
  have ⟨eb,hb⟩ := side_at sideCheck sb
  have h := CachedPhase.sound width small (valid_shape verified old) (valid_shape verified leaf)
    (valid_shape verified outside) ha hb q.dots q.label terms checked
  simpa only [ea,eb] using h

def check (bank : WordTape) (count : ℕ) (sides indices : WordTape) (c : Crossing)
    (l : Layout) (cache : Lookups) (i : ℕ) : Bool :=
  row bank count sides c l cache (indices.get i) (liftCodec.key (cache.liftBook.keys.get i))
    (liftCodec.unpack (cache.liftBook.values.get i))

theorem sound {bank : WordTape} {count : ℕ} {sides indices : WordTape} {c : Crossing}
    {l : Layout} {cache : Lookups} (verified : ShapeBank.Valid bank count)
    (sideCheck : ∀ i < cache.portBook.size, SideCache.validAt sides c l cache i = true)
    {i : ℕ} (h : check bank count sides indices c l cache i = true) : Joint.entryCheck c l cache i = true :=
  row_sound verified sideCheck _ _ _ h

/-- The same packed row certifies the ordinary label bound used to index
the children of each source generator. -/
theorem labels {bank : WordTape} {count : ℕ} {sides indices : WordTape} {c : Crossing}
    {l : Layout} {cache : Lookups}
    (sideCheck : ∀ i < cache.portBook.size, SideCache.validAt sides c l cache i = true)
    {i : ℕ} (ok : check bank count sides indices c l cache i = true) : labelCheck c l cache i = true := by
  simp only [check,row,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨hit,_,_,_,_,_,_,bound,_⟩ := ok
  have ⟨eq,_⟩ := side_at sideCheck hit
  rw [eq] at bound
  exact bound

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CachedLift
