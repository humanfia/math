-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCoverage.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookup

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskCoverage.lean. -/

/-! Every query contributing to an expanded row or to the orientation is a
hit in the corresponding certified local surface table. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

namespace Book

def hit {Q V : Type} [DecidableEq Q] (b : Book) (codec : Codec Q V) (q : Q) : Bool :=
  let i := b.index.guess (codec.code q)
  decide (i < b.size ∧ codec.key (b.keys.get i) = q)

theorem get_hit {Q V : Type} [DecidableEq Q] (b : Book) (c : Codec Q V) (f : Q → V) (q : Q)
    (h : b.hit c q = true) : ∃ i < b.size,
      c.key (b.keys.get i) = q ∧ b.read c f q = c.unpack (b.values.get i) := by
  obtain ⟨hi,he⟩ := of_decide_eq_true h
  exact ⟨_,hi,he,by simp only [read,hi,he,and_self,ite_true]⟩

end Book

namespace Coverage

def validTerm (t : Table) (z : Term) : Bool := z.src < t.size && t.live z.src && z.dots < 128

def query (t : Table) (a : Term) (b : Matching) (low high : Bool) (y : ℕ) : LiftKey :=
  ⟨(t.vertex a.src).matching,b,low,high,a.dots,y⟩

def fromRow (b : Book) (t : Table) (z : Child) : Bool :=
  let m := (t.vertex z.parent).matching
  (t.incoming z.parent).all (fun a => validTerm t a && b.hit liftCodec (query t a m z.bit z.bit z.label)) &&
    (if z.bit then b.hit liftCodec ⟨m,m,false,true,0,z.label⟩ else true)

def fromMark (b : Book) (c : Crossing) (t : Table) : Bool :=
  t.mark.all (fun a => validTerm t a && b.hit liftCodec (query t a t.oriented c.negative c.negative 0))

structure Covered (b : Book) (c : Crossing) (t u : Table) (chart : IndexChart) : Prop where
  rows : ∀ i < u.size, fromRow b t (chart.fromId i) = true
  mark : fromMark b c t = true

theorem Covered.old {b : Book} {c : Crossing} {t u : Table} {chart : IndexChart}
    (ok : Covered b c t u chart) (i : ℕ) (hi : i < u.size) (a : Term)
    (ha : a ∈ t.incoming (chart.fromId i).parent) :
    validTerm t a = true ∧
      b.hit liftCodec (query t a (t.vertex (chart.fromId i).parent).matching
        (chart.fromId i).bit (chart.fromId i).bit (chart.fromId i).label) = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ok.rows i hi)).1 a ha)

theorem Covered.edge {b : Book} {c : Crossing} {t u : Table} {chart : IndexChart}
    (ok : Covered b c t u chart) {i : ℕ} (hi : i < u.size) (h : (chart.fromId i).bit = true) :
    let z := chart.fromId i
    let m := (t.vertex z.parent).matching
    b.hit liftCodec ⟨m,m,false,true,0,z.label⟩ = true := by
  have hr := (Bool.and_eq_true_iff.mp (ok.rows i hi)).2
  simpa [h] using hr

theorem Covered.marked {b : Book} {c : Crossing} {t u : Table} {chart : IndexChart}
    (ok : Covered b c t u chart) (a : Term) (ha : a ∈ t.mark) :
    validTerm t a = true ∧ b.hit liftCodec (query t a t.oriented c.negative c.negative 0) = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.mark a ha)

end Coverage
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
