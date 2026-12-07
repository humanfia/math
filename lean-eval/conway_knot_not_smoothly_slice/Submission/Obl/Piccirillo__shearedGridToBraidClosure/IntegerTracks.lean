-- Adapted from o134, session x0290, e963bbf, IntegerTracks.lean.
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.LinearMovie

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerTracks

open Submission.Lib.KirbyBands LinearMovie

structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ

structure Sample where
  initial : Vec
  final : Vec

abbrev Span := Sample × Sample

def unitX : Vec := ⟨1,0,0⟩
def unitY : Vec := ⟨0,1,0⟩
def unitZ : Vec := ⟨0,0,1⟩
def axes := [unitX,unitY,unitZ]
def Vec.neg (v : Vec) : Vec := ⟨-v.x,-v.y,-v.z⟩
def Vec.dot (d p : Vec) : ℤ := d.x*p.x + d.y*p.y + d.z*p.z

def Vec.point (v : Vec) (s : ℕ) : Point := ![(v.x : ℚ)/s, (v.y : ℚ)/s, (v.z : ℚ)/s]
def tracks (vs : List Sample) (s t : ℕ) : Tracks vs.length :=
  fun i => ((vs[i.val]).initial.point s, (vs[i.val]).final.point t)

def spans (vs : List Sample) : List Span := vs.zip (vs.rotate 1)

def increasing (d : Vec) (e : Span) := decide
  (d.dot e.1.initial < d.dot e.2.initial ∧ d.dot e.1.final < d.dot e.2.final)

def regular (ds : List Vec) (e : Span) := ds.any fun d => increasing d e || increasing d.neg e

private def ordered (a b c e : ℤ) := decide (a < c ∧ a ≤ e ∧ b ≤ c ∧ b ≤ e)

private def separatedAlong (f : Vec → ℤ) (e h : Span) :=
  (ordered (f e.1.initial) (f e.2.initial) (f h.1.initial) (f h.2.initial) &&
   ordered (f e.1.final) (f e.2.final) (f h.1.final) (f h.2.final)) ||
  (ordered (f h.1.initial) (f h.2.initial) (f e.1.initial) (f e.2.initial) &&
   ordered (f h.1.final) (f h.2.final) (f e.1.final) (f e.2.final))

def separated (directions : List Vec) (e f : Span) :=
  separatedAlong Vec.x e f || separatedAlong Vec.y e f || separatedAlong Vec.z e f ||
    directions.any (fun d => separatedAlong (Vec.dot d) e f)

/-- Check an initial block of rows in the upper triangle of the edge-pair table. -/
def rows (directions : List Vec) : ℕ → List Span → Bool
  | 0, _ => true
  | _+1, [] => true
  | k+1, e::es => es.all (separated directions e) && rows directions k es

theorem rows_add (ds : List Vec) (i j : ℕ) (es : List Span) :
    rows ds (i+j) es = (rows ds i es && rows ds j (es.drop i)) := by
  induction i generalizing es with
  | zero => simp [rows]
  | succ i ih =>
    cases es with
    | nil => cases j <;> rfl
    | cons e es => simp [rows,Nat.succ_add,ih,Bool.and_assoc]

private theorem rows_pairs {ds : List Vec} (es : List Span) {k : ℕ} (hk : es.length ≤ k)
    (h : rows ds k es = true) :
    es.Pairwise fun e f => separated ds e f = true := by
  induction es generalizing k with
  | nil => exact .nil
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (List.all_eq_true.mp ha) (ih (by simpa using hk) ht)

private theorem dot_point (d p : Vec) (n : ℕ) :
    LinearMovie.dot (d.point 1) (p.point n) = (d.dot p : ℚ)/n := by
  simp [LinearMovie.dot,Vec.point,Vec.dot]
  ring

private theorem lt_cast {d p q : Vec} {n : ℕ} (hn : 0 < n) (h : d.dot p < d.dot q) :
    LinearMovie.dot (d.point 1) (p.point n) < LinearMovie.dot (d.point 1) (q.point n) := by
  rw [dot_point,dot_point]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hn)

private theorem le_cast {d p q : Vec} {n : ℕ} (hn : 0 < n) (h : d.dot p ≤ d.dot q) :
    LinearMovie.dot (d.point 1) (p.point n) ≤ LinearMovie.dot (d.point 1) (q.point n) := by
  rw [dot_point,dot_point]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast hn.le)

private def liftSample (a : Sample) (s t : ℕ) : Track := (a.initial.point s, a.final.point t)

private theorem ordered_cast {s : ℕ} (hs : 0 < s) {d a b c e : Vec}
    (h : ordered (d.dot a) (d.dot b) (d.dot c) (d.dot e) = true) :
    Before (d.point 1) (a.point s) (b.point s) (c.point s) (e.point s) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true h
  exact ⟨lt_cast hs h₁,le_cast hs h₂,le_cast hs h₃,le_cast hs h₄⟩

private theorem separated_cast {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    {ds : List Vec} {e f : Span} (h : separated ds e f = true) :
    ∃ d, BothBefore d (liftSample e.1 s t) (liftSample e.2 s t)
        (liftSample f.1 s t) (liftSample f.2 s t) ∨
      BothBefore d (liftSample f.1 s t) (liftSample f.2 s t)
        (liftSample e.1 s t) (liftSample e.2 s t) := by
  have pick : ∃ d : Vec, separatedAlong (Vec.dot d) e f = true := by
    simp only [separated,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with ((h|h)|h)|⟨d,_,h⟩
    · exact ⟨unitX,by simpa [separatedAlong,Vec.dot,unitX] using h⟩
    · exact ⟨unitY,by simpa [separatedAlong,Vec.dot,unitY] using h⟩
    · exact ⟨unitZ,by simpa [separatedAlong,Vec.dot,unitZ] using h⟩
    · exact ⟨d,h⟩
  obtain ⟨d,hd⟩ := pick
  refine ⟨d.point 1,?_⟩
  simp only [separatedAlong,Bool.or_eq_true,Bool.and_eq_true] at hd
  exact hd.imp (fun h => ⟨ordered_cast hs h.1, ordered_cast ht h.2⟩)
    (fun h => ⟨ordered_cast hs h.1, ordered_cast ht h.2⟩)

private theorem span_at {p : List Sample} [NeZero p.length] (i : Fin p.length) :
    (spans p)[i.val]'(by simp [spans]) = (p[i.val],p[(i+1).val]) := by
  have one : 0 < p.length := NeZero.pos _
  simp [spans,List.getElem_rotate,Fin.val_add,Nat.add_mod_mod]

theorem certificate (p : List Sample) (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    [NeZero p.length] (hlen : 3 ≤ p.length) (ds : List Vec)
    (hr : (spans p).all (regular (axes ++ ds)) = true)
    (hp : rows ds p.length (spans p) = true) : Certificate (tracks p s t) := by
  constructor
  · exact hlen
  · intro i
    have em := List.getElem_mem (l := spans p) (n := i.val) (by simp [spans])
    rw [span_at] at em
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr _ em)
    rcases Bool.or_eq_true_iff.mp hd with h|h
    · obtain ⟨a,b⟩ := of_decide_eq_true h
      exact ⟨d.point 1, lt_cast hs a, lt_cast ht b⟩
    · obtain ⟨a,b⟩ := of_decide_eq_true h
      exact ⟨d.neg.point 1, lt_cast hs a, lt_cast ht b⟩
  · intro i j hij
    have h := List.pairwise_iff_getElem.mp (rows_pairs _ (by simp [spans]) hp)
      i.val j.val (by simp [spans]) (by simp [spans]) hij
    rw [span_at,span_at] at h
    exact separated_cast (e := (p[i.val],p[(i+1).val])) (f := (p[j.val],p[(j+1).val])) hs ht h

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.IntegerTracks
