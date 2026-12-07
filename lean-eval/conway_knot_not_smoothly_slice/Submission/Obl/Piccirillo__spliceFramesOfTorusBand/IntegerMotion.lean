-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at e77e3cd,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/IntegerMotion.lean.
-- Adapted from o132/x0289, commit d469aa0, IntegerMotion.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.LinearMotion

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMotion

open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Lib.KirbyEarChecks (project)

abbrev Track := Vertex × Vertex
abbrev Edge := Track × Track

private def value (p : Track) : LinearMotion.Track := (p.1.point,p.2.point)
def rationalEdge (e : Edge) : LinearMotion.EdgeTrack := (value e.1,value e.2)
private def normal (l : Vec) : Point := ![(l.x : ℚ),(l.y : ℚ),(l.z : ℚ)]

private theorem project_normal (l : Vec) : project (normal l) = l.form := by
  funext p
  rfl

/-- A four-bit hint chooses a signed integer axis from the initial edge directions. -/
private def axis (h : ℕ) (e f : Edge) : Vec :=
  let u := dif e.2.1 e.1.1
  let v := dif f.2.1 f.1.1
  let z : Vec := ⟨0,0,1⟩
  let n := u.cross v
  let l := match h / 2 with
    | 0 => ⟨1,0,0⟩
    | 1 => ⟨0,1,0⟩
    | 2 => z
    | 3 => z.cross u
    | 4 => z.cross v
    | 5 => n
    | 6 => n.cross u
    | _ => (u.cross (dif f.1.1 e.1.1)).cross u
  if h % 2 = 0 then l else l.neg

private def ordered (l : Vec) (a b c d : Vertex) : Bool :=
  decide (delta l a c < 0 ∧ delta l a d ≤ 0 ∧ delta l b c ≤ 0 ∧ delta l b d ≤ 0)

private theorem ordered_sound {l a b c d} (h : ordered l a b c d = true) :
    LinearMotion.before (project (normal l)) (a.point,b.point) (c.point,d.point) = true := by
  simpa only [ordered,LinearMotion.before,decide_eq_true_eq,neg_delta,nonpos_delta,
    project_normal] using h

def pair (h : ℕ) (e f : Edge) : Bool :=
  let l := axis h e f
  ordered l e.1.1 e.2.1 f.1.1 f.2.1 && ordered l e.1.2 e.2.2 f.1.2 f.2.2

theorem pair_sound {h e f} (hp : pair h e f = true) :
    ∃ l, LinearMotion.separates l (rationalEdge e) (rationalEdge f) = true := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hp
  exact ⟨_,LinearMotion.constant_sep (Bool.and_eq_true_iff.mpr
    ⟨ordered_sound ha,ordered_sound hb⟩)⟩

private def row (e : Edge) (h : ℕ) : List Edge → Bool
  | [] => true
  | f::fs => pair (h % 16) e f && row e (h / 16) fs

private def table : List Edge → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | e::es, h::hs => row e h es && table es hs

private theorem row_sound {e h fs} (ok : row e h fs = true) :
    ∀ f ∈ fs, ∃ l, LinearMotion.separates l (rationalEdge e) (rationalEdge f) = true := by
  induction fs generalizing h with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact pair_sound ha
    · exact ih hb _ hg

private theorem table_sound {es hs} (ok : table es hs = true) :
    es.Pairwise (fun e f => ∃ l, LinearMotion.separates l (rationalEdge e) (rationalEdge f) = true) := by
  induction es generalizing hs with
  | nil => exact .nil
  | cons e es ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (row_sound ha) (ih hb)

private def edgeList {n : ℕ} [NeZero n] (v : Fin n → Track) : List Edge :=
  List.ofFn (fun i => (v i,v (i+1)))

/-- Check all pairs of half-open moving edges using homogeneous integer coordinates. -/
def check (p q : List Vertex) (rows : List ℕ) : Bool :=
  let es := p.zip q
  decide (3 ≤ p.length ∧ p.length = q.length) &&
    table (es.zip (es.rotate 1)) rows

def edgeTracks (p q : List Vertex) : List Edge :=
  let t := p.zip q
  t.zip (t.rotate 1)

-- Row-group assembly from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 6abb7b3,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/IntegerMotion.lean.
/-- Check a consecutive group of rows against all following edges. -/
private def firstRows : ℕ → List Edge → List ℕ → Bool
  | 0, _, _ => true
  | _+1, [], _ => true
  | _+1, _::_, [] => false
  | n+1, e::es, h::hs => row e h es && firstRows n es hs

private theorem table_of_firstRows {n es hs} (part : firstRows n es hs = true)
    (rest : table (es.drop n) (hs.drop n) = true) : table es hs = true := by
  induction n generalizing es hs with
  | zero => simpa using rest
  | succ n ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      cases hs with
      | nil => contradiction
      | cons h hs =>
        obtain ⟨test,next⟩ := Bool.and_eq_true_iff.mp part
        exact Bool.and_eq_true_iff.mpr ⟨test,ih next rest⟩

def group (p q : List Vertex) (rows : List ℕ) (start count : ℕ) : Bool :=
  firstRows count ((edgeTracks p q).drop start) (rows.drop start)

def remaining (p q : List Vertex) (rows : List ℕ) (start : ℕ) : Bool :=
  table ((edgeTracks p q).drop start) (rows.drop start)

theorem remaining_of_group {p q rows start count} (part : group p q rows start count = true)
    (rest : remaining p q rows (start+count) = true) : remaining p q rows start = true := by
  apply table_of_firstRows part
  simpa only [remaining,List.drop_drop,Nat.add_comm count start] using rest

theorem check_of_groups {p q rows} (size : 3 ≤ p.length ∧ p.length = q.length)
    (allRows : remaining p q rows 0 = true) : check p q rows = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true_eq.mpr size,by simpa only [remaining,List.drop_zero,edgeTracks] using allRows⟩

theorem checked_of_edges {p q : List Vertex} (len : 3 ≤ p.length ∧ p.length = q.length)
    (pairs : (edgeTracks p q).Pairwise (fun e f => ∃ l, LinearMotion.separates l (rationalEdge e) (rationalEdge f) = true)) :
    Motion (fun _ : Fin 1 => p.map Vertex.point) (fun _ => q.map Vertex.point) ∧
      Simple (p.map Vertex.point) ∧ Simple (q.map Vertex.point) := by
  let es := p.zip q
  have n : 3 ≤ es.length := by simp [es,←len.2,len.1]
  have : NeZero es.length := ⟨by omega⟩
  let v := fun i : Fin es.length => es[i.val]
  have edges : es.zip (es.rotate 1) = edgeList v := by
    apply List.ext_getElem
    · simp [edgeList]
    · intro i hi hj
      simp [edgeList,v,List.getElem_rotate,Fin.val_add]
  have ht : (edgeList v).Pairwise (fun e f => ∃ l, LinearMotion.separates l (rationalEdge e) (rationalEdge f) = true) := by
    rw [←edges]
    exact pairs
  have sep : LinearMotion.Separated (fun i => value (v i)) := by
    intro i j hij
    have h := List.pairwise_iff_getElem.mp ht
    simpa [edgeList,rationalEdge,LinearMotion.trackEdge] using
      h i.val j.val (by simp [edgeList]) (by simp [edgeList]) hij
  have left : (List.ofFn fun i => (value (v i)).1) = p.map Vertex.point := by
    have eq : es.map Prod.fst = p := List.map_fst_zip len.2.le
    apply (List.ofFn_getElem_eq_map es (fun t => t.1.point)).trans
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Vertex.point) eq
  have right : (List.ofFn fun i => (value (v i)).2) = q.map Vertex.point := by
    have eq : es.map Prod.snd = q := List.map_snd_zip len.2.ge
    apply (List.ofFn_getElem_eq_map es (fun t => t.2.point)).trans
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Vertex.point) eq
  rw [←left,←right]
  exact ⟨LinearMotion.motion n sep,LinearMotion.simple_first n sep,LinearMotion.simple_last n sep⟩

theorem checked {p q : List Vertex} {rows : List ℕ} (ok : check p q rows = true) :
    Motion (fun _ : Fin 1 => p.map Vertex.point) (fun _ => q.map Vertex.point) ∧
      Simple (p.map Vertex.point) ∧ Simple (q.map Vertex.point) := by
  obtain ⟨len,test⟩ := Bool.and_eq_true_iff.mp ok
  have len : 3 ≤ p.length ∧ p.length = q.length := of_decide_eq_true len
  exact checked_of_edges len (table_sound test)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMotion
