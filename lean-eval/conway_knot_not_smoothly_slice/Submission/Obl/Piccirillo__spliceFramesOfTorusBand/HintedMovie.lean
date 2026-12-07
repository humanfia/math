-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/HintedMovie.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMovie

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

theorem hintedFace_sound {h a c b p q} (hh : hintedFace h a c b p q = true) :
    faceClear a c b p q = true := by
  let test := fun k : Vec => separates k a c b p q || separates k.neg a c b p q
  have axis : test (hintAxis (h / 2) a c b p q) = true := by
    unfold hintedFace at hh
    dsimp only at hh
    split at hh <;> simp [test,hh]
  change (coordAxes.any test || test _ || List.any _ test) = true
  simp only [coordAxes,List.any_cons,List.any_nil,Bool.or_false]
  dsimp only [hintAxis] at axis
  split at axis <;> simp only [axis,Bool.true_or,Bool.or_true]

/-- Each low six-bit field describes a separating axis for one successive edge. -/
def hintedEdges (a c b p : Vertex) (h : ℕ) : List Vertex → Bool
  | [] => hintedFace (h % 64) a c b p a
  | q::tail => hintedFace (h % 64) a c b p q && hintedEdges a c b q (h / 64) tail

private theorem hintedEdges_sound {a c b p h} {vs : List Vertex}
    (hc : hintedEdges a c b p h vs = true) :
    ((p::vs).zip (vs++[a])).all (fun e => faceClear a c b e.1 e.2) = true := by
  induction vs generalizing p h with
  | nil => simpa using hintedFace_sound hc
  | cons q vs ih =>
    simp only [hintedEdges,Bool.and_eq_true] at hc
    simp [hintedFace_sound hc.1, ih hc.2]

/-- The largest signed projection of the triangle, stored as a homogeneous coordinate. -/
private structure Ceiling where
  value : Vertex → ℤ
  num : ℤ
  den : ℤ

private def makeCeiling (f : Vertex → ℤ) (a c b : Vertex) : Ceiling :=
  let upper (u v : Vertex) := if f u*v.den - f v*u.den < 0 then v else u
  let top := upper (upper a b) c
  ⟨f, f top, top.den⟩

private def Ceiling.clear (cut : Ceiling) (a b p q : Vertex) : Bool :=
  let low (v : Vertex) := cut.num*v.den-cut.value v*cut.den
  let u := low p
  let v := low q
  decide ((u < 0 ∨ u ≤ 0 ∧ p = b) ∧ (v < 0 ∨ v ≤ 0 ∧ q = a) ∧ (u < 0 ∨ v < 0))

private theorem ceiling_spec (l : Vec) (f : Vertex → ℤ)
    (hf : ∀ v, f v = l.dot v.toVec) (a c b p q : Vertex) :
    (makeCeiling f a c b).clear a b p q = separates l a c b p q := by
  obtain rfl : f = (fun v : Vertex => l.dot v.toVec) := funext hf
  rfl

private structure FaceBounds where
  xp : Ceiling
  xn : Ceiling
  yp : Ceiling
  yn : Ceiling
  zp : Ceiling
  zn : Ceiling
  outside : Ceiling
  inside : Ceiling

/-- The six coordinate directions and the two signed face normals are shared by all complementary edges. -/
private def faceBounds (a c b : Vertex) : FaceBounds :=
  let n := (dif c a).cross (dif b c)
  let mk (f : Vertex → ℤ) := makeCeiling f a c b
  ⟨mk (·.x), mk (fun v => -v.x), mk (·.y), mk (fun v => -v.y),
   mk (·.z), mk (fun v => -v.z), mk (fun v => n.dot v.toVec),
   mk (fun v => n.neg.dot v.toVec)⟩

private def boundedFace (box : FaceBounds) (h : ℕ) (a c b p q : Vertex) : Bool :=
  match h with
  | 0 => box.xp.clear a b p q
  | 1 => box.xn.clear a b p q
  | 2 => box.yp.clear a b p q
  | 3 => box.yn.clear a b p q
  | 4 => box.zp.clear a b p q
  | 5 => box.zn.clear a b p q
  | 6 => box.outside.clear a b p q
  | 7 => box.inside.clear a b p q
  | _ => hintedFace h a c b p q

private theorem boundedFace_eq (h : ℕ) (a c b p q : Vertex) :
    boundedFace (faceBounds a c b) h a c b p q = hintedFace h a c b p q := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    apply ceiling_spec
    intro v
    simp [Vec.dot,Vec.neg,hintAxis]
  | 6 | 7 => exact ceiling_spec _ _ (fun _ => rfl) a c b p q
  | _ + 8 => rfl

private def boundedEdges (box : FaceBounds) (a c b p : Vertex) (h : ℕ) : List Vertex → Bool
  | [] => boundedFace box (h % 64) a c b p a
  | q::tail => boundedFace box (h % 64) a c b p q && boundedEdges box a c b q (h / 64) tail

private theorem boundedEdges_eq (a c b p : Vertex) (h : ℕ) (vs : List Vertex) :
    boundedEdges (faceBounds a c b) a c b p h vs = hintedEdges a c b p h vs := by
  induction vs generalizing p h with
  | nil => exact boundedFace_eq _ ..
  | cons q vs ih => simp only [boundedEdges,hintedEdges,boundedFace_eq,ih]

def hintedEar (h : ℕ) (a c b : Vertex) (tail : List Vertex) : Bool :=
  let axis := middleAxis a c b
  !tail.isEmpty && decide (delta axis a c < 0 ∧ delta axis c b < 0) &&
    boundedEdges (faceBounds a c b) a c b b h tail

private theorem hintedEar_sound {a c b tail h} (he : hintedEar h a c b tail = true) :
    earTest a c b tail = true := by
  simp only [hintedEar,boundedEdges_eq,Bool.and_eq_true] at he
  simp only [earTest,Bool.and_eq_true]
  exact ⟨he.1,hintedEdges_sound he.2⟩

structure HintedChange where
  change : Change
  hint : ℕ

def HintedChange.test (x : HintedChange) (p : List Vertex) : Bool :=
  match x.change,p with
  | .rotate _, _ => true
  | .insert c, a::b::tail => hintedEar x.hint a c b tail
  | .erase, a::c::b::tail => hintedEar x.hint a c b tail
  | _, _ => false

theorem HintedChange.sound {x : HintedChange} {p : List Vertex} (h : x.test p = true) :
    Section (p.map Vertex.point) ((x.change.apply p).map Vertex.point) := by
  apply Change.sound
  cases x with
  | mk e hnt =>
    cases e with
    | rotate => rfl
    | insert c =>
      obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := p <;> simp_all only [test,Bool.false_eq_true]
      exact hintedEar_sound h
    | erase =>
      obtain _ | ⟨a,_ | ⟨c,_ | ⟨b,tail⟩⟩⟩ := p <;> simp_all only [test,Bool.false_eq_true]
      exact hintedEar_sound h

def applyHints (p : List Vertex) : List HintedChange → List Vertex
  | [] => p
  | x::xs => applyHints (x.change.apply p) xs

def checkHints (p : List Vertex) : List HintedChange → Bool
  | [] => true
  | x::xs => x.test p && checkHints (x.change.apply p) xs

theorem section_of_hints {p : List Vertex} {xs : List HintedChange} (h : checkHints p xs = true) :
    Section (p.map Vertex.point) ((applyHints p xs).map Vertex.point) := by
  induction xs generalizing p with
  | nil => exact Section.id _
  | cons x xs ih =>
    simp only [checkHints,Bool.and_eq_true] at h
    exact (HintedChange.sound h.1).comp (ih h.2)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
