-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorShape.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhase

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

open DiskValue Vectors

/-- Ordered common faces of two disk matchings. Each byte contains a root
port and its power of the Lee scale. Each port has a four-bit face index. -/
structure ColorShape where
  count : ℕ
  roots : ℕ
  slots : ℕ
  deriving Inhabited

namespace ColorShape

abbrev FacePower := (ℕ × ℕ) × ℕ

def root (p : ColorShape) (j : ℕ) := (p.roots >>> (8*j)) % 16

def power (p : ColorShape) (j : ℕ) := (p.roots >>> (8*j+4)) % 16

def slot (p : ColorShape) (i : ℕ) := (p.slots >>> (4*i)) % 16

def faces (p : ColorShape) : List FacePower :=
  (List.range p.count).map (fun j => ((p.root j,p.power j),j))

def powers (n : ℕ) (fs : List Face) : List FacePower := fs.map fun ((r,m),j) =>
  ((r,(List.range n).countP m.testBit / 2 - 1),j)

def column (p : ColorShape) {n : ℕ} (i : Fin n) := Parity.variableMask p.count (p.slot i.val)

def color (p : ColorShape) (d : ℕ) {n : ℕ} (i : Fin n) := d.testBit (p.slot i)

def check (p : ColorShape) (n a b : ℕ) : Bool :=
  let C := Cover.geometry n a b
  C.good n a b && p.count == C.roots.size &&
    p.faces == powers n (ProductPhase.faceList n a b) &&
    (List.finRange n).all fun i =>
      p.slot i == C.slots.getD i.val 0 &&
      p.slot (partner a i) == p.slot i && p.slot (partner b i) == p.slot i

structure Correct (p : ColorShape) (n a b : ℕ) : Prop where
  cover : (Cover.geometry n a b).good n a b = true
  size : p.count = (Cover.geometry n a b).roots.size
  components : p.faces = powers n (ProductPhase.faceList n a b)
  ports : ∀ i : Fin n, p.slot i.val = (Cover.geometry n a b).slots.getD i.val 0 ∧
    p.slot (partner a i) = p.slot i ∧ p.slot (partner b i) = p.slot i

theorem check_sound {p : ColorShape} {n a b : ℕ} (h : p.check n a b = true) : p.Correct n a b := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,and_assoc] at h
  exact ⟨h.1,h.2.1,h.2.2.1,fun i => h.2.2.2 i (List.mem_finRange i)⟩

variable {p : ColorShape} {n a b : ℕ} (h : p.Correct n a b)
include h

theorem column_eq : @p.column n = bitColumn (Cover.geometry n a b) := by
  funext i
  simp only [column,bitColumn,h.size,(h.ports i).1]

theorem color_eq (d : ℕ) : @p.color d n = (Cover.geometry n a b).color d := by
  funext i
  exact congrArg d.testBit (h.ports i).1

theorem fits_left (d : ℕ) : fits a (@p.color d n) = true :=
  decide_eq_true (fun i => congrArg d.testBit (h.ports i).2.1)

theorem fits_right (d : ℕ) : fits b (@p.color d n) = true :=
  decide_eq_true (fun i => congrArg d.testBit (h.ports i).2.2)

omit h
def weights {m : ℕ} (cols : PortBits m) : List FacePower → ProductPhase.Profile
  | [] => ⟨0,0,0⟩
  | ((r,k),_)::fs => (ProductPhase.Profile.face k (atRoot cols r)).add (weights cols fs)

def negative {m : ℕ} (cols : PortBits m) (dots : ℕ) : List FacePower → ℕ
  | [] => 0
  | ((r,_),i)::fs => if dots.testBit i then atRoot cols r ^^^ negative cols dots fs else negative cols dots fs

def polynomial {m : ℕ} (w : ℕ) (cols : PortBits m) (fs : List FacePower) : List (ℕ × ℤ) → Cells ℤ
  | [] => const w 0
  | (d,z)::terms => zip (·+·) (signed w (negative cols d fs) z) (polynomial w cols fs terms)

private theorem weights_powers {m : ℕ} (cols : PortBits m) (fs : List Face) :
    weights cols (powers m fs) = ProductPhase.profile cols fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨⟨r,ports⟩,j⟩
    simpa only [powers,List.map_cons,weights,ProductPhase.profile] using
      congrArg ((ProductPhase.Profile.face ((List.range m).countP ports.testBit / 2 - 1) (atRoot cols r)).add) ih

private theorem negative_powers {m : ℕ} (cols : PortBits m) (dots : ℕ) (fs : List Face) :
    negative cols dots (powers m fs) = Vectors.negative cols dots fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨⟨r,ports⟩,j⟩
    change (if dots.testBit j then atRoot cols r ^^^ negative cols dots (powers m fs)
      else negative cols dots (powers m fs)) = _
    rw [ih]
    rfl

private theorem polynomial_powers {m : ℕ} (w : ℕ) (cols : PortBits m) (fs : List Face)
    (terms : List (ℕ × ℤ)) : polynomial w cols (powers m fs) terms = poly w cols fs terms := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨d,z⟩
    simp only [polynomial,poly,negative_powers,ih]

include h

theorem weights_eq (cols : PortBits n) :
    weights cols p.faces = ProductPhase.profile cols (ProductPhase.faceList n a b) := by
  rw [h.components,weights_powers]

theorem negative_eq (cols : PortBits n) (dots : ℕ) :
    negative cols dots p.faces = Vectors.negative cols dots (ProductPhase.faceList n a b) := by
  rw [h.components,negative_powers]

theorem polynomial_eq (w : ℕ) (cols : PortBits n) (terms : List (ℕ × ℤ)) :
    polynomial w cols p.faces terms = poly w cols (ProductPhase.faceList n a b) terms := by
  rw [h.components,polynomial_powers]

end ColorShape
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
