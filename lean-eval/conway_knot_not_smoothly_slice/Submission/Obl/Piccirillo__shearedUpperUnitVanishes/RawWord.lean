-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawWord.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawComplex
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordObservation
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open Matrix ColorBundle
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteState Pattern.finiteInside
  ColorBundle.finiteGen ColorBundle.fiberFinite ColorBundle.Wiring.finiteLift

namespace ColorBundle.Observation
variable {B : Type} {X K : ColorBundle B} {D : X.Hom X} (s : Renumber K X) (x : Observation X D)

def pull : Observation K (s.pull D) where
  Data := x.Data
  encode φ k := x.encode φ (s.fiber φ k)
  hom := x.hom
  value := x.value
  degree φ k := (x.degree φ (s.fiber φ k)).trans (s.hom k.val)
  injective φ := (x.injective φ).comp (s.fiber φ).injective
  recovers := fun {φ ψ} z a => x.recovers (s.fiber φ z) (s.fiber ψ a)
  supported := fun {φ ψ} z a => x.supported (s.fiber φ z) (s.fiber ψ a)
  entry φ z a := x.entry φ (s.fiber φ z) (s.fiber φ a)

def Reading.pull (r : Reading x) : Reading (pull s x) where
  width := r.width
  leaves := r.leaves
  length := r.length
  injective := r.injective
  degree := r.degree
  value := r.value

end ColorBundle.Observation

/-- All raw data of a disk before numerical cancellation. -/
structure RawWord (B : Type) where
  shape : Pattern B
  oriented : shape.State
  cube : RawComplex shape
  seen : Observation shape.bundle cube.color
  reading : seen.Reading

namespace RawWord
variable {B C E : Type} {G : Wiring B C E}

def sew (F : Charts G) (eff : EffectiveWiring G) (A : RawWord B) (Z : RawWord C) : RawWord E where
  shape := Pattern.sew F A.shape Z.shape
  oriented := (A.oriented,Z.oriented)
  cube := RawComplex.sew F A.cube Z.cube
  seen := (A.seen.sew Z.seen F eff).pull (Pattern.renumber F A.shape Z.shape)
  reading := ((A.reading.sew Z.reading F eff).pull (Pattern.renumber F A.shape Z.shape) _)

def leaves (A : RawWord B) {φ : B → Bool} (a : A.shape.bundle.Fiber φ) : List Leaf :=
  A.reading.leaves (A.seen.encode φ a)

theorem color_entry (A : RawWord B) {φ : B → Bool} (z a : A.shape.bundle.Fiber φ) :
    A.cube.color φ z a = ColoredWord.value (A.leaves z) (A.leaves a) :=
  (A.seen.entry _ _ _).trans (A.reading.value _ _)

theorem degree (A : RawWord B) {φ : B → Bool} (a : A.shape.bundle.Fiber φ) :
    A.shape.bundle.h a.val = ColoredWord.degree (A.leaves a) :=
  (A.seen.degree _ _).symm.trans (A.reading.degree _)

abbrev marked (A : RawWord B) := A.cube.marked A.oriented

def emptyShape (B : Type) : Pattern B where
  State := Unit
  finiteState := inferInstance
  Inside _ := Empty
  finiteInside _ := inferInstance
  mate _ := id
  hom _ := 0
  shift _ := 0

def emptyComplex (B : Type) : RawComplex (emptyShape B) := RawComplex.elementary 0 (fun _ => inferInstanceAs (IsEmpty Empty))

private theorem empty_eq (X : Type) (x y : (emptyShape X).bundle.Gen) : x = y := by
  rcases x with ⟨⟨⟩,f⟩
  rcases y with ⟨⟨⟩,g⟩
  exact congrArg (Sigma.mk ()) (Subsingleton.elim (α := Empty → Bool) f g)

private def emptySeen (B : Type) [IsEmpty B] : Observation (emptyShape B).bundle (emptyComplex B).color where
  Data := Unit
  encode _ _ := ()
  hom _ := 0
  value _ _ := 0
  degree _ _ := rfl
  injective _ := fun x y _ => Subtype.ext (empty_eq B x.val y.val)
  recovers := fun _ _ _ => Subsingleton.elim _ _
  supported := fun _ _ _ => Subsingleton.elim _ _
  entry _ _ _ := rfl

def empty (B : Type) [IsEmpty B] : RawWord B where
  shape := emptyShape B
  oriented := ()
  cube := emptyComplex B
  seen := emptySeen B
  reading := {
    width := 0
    leaves := fun _ => []
    length := fun _ => rfl
    injective := fun a b _ => Subsingleton.elim (α := Unit) a b
    degree := fun _ => rfl
    value := fun _ _ => rfl
  }

def crossingShape (negative : Bool) : Pattern (Fin 4) where
  State := Bool
  finiteState := inferInstance
  Inside _ := Empty
  finiteInside _ := inferInstance
  mate bit := DiskWiring.quadMate (bit == negative)
  hom bit := (bit.toNat : ℤ) - negative.toNat
  shift bit := (bit.toNat : ℤ) + (if negative then -2 else 1)

def crossingLetter (neg : Bool) (x : Bool × (Fin 4 → Bool)) : Leaf := ⟨neg,x.1,x.2⟩

def crossingComplex (neg : Bool) : RawComplex (crossingShape neg) := RawComplex.elementary
  (fun φ z a => (crossingLetter neg (z.val.1,φ)).value (crossingLetter neg (a.val.1,φ)))
  (fun _ => inferInstanceAs (IsEmpty Empty))

private theorem crossing_eq (neg : Bool) (x y : (crossingShape neg).bundle.Gen) (h : x.1 = y.1) : x = y := by
  rcases x with ⟨b,f⟩
  rcases y with ⟨d,g⟩
  obtain rfl : b = d := h
  exact congrArg (Sigma.mk b) (Subsingleton.elim (α := Empty → Bool) f g)

private def crossingSeen (neg : Bool) : Observation (crossingShape neg).bundle (crossingComplex neg).color where
  Data := Bool × (Fin 4 → Bool)
  encode φ x := (x.val.1,φ)
  value z a := (crossingLetter neg z).value (crossingLetter neg a)
  hom x := (crossingLetter neg x).hom
  degree _ _ := rfl
  injective _ := fun z a h => Subtype.ext (crossing_eq neg _ _ (congrArg Prod.fst h))
  recovers := fun _ _ e => congrArg Prod.snd e
  supported := by
    intro φ ψ _ _ h
    by_contra ne
    exact h (ite_eq_right (fun hh => ne hh.2.1))
  entry _ _ _ := rfl

/-- One crossing, normalized so its mono-colored saddle has coefficient
twice the chosen eigenvector scale for either of its two signs. -/
def crossing (neg : Bool) : RawWord (Fin 4) where
  shape := crossingShape neg
  oriented := neg
  cube := crossingComplex neg
  seen := crossingSeen neg
  reading := {
    width := 1
    leaves := fun x => [crossingLetter neg x]
    length := fun _ => rfl
    injective := by
      intro a b h
      have he := List.cons.inj h
      exact Prod.ext (congrArg Leaf.bit he.1) (congrArg Leaf.corners he.1)
    degree := by intro d; simp [ColoredWord.degree,crossingSeen]
    value := fun _ _ => (ColoredWord.single _ _).symm
  }

end RawWord
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
