-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Disk.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Surface
import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Differential

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Lib.SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
open scoped Submission.Lib.SparseLeePairing

structure Vertex where
  matching : ℕ
  hom : ℤ
  quantum : ℤ
  deriving Inhabited, DecidableEq, Repr

/-- One term of a disk morphism. The target is the index of its incoming list. -/
structure Term where
  src : ℕ
  dots : ℕ
  coeff : ℤ
  deriving Inhabited, DecidableEq, Repr

structure Disk where
  vertex : ℕ → Vertex
  incoming : ℕ → List Term
  oriented : ℕ
  mark : List Term

/-- A basis element after closing the two disks. -/
structure BasisState where
  left : ℕ
  right : ℕ
  label : ℕ
  deriving Inhabited, DecidableEq, Repr

def BasisState.key (a : BasisState) : Key := ((a.left.pair a.right).pair a.label, [])

theorem key_inj : Function.Injective BasisState.key := by
  rintro ⟨i,k,x⟩ ⟨j,l,y⟩ h
  have h' := Nat.pair_eq_pair.mp (congrArg Prod.fst h)
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h'.1
  cases h'.2
  rfl

/-- The counts suffice to discard pairs outside the requested grading before
reading their cobordism. -/
structure Reader where
  count : ℕ → ℕ → ℕ
  shape : ℕ → ℕ → ℕ → ℕ → Surface

def reader (n : ℕ) : Reader :=
  ⟨fun a r => (circles n [a,r]).length, surface n⟩

def Reader.grade (R : Reader) (A B : Disk) (a : BasisState) (h q : ℤ) : Bool :=
  let u := A.vertex a.left
  let v := B.vertex a.right
  let size := R.count u.matching v.matching
  u.hom + v.hom == h && a.label < 2^size &&
    u.quantum + v.quantum + (size : ℤ) - 2*(pop a.label : ℤ) == q

/-- The part of a closed surface row in homological degree zero, quantum degree q.
Only the labels satisfying the degree condition can contribute. -/
def Reader.surfaceRow (R : Reader) (A B : Disk) (q : ℤ) (u v : Term) (b s y : ℕ) (factor : ℤ) : Chain :=
  let a := A.vertex u.src
  let r := B.vertex v.src
  if a.hom + r.hom != 0 then [] else
    let size := R.count a.matching r.matching
    let xdeg := a.quantum + r.quantum + (size : ℤ) - q
    if xdeg < 0 || xdeg > 2*(size : ℤ) || xdeg % 2 != 0 then [] else
    let S := R.shape a.matching b r.matching s
    let coeff := factor*u.coeff*v.coeff
    (List.range (2^size)).filterMap fun x =>
      if (2*(pop x : ℤ)) != xdeg then none else
        let t := coeff * S.entry u.dots v.dots x y
        if t = 0 then none else some ((BasisState.mk u.src v.src x).key, t)

/-- Row of the tensor differential. The right disk differential acquires the
Koszul sign from the homological degree of the left disk. -/
def Reader.differentialRow (R : Reader) (A B : Disk) (q : ℤ) (z : BasisState) : Chain :=
  let a := A.vertex z.left
  let b := B.vertex z.right
  let ls := (A.incoming z.left).flatMap fun u =>
    R.surfaceRow A B q u ⟨z.right,0,1⟩ a.matching b.matching z.label 1
  let rs := (B.incoming z.right).flatMap fun v =>
    R.surfaceRow A B q ⟨z.left,0,1⟩ v a.matching b.matching z.label
      (if a.hom % 2 = 0 then 1 else -1)
  ls ++ rs

/-- The all-unit row uses the marked morphism in each disk and reads label zero. -/
def Reader.markedRow (R : Reader) (A B : Disk) (q : ℤ) : Chain :=
  A.mark.flatMap fun u => B.mark.flatMap fun v =>
    R.surfaceRow A B q u v A.oriented B.oriented 0 1

abbrev grade (n : ℕ) := (reader n).grade
abbrev differentialRow (n : ℕ) := (reader n).differentialRow
abbrev markedRow (n : ℕ) := (reader n).markedRow

def scaleRow (c : ℤ) (v : Chain) : Chain := v.map fun x => (x.1, c*x.2)

theorem sumAt_scale (c : ℤ) (v : Chain) (k : Key) :
    sumAt (scaleRow c v) k = c * sumAt v k := by
  induction v with
  | nil => simp [sumAt, scaleRow]
  | cons x v ih =>
    change (if x.1 = k then c*x.2 else 0) + sumAt (scaleRow c v) k =
      c*((if x.1 = k then x.2 else 0) + sumAt v k)
    rw [ih, mul_add]
    split <;> simp

abbrev Witness := List (BasisState × ℤ)

def Reader.applyWitness (R : Reader) (A B : Disk) (q : ℤ) (v : Witness) : Chain :=
  v.flatMap fun t => scaleRow t.2 (R.differentialRow A B q t.1)

abbrev applyWitness (n : ℕ) := (reader n).applyWitness

theorem applyWitness_append (n : ℕ) (A B : Disk) (q : ℤ) (v w : Witness) :
    applyWitness n A B q (v ++ w) = applyWitness n A B q v ++ applyWitness n A B q w :=
  List.flatMap_append ..

theorem sumAt_applyWitness (n : ℕ) (A B : Disk) (q : ℤ) (v : Witness) (k : Key) :
    sumAt (applyWitness n A B q v) k =
      (v.map fun t => t.2 * sumAt (differentialRow n A B q t.1) k).sum := by
  simp only [applyWitness, Reader.applyWitness, sumAt_flatMap, sumAt_scale]

/-- Integer sparse row equality, allowing repetitions on either side. -/
def equalRows (a b : Chain) : Bool :=
  let diff := coefficients (a ++ scaleRow (-1) b)
  diff.toList.all fun t => t.2 == 0

theorem equalRows_sound {a b : Chain} (h : equalRows a b = true) (k : Key) :
    sumAt a k = sumAt b k := by
  let t := coefficients (a ++ scaleRow (-1) b)
  have hz : t.getD k 0 = 0 := by
    rw [Std.TreeMap.getD_eq_getD_getElem?]
    cases hk : t[k]? with
    | none => rfl
    | some c =>
      exact beq_iff_eq.mp ((List.all_eq_true.mp h) (k,c)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk))
  rw [show t = _ from rfl, coefficients_lookup, sumAt_append, sumAt_scale] at hz
  linarith

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
