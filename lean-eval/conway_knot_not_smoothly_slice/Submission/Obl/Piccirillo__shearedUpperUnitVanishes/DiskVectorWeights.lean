-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskVectorWeights.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskJointData

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskVectorWeights.lean. -/

/-! Read all boundary colorings of a disk row in parallel. Faces of the
same color contribute powers to the base, and the dotted faces contribute
the character signs. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
open DiskValue

abbrev PortBits (n : ℕ) := Fin n → ℕ

/-- A value of an exterior color is one bit in the corresponding column. -/
def At {n : ℕ} (cols : PortBits n) (d : ℕ) (φ : Color n) := ∀ i, (cols i).testBit d = φ i

def bitColumn (C : Cover) {n : ℕ} (i : Fin n) := Parity.variableMask C.roots.size (C.slots.getD i.val 0)

theorem column_at (C : Cover) {n d : ℕ} (small : C.roots.size ≤ 8) (hd : d < 2^C.roots.size) :
    At (n := n) (bitColumn C) d (C.color d) := fun i => Parity.variableMask_at small hd (C.slots.getD i.val 0)

def atRoot {n : ℕ} (cols : PortBits n) (i : ℕ) := if h : i < n then cols ⟨i,h⟩ else 0

theorem root_at {n d : ℕ} {cols : PortBits n} {φ : Color n} (hc : At cols d φ) (i : ℕ) :
    (atRoot cols i).testBit d = atPort φ i := by
  by_cases h : i < n
  · exact (by simpa only [atRoot,atPort,dite_eq_left h] using hc ⟨i,h⟩)
  · simp [atRoot,atPort,h]

def eqMask (w a b : ℕ) := Parity.full w ^^^ (a ^^^ b)

theorem eqMask_at {w d : ℕ} (hd : d < 2^w) (a b : ℕ) :
    (eqMask w a b).testBit d = (a.testBit d == b.testBit d) := by
  cases h : a.testBit d <;> cases k : b.testBit d <;> simp [eqMask,Parity.full,Nat.testBit_xor,hd,h,k]

def meet (w : ℕ) {α : Type} (f : α → ℕ) (xs : List α) := xs.foldr (fun x m => f x &&& m) (Parity.full w)

theorem meet_at {w d : ℕ} (hd : d < 2^w) {α : Type} (f : α → ℕ) (xs : List α) :
    (meet w f xs).testBit d = xs.all (fun x => (f x).testBit d) := by
  induction xs with
  | nil => simp [meet,Parity.full,hd]
  | cons a xs ih => simpa only [meet,List.foldr_cons,List.all_cons,Nat.testBit_and] using congrArg (fun q => (f a).testBit d && q) ih

def fitsMask {n : ℕ} (w : ℕ) (cols : PortBits n) (m : Matching) :=
  meet w (fun i => eqMask w (cols (partner m i)) (cols i)) (List.finRange n)

theorem fits_at {w n d : ℕ} (hd : d < 2^w) {cols : PortBits n} {φ : Color n}
    (hc : At cols d φ) (m : Matching) : (fitsMask w cols m).testBit d = fits m φ := by
  change ∀ i, (cols i).testBit d = φ i at hc
  rw [fitsMask,meet_at hd]
  simp only [eqMask_at hd,hc]
  apply Bool.eq_iff_iff.mpr
  simp [fits]

abbrev Face := (ℕ × ℕ) × ℕ

def base {n : ℕ} (w : ℕ) (cols : PortBits n) : List Face → Cells Weight
  | [] => const w Weight.unit
  | ((r,m),_)::fs =>
    let k := (List.range n).countP m.testBit / 2 - 1
    let cell := branch w (atRoot cols r) (const w (Weight.mk 1 0 k)) (const w (Weight.mk 1 k 0))
    zip Weight.mul cell (base w cols fs)

theorem base_at {w n d : ℕ} (hd : d < 2^w) {cols : PortBits n} {φ : Color n}
    (hc : At cols d φ) (fs : List Face) : Holds (base w cols fs) d (gather φ fs).base := by
  induction fs with
  | nil => exact const_at hd _
  | cons f fs ih =>
    rcases f with ⟨⟨r,m⟩,i⟩
    let k := (List.range n).countP m.testBit / 2 - 1
    have h := branch_at (bits := atRoot cols r) hd (const_at hd (Weight.mk 1 0 k)) (const_at hd (Weight.mk 1 k 0))
    have z := zip_at Weight.mul h ih
    rw [root_at hc] at z
    cases hh : atPort φ r <;> simpa [base,gather,hh,k] using z

def negative {n : ℕ} (cols : PortBits n) (dots : ℕ) : List Face → ℕ
  | [] => 0
  | ((r,_),i)::fs => if dots.testBit i then atRoot cols r ^^^ negative cols dots fs else negative cols dots fs

theorem negative_at {n d : ℕ} {cols : PortBits n} {φ : Color n} (hc : At cols d φ)
    (dots : ℕ) (fs : List Face) :
    (if (negative cols dots fs).testBit d then (-1:ℤ) else 1) = signsAt dots (gather φ fs).signs := by
  induction fs with
  | nil => simp [negative,gather,signsAt]
  | cons f fs ih =>
    rcases f with ⟨⟨r,m⟩,i⟩
    cases h : atPort φ r <;> cases k : dots.testBit i <;> cases e : (negative cols dots fs).testBit d <;>
      simp [negative,gather,signsAt,h,k,e,Nat.testBit_xor,root_at hc] at ih ⊢ <;> omega

def signed (w mask : ℕ) (z : ℤ) : Cells ℤ := branch w mask (const w (-z)) (const w z)

def poly {n : ℕ} (w : ℕ) (cols : PortBits n) (fs : List Face) : List (ℕ × ℤ) → Cells ℤ
  | [] => const w 0
  | (i,z)::xs => zip (·+·) (signed w (negative cols i fs) z) (poly w cols fs xs)

theorem poly_at {w n d : ℕ} (hd : d < 2^w) {cols : PortBits n} {φ : Color n}
    (hc : At cols d φ) (fs : List Face) (xs : List (ℕ × ℤ)) :
    Holds (poly w cols fs xs) d ((xs.map (fun p => p.2 * signsAt p.1 (gather φ fs).signs)).sum) := by
  induction xs with
  | nil => exact const_at hd _
  | cons p xs ih =>
    rcases p with ⟨i,z⟩
    have h := branch_at (bits := negative cols i fs) hd (const_at hd (-z)) (const_at hd z)
    have he := negative_at hc i fs
    have e : (if (negative cols i fs).testBit d then -z else z) = z * signsAt i (gather φ fs).signs := by
      rw [← he]
      cases (negative cols i fs).testBit d <;> simp
    rw [e] at h
    exact zip_at (·+·) h ih

/-- Simultaneous values of an arbitrary polynomial in the boundary dots. -/
def evalRow {n : ℕ} (w : ℕ) (cols : PortBits n) (a b : Matching) (xs : List (ℕ × ℤ)) : Cells Weight :=
  let fs := (components n (pairs n a ++ pairs n b)).zipIdx
  branch w (fitsMask w cols a &&& fitsMask w cols b)
    (zip Weight.scaleBy (base w cols fs) (poly w cols fs xs)) (const w Weight.zero)

theorem evalRow_at {w n d : ℕ} (hd : d < 2^w) {cols : PortBits n} {φ : Color n}
    (hc : At cols d φ) (a b : Matching) (xs : List (ℕ × ℤ)) :
    Holds (evalRow w cols a b xs) d ((signature φ a b).combine xs) := by
  let fs := (components n (pairs n a ++ pairs n b)).zipIdx
  have hh := branch_at (bits := fitsMask w cols a &&& fitsMask w cols b) hd
    (zip_at Weight.scaleBy (base_at hd hc fs) (poly_at hd hc fs xs)) (const_at hd Weight.zero)
  rw [Nat.testBit_and,fits_at hd hc,fits_at hd hc] at hh
  cases ha : fits a φ <;> cases hb : fits b φ <;>
    simpa [evalRow,signature,ha,hb,Signature.combine,Weight.scaleBy,Weight.zero,fs] using hh

def mono {n : ℕ} (w : ℕ) (cols : PortBits n) (a b d : ℕ) := evalRow w cols a b [(d,1)]

theorem mono_at {w n d : ℕ} (hd : d < 2^w) {cols : PortBits n} {φ : Color n}
    (hc : At cols d φ) (a b f : ℕ) : Holds (mono w cols a b f) d ((signature φ a b).atDots f) := by
  simpa [mono,Signature.combine,Signature.atDots] using evalRow_at hd hc a b [(f,1)]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
