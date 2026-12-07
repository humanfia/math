-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SemanticDisk.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Packed
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.TangleEdit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk

open ColorBundle PackedDiskMatching
open Submission.Obl.Piccirillo__leeBoundariesAreCycles (scale)
open scoped Classical
noncomputable section

/-- A recorded stage with its original numerical generator IDs. The same
reader accepts expanded, reduced and terminal tables. -/
structure Table where
  width : ℕ
  capacity : ℕ
  live : ℕ → Bool
  data : Closing.Disk
  markedQuantum : ℤ

def fromPacked (d : Closing.DiskTable) (width capacity : ℕ) (markQ : ℤ) : Table :=
  ⟨width,capacity,d.live,d.disk,markQ⟩

abbrev Site (t : Table) := {i : Fin t.capacity // t.live i.val = true}

def packedMate {n : ℕ} (w : ℕ) (i : Fin n) : Fin n :=
  ⟨digit w i.val % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem packedMate_eq {n w : ℕ} (M : IsMatching n w) : packedMate w = M.mate := by
  funext i
  exact Fin.ext (Nat.mod_eq_of_lt (M.bounded i))

def generators (t : Table) : ColorBundle (Fin t.width) where
  Gen := Site t
  finiteGen := Fintype.ofFinite _
  mate i := packedMate (t.data.vertex i.val.val).matching
  h i := (t.data.vertex i.val.val).hom
  q i := (t.data.vertex i.val.val).quantum

def orientation (t : Table) : ColorBundle (Fin t.width) where
  Gen := Unit
  finiteGen := inferInstance
  mate _ := packedMate t.data.oriented
  h _ := 0
  q _ := t.markedQuantum

abbrev Character (n : ℕ) := ℕ → ℕ → ℕ → (Fin n → Bool) → ℂ

private def colorAt {n : ℕ} (φ : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then φ ⟨i,h⟩ else false

/-- The normalized scalar of one alternating boundary component. The mask
has two endpoints per source arc and dots are numbered by least endpoint. -/
def component {n : ℕ} (φ : Fin n → Bool) (mask : ℕ) (dot : Bool) : ℂ :=
  let c := colorAt φ (Closing.leastBit mask).log2
  (2 * scale c)^(Closing.pop mask / 2 - 1) * (if dot && c then -1 else 1)

def evaluate {n : ℕ} (groups : List ℕ) (dots : ℕ) (φ : Fin n → Bool) : ℂ :=
  (groups.zipIdx.map (fun t => component φ t.1 (dots.testBit t.2))).prod

/-- The disk character convention from o145/x0319's disk computation and
13:38Z description: multiply over the cycles of the source/target overlay. -/
def dotCharacter (n : ℕ) : Character n := fun a b dots φ =>
  evaluate (Closing.circles n [a,b]) dots φ

/-- Only terms at the requested original source ID contribute to a column.
The coefficients are the signed integers stored by the disk computation. -/
def terms {n : ℕ} (χ : Character n) (a b : ℕ) (φ : Fin n → Bool) (xs : List Closing.Term) : ℂ :=
  (xs.map (fun x => (x.coeff : ℂ) * χ a b x.dots φ)).sum

def entries {n : ℕ} (χ : Character n) (a b j : ℕ) (φ : Fin n → Bool) (xs : List Closing.Term) : ℂ :=
  terms χ a b φ (xs.filter fun x => x.src == j)

theorem entries_append {n : ℕ} (χ : Character n) (a b j : ℕ) (φ : Fin n → Bool)
    (xs ys : List Closing.Term) :
    entries χ a b j φ (xs ++ ys) = entries χ a b j φ xs + entries χ a b j φ ys := by
  simp [entries,terms]

theorem entries_pivot {n : ℕ} (χ : Character n) (w j : ℕ) (v : ℤ) (φ : Fin n → Bool)
    (xs : List Closing.Term) (hx : xs.filter (fun x => x.src == j) = [⟨j,0,v⟩])
    (identity : χ w w 0 φ = 1) : entries χ w w j φ xs = v := by
  simp [entries,hx,terms,identity]

/-- Both differential and marked arrows use exactly the same disk character.
Fiber indices carry the compatibility of the external colors at both ends. -/
def readWith (t : Table) (χ : Character t.width) : Marked (generators t) (orientation t) where
  D φ y x :=
    entries χ (t.data.vertex x.val.val.val).matching (t.data.vertex y.val.val.val).matching
      x.val.val.val φ (t.data.incoming y.val.val.val)
  U φ _ x :=
    entries χ (t.data.vertex x.val.val.val).matching t.data.oriented x.val.val.val φ t.data.mark

def read (t : Table) : Marked (generators t) (orientation t) := readWith t (dotCharacter t.width)

theorem read_differential (t : Table) (φ : Fin t.width → Bool) (y x : (generators t).Fiber φ) :
    (read t).D φ y x =
      entries (dotCharacter t.width) (t.data.vertex x.val.val.val).matching
        (t.data.vertex y.val.val.val).matching x.val.val.val φ (t.data.incoming y.val.val.val) := rfl

theorem read_mark (t : Table) (φ : Fin t.width → Bool) (y : (orientation t).Fiber φ)
    (x : (generators t).Fiber φ) :
    (read t).U φ y x =
      entries (dotCharacter t.width) (t.data.vertex x.val.val.val).matching
        t.data.oriented x.val.val.val φ t.data.mark := rfl

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk
