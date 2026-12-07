-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorSlots.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWeightData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProducts

/- Ported from this LOT tree, o134/x0351 at 54fca99, DiskColorSlots.lean. -/

/-! Finite color checks on the physical Schur product slots. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

namespace DiskValue

structure Cover where
  roots : Array ℕ
  slots : Array ℕ
  deriving Inhabited

def Cover.geometry (n : ℕ) (a b : Matching) : Cover :=
  let faces := components n (pairs n a ++ pairs n b)
  ⟨(faces.map Prod.fst).toArray,
   ((List.range n).map fun i => faces.findIdx (fun f => f.2.testBit i)).toArray⟩

def Cover.color (C : Cover) (w : ℕ) {n : ℕ} (i : Fin n) := w.testBit (C.slots.getD i.val 0)

def reaches {n : ℕ} (a b : Matching) (root : ℕ) : ℕ → Fin n → Bool
  | 0, i => i.val == root
  | k+1, i =>
    let j := partner a i
    i.val == root || j.val == root || reaches a b root k (partner b j)

def Cover.good (C : Cover) (n : ℕ) (a b : Matching) : Bool :=
  (List.finRange n).all fun i =>
    let j := C.slots.getD i.val 0
    j < C.roots.size && reaches a b (C.roots.getD j 0) n i

def atColor {n : ℕ} (φ : Color n) (a b c d e : ℕ) (r : List (ℕ × ℤ)) : Bool :=
  let out := (signature φ a c).combine r
  let x := (signature φ a b).atDots d
  let y := (signature φ b c).atDots e
  decide (out.reduce = (x.mul y).reduce)

def checkTriple (n a b c d e : ℕ) (r : List (ℕ × ℤ)) : Bool :=
  let C := Cover.geometry n a c
  C.good n a c && (List.range (2^C.roots.size)).all
    (fun z => atColor (@Cover.color C z n) a b c d e r)

end DiskValue
namespace Products

structure Query where
  src : ℕ
  mid : ℕ
  dst : ℕ
  first : ℕ
  second : ℕ
  result : List (ℕ × ℤ)

def decode (v : ℕ) : Query :=
  let k := v % 1099511627776 - 1
  ⟨k / 1073741824,k / 4194304 % 256,k / 16384 % 256,k / 128 % 128,k % 128,unpack (v >>> 40)⟩

def colorSlot (s : Stage) (i : ℕ) : Bool :=
  let v := entry s.slots i
  let q := decode v
  if v = 0 then true else DiskValue.checkTriple s.width
    (entry s.patterns q.src) (entry s.patterns q.mid) (entry s.patterns q.dst) q.first q.second q.result

end Products

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
