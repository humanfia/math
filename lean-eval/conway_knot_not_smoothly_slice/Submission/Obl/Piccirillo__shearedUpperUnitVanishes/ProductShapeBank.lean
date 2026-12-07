-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ProductShapeBank.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductUnit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase

/-- A 48-bit word addresses the outer, source-middle and middle-target faces
of a Schur product in the common shape bank. A missing entry uses the
original geometric computation on the same matchings. -/
def fromBank (bank : WordTape) (size hints n a b c f g : ℕ) (ts : List (ℕ × ℤ)) : Bool :=
  let o := hints % 65536
  let u := (hints >>> 16) % 65536
  let v := (hints >>> 32) % 65536
  let ov := bank.get o
  let uv := bank.get u
  let vv := bank.get v
  let outer := ShapeBank.shape ov
  if o < size && u < size && v < size && ShapeBank.keyOK ov n a c &&
    ShapeBank.keyOK uv n a b && ShapeBank.keyOK vv n b c && outer.count ≤ 8 then
    checkedCompare n a b c f g outer (ShapeBank.shape uv) (ShapeBank.shape vv) ts
  else vertical n a b c f g ts

theorem fromBank_sound {bank : WordTape} {size h n a b c f g : ℕ} {ts : List (ℕ × ℤ)}
    (valid : ShapeBank.Valid bank size) (ok : fromBank bank size h n a b c f g ts = true) :
    vertical n a b c f g ts = true := by
  unfold fromBank at ok
  dsimp only at ok
  split at ok
  · rename_i used
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at used
    obtain ⟨ho,hu,hv,ko,ku,kv,small⟩ := used
    exact of_cachedCompare (ShapeBank.correct valid ho ko) (ShapeBank.correct valid hu ku)
      (ShapeBank.correct valid hv kv) small (checkedCompare_sound (ShapeBank.correct valid ho ko) ok)
  · exact ok

def bankSlot (bank : WordTape) (size : ℕ) (index : WordTape) (s : Products.Stage) (i : ℕ) : Bool :=
  let val := entry s.slots i
  let q := Products.decode val
  if val = 0 then true else fromBank bank size (index.get i) s.width (entry s.patterns q.src)
    (entry s.patterns q.mid) (entry s.patterns q.dst) q.first q.second q.result

theorem bankSlot_sound {bank index : WordTape} {size : ℕ} {s : Products.Stage} {i : ℕ}
    (valid : ShapeBank.Valid bank size) (ok : bankSlot bank size index s i = true) : slot s i = true := by
  by_cases e : entry s.slots i = 0
  · simp [slot,e]
  · simp only [bankSlot,e,ite_false] at ok
    simp only [slot,e,ite_false]
    exact fromBank_sound valid ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase
