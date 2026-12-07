-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskShapeBank.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorShape
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordTape

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeBank

def width (v : ℕ) := v % 32

def first (v : ℕ) := (v >>> 5) % (2^64)

def second (v : ℕ) := (v >>> 69) % (2^64)

def shape (v : ℕ) : ColorShape :=
  ⟨(v >>> 133) % 16, (v >>> 137) % (2^64), v >>> 201⟩

def check (t : WordTape) (i : ℕ) : Bool :=
  let v := t.get i
  (shape v).check (width v) (first v) (second v)

def Valid (t : WordTape) (size : ℕ) : Prop := ∀ i < size, check t i = true

theorem join {left right : WordTape} {a b : ℕ} (vl : Valid left a) (vr : Valid right b) :
    Valid (.join a left right) (a+b) := by
  intro i h
  by_cases e : i < a
  · simpa only [check,WordTape.join,ite_eq_left e] using vl i e
  · simpa only [check,WordTape.join,ite_eq_right e] using vr (i-a) (by omega)

def keyOK (v n a b : ℕ) := width v == n && first v == a && second v == b

theorem correct {t : WordTape} {size : ℕ} (ok : Valid t size) {i n a b : ℕ}
    (bound : i < size) (key : keyOK (t.get i) n a b = true) :
    (shape (t.get i)).Correct n a b := by
  simp only [keyOK,Bool.and_eq_true,beq_iff_eq] at key
  exact key.1.1 ▸ key.1.2 ▸ key.2 ▸ ColorShape.check_sound (ok i bound)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeBank
