-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSignedMask.lean.
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask

/-- An integer which contributes at selected bit positions, with a second
mask recording the positions at which its sign is reversed. -/
structure Term where
  support : ℕ
  negative : ℕ
  coeff : ℤ

def Term.read (t : Term) (d : ℕ) : ℤ :=
  if t.support.testBit d then (if t.negative.testBit d then -t.coeff else t.coeff) else 0

/-- Check every bit position in a region at once. The recursive regions are
the zero, positive, and negative parts of the next signed summand. -/
def balanced (region : ℕ) (offset : ℤ) : List Term → Bool
  | [] => region == 0 || offset == 0
  | t :: ts =>
    if region = 0 then true else
      let active := region &&& t.support
      let minus := active &&& t.negative
      balanced (region ^^^ active) offset ts &&
        balanced minus (offset-t.coeff) ts &&
        balanced (active ^^^ minus) (offset+t.coeff) ts

theorem balanced_sound {d : ℕ} {ts : List Term} {region : ℕ} {offset : ℤ}
    (ok : balanced region offset ts = true) (h : region.testBit d = true) :
    offset + (ts.map fun t => t.read d).sum = 0 := by
  induction ts generalizing region offset with
  | nil =>
    simp only [balanced,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with rfl | rfl <;> simp_all
  | cons t ts ih =>
    have nz : region ≠ 0 := by rintro rfl; simp at h
    simp only [balanced,ite_eq_right nz,Bool.and_eq_true] at ok
    have ⟨⟨ho,hm⟩,hp⟩ := ok
    cases hs : t.support.testBit d with
    | false =>
      have eq := ih ho (by simp [Nat.testBit_xor,Nat.testBit_and,h,hs])
      simpa [Term.read,hs] using eq
    | true =>
      cases hn : t.negative.testBit d with
      | true =>
        have eq := ih hm (by simp [Nat.testBit_and,h,hs,hn])
        simpa [Term.read,hs,hn,sub_eq_add_neg,add_assoc] using eq
      | false =>
        have eq := ih hp (by simp [Nat.testBit_xor,Nat.testBit_and,h,hs,hn])
        simpa [Term.read,hs,hn,add_assoc] using eq

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask
