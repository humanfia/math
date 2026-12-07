-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskWeights.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskValue
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSignature

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskWeights.lean. -/

/-! The exact integer tests for the two color scales imply equalities over the complex numbers. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue

open Submission.Obl.Piccirillo__leeBoundariesAreCycles

private theorem square_white : (2 * scale false)^2 = 2 := by
  rw [mul_pow,scale_sq]
  norm_num

private theorem square_black : (2 * scale true)^2 = -2 := by
  rw [mul_pow,scale_sq]
  norm_num

private theorem split_power (z : ℂ) (k : ℕ) : z^k = (z^2)^(k/2)*z^(k%2) := by
  rw [← pow_mul,← pow_add]
  congr 1
  omega

theorem Weight.reduce_value (w : Weight) : w.reduce.value = w.value := by
  unfold reduce
  split
  · rename_i h
    simp [value,h,zero]
  · unfold value
    push_cast
    rw [split_power (2*scale false) w.white,split_power (2*scale true) w.black,
      square_white,square_black]
    ring

theorem Signature.combine_value (s : Signature) (terms : List (ℕ × ℤ)) :
    (s.combine terms).value = (terms.map (fun p => (p.2 : ℂ) * (s.atDots p.1).value)).sum := by
  induction terms with
  | nil => simp [combine,Weight.value]
  | cons p ts ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    simp [combine,atDots,Weight.value,add_mul]
    ring

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.DiskValue
