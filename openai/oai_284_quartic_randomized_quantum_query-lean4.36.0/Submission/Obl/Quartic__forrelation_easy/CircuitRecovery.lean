import Submission.Obl.Quartic__forrelation_easy.CircuitClassifier
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanRecovery

open BooleanWords BooleanClassifier

/-- Recover a signed integer whenever it is inside the word's signed range. -/
theorem toInt_cast {w : ℕ} (hw : 0 < w) (z : ℤ)
    (hz : |z| < (2 : ℤ) ^ (w - 1)) : (z : BitVec w).toInt = z := by
  change (BitVec.ofInt w z).toInt = z
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hz).1.le (abs_lt.mp hz).2

/-- The built-in power-of-two word is the modular image of the integer power. -/
theorem twoPow_cast (w r : ℕ) : BitVec.twoPow w r = (Int.cast ((2 : ℤ) ^ r) : BitVec w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_intCast]
  norm_cast

/-- A fixed shift performs multiplication by its integer power of two modulo the word size. -/
theorem shift_cast (w h : ℕ) (z : ℤ) :
    (z : BitVec w) <<< h = (Int.cast ((2 : ℤ) ^ h * z) : BitVec w) := by
  calc
    _ = (z : BitVec w) * BitVec.twoPow w h := BitVec.shiftLeft_eq_mul_twoPow _ _
    _ = (Int.cast ((2 : ℤ) ^ h) : BitVec w) * (z : BitVec w) := by rw [twoPow_cast, mul_comm]
    _ = _ := (Int.cast_mul _ _).symm

/-- Bounds for integer arithmetic persist after the fixed power-of-two shifts. -/
theorem scaled_abs_lt {w L h : ℕ} (hexp : L + h ≤ w - 1) (z : ℤ)
    (hz : |z| < (2 : ℤ) ^ L) : |(2 : ℤ) ^ h * z| < (2 : ℤ) ^ (w - 1) := by
  calc
    _ = (2 : ℤ) ^ h * |z| := by rw [abs_mul, abs_of_pos (pow_pos (by decide) h)]
    _ < (2 : ℤ) ^ h * (2 : ℤ) ^ L := mul_lt_mul_of_pos_left hz (pow_pos (by decide) h)
    _ = (2 : ℤ) ^ (L + h) := by rw [pow_add]; ac_rfl
    _ ≤ _ := pow_le_pow_right₀ (by decide) hexp

theorem absWord_cast {w L : ℕ} (hw : 0 < w) (hexp : L ≤ w - 1) (z : ℤ)
    (hz : |z| < (2 : ℤ) ^ L) : absWord (z : BitVec w) = (Int.cast (|z| : ℤ) : BitVec w) := by
  have hmag : |z| < (2 : ℤ) ^ (w - 1) :=
    hz.trans_le (pow_le_pow_right₀ (by decide) hexp)
  have hrecover := toInt_cast hw z hmag
  have hsign : (z : BitVec w).msb = decide (z < 0) := by
    calc
      _ = (z : BitVec w).slt (0#w) := BitVec.slt_zero_eq_msb.symm
      _ = _ := by rw [BitVec.slt_eq_decide, hrecover, BitVec.toInt_zero]
  rw [absWord, hsign]
  by_cases hzneg : z < 0
  · simp [hzneg, abs_of_neg hzneg]
  · simp [hzneg, abs_of_nonneg (Int.le_of_not_gt hzneg)]

/-- With sufficient signed width, the two word comparisons are exactly the
integer promise comparisons, on every input including unpromised inputs. -/
theorem promise_eq_integer {w L r h : ℕ} (hw : 0 < w)
    (hexp : L + h + 1 ≤ w - 1) (hr : r < w - 1) (z : ℤ)
    (hz : |z| < (2 : ℤ) ^ L) :
    promise r h (z : BitVec w) =
      (if (2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * z then some true
        else if (2 : ℤ) ^ (h + 1) * |z| ≤ (2 : ℤ) ^ r then some false else none) := by
  have hmagK : |(2 : ℤ) ^ r| < (2 : ℤ) ^ (w - 1) := by
    rw [abs_of_pos (pow_pos (by decide) r)]
    exact pow_lt_pow_right₀ (by decide) hr
  have hK : (BitVec.twoPow w r).toInt = (2 : ℤ) ^ r := by
    rw [twoPow_cast]
    exact toInt_cast hw _ hmagK
  have hshift : ((z : BitVec w) <<< h).toInt = (2 : ℤ) ^ h * z := by
    rw [shift_cast]
    exact toInt_cast hw _ (scaled_abs_lt (w := w) (L := L) (h := h) (by omega) z hz)
  have habs : absWord (z : BitVec w) = (Int.cast (|z| : ℤ) : BitVec w) :=
    absWord_cast hw (by omega) z hz
  have habshift : (absWord (z : BitVec w) <<< (h + 1)).toInt =
      (2 : ℤ) ^ (h + 1) * |z| := by
    rw [habs, shift_cast]
    exact toInt_cast hw _ (scaled_abs_lt (w := w) (L := L) (h := h + 1) (by omega) |z| (by simpa only [abs_abs] using hz))
  have hhigh : high r h (z : BitVec w) = decide ((2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * z) := by
    simp only [high, BitVec.slt_eq_decide, hshift, hK, ← decide_not, not_lt]
  have hlow : low r h (z : BitVec w) = decide ((2 : ℤ) ^ (h + 1) * |z| ≤ (2 : ℤ) ^ r) := by
    simp only [low, BitVec.slt_eq_decide, hK, habshift, ← decide_not, not_lt]
  simp only [promise, hhigh, hlow, decide_eq_true_eq]

end BooleanRecovery
end Submission.Obl.Quartic__forrelation_easy
