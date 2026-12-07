import Submission.Obl.Quartic__forrelation_easy.Interfaces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__forrelation_easy

theorem denominator_eq (k t : ℕ) :
    (4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)) = (2 : ℝ) ^ (t * (k + 3)) := by
  calc
    _ = ((2 : ℝ) ^ 2) ^ t * (2 : ℝ) ^ (t * (k + 1)) := by norm_num
    _ = (2 : ℝ) ^ (2 * t + t * (k + 1)) := by rw [← pow_mul, ← pow_add]
    _ = _ := by congr 1; ring

theorem phi_eq_integer (k t : ℕ) (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
    phi k t a = (numerator k t a : ℝ) / (2 : ℝ) ^ (t * (k + 3)) := by
  unfold phi
  rw [denominator_eq]
  congr 1
  simp only [numerator, Int.cast_sum, Int.cast_mul, Int.cast_prod, apply_ite,
    Int.cast_neg, Int.cast_one]

theorem integer_high_iff (z : ℤ) (r h : ℕ) :
    (1 / (2 : ℝ) ^ h ≤ (z : ℝ) / (2 : ℝ) ^ r) ↔
      (2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * z := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_comm (z : ℝ)]
  exact_mod_cast (Iff.rfl : ((2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * z) ↔
    (2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * z)

theorem integer_low_iff (z : ℤ) (r h : ℕ) :
    (|(z : ℝ) / (2 : ℝ) ^ r| ≤ 1 / (2 : ℝ) ^ (h + 1)) ↔
      (2 : ℤ) ^ (h + 1) * |z| ≤ (2 : ℤ) ^ r := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_comm |(z : ℝ)|]
  exact_mod_cast (Iff.rfl : ((2 : ℤ) ^ (h + 1) * |z| ≤ (2 : ℤ) ^ r) ↔
    (2 : ℤ) ^ (h + 1) * |z| ≤ (2 : ℤ) ^ r)

theorem promise_eq_integer {k t s : ℕ}
    (v : (Fin ((k + 2) * (4 ^ t)) → Bool) →
      Fin (((k + 2) * (4 ^ t)) + s) → ℤ)
    (out : Fin (((k + 2) * (4 ^ t)) + s))
    (hv : ∀ a, v a out = numerator k t a) :
    promise k t = integerPromise v out (t * (k + 3)) (5 * (k + 2)) := by
  funext a
  unfold promise integerPromise
  simp only [phi_eq_integer, ← hv a, integer_high_iff, integer_low_iff]

theorem threshold_pos (k : ℕ) : 0 < 1 / (2 : ℝ) ^ (5 * (k + 2)) := by
  positivity

theorem threshold_le_one (k : ℕ) : 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  exact one_le_pow₀ (by norm_num)

theorem promise_gap (k t : ℕ) (a : Fin ((k + 2) * (4 ^ t)) → Bool) (b : Bool)
    (hab : promise k t a = some b) :
    if b then (1 / (2 : ℝ) ^ (5 * (k + 2))) ^ 2 ≤ (phi k t a) ^ 2
    else (phi k t a) ^ 2 ≤ (1 / (2 : ℝ) ^ (5 * (k + 2))) ^ 2 / 4 := by
  cases b with
  | true =>
    have hh : 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi k t a := by
      unfold promise at hab
      split_ifs at hab with hh hl <;> simp_all
    have hd := threshold_pos k
    have hm := mul_le_mul hh hh hd.le (hd.le.trans hh)
    simpa [pow_two] using hm
  | false =>
    have hl : |phi k t a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) := by
      unfold promise at hab
      split_ifs at hab with hh hl <;> simp_all
    have hhalf : 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) =
        (1 / (2 : ℝ) ^ (5 * (k + 2))) / 2 := by
      rw [pow_succ]
      ring
    rw [hhalf] at hl
    have hm := mul_le_mul hl hl (abs_nonneg (phi k t a))
      ((abs_nonneg (phi k t a)).trans hl)
    change (phi k t a) ^ 2 ≤ (1 / (2 : ℝ) ^ (5 * (k + 2))) ^ 2 / 4
    nlinarith [sq_abs (phi k t a)]

theorem transcript_size_bound (k t A C s G : ℕ)
    (hs : s ≤ A * (4 ^ t) * (t + 1))
    (hG : G ≤ C * ((k + 2) * (4 ^ t) + s + 1) *
      (A * (t + 1) + t * (k + 3) + 5 * (k + 2) + 1)) :
    G ≤ (C * (k + A + 3) * (A + 6 * k + 14)) * (4 ^ t) * (t + 1) ^ 2 := by
  have hm : 1 ≤ (4 : ℕ) ^ t := Nat.one_le_pow t 4 (by omega)
  have hmt : 1 ≤ (4 : ℕ) ^ t * (t + 1) := by nlinarith
  have hfirst : (k + 2) * (4 ^ t) + s + 1 ≤
      (k + A + 3) * (4 ^ t) * (t + 1) := by
    have hbase : (k + 2) * (4 ^ t) ≤ (k + 2) * (4 ^ t) * (t + 1) := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left ((k + 2) * (4 ^ t)) (show 1 ≤ t + 1 by omega)
    calc
      (k + 2) * (4 ^ t) + s + 1 ≤
          (k + 2) * (4 ^ t) * (t + 1) + A * (4 ^ t) * (t + 1) +
            (4 ^ t) * (t + 1) := Nat.add_le_add (Nat.add_le_add hbase hs) hmt
      _ = _ := by ring
  have hsecond : A * (t + 1) + t * (k + 3) + 5 * (k + 2) + 1 ≤
      (A + 6 * k + 14) * (t + 1) := by
    nlinarith
  calc
    G ≤ C * ((k + 2) * (4 ^ t) + s + 1) *
        (A * (t + 1) + t * (k + 3) + 5 * (k + 2) + 1) := hG
    _ ≤ C * ((k + A + 3) * (4 ^ t) * (t + 1)) *
        ((A + 6 * k + 14) * (t + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hfirst) hsecond
    _ = _ := by ring

end Submission.Obl.Quartic__forrelation_easy
