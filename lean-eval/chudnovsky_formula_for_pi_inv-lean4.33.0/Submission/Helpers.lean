import Mathlib.Analysis.Real.Pi.Chudnovsky
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Submission.Helpers

open Nat

lemma chudnovskyDenom_pos (n : ℕ) : 0 < chudnovskyDenom n := by
  unfold chudnovskyDenom
  positivity

lemma chudnovskyDenom_ne_zero (n : ℕ) : chudnovskyDenom n ≠ 0 :=
  (chudnovskyDenom_pos n).ne'

lemma chudnovskyTerm_cast (n : ℕ) :
    ((chudnovskyTerm n : ℚ) : ℝ) =
      ((-1 : ℝ) ^ n * ((6 * n)! : ℝ) * (545140134 * (n : ℝ) + 13591409)) /
        (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3 * (640320 : ℝ) ^ (3 * n)) := by
  simp [chudnovskyTerm, chudnovskyNum, chudnovskyDenom]

lemma factorial_ratio_le_two_pow (n : ℕ) :
    (((6 * n)! : ℝ) / (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (11 * n) := by
  let c1 := Nat.choose (6 * n) (3 * n)
  let c2 := Nat.choose (3 * n) n
  let c3 := Nat.choose (2 * n) n
  have h1 : c1 * (3 * n)! * (3 * n)! = (6 * n)! := by
    have hle : 3 * n ≤ 6 * n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (n := 6 * n) (k := 3 * n) hle
    rwa [show 6 * n - 3 * n = 3 * n by omega] at h
  have h2 : c2 * n ! * (2 * n)! = (3 * n)! := by
    have hle : n ≤ 3 * n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3 * n) (k := n) hle
    rwa [show 3 * n - n = 2 * n by omega] at h
  have h3 : c3 * n ! * n ! = (2 * n)! := by
    have hle : n ≤ 2 * n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) hle
    rwa [show 2 * n - n = n by omega] at h
  have hfac : (6 * n)! = c1 * c2 * c3 * ((3 * n)! * (n ! ^ 3)) := by
    rw [← h1, ← h2, ← h3]
    ring
  have hdenpos : 0 < (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3) := by positivity
  have hfacR :
      ((6 * n)! : ℝ) = (c1 * c2 * c3 : ℝ) * (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3) := by
    exact_mod_cast hfac
  calc
    (((6 * n)! : ℝ) / (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3)) = (c1 * c2 * c3 : ℝ) := by
      rw [hfacR]
      field_simp [hdenpos.ne']
    _ ≤ (2 : ℝ) ^ (11 * n) := by
      have hc1 : c1 ≤ 2 ^ (6 * n) := Nat.choose_le_two_pow _ _
      have hc2 : c2 ≤ 2 ^ (3 * n) := Nat.choose_le_two_pow _ _
      have hc3 : c3 ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
      have hprod : c1 * c2 * c3 ≤ 2 ^ (11 * n) := by
        calc
          c1 * c2 * c3 ≤ 2 ^ (6 * n) * 2 ^ (3 * n) * 2 ^ (2 * n) := by
            gcongr
          _ = 2 ^ (11 * n) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
      exact_mod_cast hprod

lemma norm_chudnovskyTerm_le (n : ℕ) :
    ‖((chudnovskyTerm n : ℚ) : ℝ)‖ ≤
      (545140134 * (n : ℝ) + 13591409) * (((2 : ℝ) ^ 11 / (640320 : ℝ) ^ 3) ^ n) := by
  have hdenpos : 0 < (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3 * (640320 : ℝ) ^ (3 * n)) := by
    positivity
  have hdenpos' : 0 < (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3) := by positivity
  have hlin_nonneg : 0 ≤ 545140134 * (n : ℝ) + 13591409 := by positivity
  rw [chudnovskyTerm_cast]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ ((6 * n)! : ℝ)), abs_of_nonneg hlin_nonneg,
    abs_of_pos hdenpos]
  calc
    ((6 * n)! : ℝ) * (545140134 * (n : ℝ) + 13591409) /
        (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3 * (640320 : ℝ) ^ (3 * n))
        = (545140134 * (n : ℝ) + 13591409) *
            ((((6 * n)! : ℝ) / (((3 * n)! : ℝ) * ((n)! : ℝ) ^ 3)) /
              ((640320 : ℝ) ^ (3 * n))) := by
          field_simp [hdenpos.ne', hdenpos'.ne']
    _ ≤ (545140134 * (n : ℝ) + 13591409) *
          (((2 : ℝ) ^ (11 * n)) / ((640320 : ℝ) ^ (3 * n))) := by
          gcongr
          exact factorial_ratio_le_two_pow n
    _ = (545140134 * (n : ℝ) + 13591409) * (((2 : ℝ) ^ 11 / (640320 : ℝ) ^ 3) ^ n) := by
          congr 1
          rw [div_pow, ← pow_mul, ← pow_mul]

noncomputable abbrev chudnovskyMajorantRatio : ℝ := (2 : ℝ) ^ 11 / (640320 : ℝ) ^ 3

lemma chudnovskyMajorantRatio_nonneg : 0 ≤ chudnovskyMajorantRatio := by
  unfold chudnovskyMajorantRatio
  positivity

lemma chudnovskyMajorantRatio_lt_one : chudnovskyMajorantRatio < 1 := by
  unfold chudnovskyMajorantRatio
  norm_num

lemma summable_chudnovskyMajorant :
    Summable fun n : ℕ ↦ (545140134 * (n : ℝ) + 13591409) * chudnovskyMajorantRatio ^ n := by
  have hrnorm : ‖chudnovskyMajorantRatio‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg chudnovskyMajorantRatio_nonneg]
    exact chudnovskyMajorantRatio_lt_one
  have hlinear : Summable fun n : ℕ ↦ (n : ℝ) * chudnovskyMajorantRatio ^ n := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrnorm)
  have hgeom : Summable fun n : ℕ ↦ chudnovskyMajorantRatio ^ n :=
    summable_geometric_of_lt_one chudnovskyMajorantRatio_nonneg chudnovskyMajorantRatio_lt_one
  have hA : Summable fun n : ℕ ↦ 545140134 * ((n : ℝ) * chudnovskyMajorantRatio ^ n) :=
    hlinear.mul_left _
  have hB : Summable fun n : ℕ ↦ 13591409 * chudnovskyMajorantRatio ^ n :=
    hgeom.mul_left _
  convert hA.add hB using 1
  ext n
  ring

lemma summable_chudnovskyTerm_real : Summable fun n : ℕ ↦ ((chudnovskyTerm n : ℚ) : ℝ) := by
  refine Summable.of_norm_bounded summable_chudnovskyMajorant ?_
  intro n
  simpa [chudnovskyMajorantRatio] using norm_chudnovskyTerm_le n

end Submission.Helpers
