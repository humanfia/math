import Mathlib

open Topology Filter Polynomial

abbrev putnam_1963_b1_solution : ℤ := 2
-- 2

private noncomputable def putnam_1963_b1_q (a : ℤ) : ℤ[X] :=
  X^2 - X + C a

private noncomputable def putnam_1963_b1_f : ℤ[X] :=
  X ^ 13 + X + C 90

private noncomputable def putnam_1963_b1_quotient (a : ℤ) : ℤ[X] :=
  X ^ 11 + X ^ 10 + C (1 - a) * X ^ 9 + C (1 - 2 * a) * X ^ 8
    + C (a ^ 2 - 3 * a + 1) * X ^ 7
    + C (3 * a ^ 2 - 4 * a + 1) * X ^ 6
    + C (-a ^ 3 + 6 * a ^ 2 - 5 * a + 1) * X ^ 5
    + C (-4 * a ^ 3 + 10 * a ^ 2 - 6 * a + 1) * X ^ 4
    + C (a ^ 4 - 10 * a ^ 3 + 15 * a ^ 2 - 7 * a + 1) * X ^ 3
    + C (5 * a ^ 4 - 20 * a ^ 3 + 21 * a ^ 2 - 8 * a + 1) * X ^ 2
    + C (-a ^ 5 + 15 * a ^ 4 - 35 * a ^ 3 + 28 * a ^ 2 - 9 * a + 1) * X
    + C (-6 * a ^ 5 + 35 * a ^ 4 - 56 * a ^ 3 + 36 * a ^ 2 - 10 * a + 1)

private def putnam_1963_b1_A (a : ℤ) : ℤ :=
  a ^ 5 - 19 * a ^ 4 + 32 * a ^ 3 - 20 * a ^ 2 + 5 * a - 1

private def putnam_1963_b1_B (a : ℤ) : ℤ :=
  6 * a ^ 5 - 23 * a ^ 4 + 10 * a ^ 3 - 16 * a ^ 2 - 22 * a - 45

private noncomputable def putnam_1963_b1_remainder (a : ℤ) : ℤ[X] :=
  C ((a - 2) * putnam_1963_b1_A a) * X + C ((a - 2) * putnam_1963_b1_B a)

private lemma putnam_1963_b1_division_identity (a : ℤ) :
    putnam_1963_b1_f =
      putnam_1963_b1_q a * putnam_1963_b1_quotient a + putnam_1963_b1_remainder a := by
  unfold putnam_1963_b1_f putnam_1963_b1_q putnam_1963_b1_quotient
    putnam_1963_b1_remainder putnam_1963_b1_A putnam_1963_b1_B
  ring_nf
  simp [mul_assoc]
  ring_nf

private lemma putnam_1963_b1_remainder_natDegree_lt (a : ℤ) :
    natDegree (putnam_1963_b1_remainder a) < natDegree (putnam_1963_b1_q a) := by
  have hrem : natDegree (putnam_1963_b1_remainder a) ≤ 1 := by
    unfold putnam_1963_b1_remainder
    compute_degree!
  have hq : natDegree (putnam_1963_b1_q a) = 2 := by
    unfold putnam_1963_b1_q
    compute_degree!
  omega

private lemma putnam_1963_b1_coeff_gcd_identity (a : ℤ) :
    (5094 * a ^ 4 - 11331 * a ^ 3 + 71002 * a ^ 2 - 384595 * a + 60645)
        * putnam_1963_b1_A a
      + (-849 * a ^ 4 + 14765 * a ^ 3 - 16869 * a ^ 2 + 274814 * a - 530855)
        * putnam_1963_b1_B a = 23827830 := by
  unfold putnam_1963_b1_A putnam_1963_b1_B
  ring

/--
For what integer $a$ does $x^2-x+a$ divide $x^{13}+x+90$?
-/
theorem putnam_1963_b1
: ∀ a : ℤ, (X^2 - X + (C a)) ∣ (X ^ 13 + X + (C 90)) ↔ a = putnam_1963_b1_solution :=
by
  intro a
  constructor
  · intro hdiv
    have hdiv' : putnam_1963_b1_q a ∣ putnam_1963_b1_f := by
      simpa [putnam_1963_b1_q, putnam_1963_b1_f] using hdiv
    have hremdvd : putnam_1963_b1_q a ∣ putnam_1963_b1_remainder a := by
      have hmain :
          putnam_1963_b1_q a ∣
            putnam_1963_b1_f - putnam_1963_b1_q a * putnam_1963_b1_quotient a :=
        dvd_sub hdiv' (dvd_mul_right _ _)
      convert hmain using 1
      rw [putnam_1963_b1_division_identity a]
      ring_nf
    have hrem0 : putnam_1963_b1_remainder a = 0 :=
      eq_zero_of_dvd_of_natDegree_lt hremdvd (putnam_1963_b1_remainder_natDegree_lt a)
    have hA : (a - 2) * putnam_1963_b1_A a = 0 := by
      have hcoeff := congrArg (fun p : ℤ[X] => p.coeff 1) hrem0
      rw [putnam_1963_b1_remainder] at hcoeff
      simpa only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero, if_true, if_false,
        one_ne_zero, zero_ne_one, add_zero, zero_add] using hcoeff
    have hB : (a - 2) * putnam_1963_b1_B a = 0 := by
      have hcoeff := congrArg (fun p : ℤ[X] => p.coeff 0) hrem0
      rw [putnam_1963_b1_remainder] at hcoeff
      simpa only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero, if_true, if_false,
        one_ne_zero, zero_ne_one, add_zero, zero_add] using hcoeff
    by_cases ha : a = 2
    · simp [putnam_1963_b1_solution, ha]
    · have hane : a - 2 ≠ 0 := sub_ne_zero.mpr ha
      have hAzero : putnam_1963_b1_A a = 0 := (mul_eq_zero.mp hA).resolve_left hane
      have hBzero : putnam_1963_b1_B a = 0 := (mul_eq_zero.mp hB).resolve_left hane
      have hcomb := putnam_1963_b1_coeff_gcd_identity a
      rw [hAzero, hBzero] at hcomb
      norm_num at hcomb
  · intro ha
    rw [ha, putnam_1963_b1_solution]
    use putnam_1963_b1_quotient 2
    unfold putnam_1963_b1_quotient
    ring_nf
    simp [mul_assoc]
    ring_nf
