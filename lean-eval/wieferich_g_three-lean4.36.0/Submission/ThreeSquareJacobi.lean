import Submission.ThreeSquarePrimes
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

open Nat

namespace Submission.ThreeSquareTheorem

theorem int_mod_neg_one_of_nat_mod_pred {m q : Nat} (hm : 1 < m)
    (hq : q % m = m - 1) :
    (q : Int) % (m : Int) = (-1 : Int) % (m : Int) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  have hdecomp := Nat.mod_add_div q m
  have hnat : q + 1 = m * (q / m + 1) := by
    rw [mul_add, mul_one]
    omega
  refine ⟨(q / m + 1 : Nat), ?_⟩
  norm_num
  exact_mod_cast hnat

theorem jacobi_neg_odd_one_mod_four {m q : Nat}
    (hm : Odd m) (hm4 : m % 4 = 1) (hm1 : 1 < m)
    (hq : Odd q) (hq4 : q % 4 = 1) (hqm : q % m = m - 1) :
    jacobiSym (-(m : Int)) q = 1 := by
  rw [jacobiSym.neg (m : Int) hq, ZMod.χ₄_nat_one_mod_four hq4, one_mul]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm hq4]
  have hmod := int_mod_neg_one_of_nat_mod_pred hm1 hqm
  rw [jacobiSym.mod_left' hmod]
  rw [jacobiSym.at_neg_one hm, ZMod.χ₄_nat_one_mod_four hm4]

theorem jacobi_neg_odd_three_mod_eight {m q : Nat}
    (hm : Odd m) (hm8 : m % 8 = 3) (_hm1 : 1 < m)
    (hq : Odd q) (hq4 : q % 4 = 1) (hqm : q % m = m - 2) :
    jacobiSym (-(m : Int)) q = 1 := by
  rw [jacobiSym.neg (m : Int) hq, ZMod.χ₄_nat_one_mod_four hq4, one_mul]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm hq4]
  have hInt : (q : Int) % (m : Int) = (-2 : Int) % (m : Int) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    have hdecomp := Nat.mod_add_div q m
    have hnat : q + 2 = m * (q / m + 1) := by
      rw [mul_add, mul_one]
      omega
    refine ⟨(q / m + 1 : Nat), ?_⟩
    norm_num
    exact_mod_cast hnat
  rw [jacobiSym.mod_left' hInt]
  rw [jacobiSym.at_neg_two hm]
  rw [ZMod.χ₈'_nat_eq_if_mod_eight m]
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  simp [hm2, hm8]

theorem jacobi_neg_twice_odd_one_mod_four {r q : Nat}
    (hr : Odd r) (hr4 : r % 4 = 1) (hr1 : 1 < r)
    (hq : Odd q) (hq8 : q % 8 = 1) (hqr : q % r = r - 1) :
    jacobiSym (-(2 * r : Nat) : Int) q = 1 := by
  have hq4 : q % 4 = 1 := by omega
  rw [show ((2 * r : Nat) : Int) = 2 * (r : Int) by norm_num]
  rw [jacobiSym.neg (2 * (r : Int)) hq,
    ZMod.χ₄_nat_one_mod_four hq4, one_mul]
  rw [show (2 * (r : Nat) : Int) = 2 * (r : Int) by norm_num,
    jacobiSym.mul_left, jacobiSym.at_two hq]
  rw [ZMod.χ₈_nat_eq_if_mod_eight q]
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq
  simp only [hq2, hq8, true_or, if_true]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hr hq4]
  have hmod := int_mod_neg_one_of_nat_mod_pred hr1 hqr
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hr,
    ZMod.χ₄_nat_one_mod_four hr4]
  norm_num

theorem jacobi_neg_twice_odd_three_mod_four {r q : Nat}
    (hr : Odd r) (hr4 : r % 4 = 3) (hr1 : 1 < r)
    (hq : Odd q) (hq8 : q % 8 = 5) (hqr : q % r = r - 1) :
    jacobiSym (-(2 * r : Nat) : Int) q = 1 := by
  have hq4 : q % 4 = 1 := by omega
  rw [show ((2 * r : Nat) : Int) = 2 * (r : Int) by norm_num]
  rw [jacobiSym.neg (2 * (r : Int)) hq,
    ZMod.χ₄_nat_one_mod_four hq4, one_mul]
  rw [show (2 * (r : Nat) : Int) = 2 * (r : Int) by norm_num,
    jacobiSym.mul_left, jacobiSym.at_two hq]
  rw [ZMod.χ₈_nat_eq_if_mod_eight q]
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq
  simp only [hq2, hq8]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hr hq4]
  have hmod := int_mod_neg_one_of_nat_mod_pred hr1 hqr
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hr,
    ZMod.χ₄_nat_three_mod_four hr4]
  norm_num

theorem exists_int_sq_add_dvd_of_jacobi_one {m q : Nat}
    (hq : q.Prime) (hmpos : 0 < m) (hmq : m < q)
    (hjac : jacobiSym (-(m : Int)) q = 1) :
    ∃ b : Int, (q : Int) ∣ b ^ 2 + m := by
  letI : Fact q.Prime := ⟨hq⟩
  have hmq0 : ((-(m : Int) : Int) : ZMod q) ≠ 0 := by
    intro hzero
    have hzero' : ((m : Nat) : ZMod q) = 0 := by
      have : -((m : Nat) : ZMod q) = 0 := by simpa using hzero
      exact neg_eq_zero.mp this
    rw [ZMod.natCast_eq_zero_iff] at hzero'
    have hdiv := hzero'
    have hle : q ≤ m := Nat.le_of_dvd hmpos hdiv
    omega
  have hleg : legendreSym q (-(m : Int)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hjac
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff q hmq0).1 hleg
  refine ⟨x.val, ?_⟩
  rw [← (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val ^ 2 + m) q)]
  push_cast
  rw [ZMod.natCast_zmod_val]
  rw [pow_two, ← hx]
  push_cast
  ring

end Submission.ThreeSquareTheorem
