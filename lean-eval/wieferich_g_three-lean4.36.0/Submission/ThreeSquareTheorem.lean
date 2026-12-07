import Submission.ThreeSquares
import Submission.ThreeSquarePrimes
import Submission.ThreeSquareJacobi
import Submission.ThreeSquareNorm
import Submission.ThreeSquareMinkowski
import Submission.ThreeSquareSpecialMinkowski
import Submission.ThreeSquareSpecialNorm

namespace Submission.ThreeSquareTheorem

open Nat Submission.ThreeSquares

theorem exists_prime_case_even_full {m : Nat}
    (hmpos : 0 < m) (hmeven : Even m) :
    ∃ q : Nat, m < q ∧ q.Prime ∧ q % 8 = (m - 1) % 8 ∧
      q % m = m - 1 ∧ q % (m / 2) = m / 2 - 1 := by
  let a := m - 1
  let modulus := 8 * m
  have haodd : Odd a := by
    rw [Nat.odd_iff]
    dsimp [a]
    rcases hmeven with ⟨k, rfl⟩
    omega
  have hacop : a.Coprime modulus := by
    dsimp [modulus]
    exact (coprime_eight_of_odd haodd).mul_right (coprime_pred m hmpos)
  obtain ⟨q, hmq, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m
      (by dsimp [modulus]; positivity) hacop
  have hqmod8 := Nat.ModEq.of_dvd
    (by dsimp [modulus]; exact dvd_mul_right 8 m) hqmod
  have hqmodm := Nat.ModEq.of_dvd
    (by dsimp [modulus]; exact dvd_mul_left m 8) hqmod
  have hhalfDvd : m / 2 ∣ modulus := by
    let r := m / 2
    have hmr : 2 * r = m := Nat.two_mul_div_two_of_even hmeven
    refine ⟨16, ?_⟩
    dsimp [modulus, r]
    rw [show m / 2 * 16 = 8 * (2 * (m / 2)) by ring, hmr]
  have hqmodhalf := Nat.ModEq.of_dvd hhalfDvd hqmod
  change q % 8 = a % 8 at hqmod8
  change q % m = a % m at hqmodm
  change q % (m / 2) = a % (m / 2) at hqmodhalf
  refine ⟨q, hmq, hqprime, by simpa [a] using hqmod8, ?_, ?_⟩
  · dsimp [a] at hqmodm
    rw [Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hqmodm
    exact hqmodm
  · dsimp [a] at hqmodhalf
    let r := m / 2
    have hmr : 2 * r = m := Nat.two_mul_div_two_of_even hmeven
    have hrpos : 0 < r := by omega
    have haeq : m - 1 = r + (r - 1) := by omega
    change q % r = (m - 1) % r at hqmodhalf
    have hpredmod : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
    have hamod : (m - 1) % r = r - 1 := by
      rw [haeq, Nat.add_mod, Nat.mod_self, zero_add, hpredmod]
      exact hpredmod
    rw [hamod] at hqmodhalf
    simpa [r] using hqmodhalf

theorem dvd_add_one_of_mod_pred {m q : Nat} (hm : 0 < m)
    (hqmod : q % m = m - 1) : m ∣ q + 1 := by
  have hdecomp := Nat.mod_add_div q m
  rw [hqmod] at hdecomp
  refine ⟨q / m + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

theorem exists_even_root {m q : Nat} (hqOdd : Odd q)
    (hroot : ∃ b : Int, (q : Int) ∣ b ^ 2 + m) :
    ∃ e : Int, (q : Int) ∣ (2 * e) ^ 2 + m := by
  obtain ⟨b, hb⟩ := hroot
  rcases Int.even_or_odd' b with ⟨e, rfl | rfl⟩
  · exact ⟨e, hb⟩
  · rcases hqOdd with ⟨j, hj⟩
    have hqj : (q : Int) = 2 * (j : Int) + 1 := by exact_mod_cast hj
    refine ⟨e + j + 1, ?_⟩
    have hshift : (q : Int) ∣ (2 * e + 1 + (q : Int)) ^ 2 + m := by
      have hdiv := dvd_add hb (dvd_mul_right (q : Int)
        (2 * (2 * e + 1) + (q : Int)))
      have heq : (2 * e + 1 + (q : Int)) ^ 2 + (m : Int) =
          ((2 * e + 1) ^ 2 + (m : Int)) +
            (q : Int) * (2 * (2 * e + 1) + (q : Int)) := by ring
      rw [heq]
      exact hdiv
    rw [hqj] at hshift
    convert hshift using 1
    ring

theorem ordinary_squarefree_three_squares_odd {m : Nat}
    (hm : 1 < m) (hmsq : Squarefree m) (hmOdd : Odd m)
    (hm4 : m % 4 = 1) :
    ∃ x y z : Int, x ^ 2 + y ^ 2 + z ^ 2 = (m : Int) := by
  obtain ⟨q, hmq, hqprime, hq8, hqmod⟩ :=
    exists_prime_case_odd_one_mod_four (m := m) (by omega) hm4
  have hqOdd : Odd q := by rw [Nat.odd_iff]; omega
  have hq4 : q % 4 = 1 := by omega
  have hjac := jacobi_neg_odd_one_mod_four hmOdd hm4 hm hqOdd hq4 hqmod
  obtain ⟨b, hbdiv⟩ :=
    exists_int_sq_add_dvd_of_jacobi_one (m := m) (q := q)
      hqprime (by omega) hmq hjac
  obtain ⟨h, hrel⟩ := hbdiv
  obtain ⟨x, y, z, htotal, hnorm⟩ :=
    Submission.ThreeSquareTheorem.exists_basic_total_eq_m (b := b) (h := h)
      (by omega) hqprime hmq hqmod hrel
  let U : Int := (q : Int) * x + b * y
  let R : Int := U + (m : Int) * z
  let N : Int := (q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2
  have hqplus : m ∣ q + 1 := dvd_add_one_of_mod_pred (by omega) hqmod
  obtain ⟨a, c, hac⟩ := Submission.ThreeSquareTheorem.exists_int_sq_add_sq_of_norm_rel
    (m := m) (q := q) (R := R) (N := N) (U := U) (y := y)
    (by omega) hmsq hqprime hmq hq4
    (by
      intro p _hp _hp4 hpm
      exact dvd_trans hpm hqplus)
    (by simpa [R, N, U] using htotal)
    (by simpa [R, N, U] using hnorm)
  exact ⟨R, a, c, by nlinarith⟩

theorem ordinary_squarefree_three_squares_even {m : Nat}
    (hm : 2 < m) (hmsq : Squarefree m) (hmeven : Even m) :
    ∃ x y z : Int, x ^ 2 + y ^ 2 + z ^ 2 = (m : Int) := by
  obtain ⟨q, hmq, hqprime, hq8, hqmod, hqhalf⟩ :=
    exists_prime_case_even_full (m := m) (by omega) hmeven
  have hqOdd : Odd q := hqprime.odd_of_ne_two (by omega)
  let r := m / 2
  have hmr : 2 * r = m := Nat.two_mul_div_two_of_even hmeven
  have hrOdd : Odd r := by
    rw [Nat.odd_iff]
    have hnot4 : ¬4 ∣ m := by
      intro h4
      exact (Nat.squarefree_iff_prime_squarefree.mp hmsq 2 (by norm_num))
        (by simpa using h4)
    omega
  have hr1 : 1 < r := by omega
  have hm8Cases : m % 8 = 2 ∨ m % 8 = 6 := by
    have hmEvenMod : m % 2 = 0 := Nat.even_iff.mp hmeven
    have hnot4 : ¬4 ∣ m := by
      intro h4
      exact (Nat.squarefree_iff_prime_squarefree.mp hmsq 2 (by norm_num))
        (by simpa using h4)
    have hm4ne : m % 4 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hnot4
    have hm2reduce : m % 2 = (m % 8) % 2 := by
      rw [Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 8)]
    have hm4reduce : m % 4 = (m % 8) % 4 := by
      rw [Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 8)]
    have hm8lt : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases hm8eq : m % 8 <;> omega
  have hq4 : q % 4 = 1 := by
    have hreduce : q % 4 = (q % 8) % 4 := by
      rw [Nat.mod_mod_of_dvd q (by norm_num : 4 ∣ 8)]
    rw [hreduce, hq8]
    rcases hm8Cases with hm8 | hm8 <;> omega
  have hjac : jacobiSym (-(m : Int)) q = 1 := by
    have hrCases : r % 4 = 1 ∨ r % 4 = 3 := by
      rw [Nat.odd_iff] at hrOdd
      omega
    rcases hrCases with hr4 | hr4
    · have hq8one : q % 8 = 1 := by
        have hm8 : m % 8 = 2 := by omega
        omega
      simpa [← hmr] using
        jacobi_neg_twice_odd_one_mod_four hrOdd hr4 hr1 hqOdd hq8one hqhalf
    · have hq8five : q % 8 = 5 := by
        have hm8 : m % 8 = 6 := by omega
        omega
      simpa [← hmr] using
        jacobi_neg_twice_odd_three_mod_four hrOdd hr4 hr1 hqOdd hq8five hqhalf
  obtain ⟨b, hbdiv⟩ :=
    exists_int_sq_add_dvd_of_jacobi_one (m := m) (q := q)
      hqprime (by omega) hmq hjac
  obtain ⟨h, hrel⟩ := hbdiv
  obtain ⟨x, y, z, htotal, hnorm⟩ :=
    Submission.ThreeSquareTheorem.exists_basic_total_eq_m (b := b) (h := h)
      (by omega) hqprime hmq hqmod hrel
  let U : Int := (q : Int) * x + b * y
  let R : Int := U + (m : Int) * z
  let N : Int := (q : Int) * x ^ 2 + 2 * b * x * y + h * y ^ 2
  have hqplus : m ∣ q + 1 := dvd_add_one_of_mod_pred (by omega) hqmod
  obtain ⟨a, c, hac⟩ := Submission.ThreeSquareTheorem.exists_int_sq_add_sq_of_norm_rel
    (m := m) (q := q) (R := R) (N := N) (U := U) (y := y)
    (by omega) hmsq hqprime hmq hq4
    (by
      intro p _hp _hp4 hpm
      exact dvd_trans hpm hqplus)
    (by simpa [R, N, U] using htotal)
    (by simpa [R, N, U] using hnorm)
  exact ⟨R, a, c, by nlinarith⟩

theorem special_squarefree_three_squares {m : Nat}
    (hm8 : m % 8 = 3) (hmsq : Squarefree m) :
    ∃ x y z : Int, x ^ 2 + y ^ 2 + z ^ 2 = (m : Int) := by
  have hm : 1 < m := by omega
  have hmOdd : Odd m := by rw [Nat.odd_iff]; omega
  obtain ⟨q, hmq, hqprime, hq8, hqmod⟩ :=
    exists_prime_case_three_mod_eight (m := m) hm8
  have hqOdd : Odd q := hqprime.odd_of_ne_two (by omega)
  have hq4 : q % 4 = 1 := by omega
  have hjac := jacobi_neg_odd_three_mod_eight hmOdd hm8 hm hqOdd hq4 hqmod
  obtain ⟨e, hediv⟩ := exists_even_root hqOdd <|
    exists_int_sq_add_dvd_of_jacobi_one (m := m) (q := q)
      hqprime (by omega) hmq hjac
  obtain ⟨h, hrel⟩ := hediv
  have hqDecomp := Nat.mod_add_div q 8
  have hmDecomp := Nat.mod_add_div m 8
  rw [hq8] at hqDecomp
  rw [hm8] at hmDecomp
  let q0 : Int := q / 8
  let m0 : Int := m / 8
  have hqEq : (q : Int) = 8 * q0 + 1 := by
    dsimp [q0]
    have hqEq' : (q : Int) = 1 + 8 * (q / 8 : Nat) := by
      exact_mod_cast hqDecomp.symm
    linarith
  have hmEq : (m : Int) = 8 * m0 + 3 := by
    dsimp [m0]
    have hmEq' : (m : Int) = 3 + 8 * (m / 8 : Nat) := by
      exact_mod_cast hmDecomp.symm
    linarith
  let ell : Int := e ^ 2 + 2 * m0 - 2 * q0 * h
  have hell : h = 4 * ell + 3 := by
    dsimp [ell]
    rw [hqEq, hmEq] at hrel
    nlinarith
  let c : Int := 4 * q0 + e + 4 * m0 + 2
  let k : Int := 2 * q0 + e + ell + 1
  have hc : 2 * c = (q : Int) + 2 * e + m := by
    dsimp [c]
    rw [hqEq, hmEq]
    ring
  have hk : 4 * k = (q : Int) + 2 * (2 * e) + h := by
    dsimp [k]
    rw [hqEq, hell]
    ring
  obtain ⟨R, N, U, Y, htotal, hnorm⟩ :=
    Submission.ThreeSquareTheorem.Special.exists_special_total_eq_m
      (m := m) (q := q) (b := 2 * e) (c := c) (h := h) (k := k)
      (by omega) (by omega) hmOdd hqprime hmq hqmod hc hk hrel
  have hqplusM : m ∣ q + 2 := by
    have hdecomp := Nat.mod_add_div q m
    rw [hqmod] at hdecomp
    refine ⟨q / m + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  obtain ⟨a, b, hab⟩ :=
    Submission.ThreeSquareTheorem.Special.exists_int_sq_add_sq_of_special_norm_rel
      (m := m) (q := q) (R := R) (N := N) (U := U) (y := Y)
      (by omega) hmsq hqprime hmq
      (by
        intro p _hp _hp4 hpm
        exact dvd_trans hpm hqplusM)
      htotal hnorm
  exact ⟨R, a + b, a - b, by nlinarith⟩

theorem squarefree_three_squares {m : Nat} (hm : 0 < m)
    (hmsq : Squarefree m) (hm7 : m % 8 ≠ 7) :
    ∃ x y z : Int, x ^ 2 + y ^ 2 + z ^ 2 = (m : Int) := by
  by_cases hm1 : m = 1
  · subst m
    exact ⟨1, 0, 0, by norm_num⟩
  by_cases hm2 : m = 2
  · subst m
    exact ⟨1, 1, 0, by norm_num⟩
  have hnot4 : ¬4 ∣ m := by
    intro h4
    exact (Nat.squarefree_iff_prime_squarefree.mp hmsq 2 (by norm_num))
      (by simpa using h4)
  have hcases : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
      m % 8 = 5 ∨ m % 8 = 6 := by omega
  rcases hcases with hm8 | hm8 | hm8 | hm8 | hm8
  · exact ordinary_squarefree_three_squares_odd (by omega) hmsq
      (by rw [Nat.odd_iff]; omega) (by omega)
  · exact ordinary_squarefree_three_squares_even (by omega) hmsq
      ⟨m / 2, by omega⟩
  · exact special_squarefree_three_squares hm8 hmsq
  · exact ordinary_squarefree_three_squares_odd (by omega) hmsq
      (by rw [Nat.odd_iff]; omega) (by omega)
  · exact ordinary_squarefree_three_squares_even (by omega) hmsq
      ⟨m / 2, by omega⟩

theorem odd_square_mod_eight (s : Nat) (hs : Odd s) : s ^ 2 % 8 = 1 := by
  rcases hs with ⟨k, rfl⟩
  rcases Nat.even_or_odd k with hk | hk
  · rcases hk with ⟨j, rfl⟩
    rw [show (2 * (j + j) + 1) ^ 2 = 8 * (2 * j ^ 2 + j) + 1 by ring]
    simp
  · rcases hk with ⟨j, rfl⟩
    rw [show (2 * (2 * j + 1) + 1) ^ 2 =
      8 * (2 * j ^ 2 + 3 * j + 1) + 1 by ring]
    simp

theorem threeSquareSufficiency : ThreeSquareSufficiency := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn0 : n = 0
      · subst n
        exact ⟨0, 0, 0, by norm_num⟩
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases h4 : 4 ∣ n
      · obtain ⟨r, hr⟩ := h4
        have hrpos : 0 < r := by omega
        have hrlt : r < n := by omega
        have hrnot : ¬IsThreeSquareException r := by
          rintro ⟨a, b, hab⟩
          apply hn
          refine ⟨a + 1, b, ?_⟩
          rw [hr, hab, pow_succ]
          ring
        obtain ⟨x, y, z, hxyz⟩ := ih r hrlt hrnot
        refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
        rw [hr]
        push_cast
        nlinarith
      · obtain ⟨d, s, hdpos, hspos, hsd, hdsq⟩ :=
          Nat.sq_mul_squarefree_of_pos hnpos
        have hsOdd : Odd s := by
          rw [← Nat.not_even_iff_odd]
          intro hsEven
          rcases hsEven with ⟨t, rfl⟩
          apply h4
          refine ⟨t ^ 2 * d, ?_⟩
          rw [← hsd]
          ring
        have hsmod : s ^ 2 % 8 = 1 := odd_square_mod_eight s hsOdd
        have hdmod : d % 8 = n % 8 := by
          have hmod := congrArg (fun x : Nat => x % 8) hsd
          rw [Nat.mul_mod, hsmod, one_mul, Nat.mod_mod] at hmod
          exact hmod
        have hnmod7 : n % 8 ≠ 7 := by
          intro hn7
          apply hn
          refine ⟨0, n / 8, ?_⟩
          norm_num
          have hdecomp := Nat.mod_add_div n 8
          rw [hn7] at hdecomp
          omega
        obtain ⟨x, y, z, hxyz⟩ :=
          squarefree_three_squares hdpos hdsq (by omega)
        refine ⟨(s : Int) * x, (s : Int) * y, (s : Int) * z, ?_⟩
        rw [← hsd]
        push_cast
        nlinarith

end Submission.ThreeSquareTheorem
