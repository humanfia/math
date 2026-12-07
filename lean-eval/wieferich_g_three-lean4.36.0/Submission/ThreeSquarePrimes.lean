import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

open Nat

namespace Submission.ThreeSquareTheorem

theorem coprime_two_mul_pred (m : Nat) (hm : 0 < m) :
    (2 * m - 1).Coprime m := by
  rw [show 2 * m - 1 = (m - 1) + m by omega, coprime_add_self_left]
  rw [coprime_self_sub_left (by omega)]
  simp

theorem coprime_pred (m : Nat) (hm : 0 < m) :
    (m - 1).Coprime m := by
  rw [coprime_self_sub_left (by omega)]
  simp

theorem coprime_sub_two (m : Nat) (hm : Odd m) (hm2 : 2 ≤ m) :
    (m - 2).Coprime m := by
  rw [coprime_self_sub_left hm2]
  exact Nat.coprime_two_left.mpr hm

theorem coprime_eight_of_odd {a : Nat} (ha : Odd a) : a.Coprime 8 := by
  convert (Nat.coprime_two_right.mpr ha).pow_right 3 using 1

theorem coprime_four_of_odd {a : Nat} (ha : Odd a) : a.Coprime 4 := by
  convert (Nat.coprime_two_right.mpr ha).pow_right 2 using 1

theorem exists_prime_case_odd_one_mod_four {m : Nat}
    (hmpos : 0 < m) (hm4 : m % 4 = 1) :
    ∃ q : Nat, m < q ∧ q.Prime ∧ q % 8 = 1 ∧ q % m = m - 1 := by
  let a := 2 * m - 1
  let N := 8 * m
  have haodd : Odd a := by
    rw [Nat.odd_iff]
    dsimp [a]
    omega
  have hacop : a.Coprime N := by
    dsimp [N]
    exact (coprime_eight_of_odd haodd).mul_right
      (coprime_two_mul_pred m hmpos)
  obtain ⟨q, hmq, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m (by dsimp [N]; positivity) hacop
  have hqmod8 := Nat.ModEq.of_dvd (by dsimp [N]; exact dvd_mul_right 8 m) hqmod
  have hqmodm := Nat.ModEq.of_dvd (by dsimp [N]; exact dvd_mul_left m 8) hqmod
  change q % 8 = a % 8 at hqmod8
  change q % m = a % m at hqmodm
  refine ⟨q, hmq, hqprime, ?_, ?_⟩
  · dsimp [a] at hqmod8
    clear hqmodm
    omega
  · dsimp [a] at hqmodm
    clear hqmod8
    have haeq : 2 * m - 1 = m + (m - 1) := by omega
    have hpredmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    have hamod : (2 * m - 1) % m = m - 1 := by
      rw [haeq, Nat.add_mod, Nat.mod_self, zero_add, hpredmod]
      exact hpredmod
    rw [hamod] at hqmodm
    exact hqmodm

theorem exists_prime_case_even {m : Nat}
    (hmpos : 0 < m) (hmeven : Even m) :
    ∃ q : Nat, m < q ∧ q.Prime ∧ q % 8 = (m - 1) % 8 ∧
      q % (m / 2) = m / 2 - 1 := by
  let a := m - 1
  let N := 4 * m
  have haodd : Odd a := by
    rw [Nat.odd_iff]
    dsimp [a]
    rcases hmeven with ⟨k, rfl⟩
    omega
  have hacop : a.Coprime N := by
    dsimp [N]
    exact (coprime_four_of_odd haodd).mul_right (coprime_pred m hmpos)
  obtain ⟨q, hmq, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m (by dsimp [N]; positivity) hacop
  have h8dvd : 8 ∣ N := by
    rcases hmeven with ⟨k, rfl⟩
    dsimp [N]
    use k
    ring
  have hhalfdvd : m / 2 ∣ N := by
    dsimp [N]
    refine dvd_mul_of_dvd_right ?_ 4
    exact ⟨2, by rw [Nat.mul_comm, Nat.two_mul_div_two_of_even hmeven]⟩
  have hqmod8 := Nat.ModEq.of_dvd h8dvd hqmod
  have hqmodhalf := Nat.ModEq.of_dvd hhalfdvd hqmod
  change q % 8 = a % 8 at hqmod8
  change q % (m / 2) = a % (m / 2) at hqmodhalf
  refine ⟨q, hmq, hqprime, by simpa [a] using hqmod8, ?_⟩
  dsimp [a] at hqmodhalf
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

theorem exists_prime_case_three_mod_eight {m : Nat}
    (hm8 : m % 8 = 3) :
    ∃ q : Nat, m < q ∧ q.Prime ∧ q % 8 = 1 ∧ q % m = m - 2 := by
  have hmpos : 0 < m := by omega
  have hmod2 : m % 2 = 1 := by omega
  have hmodd : Odd m := Nat.odd_iff.mpr hmod2
  let a := m - 2
  let N := 8 * m
  have haodd : Odd a := by
    rw [Nat.odd_iff]
    dsimp [a]
    omega
  have hacop : a.Coprime N := by
    dsimp [N]
    exact (coprime_eight_of_odd haodd).mul_right
      (coprime_sub_two m hmodd (by omega))
  obtain ⟨q, hmq, hqprime, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m (by dsimp [N]; positivity) hacop
  have hqmod8 := Nat.ModEq.of_dvd (by dsimp [N]; exact dvd_mul_right 8 m) hqmod
  have hqmodm := Nat.ModEq.of_dvd (by dsimp [N]; exact dvd_mul_left m 8) hqmod
  change q % 8 = a % 8 at hqmod8
  change q % m = a % m at hqmodm
  refine ⟨q, hmq, hqprime, ?_, ?_⟩
  · dsimp [a] at hqmod8
    clear hqmodm
    omega
  · dsimp [a] at hqmodm
    clear hqmod8
    rw [Nat.mod_eq_of_lt (by omega : m - 2 < m)] at hqmodm
    exact hqmodm

end Submission.ThreeSquareTheorem
