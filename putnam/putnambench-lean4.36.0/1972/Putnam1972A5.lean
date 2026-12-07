import Mathlib

open EuclideanGeometry Filter Topology Set

/--
Show that if $n$ is an integer greater than $1$, then $n$ does not divide $2^n - 1$.
-/
theorem putnam_1972_a5
(n : ℕ)
(hn : n > 1)
: ¬((n : ℤ) ∣ 2^n - 1) :=
by
  intro hdiv
  let p := n.minFac
  have hn_ne_one : n ≠ 1 := by omega
  have hp_prime : Nat.Prime p := Nat.minFac_prime hn_ne_one
  have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_int : (p : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
    exact (Int.natCast_dvd_natCast.mpr hp_dvd_n).trans hdiv
  have hpow : (2 : ZMod p) ^ n = 1 := by
    have hz : (((2 : ℤ) ^ n - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ n - 1) p).2 hp_dvd_int
    simpa [Int.cast_sub, Int.cast_pow, sub_eq_zero] using hz
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    have hn_ne_zero : n ≠ 0 := by omega
    have htwo_zero : (2 : ZMod p) = 0 := by
      change ((2 : ℕ) : ZMod p) = 0
      rw [ZMod.natCast_eq_zero_iff]
      exact hp2.symm ▸ dvd_rfl
    have hzero_one : (0 : ZMod p) = 1 := by
      rw [← hpow, htwo_zero, zero_pow hn_ne_zero]
    exact zero_ne_one hzero_one
  have htwo_ne_zero : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro htwo_zero
    have hp_dvd_two : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo_zero
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hp_dvd_two with hp_one | hp_two
    · exact hp_prime.ne_one hp_one
    · exact hp_ne_two hp_two
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one htwo_ne_zero
  have hcop : Nat.Coprime n (p - 1) := by
    apply Nat.coprime_of_lt_minFac
    · have hp_gt_one : 1 < p := hp_prime.one_lt
      omega
    · change p - 1 < p
      have hp_pos : 0 < p := hp_prime.pos
      omega
  have htwo_eq_one : (2 : ZMod p) = 1 :=
    (pow_eq_one_iff_of_coprime (a := (2 : ZMod p)) hcop).mp ⟨hpow, hfermat⟩
  have hp_dvd_one : p ∣ 1 := by
    have hmod : 1 ≡ 2 [MOD p] :=
      ((ZMod.natCast_eq_natCast_iff 2 1 p).mp (by simpa using htwo_eq_one)).symm
    simpa using (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).mp hmod
  exact hp_prime.not_dvd_one hp_dvd_one
