import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

set_option maxHeartbeats 800000

open Nat

namespace Submission.ThreeSquareTheorem.Special

theorem exists_int_sq_add_sq_of_special_norm_rel
    {m q : Nat} {R N U y : Int}
    (hm : 0 < m) (hmsq : Squarefree m)
    (hqprime : q.Prime) (hmq : m < q)
    (hqplus : ∀ p : Nat, p.Prime → p % 4 = 3 → p ∣ m → p ∣ q + 2)
    (htotal : R ^ 2 + 2 * N = (m : Int))
    (hnorm : 4 * (q : Int) * N = U ^ 2 + (m : Int) * y ^ 2) :
    ∃ a b : Int, a ^ 2 + b ^ 2 = N := by
  have hqposInt : (0 : Int) < q := by exact_mod_cast hqprime.pos
  have hNnonneg : 0 ≤ N := by
    have hrhs : 0 ≤ U ^ 2 + (m : Int) * y ^ 2 := by positivity
    nlinarith
  let Nn := N.toNat
  have hNcast : (Nn : Int) = N := Int.toNat_of_nonneg hNnonneg
  by_cases hNzero : Nn = 0
  · refine ⟨0, 0, ?_⟩
    rw [← hNcast, hNzero]
    norm_num
  have hNpos : 0 < Nn := Nat.pos_of_ne_zero hNzero
  obtain ⟨d, s, hdpos, hspos, hsd, hdsq⟩ :=
    Nat.sq_mul_squarefree_of_pos hNpos
  have htotal' : R ^ 2 + 2 * (Nn : Int) = (m : Int) := by
    simpa [hNcast] using htotal
  have hnorm' : 4 * (q : Int) * (Nn : Int) =
      U ^ 2 + (m : Int) * y ^ 2 := by
    simpa [hNcast] using hnorm
  have hdneg : IsSquare (-1 : ZMod d) :=
    (ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hdsq).2 <| by
      intro p hpMem hp4eq
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
      have hpD : p ∣ d := Nat.dvd_of_mem_primeFactors hpMem
      have hpOdd : Odd p := by
        rw [Nat.odd_iff]
        omega
      letI : Fact p.Prime := ⟨hp⟩
      have hjneg : jacobiSym (-1) p = -1 := by
        rw [jacobiSym.at_neg_one hpOdd, ZMod.χ₄_nat_three_mod_four hp4eq]
      have hpInt : Prime (p : Int) := by
        rw [Int.prime_iff_natAbs_prime]
        simpa using hp
      have hpNn : p ∣ Nn := by
        rw [← hsd]
        exact dvd_mul_of_dvd_right hpD _
      have hpNnInt : (p : Int) ∣ (Nn : Int) := by exact_mod_cast hpNn
      have hNnLeM : Nn ≤ m := by
        have hRnonneg : 0 ≤ R ^ 2 := sq_nonneg R
        exact_mod_cast (by nlinarith [htotal'] : (Nn : Int) ≤ (m : Int))
      have hpLeM : p ≤ m :=
        (Nat.le_of_dvd hNpos hpNn).trans hNnLeM
      by_cases hpM : p ∣ m
      · have hpMCopy := hpM
        obtain ⟨m1, hm1⟩ := hpM
        obtain ⟨d1, hd1⟩ := hpD
        have hpRpow : (p : Int) ∣ R ^ 2 := by
          have hpMInt : (p : Int) ∣ (m : Int) := by exact_mod_cast hpMCopy
          rw [← htotal'] at hpMInt
          have hpTwoN : (p : Int) ∣ 2 * (Nn : Int) :=
            dvd_mul_of_dvd_right hpNnInt _
          simpa using (dvd_sub hpMInt hpTwoN)
        have hpR : (p : Int) ∣ R := hpInt.dvd_of_dvd_pow hpRpow
        have hpUpow : (p : Int) ∣ U ^ 2 := by
          have hpLeft : (p : Int) ∣ 4 * (q : Int) * (Nn : Int) :=
            dvd_mul_of_dvd_right hpNnInt _
          rw [hnorm'] at hpLeft
          have hpMY : (p : Int) ∣ (m : Int) * y ^ 2 :=
            dvd_mul_of_dvd_left (by exact_mod_cast hpMCopy) _
          simpa using (dvd_sub hpLeft hpMY)
        have hpU : (p : Int) ∣ U := hpInt.dvd_of_dvd_pow hpUpow
        obtain ⟨r, hr⟩ := hpR
        obtain ⟨u, hu⟩ := hpU
        have hpm1 : ¬p ∣ m1 := by
          intro hdiv
          apply (Nat.squarefree_iff_prime_squarefree.mp hmsq p hp)
          obtain ⟨j, hj⟩ := hdiv
          refine ⟨j, ?_⟩
          rw [hm1, hj]
          ring
        have heq1 : (p : Int) * r ^ 2 + 2 * (s : Int) ^ 2 * (d1 : Int) =
            (m1 : Int) := by
          rw [← hsd] at htotal'
          rw [hm1, hd1, hr] at htotal'
          push_cast at htotal'
          have hpPosInt : (0 : Int) < p := by exact_mod_cast hp.pos
          nlinarith
        have heq2 : 4 * (q : Int) * (s : Int) ^ 2 * (d1 : Int) =
            (p : Int) * u ^ 2 + (m1 : Int) * y ^ 2 := by
          rw [← hsd] at hnorm'
          rw [hm1, hd1, hu] at hnorm'
          push_cast at hnorm'
          have hpPosInt : (0 : Int) < p := by exact_mod_cast hp.pos
          nlinarith
        have hpProd : (p : Int) ∣
            (m1 : Int) * (2 * (q : Int) - y ^ 2) := by
          refine ⟨2 * (q : Int) * r ^ 2 + u ^ 2, ?_⟩
          nlinarith [heq1, heq2]
        have hpM1Int : ¬(p : Int) ∣ (m1 : Int) := by exact_mod_cast hpm1
        have hpQminus : (p : Int) ∣ 2 * (q : Int) - y ^ 2 := by
          rcases hpInt.dvd_mul.mp hpProd with h | h
          · exact False.elim (hpM1Int h)
          · exact h
        have hpQplusNat : p ∣ q + 2 := hqplus p hp hp4eq hpMCopy
        have hpQplus : (p : Int) ∣ 2 * ((q : Int) + 2) := by
          exact dvd_mul_of_dvd_right (by exact_mod_cast hpQplusNat) _
        have hpY : (p : Int) ∣ y ^ 2 - (-1 : Int) * 2 ^ 2 := by
          have hdiv := dvd_sub hpQplus hpQminus
          have heq : y ^ 2 - (-1 : Int) * 2 ^ 2 =
              2 * ((q : Int) + 2) - (2 * (q : Int) - y ^ 2) := by ring
          rw [heq]
          exact hdiv
        obtain ⟨_hpY, hpTwo⟩ :=
          jacobiSym.prime_dvd_of_eq_neg_one hjneg hpY
        have hpTwoNat : p ∣ 2 := by exact_mod_cast hpTwo
        have hpLeTwo : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpTwoNat
        exact False.elim (by omega)
      · have hpMInt : ¬(p : Int) ∣ (m : Int) := by exact_mod_cast hpM
        have hpR : ¬(p : Int) ∣ R := by
          intro hpR
          apply hpMInt
          rw [← htotal']
          exact dvd_add (dvd_pow hpR (by norm_num))
            (dvd_mul_of_dvd_right hpNnInt _)
        have hpMR : (p : Int) ∣ (m : Int) - R ^ 2 := by
          rw [← htotal']
          ring_nf
          exact dvd_mul_of_dvd_left hpNnInt _
        have hdesc : ∀ t : Nat, 0 < t → ∀ V w : Int,
            4 * (q : Int) * ((t : Int) ^ 2 * (d : Int)) =
              V ^ 2 + (m : Int) * w ^ 2 → False := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t ih =>
              intro ht V w hrel'
              have hpLeft : (p : Int) ∣
                  4 * (q : Int) * ((t : Int) ^ 2 * (d : Int)) := by
                exact dvd_mul_of_dvd_right
                  (dvd_mul_of_dvd_right (by exact_mod_cast hpD) _) _
              rw [hrel'] at hpLeft
              have hpSquares : (p : Int) ∣
                  V ^ 2 - (-1 : Int) * (R * w) ^ 2 := by
                have hpAdjust : (p : Int) ∣
                    ((m : Int) - R ^ 2) * w ^ 2 :=
                  dvd_mul_of_dvd_left hpMR _
                have hdiv := dvd_sub hpLeft hpAdjust
                have heq : V ^ 2 - (-1 : Int) * (R * w) ^ 2 =
                    (V ^ 2 + (m : Int) * w ^ 2) -
                      (((m : Int) - R ^ 2) * w ^ 2) := by ring
                rw [heq]
                exact hdiv
              obtain ⟨hpV, hpRw⟩ :=
                jacobiSym.prime_dvd_of_eq_neg_one hjneg hpSquares
              have hpW : (p : Int) ∣ w := by
                rcases hpInt.dvd_mul.mp hpRw with h | h
                · exact False.elim (hpR h)
                · exact h
              by_cases hpT : p ∣ t
              · obtain ⟨t1, ht1⟩ := hpT
                obtain ⟨v1, hv1⟩ := hpV
                obtain ⟨w1, hw1⟩ := hpW
                have hpPos : 0 < p := hp.pos
                have ht1pos : 0 < t1 := by
                  by_contra ht1zero
                  have : t1 = 0 := Nat.eq_zero_of_not_pos ht1zero
                  rw [this] at ht1
                  simp at ht1
                  omega
                have ht1lt : t1 < t := by
                  have hpTwo : 2 ≤ p := hp.two_le
                  rw [ht1]
                  nlinarith
                apply ih t1 ht1lt ht1pos v1 w1
                rw [ht1, hv1, hw1] at hrel'
                push_cast at hrel'
                have hpSqPos : (0 : Int) < (p : Int) ^ 2 := by
                  exact sq_pos_of_pos (by exact_mod_cast hpPos)
                nlinarith
              · have hpq : ¬p ∣ q := by
                  intro hpq
                  rcases (Nat.dvd_prime hqprime).mp hpq with hpone | hpqeq
                  · exact hp.ne_one hpone
                  · subst q
                    omega
                have hppInt : (p : Int) * (p : Int) ∣
                    4 * (q : Int) * ((t : Int) ^ 2 * (d : Int)) := by
                  obtain ⟨v1, hv1⟩ := hpV
                  obtain ⟨w1, hw1⟩ := hpW
                  rw [hrel', hv1, hw1]
                  refine ⟨v1 ^ 2 + (m : Int) * w1 ^ 2, by ring⟩
                have hppNat : p * p ∣ 4 * q * (t ^ 2 * d) := by
                  exact_mod_cast hppInt
                have hpFour : p.Coprime 4 := by
                  simpa [pow_two] using
                    (Nat.coprime_two_right.mpr hpOdd).pow_right 2
                have hpqcop : p.Coprime q :=
                  hp.coprime_iff_not_dvd.mpr hpq
                have hptcop : p.Coprime t :=
                  hp.coprime_iff_not_dvd.mpr hpT
                have hcop : (p * p).Coprime (4 * q * t ^ 2) := by
                  simpa [pow_two, mul_assoc] using
                    (hpFour.mul_right
                      (hpqcop.mul_right (hptcop.pow_right 2))).pow_left 2
                have hppD : p * p ∣ d := by
                  apply hcop.dvd_of_dvd_mul_left
                  simpa [mul_assoc] using hppNat
                exact (Nat.squarefree_iff_prime_squarefree.mp hdsq p hp) hppD
        exact False.elim <| hdesc s hspos U y <| by
          rw [← hsd] at hnorm'
          simpa [mul_assoc] using hnorm'
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hdneg
  refine ⟨(s * a : Nat), (s * b : Nat), ?_⟩
  rw [← hNcast, ← hsd, hab]
  push_cast
  ring

end Submission.ThreeSquareTheorem.Special
