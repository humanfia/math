import Submission.Degree41TaylorPowers

set_option warningAsError false

noncomputable section

namespace Degree41TaylorKernel

open scoped BigOperators

def unitTrunc : Degree41Finite.Trunc :=
  Array.ofFn (fun n : Fin Degree41Finite.cutoff => if (n : Nat) = 0 then 1 else 0)

theorem power00_eq_unitTrunc : Degree41Finite.power00 = unitTrunc := by
  decide +kernel

theorem power00_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power00 n =
      (oddPrefixPolynomial ^ 0).coeff n := by
  rw [power00_eq_unitTrunc]
  by_cases h : n = 0
  · subst n
    simp [unitTrunc, Degree41Finite.coeff, Degree41Finite.cutoff, Array.getD,
      Polynomial.coeff_one]
  · simp [unitTrunc, Degree41Finite.coeff, Array.getD, hn, h,
      Polynomial.coeff_one]

theorem convolutionCoefficient_eq_coeff_mul
    (p q : Degree41Finite.Trunc) (P Q : Polynomial ℤ) (n : Nat)
    (hp : ∀ m ≤ n, Degree41Finite.coeff p m = P.coeff m)
    (hq : ∀ m ≤ n, Degree41Finite.coeff q m = Q.coeff m) :
    Degree41Finite.convolutionCoefficient p q n = (P * Q).coeff n := by
  rw [Degree41Finite.convolutionCoefficient, foldl_range_add]
  simp only [zero_add]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro m hm
  change Degree41Finite.coeff p m * Degree41Finite.coeff q (n - m) =
    P.coeff m * Q.coeff (n - m)
  rw [hp m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)),
    hq (n - m) (Nat.sub_le n m)]

theorem smallBasis_semantics (r n : Nat) (hr : r ≤ 6)
    (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff (Degree41Finite.basisPower r) n =
      (oddPrefixPolynomial ^ r).coeff n := by
  interval_cases r
  · exact power00_semantics n hn
  · exact power01_semantics n hn
  · exact power02_semantics n hn
  · exact power03_semantics n hn
  · exact power04_semantics n hn
  · exact power05_semantics n hn
  · exact power06_semantics n hn

theorem blockBasis_semantics (q n : Nat) (hq : q ≤ 6)
    (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff (Degree41Finite.basisPower (7 * q)) n =
      (oddPrefixPolynomial ^ (7 * q)).coeff n := by
  interval_cases q
  · exact power00_semantics n hn
  · exact power07_semantics n hn
  · exact power14_semantics n hn
  · exact power21_semantics n hn
  · exact power28_semantics n hn
  · exact power35_semantics n hn
  · exact power42_semantics n hn

theorem powerCoefficient_semantics (k n : Nat) (hk : k ≤ 42)
    (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.powerCoefficient k n =
      (oddPrefixPolynomial ^ k).coeff n := by
  let r := k % 7
  let q := k / 7
  let b := 7 * q
  have hr : r ≤ 6 := by
    have := Nat.mod_lt k (by norm_num : 0 < 7)
    omega
  have hq : q ≤ 6 := by
    dsimp [q]
    omega
  have hsum : b + r = k := by
    have hmod := Nat.mod_add_div k 7
    dsimp [b, q, r]
    omega
  change (if r = 0 then Degree41Finite.coeff (Degree41Finite.basisPower b) n
      else if b = 0 then Degree41Finite.coeff (Degree41Finite.basisPower r) n
      else Degree41Finite.convolutionCoefficient
        (Degree41Finite.basisPower b) (Degree41Finite.basisPower r) n) = _
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0]
    calc
      Degree41Finite.coeff (Degree41Finite.basisPower b) n =
          (oddPrefixPolynomial ^ b).coeff n := by
            simpa [b] using blockBasis_semantics q n hq hn
      _ = (oddPrefixPolynomial ^ k).coeff n := by rw [show b = k by omega]
  · rw [ite_eq_right hr0]
    by_cases hb0 : b = 0
    · rw [ite_eq_left hb0]
      calc
        Degree41Finite.coeff (Degree41Finite.basisPower r) n =
            (oddPrefixPolynomial ^ r).coeff n := smallBasis_semantics r n hr hn
        _ = (oddPrefixPolynomial ^ k).coeff n := by rw [show r = k by omega]
    · rw [ite_eq_right hb0]
      calc
        Degree41Finite.convolutionCoefficient
            (Degree41Finite.basisPower b) (Degree41Finite.basisPower r) n =
            ((oddPrefixPolynomial ^ b) * (oddPrefixPolynomial ^ r)).coeff n := by
          apply convolutionCoefficient_eq_coeff_mul
          · intro m hm
            simpa [b] using blockBasis_semantics q m hq (lt_of_le_of_lt hm hn)
          · intro m hm
            exact smallBasis_semantics r m hr (lt_of_le_of_lt hm hn)
        _ = (oddPrefixPolynomial ^ (b + r)).coeff n := by rw [pow_add]
        _ = (oddPrefixPolynomial ^ k).coeff n := by rw [hsum]

end Degree41TaylorKernel
