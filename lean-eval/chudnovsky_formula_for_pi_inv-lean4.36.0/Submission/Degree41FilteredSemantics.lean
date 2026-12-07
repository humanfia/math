import Submission.Degree41RootFilter
import Submission.Degree41Finite.FilteredAggregate

set_option warningAsError false

noncomputable section

open Complex
open scoped BigOperators

namespace Degree41TaylorKernel

theorem residue_lt_41 (k : Nat) : Degree41Finite.residue k < 41 := by
  exact Nat.mod_lt _ (by norm_num)

theorem divides_filter_iff (k n : Nat) :
    41 ∣ 24 * n + 40 * k ↔ n % 41 = Degree41Finite.residue k := by
  rw [Nat.dvd_iff_mod_eq_zero]
  simp only [Degree41Finite.residue]
  omega

theorem quotient_lt_four (n : Nat) (hn : n < Degree41Finite.cutoff) :
    n / 41 < 4 := by
  simp only [Degree41Finite.cutoff] at hn
  omega

theorem residue_add_mul_div (k n : Nat)
    (hmod : n % 41 = Degree41Finite.residue k) :
    Degree41Finite.residue k + 41 * (n / 41) = n := by
  rw [← hmod]
  exact Nat.mod_add_div n 41

def filteredPowerPolynomial (k : Nat) : Polynomial ℂ :=
  ∑ q : Fin 4,
    Polynomial.monomial
      (Degree41Finite.residue k + 41 * (q : Nat))
      ((41 : ℂ) * (Degree41Finite.filteredPowerCoefficient k q : ℂ))

theorem filteredPowerPolynomial_coeff_of_mod (k n : Nat)
    (hn : n < Degree41Finite.cutoff)
    (hmod : n % 41 = Degree41Finite.residue k) :
    (filteredPowerPolynomial k).coeff n =
      (41 : ℂ) *
        (Degree41Finite.filteredPowerCoefficient k (n / 41) : ℂ) := by
  let q : Fin 4 := ⟨n / 41, quotient_lt_four n hn⟩
  rw [filteredPowerPolynomial]
  change (Polynomial.lcoeff ℂ n)
    (∑ q : Fin 4,
      Polynomial.monomial
        (Degree41Finite.residue k + 41 * (q : Nat))
        ((41 : ℂ) * (Degree41Finite.filteredPowerCoefficient k q : ℂ))) = _
  rw [map_sum]
  change (∑ q : Fin 4,
      (Polynomial.monomial
        (Degree41Finite.residue k + 41 * (q : Nat))
        ((41 : ℂ) *
          (Degree41Finite.filteredPowerCoefficient k q : ℂ))).coeff n) = _
  rw [Finset.sum_eq_single q]
  · simp [q, residue_add_mul_div k n hmod]
  · intro b _hb hne
    have hidxq := residue_add_mul_div k n hmod
    have hidxne : Degree41Finite.residue k + 41 * (b : Nat) ≠ n := by
      intro hidxb
      apply hne
      apply Fin.ext
      change (b : Nat) = n / 41
      omega
    simp [Polynomial.coeff_monomial, Finsupp.single_apply, hidxne]
  · simp

theorem filteredPowerPolynomial_coeff_of_not_mod (k n : Nat)
    (hmod : n % 41 ≠ Degree41Finite.residue k) :
    (filteredPowerPolynomial k).coeff n = 0 := by
  rw [filteredPowerPolynomial]
  change (Polynomial.lcoeff ℂ n)
    (∑ q : Fin 4,
      Polynomial.monomial
        (Degree41Finite.residue k + 41 * (q : Nat))
        ((41 : ℂ) * (Degree41Finite.filteredPowerCoefficient k q : ℂ))) = 0
  rw [map_sum]
  change (∑ q : Fin 4,
      (Polynomial.monomial
        (Degree41Finite.residue k + 41 * (q : Nat))
        ((41 : ℂ) *
          (Degree41Finite.filteredPowerCoefficient k q : ℂ))).coeff n) = 0
  apply Finset.sum_eq_zero
  intro q _hq
  have hidxne : Degree41Finite.residue k + 41 * (q : Nat) ≠ n := by
    intro hidx
    apply hmod
    have hr := residue_lt_41 k
    omega
  simp [Polynomial.coeff_monomial, Finsupp.single_apply, hidxne]

theorem filteredPowerPolynomial_coeff_eq_translatedPowerSum
    (k n : Nat) (hk0 : 0 < k) (hk41 : k ≤ 41)
    (hn : n < Degree41Finite.cutoff) :
    (filteredPowerPolynomial k).coeff n =
      (translatedPowerSum k).coeff n := by
  by_cases hdiv : 41 ∣ 24 * n + 40 * k
  · have hmod : n % 41 = Degree41Finite.residue k :=
      (divides_filter_iff k n).mp hdiv
    have hq : n / 41 ≤ 3 := by
      have := quotient_lt_four n hn
      omega
    have hindex : Degree41Finite.residue k + 41 * (n / 41) <
        Degree41Finite.cutoff := by
      rw [residue_add_mul_div k n hmod]
      exact hn
    rw [filteredPowerPolynomial_coeff_of_mod k n hn hmod,
      Degree41Finite.filteredPowerCoefficient_eq_powerCoefficient
        k (n / 41) hk0 hk41 hq hindex,
      powerCoefficient_semantics k
        (Degree41Finite.residue k + 41 * (n / 41))
        (by omega) hindex,
      residue_add_mul_div k n hmod,
      translatedPowerSum_coeff, ite_eq_left hdiv]
    ring
  · have hmod : n % 41 ≠ Degree41Finite.residue k := by
      exact fun hm ↦ hdiv ((divides_filter_iff k n).mpr hm)
    rw [filteredPowerPolynomial_coeff_of_not_mod k n hmod,
      translatedPowerSum_coeff, ite_eq_right hdiv]
    simp

end Degree41TaylorKernel
