import Submission.Degree41FilteredSemantics
import Submission.Degree41Finite.NewtonAggregate
import Submission.NewtonIdentityGeneric

set_option warningAsError false

noncomputable section

open Complex
open scoped BigOperators

namespace Degree41TaylorKernel

def translatedRootPolynomial (nu : Fin 41) : Polynomial ℂ :=
  translatedPowerPolynomial 1 nu

theorem polynomial_comp_pow (p q : Polynomial ℂ) (k : Nat) :
    (p ^ k).comp q = (p.comp q) ^ k := by
  simpa only [Polynomial.coe_compRingHom_apply] using
    map_pow (Polynomial.compRingHom q) p k

theorem translatedPowerPolynomial_eq_pow (k : Nat) (nu : Fin 41) :
    translatedPowerPolynomial k nu = translatedRootPolynomial nu ^ k := by
  rw [translatedPowerPolynomial, translatedRootPolynomial,
    translatedPowerPolynomial]
  rw [pow_one, polynomial_comp_pow, mul_pow, ← Polynomial.C_pow,
    ← pow_mul]
  simp only [Nat.mul_one]

def analyticPowerSum (k : Nat) : Polynomial ℂ :=
  ∑ nu : Fin 41, translatedRootPolynomial nu ^ k

theorem analyticPowerSum_eq_translatedPowerSum (k : Nat) :
    analyticPowerSum k = translatedPowerSum k := by
  rw [analyticPowerSum, translatedPowerSum]
  apply Finset.sum_congr rfl
  intro nu _hnu
  exact (translatedPowerPolynomial_eq_pow k nu).symm

def analyticElementary (k : Nat) : Polynomial ℂ :=
  ((Finset.univ : Finset (Fin 41)).val.map translatedRootPolynomial).esymm k

theorem analyticElementary_zero : analyticElementary 0 = 1 := by
  simp [analyticElementary, Multiset.esymm]

theorem analytic_newton_range (k : Nat) :
    (k : Polynomial ℂ) * analyticElementary k =
      ∑ h ∈ Finset.range k,
        (-1 : Polynomial ℂ) ^ h * analyticElementary (k - (h + 1)) *
          analyticPowerSum (h + 1) := by
  simpa only [analyticElementary, analyticPowerSum,
    NewtonIdentityGeneric.elementaryValue,
    NewtonIdentityGeneric.powerSumValue] using
      (NewtonIdentityGeneric.newton_range
        (R := Polynomial ℂ) translatedRootPolynomial k)

end Degree41TaylorKernel
