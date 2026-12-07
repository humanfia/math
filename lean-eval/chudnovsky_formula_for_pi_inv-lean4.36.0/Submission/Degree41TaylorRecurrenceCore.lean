import Submission.Degree41TaylorKernel
import Mathlib.Algebra.Polynomial.Derivative

set_option warningAsError false

noncomputable section

namespace Degree41TaylorKernel

open scoped BigOperators

def logDerivativePolynomial : Polynomial ℤ :=
  ∑ h ∈ Finset.range 140,
    Polynomial.monomial h
      (Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1))

theorem logDerivativePolynomial_coeff (h : Nat) (hh : h < 140) :
    logDerivativePolynomial.coeff h =
      Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) := by
  simp [logDerivativePolynomial, Polynomial.coeff_monomial, Finsupp.single_apply, hh]

def polynomialPowerRecurrenceRhs (k : Nat) (p : Polynomial ℤ) (n : Nat) : ℤ :=
  (k : ℤ) * (List.range n).foldl
    (fun acc h => acc +
      Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) *
        p.coeff (n - (h + 1))) 0

abbrev polynomialPowerEquation (k : Nat) (p : Polynomial ℤ) (n : Nat) : Prop :=
  (n : ℤ) * p.coeff n = polynomialPowerRecurrenceRhs k p n

theorem foldl_congr_mem {α β : Type*} (l : List β) (f g : α → β → α)
    (a : α) (h : ∀ a b, b ∈ l → f a b = g a b) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [h a b (by simp)]
      apply ih
      intro a c hc
      exact h a c (by simp [hc])

theorem polynomialPowerEquation_one (n : Fin Degree41Finite.cutoff) :
    polynomialPowerEquation 1 oddPrefixPolynomial n := by
  have hrec := Degree41Finite.power01_recurrence n
  rw [Degree41Finite.powerEquation, Degree41Finite.powerRecurrenceRhs] at hrec
  rw [polynomialPowerEquation, polynomialPowerRecurrenceRhs]
  rw [oddPrefixPolynomial_coeff n n.isLt, oddPrefixTrunc_eq_power01]
  convert hrec using 1
  apply congrArg
  apply foldl_congr_mem
  intro acc h hh
  apply congrArg (fun x : ℤ => acc +
    Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) * x)
  rw [oddPrefixPolynomial_coeff]
  · rw [oddPrefixTrunc_eq_power01]
  · have hh' : h < n := by simpa using hh
    exact lt_of_le_of_lt (Nat.sub_le n (h + 1)) n.isLt

theorem foldl_range_add (f : Nat → ℤ) (n : Nat) (a : ℤ) :
    (List.range n).foldl (fun acc h => acc + f h) a =
      a + ∑ h ∈ Finset.range n, f h := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      ring

theorem coeff_logDerivativePolynomial_mul (p : Polynomial ℤ) (r : Nat)
    (hr : r < 140) :
    (logDerivativePolynomial * p).coeff r =
      ∑ h ∈ Finset.range (r + 1),
        Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) *
          p.coeff (r - h) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' : h < 140 :=
    lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)) hr
  rw [logDerivativePolynomial_coeff h hh']

end Degree41TaylorKernel
