import Submission.Degree41TaylorRecurrence

set_option warningAsError false

noncomputable section

namespace Degree41TaylorKernel

theorem oddPrefixPolynomialAux_coeff_zero (N : Nat) :
    (oddPrefixPolynomialAux N).coeff 0 = 1 := by
  induction N with
  | zero => simp [oddPrefixPolynomialAux, Polynomial.coeff_one]
  | succ N ih =>
      rw [oddPrefixPolynomialAux, Polynomial.coeff_mul]
      simp [ih]

theorem oddPrefixPolynomial_coeff_zero : oddPrefixPolynomial.coeff 0 = 1 := by
  simpa only [oddPrefixPolynomial] using oddPrefixPolynomialAux_coeff_zero 71

theorem polynomial_coeff_pow_zero (p : Polynomial ℤ) (k : Nat) :
    (p ^ k).coeff 0 = p.coeff 0 ^ k := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      simp [ih]
      rw [pow_succ]

theorem powerRecurrence_unique (k : Nat) (p : Degree41Finite.Trunc)
    (hp0 : Degree41Finite.coeff p 0 = 1)
    (hprec : ∀ n : Fin Degree41Finite.cutoff,
      Degree41Finite.powerEquation k p n)
    (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff p n = (oddPrefixPolynomial ^ k).coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [hp0, polynomial_coeff_pow_zero, oddPrefixPolynomial_coeff_zero]
          simp
      | succ n =>
          let ni : Fin Degree41Finite.cutoff := ⟨n + 1, hn⟩
          have ha := hprec ni
          have hb := polynomialPowerEquation_power k ni
          rw [Degree41Finite.powerEquation, Degree41Finite.powerRecurrenceRhs] at ha
          rw [polynomialPowerEquation, polynomialPowerRecurrenceRhs] at hb
          have hfold :
              (List.range (n + 1)).foldl
                (fun acc h => acc +
                  Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) *
                    Degree41Finite.coeff p (n + 1 - (h + 1))) 0 =
              (List.range (n + 1)).foldl
                (fun acc h => acc +
                  Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) *
                    (oddPrefixPolynomial ^ k).coeff (n + 1 - (h + 1))) 0 := by
            apply foldl_congr_mem
            intro acc h hh
            apply congrArg (fun x : ℤ => acc +
              Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) * x)
            apply ih
            · have hh' : h < n + 1 := by simpa using hh
              omega
            · exact lt_of_le_of_lt (Nat.sub_le (n + 1) (h + 1)) hn
          rw [hfold] at ha
          have hmul : (n + 1 : ℤ) * Degree41Finite.coeff p (n + 1) =
              (n + 1 : ℤ) * (oddPrefixPolynomial ^ k).coeff (n + 1) := by
            exact ha.trans hb.symm
          exact mul_left_cancel₀ (by omega : (n + 1 : ℤ) ≠ 0) hmul

theorem power01_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power01 n =
      (oddPrefixPolynomial ^ 1).coeff n :=
  powerRecurrence_unique 1 Degree41Finite.power01 (by decide +kernel)
    Degree41Finite.power01_recurrence n hn

theorem power02_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power02 n =
      (oddPrefixPolynomial ^ 2).coeff n :=
  powerRecurrence_unique 2 Degree41Finite.power02 (by decide +kernel)
    Degree41Finite.power02_recurrence n hn

theorem power03_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power03 n =
      (oddPrefixPolynomial ^ 3).coeff n :=
  powerRecurrence_unique 3 Degree41Finite.power03 (by decide +kernel)
    Degree41Finite.power03_recurrence n hn

theorem power04_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power04 n =
      (oddPrefixPolynomial ^ 4).coeff n :=
  powerRecurrence_unique 4 Degree41Finite.power04 (by decide +kernel)
    Degree41Finite.power04_recurrence n hn

theorem power05_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power05 n =
      (oddPrefixPolynomial ^ 5).coeff n :=
  powerRecurrence_unique 5 Degree41Finite.power05 (by decide +kernel)
    Degree41Finite.power05_recurrence n hn

theorem power06_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power06 n =
      (oddPrefixPolynomial ^ 6).coeff n :=
  powerRecurrence_unique 6 Degree41Finite.power06 (by decide +kernel)
    Degree41Finite.power06_recurrence n hn

theorem power07_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power07 n =
      (oddPrefixPolynomial ^ 7).coeff n :=
  powerRecurrence_unique 7 Degree41Finite.power07 (by decide +kernel)
    Degree41Finite.power07_recurrence n hn

theorem power14_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power14 n =
      (oddPrefixPolynomial ^ 14).coeff n :=
  powerRecurrence_unique 14 Degree41Finite.power14 (by decide +kernel)
    Degree41Finite.power14_recurrence n hn

theorem power21_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power21 n =
      (oddPrefixPolynomial ^ 21).coeff n :=
  powerRecurrence_unique 21 Degree41Finite.power21 (by decide +kernel)
    Degree41Finite.power21_recurrence n hn

theorem power28_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power28 n =
      (oddPrefixPolynomial ^ 28).coeff n :=
  powerRecurrence_unique 28 Degree41Finite.power28 (by decide +kernel)
    Degree41Finite.power28_recurrence n hn

theorem power35_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power35 n =
      (oddPrefixPolynomial ^ 35).coeff n :=
  powerRecurrence_unique 35 Degree41Finite.power35 (by decide +kernel)
    Degree41Finite.power35_recurrence n hn

theorem power42_semantics (n : Nat) (hn : n < Degree41Finite.cutoff) :
    Degree41Finite.coeff Degree41Finite.power42 n =
      (oddPrefixPolynomial ^ 42).coeff n :=
  powerRecurrence_unique 42 Degree41Finite.power42 (by decide +kernel)
    Degree41Finite.power42_recurrence n hn

end Degree41TaylorKernel
