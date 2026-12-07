import Submission.Escalator.DeterminantFiveClassification

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

theorem jacobi_neg_mul_of_determinantFiveProgression {a : ℕ}
    (haOdd : Odd a) (haFive : a % 5 = 2 ∨ a % 5 = 3)
    (data : DeterminantFiveProgressionPrime a) :
    J(-((a : ℕ) : ℤ) | data.beta) = 1 := by
  have hbetaEight := data.beta_mod_eight
  have hbetaFour : data.beta % 4 = 3 := by omega
  have hbetaOdd : Odd data.beta := by
    rw [Nat.odd_iff]
    omega
  have hJfive : J(5 | a) = -1 := by
    calc
      J(5 | a) = J((a : ℤ) | 5) :=
        jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) haOdd
      _ = -1 := by
        rw [jacobiSym.mod_left, ← Int.natCast_emod]
        rcases haFive with haFive | haFive <;> rw [haFive] <;> norm_num
  have hdivNat : a ∣ data.beta + 5 := by
    refine ⟨8 * data.k, ?_⟩
    rw [data.beta_add_five]
    ring
  have hdivInt : (a : ℤ) ∣ (data.beta : ℤ) + 5 := by
    exact_mod_cast hdivNat
  have hmodEq : (data.beta : ℤ) ≡ (-5 : ℤ) [ZMOD (a : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hneg : (-5 : ℤ) - (data.beta : ℤ) = -((data.beta : ℤ) + 5) := by ring
    rw [hneg]
    exact dvd_neg.mpr hdivInt
  have hJbeta : J((data.beta : ℤ) | a) = J(-5 | a) :=
    jacobiSym.mod_left' hmodEq.eq
  have haFourLt := Nat.mod_lt a (by norm_num : 0 < 4)
  have haFourOdd : a % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 4)]
    exact Nat.odd_iff.mp haOdd
  have haCases : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hJa : J((a : ℤ) | data.beta) = -1 := by
    rcases haCases with haFour | haFour
    · have hJnegFive : J(-5 | a) = -1 := by
        rw [jacobiSym.neg 5 haOdd, ZMod.χ₄_nat_one_mod_four haFour, hJfive]
        norm_num
      calc
        J((a : ℤ) | data.beta) = J((data.beta : ℤ) | a) :=
          jacobiSym.quadratic_reciprocity_one_mod_four haFour hbetaOdd
        _ = J(-5 | a) := hJbeta
        _ = -1 := hJnegFive
    · have hJnegFive : J(-5 | a) = 1 := by
        rw [jacobiSym.neg 5 haOdd, ZMod.χ₄_nat_three_mod_four haFour, hJfive]
        norm_num
      calc
        J((a : ℤ) | data.beta) = -J((data.beta : ℤ) | a) :=
          jacobiSym.quadratic_reciprocity_three_mod_four haFour hbetaFour
        _ = -J(-5 | a) := by rw [hJbeta]
        _ = -1 := by rw [hJnegFive]
  have hJnegOne : J(-1 | data.beta) = -1 := by
    calc
      J(-1 | data.beta) = ZMod.χ₄ data.beta := jacobiSym.at_neg_one hbetaOdd
      _ = -1 := ZMod.χ₄_nat_three_mod_four hbetaFour
  calc
    J(-((a : ℕ) : ℤ) | data.beta) = J((-1 : ℤ) * (a : ℤ) | data.beta) := by
      congr 2
      ring
    _ = J(-1 | data.beta) * J((a : ℤ) | data.beta) :=
      jacobiSym.mul_left _ _ _
    _ = 1 := by rw [hJnegOne, hJa]; norm_num

structure DeterminantFiveOddMultipleRootData (a : ℕ)
    extends DeterminantFiveProgressionPrime a where
  rho : ℕ
  root : beta ∣ 8 * (10 * ell + 1) + 5 * rho ^ 2

theorem exists_determinantFiveOddMultipleRootData {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (haFive : a % 5 = 2 ∨ a % 5 = 3) :
    Nonempty (DeterminantFiveOddMultipleRootData a) := by
  have haCoprime : Nat.Coprime a 5 := by
    apply (Nat.prime_five.coprime_iff_not_dvd.mpr ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  let progression := Classical.choice
    (exists_determinantFiveProgressionPrime ha haCoprime)
  have hJ := jacobi_neg_mul_of_determinantFiveProgression haOdd haFive progression
  letI : Fact (Nat.Prime progression.beta) := ⟨progression.beta_prime⟩
  have hsquare : IsSquare (-((a : ℕ) : ZMod progression.beta)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := progression.beta)
        (a := (-((a : ℕ) : ℤ))) hJ)
  obtain ⟨squareRoot, hsquareRoot⟩ := hsquare
  have hkPos : 1 ≤ progression.k := by
    dsimp [DeterminantFiveProgressionPrime.k]
    omega
  have hlarge : 8 * a ≤ 8 * a * progression.k := by
    calc
      8 * a = (8 * a) * 1 := by ring
      _ ≤ (8 * a) * progression.k := Nat.mul_le_mul_left _ hkPos
      _ = 8 * a * progression.k := by ring
  have hbetaGt : a < progression.beta := by
    rw [← progression.beta_add_five] at hlarge
    omega
  have hbetaNotDvd : ¬ progression.beta ∣ a := by
    intro hdiv
    exact (Nat.not_le_of_lt hbetaGt)
      (Nat.le_of_dvd ha hdiv)
  have haNe : ((a : ℕ) : ZMod progression.beta) ≠ 0 := by
    intro hzero
    exact hbetaNotDvd ((ZMod.natCast_eq_zero_iff a progression.beta).mp hzero)
  let rho : ZMod progression.beta :=
    squareRoot * ((a : ℕ) : ZMod progression.beta)⁻¹
  have hscaledRoot : ((a : ℕ) : ZMod progression.beta) * rho ^ 2 = -1 := by
    dsimp [rho]
    rw [pow_two, mul_mul_mul_comm, ← hsquareRoot]
    field_simp
  have hprogressRaw := congrArg
    (fun value : ℕ => (value : ZMod progression.beta)) progression.beta_add_five
  have hprogress : (5 : ZMod progression.beta) =
      8 * (a : ZMod progression.beta) * progression.k := by
    push_cast at hprogressRaw
    rw [ZMod.natCast_self] at hprogressRaw
    simpa using hprogressRaw
  have hrootZ : (8 : ZMod progression.beta) * progression.k +
      5 * rho ^ 2 = 0 := by
    apply mul_left_cancel₀ haNe
    rw [mul_zero]
    calc
      (a : ZMod progression.beta) *
          (8 * (progression.k : ZMod progression.beta) + 5 * rho ^ 2) =
          8 * (a : ZMod progression.beta) * progression.k +
            5 * ((a : ZMod progression.beta) * rho ^ 2) := by ring
      _ = 5 + 5 * ((a : ZMod progression.beta) * rho ^ 2) := by
        rw [← hprogress]
      _ = 0 := by rw [hscaledRoot]; ring
  refine ⟨{
    toDeterminantFiveProgressionPrime := progression
    rho := rho.val
    root := ?_
  }⟩
  apply (ZMod.natCast_eq_zero_iff
    (8 * progression.k + 5 * rho.val ^ 2) progression.beta).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hrootZ

def DeterminantFiveOddMultipleRootData.P {a : ℕ}
    (data : DeterminantFiveOddMultipleRootData a) : ℕ :=
  (8 * data.k + 5 * data.rho ^ 2) / data.beta

theorem DeterminantFiveOddMultipleRootData.congruence {a : ℕ}
    (data : DeterminantFiveOddMultipleRootData a) :
    data.beta * data.P = 8 * data.k + 5 * data.rho ^ 2 := by
  exact Nat.mul_div_cancel' (by
    simpa [DeterminantFiveProgressionPrime.k] using data.root)

private theorem zmod_five_inverse_two_three :
    ∀ value inverse : ZMod 5,
      (value = 2 ∨ value = 3) → value * inverse = 1 →
        (value = 2 ∧ inverse = 3) ∨ (value = 3 ∧ inverse = 2) := by
  decide

private theorem zmod_five_mul_left_cancel_even :
    ∀ factor value : ZMod 5,
      factor ≠ 0 → factor * value = factor * 1 → value = 1 := by
  decide

theorem DeterminantFiveOddMultipleRootData.P_mod_five {a : ℕ}
    (data : DeterminantFiveOddMultipleRootData a)
    (haFive : a % 5 = 2 ∨ a % 5 = 3) :
    (a % 5 = 2 ∧ data.P % 5 = 3) ∨
      (a % 5 = 3 ∧ data.P % 5 = 2) := by
  have hbetaRaw := congrArg (fun value : ℕ => (value : ZMod 5)) data.beta_add_five
  have hbeta : (data.beta : ZMod 5) =
      8 * (a : ZMod 5) * (data.k : ZMod 5) := by
    push_cast at hbetaRaw
    have hfive : (5 : ZMod 5) = 0 := by decide
    rw [hfive, add_zero] at hbetaRaw
    exact hbetaRaw
  have hcongruenceRaw := congrArg
    (fun value : ℕ => (value : ZMod 5)) data.congruence
  have hcongruence : (data.beta : ZMod 5) * (data.P : ZMod 5) =
      8 * (data.k : ZMod 5) := by
    push_cast at hcongruenceRaw
    have hfive : (5 : ZMod 5) = 0 := by decide
    rw [hfive, zero_mul, add_zero] at hcongruenceRaw
    exact hcongruenceRaw
  have hkCast : (data.k : ZMod 5) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' data.k 1 5).mpr
    simpa using data.k_mod_five
  have hfactorNe : (8 : ZMod 5) * (data.k : ZMod 5) ≠ 0 := by
    rw [hkCast]
    decide
  have hAP : (a : ZMod 5) * (data.P : ZMod 5) = 1 := by
    apply zmod_five_mul_left_cancel_even
    · exact hfactorNe
    · calc
        ((8 : ZMod 5) * data.k) * ((a : ZMod 5) * data.P) =
            (data.beta : ZMod 5) * data.P := by rw [hbeta]; ring
        _ = 8 * (data.k : ZMod 5) := hcongruence
        _ = ((8 : ZMod 5) * data.k) * 1 := by ring
  have haCast : (a : ZMod 5) = 2 ∨ (a : ZMod 5) = 3 := by
    rcases haFive with haFive | haFive
    · left
      exact (ZMod.natCast_eq_natCast_iff' a 2 5).mpr (by simpa using haFive)
    · right
      exact (ZMod.natCast_eq_natCast_iff' a 3 5).mpr (by simpa using haFive)
  rcases zmod_five_inverse_two_three (a : ZMod 5) data.P haCast hAP with
    hcase | hcase
  · left
    exact ⟨(ZMod.natCast_eq_natCast_iff' a 2 5).mp hcase.1,
      (ZMod.natCast_eq_natCast_iff' data.P 3 5).mp hcase.2⟩
  · right
    exact ⟨(ZMod.natCast_eq_natCast_iff' a 3 5).mp hcase.1,
      (ZMod.natCast_eq_natCast_iff' data.P 2 5).mp hcase.2⟩

structure DeterminantFiveOddMultipleWitness (a : ℕ) where
  beta : ℕ
  rho : ℕ
  s : ℤ
  c : ℕ
  beta_prime : Nat.Prime beta
  beta_mod_eight : beta % 8 = 3
  determinant :
    ((5 * a : ℕ) : ℤ) *
        ((beta : ℤ) * c - (rho : ℤ) ^ 2) - (beta : ℤ) * s ^ 2 = 5

def DeterminantFiveOddMultipleWitness.form {a : ℕ}
    (witness : DeterminantFiveOddMultipleWitness a) : Matrix (Fin 3) (Fin 3) ℤ :=
  dicksonDeterminantTenForm (5 * a) witness.beta witness.rho witness.s witness.c

theorem DeterminantFiveOddMultipleWitness.form_posDef {a : ℕ}
    (witness : DeterminantFiveOddMultipleWitness a) (ha : 0 < a) :
    witness.form.PosDef := by
  apply dicksonDeterminantFiveForm_posDef
  · exact_mod_cast Nat.mul_pos (by norm_num : 0 < 5) ha
  · exact_mod_cast witness.beta_prime.pos
  · simpa using witness.determinant

theorem DeterminantFiveOddMultipleWitness.form_det {a : ℕ}
    (witness : DeterminantFiveOddMultipleWitness a) : witness.form.det = 5 := by
  rw [DeterminantFiveOddMultipleWitness.form, det_dicksonDeterminantTenForm]
  simpa using witness.determinant

theorem determinantFiveTForm_represents_of_oddMultipleWitness
    {a : ℕ} (ha : 0 < a) (witness : DeterminantFiveOddMultipleWitness a) :
    Represents determinantFiveTForm ((5 * a : ℕ) : ℤ) := by
  obtain ⟨change, hchange, hcanonical | hcanonical⟩ :=
    determinantFive_classification witness.form (witness.form_posDef ha) witness.form_det
  · rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        (5 * a) witness.beta witness.rho witness.s witness.c)
  · exfalso
    apply determinantFiveSForm_not_represents_mod_eight_three
      witness.beta witness.beta_mod_eight
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        (5 * a) witness.beta witness.rho witness.s witness.c)

private theorem determinant_five_odd_multiple_plus {a beta k rho P c : ℕ}
    (hbeta : beta + 5 = 8 * a * k)
    (hcongruence : beta * P = 8 * k + 5 * rho ^ 2)
    (hcoefficient : (5 : ℤ) * c = P + 4 * a + 4) :
    ((5 * a : ℕ) : ℤ) * ((beta : ℤ) * c - (rho : ℤ) ^ 2) -
      (beta : ℤ) * (2 * (a : ℤ) + 1) ^ 2 = 5 := by
  have hbetaInt : (beta : ℤ) + 5 = 8 * a * k := by exact_mod_cast hbeta
  have hcongruenceInt : (beta : ℤ) * P = 8 * k + 5 * (rho : ℤ) ^ 2 := by
    exact_mod_cast hcongruence
  push_cast
  calc
    5 * (a : ℤ) * (beta * c - rho ^ 2) - beta * (2 * a + 1) ^ 2 =
        (a : ℤ) * beta * P - beta - 5 * a * rho ^ 2 := by
          linear_combination (a : ℤ) * beta * hcoefficient
    _ = 8 * (a : ℤ) * k - beta := by
      linear_combination (a : ℤ) * hcongruenceInt
    _ = 5 := by linear_combination -hbetaInt

private theorem determinant_five_odd_multiple_minus {a beta k rho P c : ℕ}
    (hbeta : beta + 5 = 8 * a * k)
    (hcongruence : beta * P = 8 * k + 5 * rho ^ 2)
    (hcoefficient : (5 : ℤ) * c = P + 4 * a - 4) :
    ((5 * a : ℕ) : ℤ) * ((beta : ℤ) * c - (rho : ℤ) ^ 2) -
      (beta : ℤ) * (2 * (a : ℤ) - 1) ^ 2 = 5 := by
  have hbetaInt : (beta : ℤ) + 5 = 8 * a * k := by exact_mod_cast hbeta
  have hcongruenceInt : (beta : ℤ) * P = 8 * k + 5 * (rho : ℤ) ^ 2 := by
    exact_mod_cast hcongruence
  push_cast
  calc
    5 * (a : ℤ) * (beta * c - rho ^ 2) - beta * (2 * a - 1) ^ 2 =
        (a : ℤ) * beta * P - beta - 5 * a * rho ^ 2 := by
          linear_combination (a : ℤ) * beta * hcoefficient
    _ = 8 * (a : ℤ) * k - beta := by
      linear_combination (a : ℤ) * hcongruenceInt
    _ = 5 := by linear_combination -hbetaInt

theorem exists_determinantFiveOddMultipleWitness {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (haFive : a % 5 = 2 ∨ a % 5 = 3) :
    Nonempty (DeterminantFiveOddMultipleWitness a) := by
  let rootData := Classical.choice
    (exists_determinantFiveOddMultipleRootData ha haOdd haFive)
  rcases rootData.P_mod_five haFive with htwo | hthree
  · let c := (rootData.P + 4 * a + 4) / 5
    have hmod : (rootData.P + 4 * a + 4) % 5 = 0 := by omega
    have hcoefficient : 5 * c = rootData.P + 4 * a + 4 := by
      apply Nat.mul_div_cancel'
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hcoefficientInt : (5 : ℤ) * c = rootData.P + 4 * a + 4 := by
      exact_mod_cast hcoefficient
    refine ⟨{
      beta := rootData.beta
      rho := rootData.rho
      s := 2 * (a : ℤ) + 1
      c := c
      beta_prime := rootData.beta_prime
      beta_mod_eight := rootData.beta_mod_eight
      determinant := ?_
    }⟩
    exact determinant_five_odd_multiple_plus rootData.beta_add_five
      rootData.congruence hcoefficientInt
  · let c := (rootData.P + 4 * a - 4) / 5
    have hfourLe : 4 ≤ rootData.P + 4 * a := by omega
    have hmod : (rootData.P + 4 * a - 4) % 5 = 0 := by omega
    have hcoefficient : 5 * c = rootData.P + 4 * a - 4 := by
      apply Nat.mul_div_cancel'
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hcoefficientInt : (5 : ℤ) * c = rootData.P + 4 * a - 4 := by
      calc
        (5 : ℤ) * c = ((5 * c : ℕ) : ℤ) := by push_cast; rfl
        _ = ((rootData.P + 4 * a - 4 : ℕ) : ℤ) := by rw [hcoefficient]
        _ = rootData.P + 4 * a - 4 := by
          rw [Nat.cast_sub hfourLe]
          push_cast
          rfl
    refine ⟨{
      beta := rootData.beta
      rho := rootData.rho
      s := 2 * (a : ℤ) - 1
      c := c
      beta_prime := rootData.beta_prime
      beta_mod_eight := rootData.beta_mod_eight
      determinant := ?_
    }⟩
    exact determinant_five_odd_multiple_minus rootData.beta_add_five
      rootData.congruence hcoefficientInt

theorem determinantFiveT_odd_reduced_multiple_five {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (haFive : a % 5 = 2 ∨ a % 5 = 3) :
    Represents determinantFiveTForm ((5 * a : ℕ) : ℤ) := by
  let witness := Classical.choice
    (exists_determinantFiveOddMultipleWitness ha haOdd haFive)
  exact determinantFiveTForm_represents_of_oddMultipleWitness ha witness

theorem oneTwoFive_exception_mul_four {n : ℕ}
    (hn : IsOneTwoFiveException n) : IsOneTwoFiveException (4 * n) := by
  obtain ⟨exponent, k, hn | hn⟩ := hn
  · refine ⟨exponent, 4 * k + 1, Or.inr ?_⟩
    rw [hn]
    ring
  · refine ⟨exponent, 4 * k + 2, Or.inl ?_⟩
    rw [hn]
    ring

theorem determinantFiveT_nonexception :
    ∀ m : ℕ, 0 < m → ¬ IsOneTwoFiveException (2 * m) →
      Represents determinantFiveTForm (m : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m inductionHypothesis =>
      intro hmPos hmException
      by_cases hTwentyFive : 25 ∣ m
      · let quotient := m / 25
        have hmEqual : m = 25 * quotient := by
          simpa [quotient, Nat.mul_comm] using (Nat.div_mul_cancel hTwentyFive).symm
        have hquotientPos : 0 < quotient := by
          rw [hmEqual] at hmPos
          omega
        have hquotientLt : quotient < m := by
          rw [hmEqual]
          omega
        have hquotientException : ¬ IsOneTwoFiveException (2 * quotient) := by
          intro hException
          apply hmException
          have hscaled := oneTwoFive_exception_mul_twentyFive hException
          convert hscaled using 1
          simp only [hmEqual]
          ring
        have hquotientRep := inductionHypothesis quotient hquotientLt hquotientPos
          hquotientException
        have hscaled := Submission.Helpers.represents_mul_sq hquotientRep 5
        convert hscaled using 1
        norm_num [hmEqual, pow_two]
      · by_cases hFour : 4 ∣ m
        · let quotient := m / 4
          have hmEqual : m = 4 * quotient := by
            simpa [quotient, Nat.mul_comm] using (Nat.div_mul_cancel hFour).symm
          have hquotientPos : 0 < quotient := by
            rw [hmEqual] at hmPos
            omega
          have hquotientLt : quotient < m := by
            rw [hmEqual]
            omega
          have hquotientException : ¬ IsOneTwoFiveException (2 * quotient) := by
            intro hException
            apply hmException
            have hscaled := oneTwoFive_exception_mul_four hException
            convert hscaled using 1
            simp only [hmEqual]
            ring
          have hquotientRep := inductionHypothesis quotient hquotientLt hquotientPos
            hquotientException
          have hscaled := Submission.Helpers.represents_mul_sq hquotientRep 2
          convert hscaled using 1
          norm_num [hmEqual, pow_two]
        · by_cases hFive : 5 ∣ m
          · let a := m / 5
            have hmEqual : m = 5 * a := by
              simpa [a, Nat.mul_comm] using (Nat.div_mul_cancel hFive).symm
            have haPos : 0 < a := by
              rw [hmEqual] at hmPos
              omega
            have haModNe : a % 5 ≠ 0 := by
              intro haMod
              apply hTwentyFive
              have hFiveA : 5 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr haMod
              rw [hmEqual, show 25 = 5 * 5 by norm_num]
              exact mul_dvd_mul_left 5 hFiveA
            have haModNotOne : a % 5 ≠ 1 := by
              intro haMod
              apply hmException
              refine ⟨0, 2 * (a / 5), Or.inl ?_⟩
              rw [pow_zero, one_mul, hmEqual]
              have hdecomposition := Nat.mod_add_div a 5
              omega
            have haModNotFour : a % 5 ≠ 4 := by
              intro haMod
              apply hmException
              refine ⟨0, 2 * (a / 5) + 1, Or.inr ?_⟩
              rw [pow_zero, one_mul, hmEqual]
              have hdecomposition := Nat.mod_add_div a 5
              omega
            have haFive : a % 5 = 2 ∨ a % 5 = 3 := by
              have haModLt := Nat.mod_lt a (by norm_num : 0 < 5)
              omega
            by_cases haOdd : Odd a
            · simpa [hmEqual] using
                determinantFiveT_odd_reduced_multiple_five haPos haOdd haFive
            · have haEven : Even a := Nat.not_odd_iff_even.mp haOdd
              have haNotFour : ¬4 ∣ a := by
                intro haDiv
                apply hFour
                rw [hmEqual]
                exact dvd_mul_of_dvd_right haDiv 5
              let d := a / 2
              have haEqual : a = 2 * d := by
                simpa [d] using (Nat.two_mul_div_two_of_even haEven).symm
              have hdPos : 0 < d := by
                rw [haEqual] at haPos
                omega
              have hdOdd : Odd d := Nat.not_even_iff_odd.mp (by
                intro hdEven
                obtain ⟨e, he⟩ := hdEven
                apply haNotFour
                rw [haEqual, he]
                refine ⟨e, ?_⟩
                ring)
              have hdFive : d % 5 = 1 ∨ d % 5 = 4 := by
                have hdDecomposition := Nat.mod_add_div d 5
                rcases haFive with haFive | haFive
                · left
                  rw [haEqual] at haFive
                  omega
                · right
                  rw [haEqual] at haFive
                  omega
              have hdRep := oneTwoFive_odd_reduced_multiple_five hdPos hdOdd hdFive
              apply determinantFiveTForm_represents_of_oneTwoFive_twice
              have hscaled := Submission.Helpers.represents_mul_sq hdRep 2
              convert hscaled using 1
              norm_num [hmEqual, haEqual, pow_two]
              ring
          · have hmFive : Nat.Coprime m 5 :=
              (Nat.prime_five.coprime_iff_not_dvd.mpr hFive).symm
            exact determinantFive_primitive_coprime m hmPos hmFive

theorem oneTwoFive_even_nonexception {n : ℕ} (hnPos : 0 < n) (hnEven : Even n)
    (hnException : ¬ IsOneTwoFiveException n) :
    Represents oneTwoFiveTernaryForm (n : ℤ) := by
  let m := n / 2
  have hnEqual : n = 2 * m := by
    simpa [m] using (Nat.two_mul_div_two_of_even hnEven).symm
  have hmPos : 0 < m := by
    rw [hnEqual] at hnPos
    omega
  have hmRep := determinantFiveT_nonexception m hmPos (by
    simpa [hnEqual] using hnException)
  simpa [hnEqual] using
    oneTwoFiveTernaryForm_represents_twice_of_determinantFiveT hmRep

theorem oneTwoFive_regular :
    RegularTernaryKind.oneTwoFive.RepresentsNonexceptions := by
  intro n hnException
  by_cases hnZero : n = 0
  · subst n
    refine ⟨0, ?_⟩
    simp [RegularTernaryKind.form, evalQ_oneTwoFiveTernaryForm]
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
    by_cases hnOdd : Odd n
    · simpa [RegularTernaryKind.form] using
        oneTwoFive_odd_nonexception n hnPos hnOdd
          (by simpa [RegularTernaryKind.IsException] using hnException)
    · have hnEven : Even n := Nat.not_odd_iff_even.mp hnOdd
      simpa [RegularTernaryKind.form] using
        oneTwoFive_even_nonexception hnPos hnEven
          (by simpa [RegularTernaryKind.IsException] using hnException)

end Submission.Escalator
