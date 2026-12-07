import Submission.Escalator.DeterminantTenClassification

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

theorem coprime_ten_of_odd_of_mod_five {a : ℕ} (haOdd : Odd a)
    (haFive : a % 5 = 1 ∨ a % 5 = 4) : Nat.Coprime a 10 := by
  have hnotTwo : ¬2 ∣ a := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp haOdd]
    norm_num
  have haTwo : Nat.Coprime a 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnotTwo).symm
  have hnotFive : ¬5 ∣ a := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have haFiveCoprime : Nat.Coprime a 5 :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr hnotFive).symm
  simpa using haTwo.mul_right haFiveCoprime

theorem jacobi_neg_two_mul_of_oneTwoFiveProgression {a : ℕ}
    (haOdd : Odd a) (haFive : a % 5 = 1 ∨ a % 5 = 4)
    (data : OneTwoFiveProgressionPrime a) :
    J(-((2 * a : ℕ) : ℤ) | data.beta) = 1 := by
  have hbetaEight := data.beta_mod_eight
  have hbetaFour : data.beta % 4 = 3 := by omega
  have hbetaOdd : Odd data.beta := by
    rw [Nat.odd_iff]
    omega
  have hJfive : J(5 | a) = 1 := by
    calc
      J(5 | a) = J((a : ℤ) | 5) :=
        jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) haOdd
      _ = 1 := by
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
  have hJa : J((a : ℤ) | data.beta) = 1 := by
    rcases haCases with haFour | haFour
    · have hJnegFive : J(-5 | a) = 1 := by
        rw [jacobiSym.neg 5 haOdd, ZMod.χ₄_nat_one_mod_four haFour, hJfive]
        norm_num
      calc
        J((a : ℤ) | data.beta) = J((data.beta : ℤ) | a) :=
          jacobiSym.quadratic_reciprocity_one_mod_four haFour hbetaOdd
        _ = J(-5 | a) := hJbeta
        _ = 1 := hJnegFive
    · have hJnegFive : J(-5 | a) = -1 := by
        rw [jacobiSym.neg 5 haOdd, ZMod.χ₄_nat_three_mod_four haFour, hJfive]
        norm_num
      calc
        J((a : ℤ) | data.beta) = -J((data.beta : ℤ) | a) :=
          jacobiSym.quadratic_reciprocity_three_mod_four haFour hbetaFour
        _ = -J(-5 | a) := by rw [hJbeta]
        _ = 1 := by rw [hJnegFive]; norm_num
  have hJnegTwo : J(-2 | data.beta) = 1 := by
    calc
      J(-2 | data.beta) = ZMod.χ₈' data.beta := jacobiSym.at_neg_two hbetaOdd
      _ = 1 := by
        rw [ZMod.χ₈'_nat_eq_if_mod_eight, Nat.odd_iff.mp hbetaOdd, hbetaEight]
        norm_num
  calc
    J(-((2 * a : ℕ) : ℤ) | data.beta) =
        J((-2 : ℤ) * (a : ℤ) | data.beta) := by
      congr 2
    _ = J(-2 | data.beta) * J((a : ℤ) | data.beta) :=
      jacobiSym.mul_left _ _ _
    _ = 1 := by rw [hJnegTwo, hJa]; norm_num

structure OneTwoFiveOddMultipleRootData (a : ℕ)
    extends OneTwoFiveProgressionPrime a where
  rho : ℕ
  root : beta ∣ 8 * (10 * ell + 3) + 10 * rho ^ 2

theorem exists_oneTwoFiveOddMultipleRootData {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (haFive : a % 5 = 1 ∨ a % 5 = 4) :
    Nonempty (OneTwoFiveOddMultipleRootData a) := by
  let progression := Classical.choice
    (exists_oneTwoFiveProgressionPrime ha
      (coprime_ten_of_odd_of_mod_five haOdd haFive))
  have hJ := jacobi_neg_two_mul_of_oneTwoFiveProgression haOdd haFive progression
  letI : Fact (Nat.Prime progression.beta) := ⟨progression.beta_prime⟩
  have hsquare : IsSquare (-((2 * a : ℕ) : ZMod progression.beta)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := progression.beta)
        (a := (-((2 * a : ℕ) : ℤ))) hJ)
  obtain ⟨squareRoot, hsquareRoot⟩ := hsquare
  have hkLower : 3 ≤ progression.k := by
    dsimp [OneTwoFiveProgressionPrime.k]
    omega
  have hlarge : 24 * a ≤ 8 * a * progression.k := by
    calc
      24 * a = (8 * a) * 3 := by ring
      _ ≤ (8 * a) * progression.k := Nat.mul_le_mul_left _ hkLower
      _ = 8 * a * progression.k := by ring
  have hbetaGt : 2 * a < progression.beta := by
    have hbetaAdd := progression.beta_add_five
    omega
  have hbetaNotDvd : ¬ progression.beta ∣ 2 * a := by
    intro hdiv
    exact (Nat.not_le_of_lt hbetaGt)
      (Nat.le_of_dvd (Nat.mul_pos (by norm_num) ha) hdiv)
  have htwoANe : ((2 * a : ℕ) : ZMod progression.beta) ≠ 0 := by
    intro hzero
    exact hbetaNotDvd ((ZMod.natCast_eq_zero_iff (2 * a) progression.beta).mp hzero)
  let rho : ZMod progression.beta :=
    squareRoot * ((2 * a : ℕ) : ZMod progression.beta)⁻¹
  have hscaledRoot : ((2 * a : ℕ) : ZMod progression.beta) * rho ^ 2 = -1 := by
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
  have haNe : (a : ZMod progression.beta) ≠ 0 := by
    intro hzero
    apply htwoANe
    simp [hzero]
  have hrootZ : (8 : ZMod progression.beta) * progression.k +
      10 * rho ^ 2 = 0 := by
    apply mul_left_cancel₀ haNe
    rw [mul_zero]
    calc
      (a : ZMod progression.beta) *
          (8 * (progression.k : ZMod progression.beta) + 10 * rho ^ 2) =
          8 * (a : ZMod progression.beta) * progression.k +
            5 * (((2 * a : ℕ) : ZMod progression.beta) * rho ^ 2) := by
              push_cast
              ring
      _ = 5 + 5 * (((2 * a : ℕ) : ZMod progression.beta) * rho ^ 2) := by
        rw [← hprogress]
      _ = 0 := by rw [hscaledRoot]; ring
  refine ⟨{
    toOneTwoFiveProgressionPrime := progression
    rho := rho.val
    root := ?_
  }⟩
  apply (ZMod.natCast_eq_zero_iff
    (8 * progression.k + 10 * rho.val ^ 2) progression.beta).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hrootZ

def OneTwoFiveOddMultipleRootData.P {a : ℕ}
    (data : OneTwoFiveOddMultipleRootData a) : ℕ :=
  (8 * data.k + 10 * data.rho ^ 2) / data.beta

theorem OneTwoFiveOddMultipleRootData.congruence {a : ℕ}
    (data : OneTwoFiveOddMultipleRootData a) :
    data.beta * data.P = 8 * data.k + 10 * data.rho ^ 2 := by
  exact Nat.mul_div_cancel' (by
    simpa [OneTwoFiveProgressionPrime.k] using data.root)

private theorem zmod_five_mul_left_cancel :
    ∀ factor value : ZMod 5,
      factor ≠ 0 → factor * value = factor * 1 → value = 1 := by
  decide

theorem OneTwoFiveOddMultipleRootData.P_mod_five {a : ℕ}
    (data : OneTwoFiveOddMultipleRootData a)
    (haFive : a % 5 = 1 ∨ a % 5 = 4) : data.P % 5 = a % 5 := by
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
    have hten : (10 : ZMod 5) = 0 := by decide
    rw [hten, zero_mul, add_zero] at hcongruenceRaw
    exact hcongruenceRaw
  have hkCast : (data.k : ZMod 5) = 3 := by
    apply (ZMod.natCast_eq_natCast_iff' data.k 3 5).mpr
    simpa using data.k_mod_five
  have hfactorNe : (8 : ZMod 5) * (data.k : ZMod 5) ≠ 0 := by
    rw [hkCast]
    decide
  have hAP : (a : ZMod 5) * (data.P : ZMod 5) = 1 := by
    apply zmod_five_mul_left_cancel
    · exact hfactorNe
    · calc
        ((8 : ZMod 5) * data.k) * ((a : ZMod 5) * data.P) =
            (data.beta : ZMod 5) * data.P := by rw [hbeta]; ring
        _ = 8 * (data.k : ZMod 5) := hcongruence
        _ = ((8 : ZMod 5) * data.k) * 1 := by ring
  have haCast : (a : ZMod 5) = 1 ∨ (a : ZMod 5) = 4 := by
    rcases haFive with haFive | haFive
    · left
      exact (ZMod.natCast_eq_natCast_iff' a 1 5).mpr (by simpa using haFive)
    · right
      exact (ZMod.natCast_eq_natCast_iff' a 4 5).mpr (by simpa using haFive)
  have haSq : (a : ZMod 5) * (a : ZMod 5) = 1 := by
    rcases haCast with haCast | haCast <;> rw [haCast] <;> decide
  have hP : (data.P : ZMod 5) = (a : ZMod 5) := by
    calc
      (data.P : ZMod 5) = 1 * data.P := by ring
      _ = ((a : ZMod 5) * a) * data.P := by rw [haSq]
      _ = (a : ZMod 5) * ((a : ZMod 5) * data.P) := by ring
      _ = a := by rw [hAP]; ring
  exact (ZMod.natCast_eq_natCast_iff' data.P a 5).mp hP

structure OneTwoFiveOddMultipleWitness (a : ℕ) where
  beta : ℕ
  rho : ℕ
  s : ℤ
  c : ℕ
  beta_prime : Nat.Prime beta
  beta_mod_eight : beta % 8 = 3
  determinant :
    ((5 * a : ℕ) : ℤ) *
        (((2 * beta : ℕ) : ℤ) * c - ((2 * rho : ℕ) : ℤ) ^ 2) -
      ((2 * beta : ℕ) : ℤ) * s ^ 2 = 10

def OneTwoFiveOddMultipleWitness.form {a : ℕ}
    (witness : OneTwoFiveOddMultipleWitness a) : Matrix (Fin 3) (Fin 3) ℤ :=
  dicksonDeterminantTenForm (5 * a) (2 * witness.beta) (2 * witness.rho)
    witness.s witness.c

theorem OneTwoFiveOddMultipleWitness.form_posDef {a : ℕ}
    (witness : OneTwoFiveOddMultipleWitness a) (ha : 0 < a) :
    witness.form.PosDef := by
  apply dicksonDeterminantTenForm_posDef
  · exact_mod_cast Nat.mul_pos (by norm_num : 0 < 5) ha
  · exact_mod_cast Nat.mul_pos (by norm_num : 0 < 2) witness.beta_prime.pos
  · simpa using witness.determinant

theorem OneTwoFiveOddMultipleWitness.form_det {a : ℕ}
    (witness : OneTwoFiveOddMultipleWitness a) : witness.form.det = 10 := by
  rw [OneTwoFiveOddMultipleWitness.form, det_dicksonDeterminantTenForm]
  simpa using witness.determinant

theorem OneTwoFiveOddMultipleWitness.twice_beta_mod_sixteen {a : ℕ}
    (witness : OneTwoFiveOddMultipleWitness a) :
    (2 * witness.beta) % 16 = 6 := by
  have hbeta16lt := Nat.mod_lt witness.beta (by norm_num : 0 < 16)
  have hmodmod : (witness.beta % 16) % 8 = witness.beta % 8 :=
    Nat.mod_mod_of_dvd witness.beta (by norm_num : 8 ∣ 16)
  have hbetaEight := witness.beta_mod_eight
  have hcases : witness.beta % 16 = 3 ∨ witness.beta % 16 = 11 := by omega
  rcases hcases with h | h
  · rw [Nat.mul_mod, h]
  · rw [Nat.mul_mod, h]

theorem oneTwoFiveTernaryForm_represents_of_oddMultipleWitness
    (hclassification : DeterminantTenClassification) {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (witness : OneTwoFiveOddMultipleWitness a) :
    Represents oneTwoFiveTernaryForm ((5 * a : ℕ) : ℤ) := by
  obtain ⟨change, hchange, hcanonical | hcanonical | hcanonical | hcanonical⟩ :=
    hclassification witness.form (witness.form_posDef ha) witness.form_det
  · rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        (5 * a) (2 * witness.beta) (2 * witness.rho) witness.s witness.c)
  · exfalso
    apply determinantTenFormJ_not_represents_mod_sixteen_six
      (2 * witness.beta) witness.twice_beta_mod_sixteen
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        (5 * a) (2 * witness.beta) (2 * witness.rho) witness.s witness.c)
  · exfalso
    apply determinantTenFormK_not_represents_mod_sixteen_six
      (2 * witness.beta) witness.twice_beta_mod_sixteen
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_second
        (5 * a) (2 * witness.beta) (2 * witness.rho) witness.s witness.c)
  · exfalso
    apply determinantTenFormL_not_represents_odd (5 * a) (Odd.mul (by norm_num) haOdd)
    rw [← hcanonical]
    exact (represents_gram_iff_of_isUnit hchange).2
      (dicksonDeterminantTenForm_represents_first
        (5 * a) (2 * witness.beta) (2 * witness.rho) witness.s witness.c)

private theorem odd_multiple_determinant_minus {a beta k rho P c : ℕ}
    (hbeta : beta + 5 = 8 * a * k)
    (hcongruence : beta * P = 8 * k + 10 * rho ^ 2)
    (hcoefficient : (5 : ℤ) * c = P + a - 2) :
    ((5 * a : ℕ) : ℤ) *
        (((2 * beta : ℕ) : ℤ) * c - ((2 * rho : ℕ) : ℤ) ^ 2) -
      ((2 * beta : ℕ) : ℤ) * (1 - (a : ℤ)) ^ 2 = 10 := by
  have hbetaInt : (beta : ℤ) + 5 = 8 * a * k := by exact_mod_cast hbeta
  have hcongruenceInt : (beta : ℤ) * P = 8 * k + 10 * (rho : ℤ) ^ 2 := by
    exact_mod_cast hcongruence
  push_cast
  calc
    5 * (a : ℤ) * (2 * beta * c - (2 * rho) ^ 2) -
        2 * beta * (1 - a) ^ 2 =
        2 * ((a : ℤ) * beta * P - beta - 10 * a * rho ^ 2) := by
          linear_combination 2 * (a : ℤ) * beta * hcoefficient
    _ = 2 * (8 * (a : ℤ) * k - beta) := by
      linear_combination 2 * (a : ℤ) * hcongruenceInt
    _ = 10 := by linear_combination -2 * hbetaInt

private theorem odd_multiple_determinant_plus {a beta k rho P c : ℕ}
    (hbeta : beta + 5 = 8 * a * k)
    (hcongruence : beta * P = 8 * k + 10 * rho ^ 2)
    (hcoefficient : (5 : ℤ) * c = P + a + 2) :
    ((5 * a : ℕ) : ℤ) *
        (((2 * beta : ℕ) : ℤ) * c - ((2 * rho : ℕ) : ℤ) ^ 2) -
      ((2 * beta : ℕ) : ℤ) * (1 + (a : ℤ)) ^ 2 = 10 := by
  have hbetaInt : (beta : ℤ) + 5 = 8 * a * k := by exact_mod_cast hbeta
  have hcongruenceInt : (beta : ℤ) * P = 8 * k + 10 * (rho : ℤ) ^ 2 := by
    exact_mod_cast hcongruence
  push_cast
  calc
    5 * (a : ℤ) * (2 * beta * c - (2 * rho) ^ 2) -
        2 * beta * (1 + a) ^ 2 =
        2 * ((a : ℤ) * beta * P - beta - 10 * a * rho ^ 2) := by
          linear_combination 2 * (a : ℤ) * beta * hcoefficient
    _ = 2 * (8 * (a : ℤ) * k - beta) := by
      linear_combination 2 * (a : ℤ) * hcongruenceInt
    _ = 10 := by linear_combination -2 * hbetaInt

theorem exists_oneTwoFiveOddMultipleWitness {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (haFive : a % 5 = 1 ∨ a % 5 = 4) :
    Nonempty (OneTwoFiveOddMultipleWitness a) := by
  let rootData := Classical.choice
    (exists_oneTwoFiveOddMultipleRootData ha haOdd haFive)
  have hPmod := rootData.P_mod_five haFive
  rcases haFive with haFive | haFive
  · let c := (rootData.P + a - 2) / 5
    have htwoLe : 2 ≤ rootData.P + a := by
      have hPpos : 0 < rootData.P := by
        have hPne : rootData.P % 5 ≠ 0 := by omega
        exact Nat.pos_of_ne_zero (fun hzero => hPne (by simp [hzero]))
      omega
    have hmod : (rootData.P + a - 2) % 5 = 0 := by omega
    have hcoefficient : 5 * c = rootData.P + a - 2 := by
      apply Nat.mul_div_cancel'
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hcoefficientInt : (5 : ℤ) * c = rootData.P + a - 2 := by
      calc
        (5 : ℤ) * c = ((5 * c : ℕ) : ℤ) := by push_cast; rfl
        _ = ((rootData.P + a - 2 : ℕ) : ℤ) := by rw [hcoefficient]
        _ = rootData.P + a - 2 := by rw [Nat.cast_sub htwoLe]; push_cast; rfl
    refine ⟨{
      beta := rootData.beta
      rho := rootData.rho
      s := 1 - (a : ℤ)
      c := c
      beta_prime := rootData.beta_prime
      beta_mod_eight := rootData.beta_mod_eight
      determinant := ?_
    }⟩
    exact odd_multiple_determinant_minus rootData.beta_add_five
      rootData.congruence hcoefficientInt
  · let c := (rootData.P + a + 2) / 5
    have hmod : (rootData.P + a + 2) % 5 = 0 := by omega
    have hcoefficient : 5 * c = rootData.P + a + 2 := by
      apply Nat.mul_div_cancel'
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod
    have hcoefficientInt : (5 : ℤ) * c = rootData.P + a + 2 := by
      exact_mod_cast hcoefficient
    refine ⟨{
      beta := rootData.beta
      rho := rootData.rho
      s := 1 + (a : ℤ)
      c := c
      beta_prime := rootData.beta_prime
      beta_mod_eight := rootData.beta_mod_eight
      determinant := ?_
    }⟩
    exact odd_multiple_determinant_plus rootData.beta_add_five
      rootData.congruence hcoefficientInt

theorem oneTwoFive_odd_reduced_multiple_five {a : ℕ} (ha : 0 < a)
    (haOdd : Odd a) (haFive : a % 5 = 1 ∨ a % 5 = 4) :
    Represents oneTwoFiveTernaryForm ((5 * a : ℕ) : ℤ) := by
  let witness := Classical.choice
    (exists_oneTwoFiveOddMultipleWitness ha haOdd haFive)
  exact oneTwoFiveTernaryForm_represents_of_oddMultipleWitness
    determinantTen_classification ha haOdd witness

theorem oneTwoFive_exception_mul_twentyFive {n : ℕ}
    (hn : IsOneTwoFiveException n) : IsOneTwoFiveException (25 * n) := by
  obtain ⟨exponent, k, hn | hn⟩ := hn
  · refine ⟨exponent + 1, k, Or.inl ?_⟩
    rw [hn, pow_succ]
    ring
  · refine ⟨exponent + 1, k, Or.inr ?_⟩
    rw [hn, pow_succ]
    ring

theorem oneTwoFive_odd_nonexception :
    ∀ n : ℕ, 0 < n → Odd n → ¬ IsOneTwoFiveException n →
      Represents oneTwoFiveTernaryForm (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n inductionHypothesis =>
      intro hnPos hnOdd hnException
      by_cases hTwentyFive : 25 ∣ n
      · let quotient := n / 25
        have hnEqual : n = 25 * quotient := by
          simpa [quotient, Nat.mul_comm] using (Nat.div_mul_cancel hTwentyFive).symm
        have hquotientPos : 0 < quotient := by
          rw [hnEqual] at hnPos
          omega
        have hquotientLt : quotient < n := by
          rw [hnEqual]
          omega
        have hquotientOdd : Odd quotient := by
          rw [hnEqual] at hnOdd
          exact Nat.Odd.of_mul_right hnOdd
        have hquotientException : ¬ IsOneTwoFiveException quotient := by
          intro hException
          apply hnException
          simpa [hnEqual] using oneTwoFive_exception_mul_twentyFive hException
        have hquotientRep := inductionHypothesis quotient hquotientLt hquotientPos
          hquotientOdd hquotientException
        have hscaled := Submission.Helpers.represents_mul_sq hquotientRep 5
        convert hscaled using 1
        norm_num [hnEqual, pow_two]
      · by_cases hFive : 5 ∣ n
        · let a := n / 5
          have hnEqual : n = 5 * a := by
            simpa [a, Nat.mul_comm] using (Nat.div_mul_cancel hFive).symm
          have haPos : 0 < a := by
            rw [hnEqual] at hnPos
            omega
          have haOdd : Odd a := by
            rw [hnEqual] at hnOdd
            exact Nat.Odd.of_mul_right hnOdd
          have haModNe : a % 5 ≠ 0 := by
            intro haMod
            apply hTwentyFive
            have hFiveA : 5 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr haMod
            rw [hnEqual, show 25 = 5 * 5 by norm_num]
            exact mul_dvd_mul_left 5 hFiveA
          have haModNotTwo : a % 5 ≠ 2 := by
            intro haMod
            apply hnException
            refine ⟨0, a / 5, Or.inl ?_⟩
            rw [pow_zero, one_mul, hnEqual]
            have hdecomposition := Nat.mod_add_div a 5
            omega
          have haModNotThree : a % 5 ≠ 3 := by
            intro haMod
            apply hnException
            refine ⟨0, a / 5, Or.inr ?_⟩
            rw [pow_zero, one_mul, hnEqual]
            have hdecomposition := Nat.mod_add_div a 5
            omega
          have haFive : a % 5 = 1 ∨ a % 5 = 4 := by
            have haModLt := Nat.mod_lt a (by norm_num : 0 < 5)
            omega
          simpa [hnEqual] using
            (oneTwoFive_odd_reduced_multiple_five haPos haOdd haFive)
        · have hnotTwo : ¬2 ∣ n := by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hnOdd]
            norm_num
          have hnTwo : Nat.Coprime n 2 :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr hnotTwo).symm
          have hnFive : Nat.Coprime n 5 :=
            (Nat.prime_five.coprime_iff_not_dvd.mpr hFive).symm
          have hnTen : Nat.Coprime n 10 := by
            simpa using hnTwo.mul_right hnFive
          exact oneTwoFive_primitive_coprime n hnPos hnTen

end Submission.Escalator
