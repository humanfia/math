import Submission.Escalator.DeterminantSevenPrimitiveArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix NumberTheorySymbols

namespace Submission.Escalator

def IsSevenSquareResidue (a : ℕ) : Prop :=
  a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4

theorem coprime_seven_of_sevenSquareResidue {a : ℕ}
    (ha : IsSevenSquareResidue a) : Nat.Coprime a 7 := by
  rw [Nat.coprime_comm, Nat.prime_seven.coprime_iff_not_dvd,
    Nat.dvd_iff_mod_eq_zero]
  rcases ha with ha | ha | ha <;> omega

structure DeterminantSevenMultipleProgressionPrime (a : ℕ) where
  beta : ℕ
  k : ℕ
  beta_prime : Nat.Prime beta
  beta_gt : 8 * a < beta
  beta_relation : 7 * beta + 1 = 8 * a * k

theorem exists_determinantSevenMultipleProgressionPrime {a : ℕ}
    (ha : 0 < a) (haResidue : IsSevenSquareResidue a) :
    Nonempty (DeterminantSevenMultipleProgressionPrime a) := by
  classical
  let modulus := 8 * a
  have hmodulusPos : 0 < modulus := by simp [modulus, ha]
  have hsevenA : Nat.Coprime 7 a :=
    (coprime_seven_of_sevenSquareResidue haResidue).symm
  have hsevenEight : Nat.Coprime 7 8 := by norm_num
  have hsevenModulus : Nat.Coprime 7 modulus := by
    simpa [modulus] using hsevenEight.mul_right hsevenA
  have hsevenUnit : IsUnit (7 : ZMod modulus) :=
    (ZMod.isUnit_iff_coprime 7 modulus).mpr hsevenModulus
  have hsevenInvUnit : IsUnit ((7 : ZMod modulus)⁻¹) := by
    simpa using (ZMod.isUnit_inv (m := modulus) (n := (7 : ℤ))
      (by simpa using hsevenUnit))
  have hresidueUnit : IsUnit (-((7 : ZMod modulus)⁻¹)) :=
    IsUnit.neg hsevenInvUnit
  haveI : NeZero modulus := ⟨Nat.ne_of_gt hmodulusPos⟩
  obtain ⟨beta, hbetaGt, hbetaPrime, hbetaEq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := modulus)
      (a := -((7 : ZMod modulus)⁻¹)) hresidueUnit modulus
  have hzero : ((7 * beta + 1 : ℕ) : ZMod modulus) = 0 := by
    push_cast
    rw [hbetaEq]
    calc
      (7 : ZMod modulus) * -((7 : ZMod modulus)⁻¹) + 1 =
          -((7 : ZMod modulus) * (7 : ZMod modulus)⁻¹) + 1 := by ring
      _ = 0 := by
        rw [ZMod.mul_inv_of_unit (7 : ZMod modulus) hsevenUnit]
        ring
  have hdiv : modulus ∣ 7 * beta + 1 :=
    (ZMod.natCast_eq_zero_iff (7 * beta + 1) modulus).mp hzero
  let k := (7 * beta + 1) / modulus
  have hrelation : 7 * beta + 1 = 8 * a * k := by
    have hmul : modulus * k = 7 * beta + 1 := Nat.mul_div_cancel' hdiv
    simpa [modulus, k] using hmul.symm
  exact ⟨{
    beta := beta
    k := k
    beta_prime := hbetaPrime
    beta_gt := by simpa [modulus] using hbetaGt
    beta_relation := hrelation
  }⟩

theorem DeterminantSevenMultipleProgressionPrime.beta_mod_eight {a : ℕ}
    (data : DeterminantSevenMultipleProgressionPrime a) :
    data.beta % 8 = 1 := by
  have hmod : (7 * data.beta + 1) % 8 = 0 := by
    rw [data.beta_relation]
    apply Nat.dvd_iff_mod_eq_zero.mp
    refine ⟨a * data.k, ?_⟩
    ring
  have hbetaLt := Nat.mod_lt data.beta (by norm_num : 0 < 8)
  interval_cases hbeta : data.beta % 8
  all_goals norm_num [Nat.add_mod, Nat.mul_mod, hbeta] at hmod
  all_goals rfl

private theorem half_sevenSquareResidue {a b : ℕ} (ha : a = 2 * b)
    (haResidue : IsSevenSquareResidue a) : IsSevenSquareResidue b := by
  unfold IsSevenSquareResidue at haResidue ⊢
  have hbLt := Nat.mod_lt b (by norm_num : 0 < 7)
  interval_cases hb : b % 7
  all_goals norm_num [ha, Nat.mul_mod, hb] at haResidue
  all_goals norm_num [hb]

private theorem jacobi_seven_eq_neg_one {a : ℕ} (haOdd : Odd a)
    (haResidue : IsSevenSquareResidue a) : J(7 | a) = J(-1 | a) := by
  have hJaSeven : J((a : ℤ) | 7) = 1 := by
    rw [jacobiSym.mod_left, ← Int.natCast_emod]
    rcases haResidue with ha | ha | ha <;> rw [ha] <;> norm_num
  have haFourLt := Nat.mod_lt a (by norm_num : 0 < 4)
  have haFourOdd : a % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 4)]
    exact Nat.odd_iff.mp haOdd
  have haCases : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases haCases with haFour | haFour
  · calc
      J(7 | a) = J((a : ℤ) | 7) :=
        jacobiSym.quadratic_reciprocity_one_mod_four' (by norm_num) haFour
      _ = 1 := hJaSeven
      _ = J(-1 | a) := by
        rw [jacobiSym.at_neg_one haOdd, ZMod.χ₄_nat_one_mod_four haFour]
  · calc
      J(7 | a) = -J((a : ℤ) | 7) :=
        jacobiSym.quadratic_reciprocity_three_mod_four (by norm_num) haFour
      _ = -1 := by rw [hJaSeven]
      _ = J(-1 | a) := by
        rw [jacobiSym.at_neg_one haOdd, ZMod.χ₄_nat_three_mod_four haFour]

theorem jacobi_neg_of_seven_relation {a beta : ℕ} (ha : 0 < a)
    (hbetaEight : beta % 8 = 1) (haResidue : IsSevenSquareResidue a)
    (hdiv : a ∣ 7 * beta + 1) : J(-((a : ℕ) : ℤ) | beta) = 1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      have hbetaOdd : Odd beta := by
        rw [Nat.odd_iff]
        omega
      have hbetaFour : beta % 4 = 1 := by omega
      by_cases haOdd : Odd a
      · have hJseven := jacobi_seven_eq_neg_one haOdd haResidue
        have hdivInt : (a : ℤ) ∣ 7 * (beta : ℤ) + 1 := by
          exact_mod_cast hdiv
        have hmodEq : (7 * (beta : ℤ) : ℤ) ≡ (-1 : ℤ) [ZMOD (a : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have hneg : (-1 : ℤ) - 7 * (beta : ℤ) = -(7 * (beta : ℤ) + 1) := by ring
          rw [hneg]
          exact dvd_neg.mpr hdivInt
        have hJmod : J((7 * beta : ℕ) | a) = J(-1 | a) := by
          simpa [Nat.cast_mul] using jacobiSym.mod_left' hmodEq.eq
        have heq : J(7 | a) * J((beta : ℤ) | a) = J(-1 | a) := by
          rw [← jacobiSym.mul_left]
          exact hJmod
        have haFourLt := Nat.mod_lt a (by norm_num : 0 < 4)
        have haFourOdd : a % 4 % 2 = 1 := by
          rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 4)]
          exact Nat.odd_iff.mp haOdd
        have haCases : a % 4 = 1 ∨ a % 4 = 3 := by omega
        have hJbetaA : J((beta : ℤ) | a) = 1 := by
          rcases haCases with haFour | haFour
          · have hJminus : J(-1 | a) = 1 := by
              rw [jacobiSym.at_neg_one haOdd, ZMod.χ₄_nat_one_mod_four haFour]
            rw [hJseven, hJminus] at heq
            simpa using heq
          · have hJminus : J(-1 | a) = -1 := by
              rw [jacobiSym.at_neg_one haOdd, ZMod.χ₄_nat_three_mod_four haFour]
            rw [hJseven, hJminus] at heq
            linarith
        have hJaBeta : J((a : ℤ) | beta) = 1 := by
          calc
            J((a : ℤ) | beta) = J((beta : ℤ) | a) :=
              jacobiSym.quadratic_reciprocity_one_mod_four' haOdd hbetaFour
            _ = 1 := hJbetaA
        calc
          J(-((a : ℕ) : ℤ) | beta) =
              ZMod.χ₄ beta * J((a : ℤ) | beta) := jacobiSym.neg (a : ℤ) hbetaOdd
          _ = 1 := by
            rw [ZMod.χ₄_nat_one_mod_four hbetaFour, hJaBeta]
            norm_num
      · have haEven : Even a := Nat.not_odd_iff_even.mp haOdd
        obtain ⟨b, hb⟩ := haEven
        have haEq : a = 2 * b := by omega
        have hbPos : 0 < b := by omega
        have hbLt : b < a := by omega
        have hbResidue : IsSevenSquareResidue b :=
          half_sevenSquareResidue haEq haResidue
        have hbDvdA : b ∣ a := by
          refine ⟨2, ?_⟩
          omega
        have hbDiv : b ∣ 7 * beta + 1 := dvd_trans hbDvdA hdiv
        have hInduction := ih b hbLt hbPos hbResidue hbDiv
        have hJtwo : J(2 | beta) = 1 := by
          calc
            J(2 | beta) = ZMod.χ₈ beta := jacobiSym.at_two hbetaOdd
            _ = 1 := by
              rw [ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp hbetaOdd,
                hbetaEight]
              norm_num
        calc
          J(-((a : ℕ) : ℤ) | beta) = J((2 : ℤ) * (-(b : ℤ)) | beta) := by
            congr 2
            rw [haEq]
            push_cast
            ring
          _ = J(2 | beta) * J(-(b : ℤ) | beta) := jacobiSym.mul_left _ _ _
          _ = 1 := by rw [hJtwo, hInduction]; norm_num

structure DeterminantSevenMultipleRootData (a : ℕ)
    extends DeterminantSevenMultipleProgressionPrime a where
  r : ℕ
  root : beta ∣ 8 * k + r ^ 2

theorem exists_determinantSevenMultipleRootData {a : ℕ} (ha : 0 < a)
    (haResidue : IsSevenSquareResidue a) :
    Nonempty (DeterminantSevenMultipleRootData a) := by
  let progression := Classical.choice
    (exists_determinantSevenMultipleProgressionPrime ha haResidue)
  have hJ := jacobi_neg_of_seven_relation ha progression.beta_mod_eight
    haResidue (by
      refine ⟨8 * progression.k, ?_⟩
      rw [progression.beta_relation]
      ring)
  letI : Fact (Nat.Prime progression.beta) := ⟨progression.beta_prime⟩
  have hsquare : IsSquare (-((a : ℕ) : ZMod progression.beta)) := by
    simpa [Int.cast_neg, Int.cast_natCast] using
      (ZMod.isSquare_of_jacobiSym_eq_one (p := progression.beta)
        (a := (-((a : ℕ) : ℤ))) hJ)
  obtain ⟨squareRoot, hsquareRoot⟩ := hsquare
  have hsquareRoot' : squareRoot ^ 2 = -(a : ZMod progression.beta) := by
    rw [pow_two, ← hsquareRoot]
  let P := 8 * progression.k
  have hAPNat : a * P = 7 * progression.beta + 1 := by
    dsimp [P]
    rw [progression.beta_relation]
    ring
  have hAP : (a : ZMod progression.beta) * (P : ZMod progression.beta) = 1 := by
    calc
      (a : ZMod progression.beta) * (P : ZMod progression.beta) =
          ((a * P : ℕ) : ZMod progression.beta) := by push_cast; rfl
      _ = ((7 * progression.beta + 1 : ℕ) : ZMod progression.beta) := by
        rw [hAPNat]
      _ = 1 := by push_cast; simp
  let transformedRoot : ZMod progression.beta :=
    (P : ZMod progression.beta) * squareRoot
  have htransformedSquare : transformedRoot ^ 2 = -(P : ZMod progression.beta) := by
    dsimp [transformedRoot]
    calc
      ((P : ZMod progression.beta) * squareRoot) ^ 2 =
          (P : ZMod progression.beta) ^ 2 * squareRoot ^ 2 := by ring
      _ = (P : ZMod progression.beta) ^ 2 * (-(a : ZMod progression.beta)) := by
        rw [hsquareRoot']
      _ = -(P : ZMod progression.beta) *
          ((a : ZMod progression.beta) * (P : ZMod progression.beta)) := by ring
      _ = -(P : ZMod progression.beta) := by rw [hAP]; ring
  have hroot : progression.beta ∣ P + transformedRoot.val ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff
      (P + transformedRoot.val ^ 2) progression.beta).mp
    push_cast
    rw [ZMod.natCast_zmod_val, htransformedSquare]
    ring
  exact ⟨{
    toDeterminantSevenMultipleProgressionPrime := progression
    r := transformedRoot.val
    root := by simpa [P] using hroot
  }⟩

theorem exists_determinantSevenMultipleWitness {a : ℕ} (ha : 0 < a)
    (haResidue : IsSevenSquareResidue a) :
    Nonempty (DeterminantSevenWitness (7 * a)) := by
  let rootData := Classical.choice
    (exists_determinantSevenMultipleRootData ha haResidue)
  let P := 8 * rootData.k
  let c := (P + rootData.r ^ 2) / rootData.beta
  have hquotient : rootData.beta * c = P + rootData.r ^ 2 := by
    exact Nat.mul_div_cancel' (by simpa [P] using rootData.root)
  have hquotientInt :
      (rootData.beta : ℤ) * c = P + rootData.r ^ 2 := by
    exact_mod_cast hquotient
  have hrelationInt :
      7 * (rootData.beta : ℤ) + 1 = (a : ℤ) * P := by
    have hcast :
        7 * (rootData.beta : ℤ) + 1 = 8 * (a : ℤ) * rootData.k := by
      exact_mod_cast rootData.beta_relation
    calc
      7 * (rootData.beta : ℤ) + 1 = 8 * (a : ℤ) * rootData.k := hcast
      _ = (a : ℤ) * P := by simp [P]; ring
  refine ⟨{
    beta := rootData.beta
    r := rootData.r
    s := 7
    c := c
    beta_prime := rootData.beta_prime
    beta_mod_eight := rootData.beta_mod_eight
    determinant := ?_
  }⟩
  calc
    ((7 * a : ℕ) : ℤ) *
          ((rootData.beta : ℤ) * c - (rootData.r : ℤ) ^ 2) -
        (rootData.beta : ℤ) * (7 : ℤ) ^ 2 =
        7 * ((a : ℤ) * P - 7 * rootData.beta) := by
          rw [hquotientInt]
          push_cast
          ring
    _ = 7 := by nlinarith only [hrelationInt]

theorem determinantSeven_genus_represents_valuation_one {a : ℕ}
    (ha : 0 < a) (haResidue : IsSevenSquareResidue a) :
    Represents sevenAdicTernaryForm ((7 * a : ℕ) : ℤ) ∨
      Represents determinantSevenFForm ((7 * a : ℕ) : ℤ) := by
  let witness := Classical.choice
    (exists_determinantSevenMultipleWitness ha haResidue)
  exact determinantSeven_genus_represents_of_witness
    determinantSeven_classification (Nat.mul_pos (by norm_num) ha) witness

end Submission.Escalator
